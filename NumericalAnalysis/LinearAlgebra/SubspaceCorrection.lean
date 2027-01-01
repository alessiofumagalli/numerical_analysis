/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.LinearAlgebra.Richardson
public import NumericalAnalysis.Variational.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Subspace corrections: Schwarz methods and two-grid methods

The inner product is the energy of a symmetric and coercive problem. In each subspace `S i` the
problem for the residual is solved exactly, so the correction of the error is the orthogonal
projection on `S i`. The corrections can be added all together (additive Schwarz, block Jacobi) or
used one after the other (alternating method of Schwarz, block Gauss-Seidel, multigrid with
Gauss-Seidel smoothing).

## Main results

* `schwarz_lower_iff`: the lower bound of the additive operator is equivalent to the existence of a
  stable decomposition, with the same constant; `inner_additiveSchwarz_le`: upper bound with the
  largest number of subspaces that interact; `norm_additive_richardson_le`: the rate that follows.
* `successive_iff`: the successive corrections contract the error by `√(1 - 1 / K)` if and only if
  there is a decomposition with constant `K` (identity of Xu and Zikatanov).
* `norm_sq_correctionError_le`: a bound of `K` with the stable decomposition.
* `two_grid_post`, `two_grid_pre`: a smoother and a coarse space; `relaxation_smoothing`.
-/

@[expose] public section

namespace NumericalAnalysis

open Finset
open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-! ### Additive methods -/

section Additive

variable {ι : Type*} (s : Finset ι) (S : ι → Submodule ℝ V) [∀ i, (S i).HasOrthogonalProjection]

/-- The sum of the corrections in all the subspaces. -/
noncomputable def additiveSchwarz : V →L[ℝ] V := ∑ i ∈ s, (S i).starProjection

theorem additiveSchwarz_apply (v : V) :
    additiveSchwarz s S v = ∑ i ∈ s, (S i).starProjection v := by
  simp [additiveSchwarz]

theorem inner_additiveSchwarz (v w : V) :
    ⟪additiveSchwarz s S v, w⟫_ℝ = ∑ i ∈ s, ⟪(S i).starProjection v, (S i).starProjection w⟫_ℝ := by
  rw [additiveSchwarz_apply, sum_inner]
  refine sum_congr rfl fun i _ => ?_
  rw [← (S i).inner_starProjection_left_eq_right ((S i).starProjection v) w,
    (S i).starProjection_eq_self_iff.2 ((S i).starProjection_apply_mem v)]

theorem inner_additiveSchwarz_self (v : V) :
    ⟪additiveSchwarz s S v, v⟫_ℝ = ∑ i ∈ s, ‖(S i).starProjection v‖ ^ 2 := by
  simp [inner_additiveSchwarz]

/-- **Lower bound of the additive method** (lemma of Lions, with its converse): the constant is the
best one in the decompositions `v = ∑ x i`. -/
theorem schwarz_lower_iff [CompleteSpace V] {C : ℝ} (hC : 0 < C) :
    (∀ v, ‖v‖ ^ 2 ≤ C * ⟪additiveSchwarz s S v, v⟫_ℝ) ↔
      ∀ v, ∃ x : ι → V, (∀ i, x i ∈ S i) ∧ ∑ i ∈ s, x i = v ∧ ∑ i ∈ s, ‖x i‖ ^ 2 ≤ C * ‖v‖ ^ 2 := by
  constructor
  · intro h v
    -- `u` is the inverse of the operator applied to `v`
    obtain ⟨u, hu, hn, -⟩ := lax_milgram ((innerSL ℝ).comp (additiveSchwarz s S)) (innerSL ℝ v)
      (inv_pos.2 hC) fun w => by
        rw [inv_mul_le_iff₀ hC]; exact h w
    have hu : ∀ w, ⟪additiveSchwarz s S u, w⟫_ℝ = ⟪v, w⟫_ℝ := hu
    rw [innerSL_apply_norm, div_inv_eq_mul] at hn
    refine ⟨fun i => (S i).starProjection u, fun i => (S i).starProjection_apply_mem u, ?_, ?_⟩
    · rw [← additiveSchwarz_apply]
      exact ext_inner_right ℝ hu
    · rw [← inner_additiveSchwarz_self, hu]
      calc ⟪v, u⟫_ℝ ≤ ‖v‖ * (‖v‖ * C) := (real_inner_le_norm _ _).trans (by gcongr)
        _ = C * ‖v‖ ^ 2 := by ring
  · intro h v
    obtain ⟨x, hx, hsum, hle⟩ := h v
    have h1 : ‖v‖ ^ 2 = ∑ i ∈ s, ⟪x i, (S i).starProjection v⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq]
      nth_rw 1 [← hsum]
      rw [sum_inner]
      refine sum_congr rfl fun i _ => ?_
      rw [← (S i).inner_starProjection_left_eq_right, (S i).starProjection_eq_self_iff.2 (hx i)]
    have h2 : (‖v‖ ^ 2) ^ 2 ≤ C * ‖v‖ ^ 2 * ⟪additiveSchwarz s S v, v⟫_ℝ := by
      have h3 : ‖v‖ ^ 2 ≤ ∑ i ∈ s, ‖x i‖ * ‖(S i).starProjection v‖ :=
        h1.trans_le (sum_le_sum fun i _ => real_inner_le_norm _ _)
      refine (pow_le_pow_left₀ (sq_nonneg _) h3 2).trans ((sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_)
      rw [inner_additiveSchwarz_self]
      gcongr
    rcases (sq_nonneg ‖v‖).eq_or_lt with h0 | h0
    · rw [← h0, inner_additiveSchwarz_self]; positivity
    · refine le_of_mul_le_mul_left ?_ h0
      linarith

open Classical in
/-- **Upper bound of the additive method**: `N` is the largest number of subspaces that are not
orthogonal to one of them, itself included. -/
theorem inner_additiveSchwarz_le {N : ℕ} (hN : ∀ i ∈ s, #{j ∈ s | ¬ S i ⟂ S j} ≤ N) (v : V) :
    ⟪additiveSchwarz s S v, v⟫_ℝ ≤ N * ‖v‖ ^ 2 := by
  let u := fun i => (S i).starProjection v
  -- the pairs that are not orthogonal
  have h1 : ∀ i ∈ s, ∀ j ∈ s, ⟪u i, u j⟫_ℝ ≤
      (if ¬ S i ⟂ S j then ‖u i‖ ^ 2 / 2 else 0) + if ¬ S j ⟂ S i then ‖u j‖ ^ 2 / 2 else 0 := by
    intro i _ j _
    by_cases h : S i ⟂ S j
    · have h' := h.symm
      have h0 : ⟪u i, u j⟫_ℝ = 0 := Submodule.isOrtho_iff_inner_eq.1 h _
        ((S i).starProjection_apply_mem v) _ ((S j).starProjection_apply_mem v)
      simp [h, h', h0]
    · have h' : ¬ S j ⟂ S i := fun h2 => h h2.symm
      rw [ite_eq_left h, ite_eq_left h']
      linarith [real_inner_le_norm (u i) (u j), two_mul_le_add_sq ‖u i‖ ‖u j‖]
  have h2 : ∑ i ∈ s, ∑ j ∈ s, (if ¬ S i ⟂ S j then ‖u i‖ ^ 2 / 2 else 0) ≤
      N / 2 * ∑ i ∈ s, ‖u i‖ ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have : (#{j ∈ s | ¬ S i ⟂ S j} : ℝ) ≤ N := by exact_mod_cast hN i hi
    nlinarith [sq_nonneg ‖u i‖]
  have h3 : ‖additiveSchwarz s S v‖ ^ 2 ≤ N * ⟪additiveSchwarz s S v, v⟫_ℝ := by
    have h4 : additiveSchwarz s S v = ∑ i ∈ s, u i := additiveSchwarz_apply s S v
    rw [inner_additiveSchwarz_self, ← real_inner_self_eq_norm_sq, h4, sum_inner]
    simp only [inner_sum]
    refine (sum_le_sum fun i hi => sum_le_sum fun j hj => h1 i hi j hj).trans ?_
    simp only [sum_add_distrib]
    rw [sum_comm (f := fun i j => if ¬ S j ⟂ S i then ‖u j‖ ^ 2 / 2 else 0)]
    linarith
  have h5 := real_inner_le_norm (additiveSchwarz s S v) v
  have h6 : ‖additiveSchwarz s S v‖ ≤ N * ‖v‖ := by
    rw [← one_mul ‖additiveSchwarz s S v‖]
    refine mul_le_of_mul_sq_le (norm_nonneg _) (by positivity) ?_
    rw [one_mul]
    refine h3.trans ((mul_le_mul_of_nonneg_left h5 N.cast_nonneg).trans (le_of_eq (by ring)))
  refine h5.trans ((mul_le_mul_of_nonneg_right h6 (norm_nonneg v)).trans (le_of_eq (by ring)))

open Classical in
/-- **Rate of the method of Richardson with the additive preconditioner**: with a stable
decomposition of constant `C` and at most `N` interactions the condition number is at most `N C`. -/
theorem norm_additive_richardson_le [CompleteSpace V] [Nontrivial V] {C : ℝ} {N : ℕ} (hC : 0 < C)
    (h : ∀ v, ∃ x : ι → V, (∀ i, x i ∈ S i) ∧ ∑ i ∈ s, x i = v ∧
      ∑ i ∈ s, ‖x i‖ ^ 2 ≤ C * ‖v‖ ^ 2) (hN : ∀ i ∈ s, #{j ∈ s | ¬ S i ⟂ S j} ≤ N) :
    ‖1 - (2 / (1 / C + N)) • additiveSchwarz s S‖ ≤ (N * C - 1) / (N * C + 1) := by
  have hlow : ∀ v, 1 / C * ‖v‖ ^ 2 ≤ ⟪additiveSchwarz s S v, v⟫_ℝ := fun v => by
    rw [one_div, inv_mul_le_iff₀ hC]; exact (schwarz_lower_iff s S hC).2 h v
  have hup := inner_additiveSchwarz_le s S hN
  have hmM : 1 / C ≤ N := by
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact le_of_mul_le_mul_right ((hlow v).trans (hup v)) (by positivity)
  have hsymm : (additiveSchwarz s S).IsSymmetric := fun v w => by
    change ⟪additiveSchwarz s S v, w⟫_ℝ = ⟪v, additiveSchwarz s S w⟫_ℝ
    rw [real_inner_comm _ v, inner_additiveSchwarz, inner_additiveSchwarz]
    exact sum_congr rfl fun i _ => real_inner_comm _ _
  refine (norm_one_sub_optimal_smul_le hsymm (one_div_pos.2 hC) hmM hlow hup).trans (le_of_eq ?_)
  field_simp

end Additive

/-! ### Successive corrections -/

section Successive

variable (S : ℕ → Submodule ℝ V) [∀ i, (S i).HasOrthogonalProjection]

/-- The error after the corrections in the first `k` subspaces. -/
noncomputable def correctionError : ℕ → V →L[ℝ] V
  | 0 => ContinuousLinearMap.id ℝ V
  | k + 1 => (ContinuousLinearMap.id ℝ V - (S k).starProjection).comp (correctionError k)

theorem correctionError_succ (k : ℕ) (v : V) : correctionError S (k + 1) v =
    correctionError S k v - (S k).starProjection (correctionError S k v) := rfl

/-- The energy lost is the sum of the energies of the corrections. -/
theorem inner_sub_correctionError (J : ℕ) (v w : V) :
    ⟪v, w⟫_ℝ - ⟪correctionError S J v, correctionError S J w⟫_ℝ = ∑ j ∈ range J,
      ⟪(S j).starProjection (correctionError S j v), (S j).starProjection (correctionError S j w)⟫_ℝ
      := by
  induction J with
  | zero => simp [correctionError]
  | succ J ih =>
    rw [sum_range_succ, ← ih, correctionError_succ, correctionError_succ]
    set x := correctionError S J v
    set y := correctionError S J w
    have h1 : ⟪x, (S J).starProjection y⟫_ℝ =
        ⟪(S J).starProjection x, (S J).starProjection y⟫_ℝ := by
      rw [← (S J).inner_starProjection_left_eq_right, ← (S J).inner_starProjection_left_eq_right,
        (S J).starProjection_eq_self_iff.2 ((S J).starProjection_apply_mem x)]
    have h2 : ⟪(S J).starProjection x, y⟫_ℝ =
        ⟪(S J).starProjection x, (S J).starProjection y⟫_ℝ := by
      rw [← h1, (S J).inner_starProjection_left_eq_right]
    rw [inner_sub_left, inner_sub_right, inner_sub_right, h1, h2]
    ring

theorem sub_correctionError (J : ℕ) (v : V) : v - correctionError S J v =
    ∑ j ∈ range J, (S j).starProjection (correctionError S j v) := by
  induction J with
  | zero => simp [correctionError]
  | succ J ih => rw [sum_range_succ, ← ih, correctionError_succ]; abel

/-- The inner product with a decomposition, through the corrections. -/
theorem inner_sum_eq_sum_correction {x : ℕ → V} (hx : ∀ i, x i ∈ S i) (J : ℕ) (v : V) :
    ⟪∑ i ∈ range J, x i, v⟫_ℝ = ∑ j ∈ range J, ⟪(S j).starProjection (∑ i ∈ Ico j J, x i),
      (S j).starProjection (correctionError S j v)⟫_ℝ := by
  have hP : ∀ j y z, ⟪(S j).starProjection y, (S j).starProjection z⟫_ℝ =
      ⟪y, (S j).starProjection z⟫_ℝ := fun j y z => by
    rw [(S j).inner_starProjection_left_eq_right, (S j).starProjection_eq_self_iff.2
      ((S j).starProjection_apply_mem z)]
  simp only [hP]
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_range_succ, inner_add_left, ih, sum_range_succ, Nat.Ico_succ_singleton, sum_singleton]
    have h1 : ∀ j ∈ range J, ⟪∑ i ∈ Ico j (J + 1), x i,
        (S j).starProjection (correctionError S j v)⟫_ℝ =
        ⟪∑ i ∈ Ico j J, x i, (S j).starProjection (correctionError S j v)⟫_ℝ +
          ⟪x J, (S j).starProjection (correctionError S j v)⟫_ℝ := fun j hj => by
      rw [sum_Ico_succ_top (mem_range.1 hj).le, inner_add_left]
    rw [sum_congr rfl h1, sum_add_distrib, ← inner_sum, ← sub_correctionError,
      ← (S J).inner_starProjection_left_eq_right, (S J).starProjection_eq_self_iff.2 (hx J),
      inner_sub_right]
    ring

/-- Elements of the subspaces with given projections of the partial sums, from the last one. -/
theorem exists_partial_sums {w : ℕ → V} (hw : ∀ i, w i ∈ S i) (J : ℕ) :
    ∃ x : ℕ → V, (∀ i, x i ∈ S i) ∧
      ∀ j < J, (S j).starProjection (∑ i ∈ Ico j J, x i) = w j := by
  have key : ∀ k ≤ J, ∃ x : ℕ → V, (∀ i, x i ∈ S i) ∧
      ∀ j < J, J - k ≤ j → (S j).starProjection (∑ i ∈ Ico j J, x i) = w j := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨0, fun i => zero_mem _, fun j h1 h2 => by omega⟩
    | succ k ih =>
      intro hk
      obtain ⟨x, hx, hxw⟩ := ih (by omega)
      set m := J - (k + 1) with hm
      set t := ∑ i ∈ Ico (m + 1) J, x i with ht
      have hmem : w m - (S m).starProjection t ∈ S m :=
        sub_mem (hw m) ((S m).starProjection_apply_mem t)
      refine ⟨Function.update x m (w m - (S m).starProjection t), fun i => ?_, fun j hj hmj => ?_⟩
      · rcases eq_or_ne i m with rfl | hi
        · rwa [Function.update_self]
        · rw [Function.update_of_ne hi]; exact hx i
      · have hoff : ∀ l, m < l → ∑ i ∈ Ico l J, Function.update x m (w m - (S m).starProjection t) i
            = ∑ i ∈ Ico l J, x i := fun l hl => sum_congr rfl fun i hi =>
          Function.update_of_ne (by have := (mem_Ico.1 hi).1; omega) _ _
        rcases hmj.eq_or_lt with h | h
        · rw [← h, sum_eq_sum_Ico_succ_bot (by omega), Function.update_self, hoff _ (by omega),
            map_add, map_sub, (S m).starProjection_eq_self_iff.2 (hw m),
            (S m).starProjection_eq_self_iff.2 ((S m).starProjection_apply_mem t)]
          abel
        · rw [hoff j h]; exact hxw j hj (by omega)
  obtain ⟨x, hx, h⟩ := key J le_rfl
  exact ⟨x, hx, fun j hj => h j hj (by omega)⟩

/-- **Identity of Xu and Zikatanov**: the best constant in the decompositions of `v` gives exactly
the norm of the error after the corrections in `J` subspaces. -/
theorem successive_iff [CompleteSpace V] (J : ℕ) {K : ℝ} (hK : 0 < K) :
    (∀ v, ‖correctionError S J v‖ ^ 2 ≤ (1 - 1 / K) * ‖v‖ ^ 2) ↔
      ∀ v, ∃ x : ℕ → V, (∀ i, x i ∈ S i) ∧ ∑ i ∈ range J, x i = v ∧
        ∑ j ∈ range J, ‖(S j).starProjection (∑ i ∈ Ico j J, x i)‖ ^ 2 ≤ K * ‖v‖ ^ 2 := by
  have hE : ∀ v, ‖v‖ ^ 2 - ‖correctionError S J v‖ ^ 2 =
      ∑ j ∈ range J, ‖(S j).starProjection (correctionError S j v)‖ ^ 2 := fun v => by
    simpa using inner_sub_correctionError S J v v
  constructor
  · intro h v
    let E := correctionError S J
    obtain ⟨u, hu, hn, -⟩ := lax_milgram (innerSL ℝ - (innerSL ℝ).bilinearComp E E) (innerSL ℝ v)
      (one_div_pos.2 hK) fun w => by
        change 1 / K * ‖w‖ ^ 2 ≤ ⟪w, w⟫_ℝ - ⟪E w, E w⟫_ℝ
        rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
        have := h w
        linarith
    have hu : ∀ w, ⟪u, w⟫_ℝ - ⟪E u, E w⟫_ℝ = ⟪v, w⟫_ℝ := hu
    rw [innerSL_apply_norm, div_div_eq_mul_div, div_one] at hn
    obtain ⟨x, hx, hxw⟩ := exists_partial_sums S
      (fun j => (S j).starProjection_apply_mem (correctionError S j u)) J
    refine ⟨x, hx, ext_inner_right ℝ fun w => ?_, ?_⟩
    · rw [inner_sum_eq_sum_correction S hx, ← hu, inner_sub_correctionError]
      exact sum_congr rfl fun j hj => by rw [hxw j (mem_range.1 hj)]
    · rw [sum_congr rfl fun j hj => by rw [hxw j (mem_range.1 hj)], ← hE]
      have h1 := hu u
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h1
      rw [h1]
      calc ⟪v, u⟫_ℝ ≤ ‖v‖ * (‖v‖ * K) := (real_inner_le_norm _ _).trans (by gcongr)
        _ = K * ‖v‖ ^ 2 := by ring
  · intro h v
    obtain ⟨x, hx, hsum, hle⟩ := h v
    have h1 : (‖v‖ ^ 2) ^ 2 ≤ K * ‖v‖ ^ 2 * (‖v‖ ^ 2 - ‖correctionError S J v‖ ^ 2) := by
      have h3 : ‖v‖ ^ 2 ≤ ∑ j ∈ range J, ‖(S j).starProjection (∑ i ∈ Ico j J, x i)‖ *
          ‖(S j).starProjection (correctionError S j v)‖ := by
        rw [← real_inner_self_eq_norm_sq]
        nth_rw 1 [← hsum]
        rw [inner_sum_eq_sum_correction S hx]
        exact sum_le_sum fun i _ => real_inner_le_norm _ _
      refine (pow_le_pow_left₀ (sq_nonneg _) h3 2).trans ((sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_)
      rw [hE]
      gcongr
    have h0 : 0 ≤ ‖v‖ ^ 2 - ‖correctionError S J v‖ ^ 2 := by rw [hE]; positivity
    rcases (sq_nonneg ‖v‖).eq_or_lt with h2 | h2
    · rw [← h2] at h0 ⊢; linarith
    · have h3 : ‖v‖ ^ 2 ≤ K * (‖v‖ ^ 2 - ‖correctionError S J v‖ ^ 2) :=
        le_of_mul_le_mul_left (by linarith) h2
      rw [sub_mul, one_mul, div_mul_eq_mul_div, one_mul, le_sub_iff_add_le, ← le_sub_iff_add_le',
        div_le_iff₀ hK]
      linarith

open Classical in
/-- **Rate of the successive corrections with a stable decomposition** of constant `C` and at most
`N` interactions: the constant of the identity is at most `N² C`. -/
theorem norm_sq_correctionError_le [CompleteSpace V] (J : ℕ) {C : ℝ} {N : ℕ} (hC : 0 < C)
    (hN0 : 0 < N) (h : ∀ v, ∃ x : ℕ → V, (∀ i, x i ∈ S i) ∧ ∑ i ∈ range J, x i = v ∧
      ∑ i ∈ range J, ‖x i‖ ^ 2 ≤ C * ‖v‖ ^ 2)
    (hN : ∀ i ∈ range J, #{j ∈ range J | ¬ S i ⟂ S j} ≤ N) (v : V) :
    ‖correctionError S J v‖ ^ 2 ≤ (1 - 1 / (N ^ 2 * C)) * ‖v‖ ^ 2 := by
  refine (successive_iff S J (by positivity)).2 (fun v => ?_) v
  obtain ⟨x, hx, hsum, hle⟩ := h v
  refine ⟨x, hx, hsum, ?_⟩
  have h1 : ∀ j ∈ range J, ‖(S j).starProjection (∑ i ∈ Ico j J, x i)‖ ^ 2 ≤
      N * ∑ i ∈ range J, if ¬ S j ⟂ S i then ‖x i‖ ^ 2 else 0 := fun j hj => by
    have h2 : ‖(S j).starProjection (∑ i ∈ Ico j J, x i)‖ ≤
        ∑ i ∈ range J with ¬ S j ⟂ S i, ‖x i‖ := by
      rw [map_sum]
      refine (norm_sum_le _ _).trans ?_
      rw [sum_filter]
      refine (sum_le_sum_of_subset_of_nonneg (fun i hi => mem_range.2 (mem_Ico.1 hi).2)
        fun _ _ _ => norm_nonneg _).trans (sum_le_sum fun i _ => ?_)
      by_cases ho : S j ⟂ S i
      · have : (S j).starProjection (x i) = 0 := (S j).starProjection_apply_eq_zero_iff.2
          (ho.symm.le (hx i))
        simp [ho, this]
      · rw [ite_eq_left ho]; exact (S j).norm_starProjection_apply_le _
    refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans (sq_sum_le_card_mul_sum_sq.trans ?_)
    rw [← sum_filter]
    have : (#{i ∈ range J | ¬ S j ⟂ S i} : ℝ) ≤ N := by exact_mod_cast hN j hj
    gcongr
  refine (sum_le_sum h1).trans ?_
  rw [← mul_sum, sum_comm]
  have h3 : ∀ i ∈ range J, ∑ j ∈ range J, (if ¬ S j ⟂ S i then ‖x i‖ ^ 2 else 0) ≤
      N * ‖x i‖ ^ 2 := fun i hi => by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have h4 : #{j ∈ range J | ¬ S j ⟂ S i} = #{j ∈ range J | ¬ S i ⟂ S j} := by
      congr 1; exact filter_congr fun j _ => not_congr Submodule.isOrtho_comm
    have : (#{j ∈ range J | ¬ S j ⟂ S i} : ℝ) ≤ N := by rw [h4]; exact_mod_cast hN i hi
    gcongr
  calc (N : ℝ) * ∑ i ∈ range J, ∑ j ∈ range J, (if ¬ S j ⟂ S i then ‖x i‖ ^ 2 else 0)
      ≤ N * ∑ i ∈ range J, N * ‖x i‖ ^ 2 := by gcongr with i hi; exact h3 i hi
    _ = N ^ 2 * ∑ i ∈ range J, ‖x i‖ ^ 2 := by rw [← mul_sum]; ring
    _ ≤ N ^ 2 * (C * ‖v‖ ^ 2) := by gcongr
    _ = _ := by ring

end Successive

/-! ### Two grids -/

section TwoGrid

variable {W : Submodule ℝ V} [W.HasOrthogonalProjection] {G : V → V} {n₀ n₂ : V → ℝ} {σ τ ω η : ℝ}

omit [W.HasOrthogonalProjection] in
/-- The approximation property on the errors after the coarse correction. -/
theorem norm_sq_coarse_le (hdual : ∀ x y, ⟪x, y⟫_ℝ ≤ n₀ x * n₂ y) (hn₂ : ∀ x, 0 ≤ n₂ x)
    (hτ : 0 ≤ τ) (happrox : ∀ e, ∃ c ∈ W, n₀ (e - c) ≤ √τ * ‖e‖) {e : V} (he : e ∈ Wᗮ) :
    ‖e‖ ^ 2 ≤ τ * n₂ e ^ 2 := by
  obtain ⟨c, hc, h⟩ := happrox e
  have h1 : ‖e‖ ^ 2 ≤ √τ * n₂ e * ‖e‖ := by
    have h2 : ⟪e - c, e⟫_ℝ = ‖e‖ ^ 2 := by
      rw [inner_sub_left, he c hc, sub_zero, real_inner_self_eq_norm_sq]
    rw [← h2]
    refine (hdual _ _).trans ((mul_le_mul_of_nonneg_right h (hn₂ e)).trans (le_of_eq (by ring)))
  have h3 := mul_le_of_mul_sq_le (α := 1) (norm_nonneg e) (mul_nonneg (Real.sqrt_nonneg _) (hn₂ e))
    (by linarith)
  rw [one_mul] at h3
  calc ‖e‖ ^ 2 ≤ (√τ * n₂ e) ^ 2 := by gcongr
    _ = τ * n₂ e ^ 2 := by rw [mul_pow, Real.sq_sqrt hτ]

/-- **Two grids, smoothing after the coarse correction**. The smoother `G` removes the part of the
error that is large in `n₂`, the coarse space `W` approximates the rest in `n₀`. -/
theorem two_grid_post (hdual : ∀ x y, ⟪x, y⟫_ℝ ≤ n₀ x * n₂ y) (hn₂ : ∀ x, 0 ≤ n₂ x) (hσ : 0 ≤ σ)
    (hτ : 0 < τ) (happrox : ∀ e, ∃ c ∈ W, n₀ (e - c) ≤ √τ * ‖e‖)
    (hsmooth : ∀ e, ‖G e‖ ^ 2 ≤ ‖e‖ ^ 2 - σ * n₂ e ^ 2) (e : V) :
    ‖G (e - W.starProjection e)‖ ^ 2 ≤ (1 - σ / τ) * ‖e - W.starProjection e‖ ^ 2 := by
  have h1 := norm_sq_coarse_le hdual hn₂ hτ.le happrox (W.sub_starProjection_mem_orthogonal e)
  have h2 := hsmooth (e - W.starProjection e)
  have h3 := mul_le_mul_of_nonneg_left h1 (div_nonneg hσ hτ.le)
  have h4 : ∀ r : ℝ, σ / τ * (τ * r) = σ * r := fun r => by field_simp
  rw [h4] at h3
  linarith

/-- **Two grids, smoothing before the coarse correction**. The approximation property is needed only
for the errors orthogonal to `W`, with the function zero. -/
theorem two_grid_pre (hdual : ∀ x y, ⟪x, y⟫_ℝ ≤ n₀ x * n₂ y) (hn₂ : ∀ x, 0 ≤ n₂ x) (hσ : 0 ≤ σ)
    (hτ : 0 < τ) (happrox : ∀ e ∈ Wᗮ, n₀ e ≤ √τ * ‖e‖)
    (hsmooth : ∀ e, ‖G e‖ ^ 2 ≤ ‖e‖ ^ 2 - σ * n₂ (G e) ^ 2) (e : V) :
    ‖G e - W.starProjection (G e)‖ ^ 2 ≤ 1 / (1 + σ / τ) * ‖e‖ ^ 2 := by
  set x := G e
  set t := x - W.starProjection x with ht
  have hmem : t ∈ Wᗮ := W.sub_starProjection_mem_orthogonal x
  have h1 : ⟪t, x⟫_ℝ = ‖t‖ ^ 2 := by
    have h2 : x = t + W.starProjection x := by rw [ht]; abel
    nth_rw 1 [h2]
    rw [inner_add_right, (W.mem_orthogonal' t).1 hmem _ (W.starProjection_apply_mem x), add_zero,
      real_inner_self_eq_norm_sq]
  have h2 : ‖t‖ ≤ ‖x‖ := by
    rw [← one_mul ‖t‖]
    refine mul_le_of_mul_sq_le (norm_nonneg _) (norm_nonneg _) ?_
    rw [one_mul, ← h1, mul_comm]; exact real_inner_le_norm _ _
  have h3 : ‖t‖ ≤ √τ * n₂ x := by
    rw [← one_mul ‖t‖]
    refine mul_le_of_mul_sq_le (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (hn₂ x)) ?_
    rw [one_mul, ← h1]
    exact (hdual _ _).trans ((mul_le_mul_of_nonneg_right (happrox t hmem) (hn₂ x)).trans
      (le_of_eq (by ring)))
  have h4 : ‖t‖ ^ 2 ≤ τ * n₂ x ^ 2 :=
    calc ‖t‖ ^ 2 ≤ (√τ * n₂ x) ^ 2 := by gcongr
      _ = τ * n₂ x ^ 2 := by rw [mul_pow, Real.sq_sqrt hτ.le]
  have h5 : ‖t‖ ^ 2 ≤ ‖x‖ ^ 2 := by gcongr
  have h6 := mul_le_mul_of_nonneg_left h4 (div_nonneg hσ hτ.le)
  have h7 : σ / τ * (τ * n₂ x ^ 2) = σ * n₂ x ^ 2 := by field_simp
  have h8 := hsmooth e
  have h9 : 0 ≤ σ / τ := div_nonneg hσ hτ.le
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by linarith)]
  linarith

/-- **Smoothing property of a relaxation** `e ↦ e - ω R e`, where `R` is symmetric for the energy,
for instance `R = D⁻¹ A` for the method of Jacobi: `σ = ω (2 - ω η)`, and the best one is `1 / η`
for `ω = 1 / η`. -/
theorem relaxation_smoothing {R : V →ₗ[ℝ] V} (hη : ∀ e, ‖R e‖ ^ 2 ≤ η * ⟪R e, e⟫_ℝ) (e : V) :
    ‖e - ω • R e‖ ^ 2 ≤ ‖e‖ ^ 2 - ω * (2 - ω * η) * ⟪R e, e⟫_ℝ := by
  rw [norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_right,
    real_inner_comm]
  have := mul_le_mul_of_nonneg_left (hη e) (sq_nonneg ω)
  linarith

end TwoGrid

end NumericalAnalysis
