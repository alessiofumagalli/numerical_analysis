/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.LinearAlgebra.SubspaceCorrection
public import Mathlib.Analysis.Complex.Basic

/-!
# Subspace corrections in the plane

Two lines at 45 degrees, where the norm of the error is `1 / √2` and every constant is known, two
orthogonal lines, and a two-grid method with one coarse unknown.
-/

@[expose] public section

namespace NumericalAnalysis.Test

open Finset
open scoped InnerProductSpace

/-- The real line and the line of `1 + i`. -/
noncomputable def lines (i : ℕ) : Submodule ℝ ℂ :=
  if i = 0 then ℝ ∙ (1 : ℂ) else ℝ ∙ (1 + Complex.I)

instance lines_hasProjection (i : ℕ) : (lines i).HasOrthogonalProjection := by
  have := FiniteDimensional.completeSpace ℝ (lines i)
  infer_instance

theorem lines_zero_proj (v : ℂ) : (lines 0).starProjection v = (v.re : ℂ) := by
  refine (lines 0).eq_starProjection_of_mem_of_inner_eq_zero ?_ fun w hw => ?_
  · exact Submodule.mem_span_singleton.2 ⟨v.re, by simp⟩
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
    simp [Complex.inner]

theorem lines_one_proj (v : ℂ) :
    (lines 1).starProjection v = ((v.re + v.im) / 2 : ℝ) • (1 + Complex.I) := by
  refine (lines 1).eq_starProjection_of_mem_of_inner_eq_zero ?_ fun w hw => ?_
  · exact Submodule.mem_span_singleton.2 ⟨_, rfl⟩
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
    have h : ∀ r : ℝ, ⟪v - r • (1 + Complex.I), c • (1 + Complex.I)⟫_ℝ =
        c * (v.re + v.im - 2 * r) := fun r => by simp [Complex.inner]; ring
    rw [h]; ring

theorem norm_sq_re_im (v : ℂ) : ‖v‖ ^ 2 = v.re ^ 2 + v.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

/-! ### Additive method -/

/-- The energy of the additive operator on the two lines. -/
theorem lines_additive (v : ℂ) : ⟪additiveSchwarz (range 2) lines v, v⟫_ℝ =
    v.re ^ 2 + (v.re + v.im) ^ 2 / 2 := by
  rw [inner_additiveSchwarz_self, sum_range_succ, sum_range_one, lines_zero_proj, lines_one_proj,
    norm_sq_re_im, norm_sq_re_im]
  simp; ring

theorem lines_additive_one : additiveSchwarz (range 2) lines 1 = 3 / 2 + 1 / 2 * Complex.I := by
  rw [additiveSchwarz_apply, sum_range_succ, sum_range_one, lines_zero_proj, lines_one_proj]
  apply Complex.ext <;> norm_num

/-- The mixed products: the operator is symmetric. -/
theorem lines_additive_symm : ⟪additiveSchwarz (range 2) lines 1, Complex.I⟫_ℝ =
    ⟪additiveSchwarz (range 2) lines Complex.I, 1⟫_ℝ := by
  rw [inner_additiveSchwarz, inner_additiveSchwarz]
  exact sum_congr rfl fun i _ => real_inner_comm _ _

/-- The decomposition `v = (re v - im v) + im v (1 + i)` is stable with constant four. -/
theorem lines_stable (v : ℂ) : ∃ x : ℕ → ℂ, (∀ i, x i ∈ lines i) ∧ ∑ i ∈ range 2, x i = v ∧
    ∑ i ∈ range 2, ‖x i‖ ^ 2 ≤ 4 * ‖v‖ ^ 2 := by
  refine ⟨fun i => if i = 0 then ((v.re - v.im : ℝ) : ℂ) else v.im • (1 + Complex.I), fun i => ?_,
    ?_, ?_⟩
  · by_cases h : i = 0
    · subst h; exact Submodule.mem_span_singleton.2 ⟨v.re - v.im, by simp⟩
    · simp only [lines, h, ite_false]; exact Submodule.mem_span_singleton.2 ⟨_, rfl⟩
  · rw [sum_range_succ, sum_range_one]; apply Complex.ext <;> simp
  · rw [sum_range_succ, sum_range_one, norm_sq_re_im v]
    simp only [ite_true, one_ne_zero, ite_false, norm_sq_re_im]
    simp
    nlinarith [sq_nonneg (v.re + v.im)]

/-- So the additive operator is at least one fourth of the identity. -/
theorem lines_lower (v : ℂ) : ‖v‖ ^ 2 ≤ 4 * (v.re ^ 2 + (v.re + v.im) ^ 2 / 2) := by
  rw [← lines_additive]
  exact (schwarz_lower_iff (range 2) lines four_pos).2 lines_stable v

/-- From the lower bound to a decomposition, for three times the real line: the constant is
`1 / 3`, better than one since the three parts can share the vector. -/
theorem repeated_stable (v : ℝ) : ∃ x : ℕ → ℝ, ∑ i ∈ range 3, x i = v ∧
    ∑ i ∈ range 3, ‖x i‖ ^ 2 ≤ 1 / 3 * ‖v‖ ^ 2 := by
  obtain ⟨x, -, h⟩ := (schwarz_lower_iff (range 3) (fun _ => (⊤ : Submodule ℝ ℝ))
    (by norm_num : (0 : ℝ) < 1 / 3)).1 (fun v => by
      rw [inner_additiveSchwarz_self]; simp [Submodule.starProjection_top]) v
  exact ⟨x, h⟩

open Classical in
theorem lines_count (i : ℕ) : #{j ∈ range 2 | ¬ lines i ⟂ lines j} ≤ 2 :=
  (card_filter_le _ _).trans (by simp)

open Classical in
/-- The largest eigenvalue is at most two. -/
theorem lines_upper (v : ℂ) : v.re ^ 2 + (v.re + v.im) ^ 2 / 2 ≤ 2 * ‖v‖ ^ 2 := by
  rw [← lines_additive]
  exact_mod_cast inner_additiveSchwarz_le (range 2) lines (N := 2) (fun i _ => lines_count i) v

open Classical in
/-- With equal subspaces the number of interactions is reached. -/
theorem repeated_upper (v : ℝ) :
    ⟪additiveSchwarz (range 3) (fun _ => (⊤ : Submodule ℝ ℝ)) v, v⟫_ℝ ≤ 3 * ‖v‖ ^ 2 ∧
    ⟪additiveSchwarz (range 3) (fun _ => (⊤ : Submodule ℝ ℝ)) v, v⟫_ℝ = 3 * ‖v‖ ^ 2 := by
  constructor
  · exact_mod_cast inner_additiveSchwarz_le (range 3) _ (N := 3)
      (fun i _ => (card_filter_le _ _).trans (by simp)) v
  · rw [inner_additiveSchwarz_self]; simp [Submodule.starProjection_top]

open Classical in
/-- The rate with these constants: `7 / 9`. -/
theorem lines_richardson : ‖1 - (2 / (1 / 4 + (2 : ℕ)) : ℝ) • additiveSchwarz (range 2) lines‖ ≤
    7 / 9 := by
  refine (norm_additive_richardson_le (range 2) lines four_pos lines_stable
    fun i _ => lines_count i).trans (by norm_num)

open Classical in
/-- With one subspace, the whole space, the method is exact. -/
theorem whole_richardson : ‖1 - (2 / (1 / 1 + (1 : ℕ)) : ℝ) •
    additiveSchwarz (range 1) (fun _ => (⊤ : Submodule ℝ ℂ))‖ = 0 := by
  refine le_antisymm ((norm_additive_richardson_le (range 1) _ one_pos (fun v =>
    ⟨fun _ => v, fun _ => trivial, by simp, by simp⟩)
    fun i _ => (card_filter_le _ _).trans (by simp)).trans (by norm_num)) (norm_nonneg _)

/-! ### Successive corrections -/

/-- The error after the two corrections. -/
theorem lines_error (v : ℂ) : correctionError lines 2 v = (v.im / 2 : ℝ) • (-1 + Complex.I) := by
  rw [correctionError_succ, correctionError_succ, correctionError, ContinuousLinearMap.id_apply,
    lines_zero_proj, lines_one_proj]
  apply Complex.ext
  · simp
  · simp; ring

/-- **The norm of the error is exactly `1 / √2`**, so the best constant is `K = 2`. -/
theorem lines_error_norm (v : ℂ) : ‖correctionError lines 2 v‖ ^ 2 = v.im ^ 2 / 2 := by
  rw [lines_error, norm_sq_re_im]; simp; ring

theorem lines_error_le (v : ℂ) : ‖correctionError lines 2 v‖ ^ 2 ≤ (1 - 1 / 2) * ‖v‖ ^ 2 := by
  rw [lines_error_norm, norm_sq_re_im]; nlinarith [sq_nonneg v.re]

/-- From the norm to the decomposition with the same constant. -/
theorem lines_decomposition (v : ℂ) : ∃ x : ℕ → ℂ, (∀ i, x i ∈ lines i) ∧
    ∑ i ∈ range 2, x i = v ∧ ∑ j ∈ range 2,
      ‖(lines j).starProjection (∑ i ∈ Ico j 2, x i)‖ ^ 2 ≤ 2 * ‖v‖ ^ 2 :=
  (successive_iff lines 2 two_pos).1 lines_error_le v

/-- **No smaller constant is possible**. -/
theorem not_lines_decomposition {K : ℝ} (h0 : 0 < K) (hK : K < 2) :
    ¬ ∀ v : ℂ, ∃ x : ℕ → ℂ, (∀ i, x i ∈ lines i) ∧ ∑ i ∈ range 2, x i = v ∧ ∑ j ∈ range 2,
      ‖(lines j).starProjection (∑ i ∈ Ico j 2, x i)‖ ^ 2 ≤ K * ‖v‖ ^ 2 := fun h => by
  have h1 := (successive_iff lines 2 h0).2 h Complex.I
  rw [lines_error_norm, norm_sq_re_im] at h1
  have h2 : 1 / 2 < 1 / K := one_div_lt_one_div_of_lt h0 hK
  simp at h1 h2
  linarith

/-- The energy lost in the two steps. -/
theorem lines_lost (v : ℂ) : ‖v‖ ^ 2 - ‖correctionError lines 2 v‖ ^ 2 =
    v.re ^ 2 + v.im ^ 2 / 2 := by
  rw [lines_error_norm, norm_sq_re_im]; ring

theorem lines_lost_sum : ∑ j ∈ range 2, ⟪(lines j).starProjection (correctionError lines j
    (1 + Complex.I)), (lines j).starProjection (correctionError lines j (1 + Complex.I))⟫_ℝ =
    3 / 2 := by
  rw [← inner_sub_correctionError, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    lines_lost]
  norm_num

/-- With two different vectors: the real and the imaginary unit. -/
theorem lines_lost_mixed : ∑ j ∈ range 2, ⟪(lines j).starProjection (correctionError lines j 1),
    (lines j).starProjection (correctionError lines j Complex.I)⟫_ℝ = 0 := by
  rw [← inner_sub_correctionError, lines_error, lines_error]
  simp [Complex.inner]

/-- The sum of the corrections. -/
theorem lines_corrections : ∑ j ∈ range 2, (lines j).starProjection (correctionError lines j
    Complex.I) = 1 / 2 + 1 / 2 * Complex.I := by
  rw [← sub_correctionError, lines_error]
  apply Complex.ext <;> norm_num

theorem one_correction (v : ℂ) : v - correctionError lines 1 v = (v.re : ℂ) := by
  rw [sub_correctionError, sum_range_one, correctionError, ContinuousLinearMap.id_apply,
    lines_zero_proj]

/-- The product with a decomposition, by hand on both sides: `1 + (1 + i)` and `i`. -/
theorem lines_product : ∑ j ∈ range 2, ⟪(lines j).starProjection (∑ i ∈ Ico j 2,
    (if i = 0 then 1 else 1 + Complex.I : ℂ)), (lines j).starProjection
      (correctionError lines j Complex.I)⟫_ℝ = 1 := by
  rw [← inner_sum_eq_sum_correction lines (fun i => ?_), sum_range_succ, sum_range_one]
  · simp [Complex.inner]
  · by_cases h : i = 0
    · subst h; exact Submodule.mem_span_singleton_self _
    · simp only [lines, h, ite_false]; exact Submodule.mem_span_singleton_self _

/-- If the corrections are all zero, the vector is orthogonal to every decomposition. -/
theorem product_zero {x : ℕ → ℂ} (hx : ∀ i, x i ∈ lines i) {v : ℂ}
    (hv : ∀ j < 2, (lines j).starProjection (correctionError lines j v) = 0) :
    ⟪∑ i ∈ range 2, x i, v⟫_ℝ = 0 := by
  rw [inner_sum_eq_sum_correction lines hx]
  exact sum_eq_zero fun j hj => by rw [hv j (mem_range.1 hj), inner_zero_right]

/-- Partial sums with given projections: one on the real line, and zero on the other one. -/
theorem lines_partial_sums : ∃ x : ℕ → ℂ, (∀ i, x i ∈ lines i) ∧
    (lines 0).starProjection (x 0 + x 1) = 1 ∧ (lines 1).starProjection (x 1) = 0 := by
  obtain ⟨x, hx, h⟩ := exists_partial_sums lines (w := fun i => if i = 0 then 1 else 0)
    (fun i => by
      by_cases hi : i = 0
      · subst hi; exact Submodule.mem_span_singleton_self _
      · simp [hi]) 2
  have h0 := h 0 two_pos
  have h1 := h 1 one_lt_two
  rw [sum_Ico_eq_sum_range, sum_range_succ, sum_range_one] at h0
  rw [Nat.Ico_succ_singleton, sum_singleton] at h1
  exact ⟨x, hx, by simpa using h0, by simpa using h1⟩

/-- In the whole line the partial sums are free. -/
theorem free_partial_sums (w : ℕ → ℝ) : ∃ x : ℕ → ℝ, ∀ j < 5, ∑ i ∈ Ico j 5, x i = w j := by
  obtain ⟨x, -, h⟩ := exists_partial_sums (fun _ => (⊤ : Submodule ℝ ℝ)) (w := w)
    (fun _ => trivial) 5
  exact ⟨x, fun j hj => by simpa [Submodule.starProjection_top] using h j hj⟩

open Classical in
/-- The bound with the stable decomposition: `1 - 1 / 16`, far from the exact `1 / 2`. -/
theorem lines_error_stable (v : ℂ) :
    ‖correctionError lines 2 v‖ ^ 2 ≤ (1 - 1 / ((2 : ℕ) ^ 2 * 4)) * ‖v‖ ^ 2 :=
  norm_sq_correctionError_le lines 2 four_pos two_pos lines_stable (fun i _ => lines_count i) v

open Classical in
/-- With one subspace, the whole space, one correction is enough. -/
theorem whole_error (v : ℂ) : correctionError (fun _ => (⊤ : Submodule ℝ ℂ)) 1 v = 0 := by
  have h := norm_sq_correctionError_le (fun _ => (⊤ : Submodule ℝ ℂ)) 1 one_pos one_pos
    (fun v => ⟨fun _ => v, fun _ => trivial, by simp, by simp⟩)
    (fun i _ => (card_filter_le _ _).trans (by simp)) v
  have h1 : ‖correctionError (fun _ => (⊤ : Submodule ℝ ℂ)) 1 v‖ ^ 2 ≤ 0 := by simpa using h
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h1 (sq_nonneg _)))

/-! ### Two grids

The coarse space is the real line, the smoother halves the error, `n₀` is the norm and `n₂` too. -/

/-- A relaxation with `R` the identity and `ω = 1 / 2`. -/
theorem half_smoothing (e : ℂ) : ‖e - (1 / 2 : ℝ) • (LinearMap.id : ℂ →ₗ[ℝ] ℂ) e‖ ^ 2 ≤
    ‖e‖ ^ 2 - 1 / 2 * (2 - 1 / 2 * 1) * ⟪(LinearMap.id : ℂ →ₗ[ℝ] ℂ) e, e⟫_ℝ :=
  relaxation_smoothing (fun e => by simp) e

/-- With the best `ω = 1 / η` for `R = 3`: the error disappears. -/
theorem best_smoothing (e : ℂ) :
    e - (1 / 3 : ℝ) • ((3 : ℝ) • (LinearMap.id : ℂ →ₗ[ℝ] ℂ)) e = 0 := by
  have h := relaxation_smoothing (R := (3 : ℝ) • (LinearMap.id : ℂ →ₗ[ℝ] ℂ)) (η := 3) (ω := 1 / 3)
    (fun e => by
      simp only [LinearMap.smul_apply, LinearMap.id_apply, norm_smul, real_inner_smul_left,
        real_inner_self_eq_norm_sq, mul_pow]
      norm_num
      linarith) e
  have h1 : ‖e - (1 / 3 : ℝ) • ((3 : ℝ) • (LinearMap.id : ℂ →ₗ[ℝ] ℂ)) e‖ ^ 2 ≤ 0 := by
    refine h.trans (le_of_eq ?_)
    simp only [LinearMap.smul_apply, LinearMap.id_apply, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    ring
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h1 (sq_nonneg _)))

theorem coarse_approx (e : ℂ) : ∃ c ∈ lines 0, ‖e - c‖ ≤ √1 * ‖e‖ :=
  ⟨0, zero_mem _, by simp⟩

theorem coarse_norm {e : ℂ} (he : e ∈ (lines 0)ᗮ) : ‖e‖ ^ 2 ≤ 1 * ‖e‖ ^ 2 :=
  norm_sq_coarse_le (n₀ := norm) (n₂ := norm) real_inner_le_norm norm_nonneg zero_le_one
    coarse_approx he

/-- The approximation property gives a bound also with other norms: `n₀ = 2 ‖·‖`, `n₂ = ‖·‖ / 2`. -/
theorem coarse_norm_scaled {e : ℂ} (he : e ∈ (lines 0)ᗮ) : ‖e‖ ^ 2 ≤ 4 * (‖e‖ / 2) ^ 2 := by
  refine norm_sq_coarse_le (n₀ := fun x => 2 * ‖x‖) (n₂ := fun x => ‖x‖ / 2) (fun x y => ?_)
    (fun x => by positivity) zero_le_four (fun e => ⟨0, zero_mem _, ?_⟩) he
  · have := real_inner_le_norm x y; linarith
  · rw [sub_zero, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]

/-- Smoothing after the coarse correction: the factor `1 - 3 / 4` is reached. -/
theorem two_grid_after (e : ℂ) :
    ‖(1 / 2 : ℝ) • (e - (lines 0).starProjection e)‖ ^ 2 ≤
      (1 - 3 / 4 / 1) * ‖e - (lines 0).starProjection e‖ ^ 2 ∧
    ‖(1 / 2 : ℝ) • (e - (lines 0).starProjection e)‖ ^ 2 =
      (1 - 3 / 4 / 1) * ‖e - (lines 0).starProjection e‖ ^ 2 := by
  refine ⟨two_grid_post (G := fun e => (1 / 2 : ℝ) • e) (n₀ := norm) (n₂ := norm)
    real_inner_le_norm norm_nonneg (by norm_num) one_pos coarse_approx (fun e => ?_) e, ?_⟩
  · rw [norm_smul, mul_pow]; norm_num; linarith
  · rw [norm_smul, mul_pow]; norm_num

/-- Without a smoother nothing is gained in general. -/
theorem two_grid_identity (e : ℂ) : ‖e - (lines 0).starProjection e‖ ^ 2 ≤
    (1 - 0 / 1) * ‖e - (lines 0).starProjection e‖ ^ 2 :=
  two_grid_post (G := id) (n₀ := norm) (n₂ := norm) real_inner_le_norm norm_nonneg le_rfl one_pos
    coarse_approx (fun e => by simp) e

/-- Smoothing before the coarse correction: `1 / (1 + 3) = 1 / 4` with `σ = 3`. -/
theorem two_grid_before (e : ℂ) :
    ‖(1 / 2 : ℝ) • e - (lines 0).starProjection ((1 / 2 : ℝ) • e)‖ ^ 2 ≤
      1 / (1 + 3 / 1) * ‖e‖ ^ 2 :=
  two_grid_pre (G := fun e => (1 / 2 : ℝ) • e) (n₀ := norm) (n₂ := norm) real_inner_le_norm
    norm_nonneg zero_le_three one_pos (fun e _ => by simp)
    (fun e => by rw [norm_smul, mul_pow]; norm_num; linarith) e

/-- The bound is reached by the imaginary unit. -/
theorem two_grid_before_eq :
    ‖(1 / 2 : ℝ) • Complex.I - (lines 0).starProjection ((1 / 2 : ℝ) • Complex.I)‖ ^ 2 =
      1 / (1 + 3 / 1) * ‖Complex.I‖ ^ 2 := by
  rw [lines_zero_proj, norm_sq_re_im, norm_sq_re_im]; norm_num

theorem two_grid_before_identity (e : ℂ) : ‖e - (lines 0).starProjection e‖ ^ 2 ≤
    1 / (1 + 0 / 1) * ‖e‖ ^ 2 :=
  two_grid_pre (G := id) (n₀ := norm) (n₂ := norm) real_inner_le_norm norm_nonneg le_rfl one_pos
    (fun e _ => by simp) (fun e => by simp) e

end NumericalAnalysis.Test
