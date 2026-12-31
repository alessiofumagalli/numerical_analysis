/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Analysis.Taylor

/-!
# Symmetry of the derivatives of any order

mathlib has the symmetry of the second derivative of a function of class `C²` and that of every
derivative of an analytic function. Here the function is of class `Cⁿ`.

## Main results

* `iteratedFDeriv_comp_perm`: the derivative of order `n` is symmetric.
* `lineDeriv_taylorPoly`: the derivative of the Taylor polynomial is the Taylor polynomial of the
  derivative.
* `abs_fderiv_sub_taylorPoly_le`: the error of the derivative of the Taylor polynomial.
-/

@[expose] public section

open Equiv
open scoped Nat Topology

namespace NumericalAnalysis

variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {f : X → F} {a : X} {n : ℕ}

/-- The derivative of order `n` of the derivative in the direction `w`. -/
theorem iteratedFDeriv_fderiv_apply (hf : ContDiffAt ℝ (n + 1 : ℕ) f a) (w : X) (m : Fin n → X) :
    iteratedFDeriv ℝ n (fun z => fderiv ℝ f z w) a m = iteratedFDeriv ℝ n (fderiv ℝ f) a m w := by
  have h1 : ContDiffAt ℝ n (fderiv ℝ f) a := hf.fderiv_right (by simp)
  have h2 := (ContinuousLinearMap.apply ℝ F w).iteratedFDeriv_comp_left h1 le_rfl
  exact congrArg (fun A => A m) h2

theorem norm_iteratedFDeriv_fderiv_apply_le (hf : ContDiffAt ℝ (n + 1 : ℕ) f a) (w : X) :
    ‖iteratedFDeriv ℝ n (fun z => fderiv ℝ f z w) a‖ ≤ ‖iteratedFDeriv ℝ (n + 1) f a‖ * ‖w‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m => ?_
  rw [iteratedFDeriv_fderiv_apply hf, ← norm_iteratedFDeriv_fderiv]
  refine (ContinuousLinearMap.le_opNorm _ w).trans ?_
  rw [mul_right_comm]
  gcongr
  exact ContinuousMultilinearMap.le_opNorm _ m

/-- **The derivatives of any order are symmetric.** -/
theorem iteratedFDeriv_comp_perm (hf : ContDiffAt ℝ n f a) (m : Fin n → X) (σ : Perm (Fin n)) :
    iteratedFDeriv ℝ n f a (m ∘ σ) = iteratedFDeriv ℝ n f a m := by
  have hn : ∀ k : ℕ, (k : WithTop ℕ∞) ≠ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun k => by simp
  induction n generalizing f a with
  | zero => rw [Subsingleton.elim (m ∘ σ) m]
  | succ n ih =>
    -- the adjacent transpositions generate the group
    have hσ : σ ∈ Submonoid.closure (Set.range fun i : Fin n => swap i.castSucc i.succ) := by
      rw [Perm.mclosure_swap_castSucc_succ]
      trivial
    induction hσ using Submonoid.closure_induction generalizing m with
    | one => rfl
    | mul σ τ _ _ h1 h2 => rw [Perm.coe_mul, ← Function.comp_assoc, h2, h1]
    | mem σ hσ =>
      obtain ⟨i, rfl⟩ := hσ
      cases n with
      | zero => exact i.elim0
      | succ n =>
      induction i using Fin.lastCases with
      | cast i =>
        -- the last vector is fixed
        have h1 : Fin.init (m ∘ swap i.castSucc.castSucc i.castSucc.succ) =
            Fin.init m ∘ swap i.castSucc i.succ := by
          ext j
          simp only [Fin.init, Function.comp_apply]
          rw [(Fin.castSucc_injective _).map_swap, Fin.succ_castSucc]
        have h2 : (m ∘ swap i.castSucc.castSucc i.castSucc.succ) (Fin.last _) =
            m (Fin.last _) := by
          rw [Function.comp_apply, swap_apply_of_ne_of_ne (Fin.castSucc_lt_last _).ne'
            (by rw [Fin.succ_castSucc]; exact (Fin.castSucc_lt_last _).ne')]
        have h3 : ∀ m : Fin (n + 2) → X, iteratedFDeriv ℝ (n + 2) f a m = iteratedFDeriv ℝ (n + 1)
            (fun z => fderiv ℝ f z (m (Fin.last _))) a (Fin.init m) := fun m => by
          rw [iteratedFDeriv_fderiv_apply hf]
          exact iteratedFDeriv_succ_apply_right m
        rw [h3, h3 m, h1, h2]
        exact ih ((hf.fderiv_right (by simp)).clm_apply contDiffAt_const) _ _
      | last =>
        cases n with
        | zero =>
          have h1 := hf.isSymmSndFDerivAt (by simp) (m 1) (m 0)
          rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
          simpa using h1
        | succ n =>
          -- the first vector is fixed
          have h1 : Fin.tail (m ∘ swap (Fin.last (n + 1)).castSucc (Fin.last (n + 1)).succ) =
              Fin.tail m ∘ swap (Fin.last n).castSucc (Fin.last n).succ := by
            ext j
            simp only [Fin.tail, Function.comp_apply]
            rw [(Fin.succ_injective _).map_swap]
            rfl
          have h2 : (m ∘ swap (Fin.last (n + 1)).castSucc (Fin.last (n + 1)).succ) 0 = m 0 := by
            rw [Function.comp_apply, swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by simp))
              (Fin.succ_ne_zero _).symm]
          have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ (n + 2) f) a :=
            hf.differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self _)
          have h3 : ∀ v : Fin (n + 2) → X, fderiv ℝ (iteratedFDeriv ℝ (n + 2) f) a (m 0) v =
              fderiv ℝ (fun y => iteratedFDeriv ℝ (n + 2) f y v) a (m 0) := fun v => by
            have h4 := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin (n + 2) => X) F
              v).hasFDerivAt.comp a hd.hasFDerivAt).fderiv
            exact (congrArg (fun A => A (m 0)) h4).symm
          rw [iteratedFDeriv_succ_apply_left, iteratedFDeriv_succ_apply_left, h1, h2, h3, h3]
          congr 1
          refine Filter.EventuallyEq.fderiv_eq ?_
          filter_upwards [(hf.of_le (by exact_mod_cast Nat.le_succ _ :
            ((n + 2 : ℕ) : WithTop ℕ∞) ≤ (n + 2 + 1 : ℕ))).eventually (hn (n + 2))] with y hy
          exact ih hy _ _

/-- The derivative of a homogeneous term of Taylor's formula. -/
theorem hasLineDerivAt_iteratedFDeriv (hf : ContDiffAt ℝ (n + 1 : ℕ) f a) (y w : X) :
    HasLineDerivAt ℝ (fun x => iteratedFDeriv ℝ (n + 1) f a fun _ => x - a)
      ((n + 1 : ℝ) • iteratedFDeriv ℝ n (fun z => fderiv ℝ f z w) a fun _ => y - a) y w := by
  classical
  set A := iteratedFDeriv ℝ (n + 1) f a
  have h1 : HasFDerivAt (fun x : X => fun _ : Fin (n + 1) => x - a)
      (ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ X) y :=
    hasFDerivAt_pi.2 fun _ => (hasFDerivAt_id y).sub_const a
  have h2 : HasLineDerivAt ℝ (fun x => A fun _ => x - a)
      (A.linearDeriv (fun _ => y - a) fun _ => w) y w :=
    ((A.hasFDerivAt (x := fun _ => y - a)).comp y h1).hasLineDerivAt w
  have h3 : ∀ i, A (Function.update (fun _ => y - a) i w) =
      iteratedFDeriv ℝ n (fun z => fderiv ℝ f z w) a fun _ => y - a := fun i => by
    have h4 : Function.update (fun _ => y - a) i w =
        Function.update (fun _ => y - a) (Fin.last n) w ∘ swap i (Fin.last n) := by
      ext j
      rcases eq_or_ne j i with rfl | hj
      · simp
      · rw [Function.update_of_ne hj, Function.comp_apply]
        rcases eq_or_ne j (Fin.last n) with rfl | hj'
        · rw [swap_apply_right, Function.update_of_ne hj.symm]
        · rw [swap_apply_of_ne_of_ne hj hj', Function.update_of_ne hj']
    rw [h4, iteratedFDeriv_comp_perm hf, iteratedFDeriv_succ_apply_right,
      iteratedFDeriv_fderiv_apply hf, Fin.init_update_last, Function.update_self]
    rfl
  rw [ContinuousMultilinearMap.linearDeriv_apply, Finset.sum_congr rfl fun i _ => h3 i,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ] at h2
  push_cast at h2
  exact h2

/-- **The derivative of the Taylor polynomial** is the Taylor polynomial of the derivative. -/
theorem lineDeriv_taylorPoly {f : X → ℝ} (hf : ContDiffAt ℝ (n + 1 : ℕ) f a) (y w : X) :
    lineDeriv ℝ (taylorPoly f (n + 1) a) y w = taylorPoly (fun z => fderiv ℝ f z w) n a y := by
  have h1 : ∀ j ∈ Finset.range (n + 1), HasLineDerivAt ℝ
      (fun x => ((j + 1)! : ℝ)⁻¹ * iteratedFDeriv ℝ (j + 1) f a fun _ => x - a)
      ((j ! : ℝ)⁻¹ * iteratedFDeriv ℝ j (fun z => fderiv ℝ f z w) a fun _ => y - a) y w :=
    fun j hj => by
      have h2 := hasLineDerivAt_iteratedFDeriv (n := j) (hf.of_le (by
        exact_mod_cast Finset.mem_range.1 hj)) y w
      refine (HasDerivAt.const_mul ((j + 1)! : ℝ)⁻¹ h2).congr_deriv ?_
      rw [Nat.factorial_succ, smul_eq_mul, ← mul_assoc]
      congr 1
      push_cast
      field_simp
  have h2 : HasDerivAt (fun t : ℝ => ∑ j ∈ Finset.range (n + 1),
      ((j + 1)! : ℝ)⁻¹ * iteratedFDeriv ℝ (j + 1) f a fun _ => y + t • w - a)
      (taylorPoly (fun z => fderiv ℝ f z w) n a y) 0 := HasDerivAt.fun_sum h1
  have h3 : ∀ t : ℝ, taylorPoly f (n + 1) a (y + t • w) = (∑ j ∈ Finset.range (n + 1),
      ((j + 1)! : ℝ)⁻¹ * iteratedFDeriv ℝ (j + 1) f a fun _ => y + t • w - a) + f a := fun t => by
    rw [taylorPoly, Finset.sum_range_succ']
    simp
  rw [lineDeriv, funext h3]
  exact (h2.add_const _).deriv

/-- **Error of the derivative** of the Taylor polynomial. -/
theorem abs_fderiv_sub_taylorPoly_le {f : X → ℝ} {x : X} {M : ℝ}
    (hf : ∀ y ∈ segment ℝ a x, ContDiffAt ℝ (n + 2 : ℕ) f y)
    (hM : ∀ y ∈ segment ℝ a x, ‖iteratedFDeriv ℝ (n + 2) f y‖ ≤ M) (w : X) :
    |fderiv ℝ f x w - lineDeriv ℝ (taylorPoly f (n + 1) a) x w| ≤
      M * ‖w‖ * ‖x - a‖ ^ (n + 1) / (n + 1)! := by
  have hf' : ∀ y ∈ segment ℝ a x, ContDiffAt ℝ (n + 1 : ℕ) (fderiv ℝ f) y := fun y hy =>
    (hf y hy).fderiv_right (by norm_cast)
  have ha : ContDiffAt ℝ (n + 1 : ℕ) f a :=
    (hf a (left_mem_segment ℝ a x)).of_le (Nat.cast_le.2 (Nat.le_succ (n + 1)))
  rw [lineDeriv_taylorPoly ha]
  have h1 : ∀ y ∈ segment ℝ a x, ContDiffAt ℝ (n + 1 : ℕ) (fun z => fderiv ℝ f z w) y :=
    fun y hy => (hf' y hy).clm_apply contDiffAt_const
  have h2 : ∀ y ∈ segment ℝ a x,
      ‖iteratedFDeriv ℝ (n + 1) (fun z => fderiv ℝ f z w) y‖ ≤ M * ‖w‖ := fun y hy => by
    have h3 := norm_iteratedFDeriv_fderiv_apply_le (n := n + 1) (hf y hy) w
    exact h3.trans (mul_le_mul_of_nonneg_right (hM y hy) (norm_nonneg w))
  have h3 := abs_sub_taylorPoly_le (M := M * ‖w‖) h1 h2
  exact h3

end NumericalAnalysis
