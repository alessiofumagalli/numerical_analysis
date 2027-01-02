/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import Mathlib

/-!
# Taylor's formula

* `norm_sub_taylorSum_le`: any order, for a vector valued function of one variable, with the
  remainder `L (t - a) ^ (n + 1) / (n + 1)!` if the last derivative is Lipschitz continuous.
* `norm_sub_sub_smul_deriv_le`: first order, for a vector valued function with a Lipschitz
  derivative, with the sharp constant `L / 2`; no second derivative is needed. The same in several
  variables, on a convex set: `norm_sub_sub_fderiv_le`.
* `abs_sub_taylorPoly_le`: any order in several variables, with the remainder
  `M ‖x - a‖ ^ (n + 1) / (n + 1)!`.
-/

@[expose] public section

open Finset Set

namespace NumericalAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Taylor's formula with values in a normed space**: `g j` is the derivative of order `j`, and
the last one is Lipschitz continuous with respect to the point `a`. -/
theorem norm_sub_taylorSum_le {g : ℕ → ℝ → E} {a b L : ℝ} {n : ℕ}
    (hg : ∀ j < n, ∀ t ∈ Icc a b, HasDerivWithinAt (g j) (g (j + 1) t) (Icc a b) t)
    (hL : ∀ t ∈ Icc a b, ‖g n t - g n a‖ ≤ L * (t - a)) : ∀ t ∈ Icc a b,
      ‖g 0 t - ∑ j ∈ range (n + 1), ((t - a) ^ j / j.factorial) • g j a‖ ≤
        L * (t - a) ^ (n + 1) / (n + 1).factorial := by
  induction n generalizing g with
  | zero => simpa using hL
  | succ n ih =>
    intro t ht
    -- the remainder of the derivative is the derivative of the remainder
    have h1 := ih (g := fun j => g (j + 1)) (fun j hj => hg (j + 1) (by omega)) hL
    have h2 : ∀ s ∈ Icc a b, HasDerivWithinAt
        (fun s => g 0 s - ∑ j ∈ range (n + 2), ((s - a) ^ j / j.factorial) • g j a)
        (g 1 s - ∑ j ∈ range (n + 1), ((s - a) ^ j / j.factorial) • g (j + 1) a) (Icc a b) s := by
      intro s hs
      refine (hg 0 (by omega) s hs).sub ?_
      have h3 : ∀ j ∈ range (n + 2), HasDerivWithinAt
          (fun s : ℝ => ((s - a) ^ j / j.factorial) • g j a)
          ((j * (s - a) ^ (j - 1) / j.factorial) • g j a) (Icc a b) s := fun j _ => by
        have h4 := ((((hasDerivAt_id s).sub_const a).pow j).div_const (j.factorial : ℝ)).smul_const
          (g j a)
        simpa using h4.hasDerivWithinAt
      refine (HasDerivWithinAt.fun_sum h3).congr_deriv ?_
      rw [sum_range_succ', Nat.cast_zero, zero_mul, zero_div, zero_smul, add_zero]
      refine sum_congr rfl fun j _ => ?_
      congr 1
      rw [Nat.factorial_succ, Nat.add_sub_cancel]
      push_cast
      field_simp
    have h5 := image_norm_le_of_norm_deriv_right_le_deriv_boundary'
      (f := fun s => g 0 s - ∑ j ∈ range (n + 2), ((s - a) ^ j / j.factorial) • g j a)
      (B := fun s => L * (s - a) ^ (n + 2) / (n + 2).factorial)
      (B' := fun s => L * (s - a) ^ (n + 1) / (n + 1).factorial)
      (fun s hs => (h2 s hs).continuousWithinAt)
      (fun s hs => (h2 s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hs)) (by simp [sum_range_succ']) (by fun_prop)
      (fun s _ => ?_) (fun s hs => h1 s (Ico_subset_Icc_self hs))
    · exact h5 ht
    · have h6 := ((((hasDerivAt_id s).sub_const a).pow (n + 2)).const_mul L).div_const
        ((n + 2).factorial : ℝ)
      refine (h6.congr_deriv ?_).hasDerivWithinAt
      rw [Nat.factorial_succ (n + 1)]
      simp only [id, show n + 2 - 1 = n + 1 by omega]
      push_cast
      field_simp
      ring

/-- The first order Taylor formula, with derivatives within the interval. -/
theorem norm_sub_sub_smul_derivWithin_le {g g' : ℝ → E} {a b L : ℝ} (hab : a ≤ b)
    (hg : ∀ t ∈ Icc a b, HasDerivWithinAt g (g' t) (Icc a b) t)
    (hL : ∀ t ∈ Icc a b, ‖g' t - g' a‖ ≤ L * (t - a)) :
    ‖g b - g a - (b - a) • g' a‖ ≤ L / 2 * (b - a) ^ 2 := by
  have h := norm_sub_taylorSum_le (g := fun j => if j = 0 then g else g') (n := 1)
    (fun j hj t ht => by simpa [Nat.lt_one_iff.mp hj] using hg t ht) hL b (right_mem_Icc.mpr hab)
  simpa [Finset.sum_range_succ, sub_sub, mul_div_right_comm] using h

theorem norm_sub_sub_smul_deriv_le {g g' : ℝ → E} {a b L : ℝ} (hab : a ≤ b)
    (hg : ∀ t ∈ Icc a b, HasDerivAt g (g' t) t)
    (hL : ∀ t ∈ Icc a b, ‖g' t - g' a‖ ≤ L * (t - a)) :
    ‖g b - g a - (b - a) • g' a‖ ≤ L / 2 * (b - a) ^ 2 :=
  norm_sub_sub_smul_derivWithin_le hab (fun t ht => (hg t ht).hasDerivWithinAt) hL

/-! ### Several variables -/

section SeveralVariables

open scoped Nat

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : X → ℝ} {a v x : X} {n : ℕ}

/-- **First order Taylor formula on a convex set**, with values in a normed space. -/
theorem norm_sub_sub_fderiv_le {s : Set X} {g : X → E} {g' : X → X →L[ℝ] E} {M : ℝ}
    (hs : Convex ℝ s) (hg : ∀ x ∈ s, HasFDerivWithinAt g (g' x) s x)
    (hM : ∀ x ∈ s, ∀ y ∈ s, ‖g' y - g' x‖ ≤ M * ‖y - x‖) {x y : X} (hx : x ∈ s) (hy : y ∈ s) :
    ‖g y - g x - g' x (y - x)‖ ≤ M / 2 * ‖y - x‖ ^ 2 := by
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ s := fun t ht =>
    hs.add_smul_sub_mem hx hy ht
  have h := norm_sub_sub_smul_derivWithin_le (g := fun t : ℝ => g (x + t • (y - x)))
    (g' := fun t => g' (x + t • (y - x)) (y - x)) (L := M * ‖y - x‖ ^ 2) zero_le_one
    (fun t ht => by
      have h1 : HasDerivAt (fun t : ℝ => x + t • (y - x)) (y - x) t := by
        simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
      exact (hg _ (hseg t ht)).comp_hasDerivWithinAt t h1.hasDerivWithinAt hseg)
    (fun t ht => by
      rw [zero_smul, add_zero, ← sub_apply]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      have h2 := hM x hx _ (hseg t ht)
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1] at h2
      calc _ ≤ M * (t * ‖y - x‖) * ‖y - x‖ := by gcongr
        _ = _ := by ring)
  simp only [one_smul, zero_smul, add_zero, sub_zero, add_sub_cancel] at h
  exact h.trans (le_of_eq (by ring))

/-- **The derivatives along a line** are the values of the differentials in its direction. -/
theorem iteratedDeriv_line {t : ℝ} (hf : ContDiffAt ℝ n f (a + t • v)) :
    iteratedDeriv n (fun s : ℝ => f (a + s • v)) t =
      iteratedFDeriv ℝ n f (a + t • v) fun _ => v := by
  let g : ℝ →L[ℝ] X := ContinuousLinearMap.toSpanSingleton ℝ v
  let U : Set X := {y | ContDiffAt ℝ n f (a + y)}
  have hU : IsOpen U := by
    have h1 : IsOpen {y | ContDiffAt ℝ n f y} := isOpen_iff_mem_nhds.2 fun y hy =>
      ContDiffAt.eventually hy (by simp)
    exact h1.preimage (continuous_const.add continuous_id)
  have h2 : ContDiffOn ℝ n (fun y => f (a + y)) U := fun y hy =>
    (ContDiffAt.comp y hy (contDiffAt_const.add contDiffAt_id)).contDiffWithinAt
  have h3 := g.iteratedFDerivWithin_comp_right h2 hU.uniqueDiffOn
    (hU.preimage g.continuous).uniqueDiffOn (x := t) (by simpa [U, g] using hf) le_rfl
  rw [iteratedFDerivWithin_of_isOpen n (hU.preimage g.continuous) (by simpa [U, g] using hf),
    iteratedFDerivWithin_of_isOpen n hU (by simpa [U, g] using hf),
    iteratedFDeriv_comp_add_left] at h3
  have h4 := congrArg (fun m => m fun _ => (1 : ℝ)) h3
  simpa [iteratedDeriv_eq_iteratedFDeriv, g, Function.comp_def] using h4

/-- The Taylor polynomial of degree `n` in the point `a`. -/
noncomputable def taylorPoly (f : X → ℝ) (n : ℕ) (a x : X) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), (j ! : ℝ)⁻¹ * iteratedFDeriv ℝ j f a fun _ => x - a

theorem taylorPoly_self (f : X → ℝ) (n : ℕ) (a : X) : taylorPoly f n a a = f a := by
  rw [taylorPoly, Finset.sum_range_succ', Finset.sum_eq_zero fun j _ => by
    rw [sub_self, ContinuousMultilinearMap.map_coord_zero _ 0 rfl, mul_zero]]
  simp

/-- **Taylor's formula in several variables**, with an explicit bound of the remainder. -/
theorem abs_sub_taylorPoly_le {M : ℝ} (hf : ∀ y ∈ segment ℝ a x, ContDiffAt ℝ (n + 1 : ℕ) f y)
    (hM : ∀ y ∈ segment ℝ a x, ‖iteratedFDeriv ℝ (n + 1) f y‖ ≤ M) :
    |f x - taylorPoly f n a x| ≤ M * ‖x - a‖ ^ (n + 1) / (n + 1)! := by
  rw [taylorPoly]
  have hs : ∀ t ∈ Set.Icc (0 : ℝ) 1, a + t • (x - a) ∈ segment ℝ a x := fun t ht => by
    rw [segment_eq_image']
    exact ⟨t, ht, rfl⟩
  have hg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ContDiffAt ℝ (n + 1 : ℕ) (fun s : ℝ => f (a + s • (x - a))) t := fun t ht =>
    ContDiffAt.comp t (hf _ (hs t ht)) (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))
  have hI : Set.uIcc (0 : ℝ) 1 = Set.Icc 0 1 := Set.uIcc_of_le zero_le_one
  obtain ⟨t, ht, h1⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := n) zero_ne_one
    (f := fun s : ℝ => f (a + s • (x - a))) (by
      rw [hI]
      exact fun t ht => (hg t ht).contDiffWithinAt)
  rw [Set.uIoo_of_le zero_le_one] at ht
  have ht' := hs t (Set.Ioo_subset_Icc_self ht)
  have h2 : ∀ j ∈ Finset.range (n + 1), ((j ! : ℝ)⁻¹ * (1 - 0) ^ j) •
      iteratedDerivWithin j (fun s : ℝ => f (a + s • (x - a))) (Set.uIcc 0 1) 0 =
      (j ! : ℝ)⁻¹ * iteratedFDeriv ℝ j f a fun _ => x - a := fun j hj => by
    have hj' : (j : WithTop ℕ∞) ≤ (n + 1 : ℕ) := by exact_mod_cast (Finset.mem_range.1 hj).le
    have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by simp
    rw [hI, iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      ((hg 0 h0).of_le hj') h0, iteratedDeriv_line ((hf _ (hs 0 h0)).of_le hj')]
    simp
  rw [taylor_within_apply, Finset.sum_congr rfl h2, iteratedDeriv_line (hf _ ht')] at h1
  simp only [one_smul, add_sub_cancel, sub_zero, one_pow, mul_one] at h1
  rw [h1, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n + 1)!)]
  gcongr
  refine ((iteratedFDeriv ℝ (n + 1) f (a + t • (x - a))).le_opNorm _).trans ?_
  simpa using mul_le_mul_of_nonneg_right (hM _ ht') (by positivity : 0 ≤ ‖x - a‖ ^ (n + 1))

end SeveralVariables

end NumericalAnalysis
