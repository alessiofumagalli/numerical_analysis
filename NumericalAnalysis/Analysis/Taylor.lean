/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import Mathlib

/-!
# Taylor's formula

* `norm_sub_sub_smul_deriv_le`: first order, for a vector valued function with a Lipschitz
  derivative, with the sharp constant `L / 2`; no second derivative is needed.
* `abs_sub_taylorPoly_le`: any order in several variables, with the remainder
  `M ‖x - a‖ ^ (n + 1) / (n + 1)!`.
-/

@[expose] public section

open Set

namespace NumericalAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The first order Taylor formula, with derivatives within the interval. -/
theorem norm_sub_sub_smul_derivWithin_le {g g' : ℝ → E} {a b L : ℝ} (hab : a ≤ b)
    (hg : ∀ t ∈ Icc a b, HasDerivWithinAt g (g' t) (Icc a b) t)
    (hL : ∀ t ∈ Icc a b, ‖g' t - g' a‖ ≤ L * (t - a)) :
    ‖g b - g a - (b - a) • g' a‖ ≤ L / 2 * (b - a) ^ 2 := by
  have hr : ∀ t ∈ Icc a b, HasDerivWithinAt (fun s => g s - g a - (s - a) • g' a)
      (g' t - g' a) (Icc a b) t := fun t ht => by
    have h := ((hg t ht).sub_const (g a)).sub
      (((hasDerivAt_id t).sub_const a).smul_const (g' a)).hasDerivWithinAt
    rw [one_smul] at h
    exact h
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := fun s => g s - g a - (s - a) • g' a) (f' := fun t => g' t - g' a)
    (B := fun s => L / 2 * (s - a) ^ 2) (B' := fun s => L * (s - a))
    (fun t ht => (hr t ht).continuousWithinAt)
    (fun t ht => (hr t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)) (by simp) (fun t => ?_)
    (fun t ht => hL t (Ico_subset_Icc_self ht)) (right_mem_Icc.mpr hab)
  have h := (((hasDerivAt_id t).sub_const a).pow 2).const_mul (L / 2)
  refine h.congr_deriv ?_
  change L / 2 * ((2 : ℕ) * (t - a) ^ 1 * 1) = L * (t - a)
  push_cast
  ring

theorem norm_sub_sub_smul_deriv_le {g g' : ℝ → E} {a b L : ℝ} (hab : a ≤ b)
    (hg : ∀ t ∈ Icc a b, HasDerivAt g (g' t) t)
    (hL : ∀ t ∈ Icc a b, ‖g' t - g' a‖ ≤ L * (t - a)) :
    ‖g b - g a - (b - a) • g' a‖ ≤ L / 2 * (b - a) ^ 2 :=
  norm_sub_sub_smul_derivWithin_le hab (fun t ht => (hg t ht).hasDerivWithinAt) hL

/-! ### Several variables -/

section SeveralVariables

open scoped Nat

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : X → ℝ} {a v x : X} {n : ℕ}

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
