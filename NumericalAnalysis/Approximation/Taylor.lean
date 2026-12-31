/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Taylor's formula in several variables

## Main results

* `iteratedDeriv_line`: the derivatives of a function along a line.
* `abs_sub_taylor_le`: the remainder of degree `n` is at most `M ‖x - a‖ ^ (n + 1) / (n + 1)!`.
-/

@[expose] public section

open Finset Nat Filter Topology

namespace NumericalAnalysis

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

/-- **Taylor's formula in several variables**, with an explicit bound of the remainder. -/
theorem abs_sub_taylor_le {M : ℝ} (hf : ∀ y ∈ segment ℝ a x, ContDiffAt ℝ (n + 1 : ℕ) f y)
    (hM : ∀ y ∈ segment ℝ a x, ‖iteratedFDeriv ℝ (n + 1) f y‖ ≤ M) :
    |f x - ∑ j ∈ range (n + 1), (j ! : ℝ)⁻¹ * iteratedFDeriv ℝ j f a fun _ => x - a| ≤
      M * ‖x - a‖ ^ (n + 1) / (n + 1)! := by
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
  have h2 : ∀ j ∈ range (n + 1), ((j ! : ℝ)⁻¹ * (1 - 0) ^ j) •
      iteratedDerivWithin j (fun s : ℝ => f (a + s • (x - a))) (Set.uIcc 0 1) 0 =
      (j ! : ℝ)⁻¹ * iteratedFDeriv ℝ j f a fun _ => x - a := fun j hj => by
    have hj' : (j : WithTop ℕ∞) ≤ (n + 1 : ℕ) := by exact_mod_cast (mem_range.1 hj).le
    have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by simp
    rw [hI, iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      ((hg 0 h0).of_le hj') h0, iteratedDeriv_line ((hf _ (hs 0 h0)).of_le hj')]
    simp
  rw [taylor_within_apply, sum_congr rfl h2, iteratedDeriv_line (hf _ ht')] at h1
  simp only [one_smul, add_sub_cancel, sub_zero, one_pow, mul_one] at h1
  rw [h1, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n + 1)!)]
  gcongr
  refine ((iteratedFDeriv ℝ (n + 1) f (a + t • (x - a))).le_opNorm _).trans ?_
  simpa using mul_le_mul_of_nonneg_right (hM _ ht') (by positivity : 0 ≤ ‖x - a‖ ^ (n + 1))

end NumericalAnalysis
