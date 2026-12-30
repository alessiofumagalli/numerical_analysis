/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import Mathlib

/-!
# Jacobi and Gauss-Seidel on diagonally dominant matrices

Both methods contract the error in the maximum norm by the dominance ratio `θ`. A step is given
by the equations it satisfies.
-/

@[expose] public section

open Matrix Finset

namespace NumericalAnalysis

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `y` follows from `x` by one Jacobi step for `A s = b`. -/
def IsJacobiStep (A : Matrix ι ι ℝ) (b x y : ι → ℝ) : Prop :=
  ∀ i, A i i * y i + ∑ j ∈ univ.erase i, A i j * x j = b i

/-- `y` follows from `x` by one Gauss-Seidel step for `A s = b`, in the order of `ι`. -/
def IsGaussSeidelStep [LinearOrder ι] (A : Matrix ι ι ℝ) (b x y : ι → ℝ) : Prop :=
  ∀ i, A i i * y i + ∑ j ∈ univ.erase i, A i j * (if j < i then y j else x j) = b i

/-- One step with any mix `z` of old and new values, controlled entrywise by `c`. -/
theorem abs_step_sub_le {A : Matrix ι ι ℝ} {b s y z : ι → ℝ} {θ c : ℝ} {i : ι}
    (hii : A i i ≠ 0) (hA : ∑ j ∈ univ.erase i, |A i j| ≤ θ * |A i i|) (hs : A *ᵥ s = b)
    (hy : A i i * y i + ∑ j ∈ univ.erase i, A i j * z j = b i)
    (hc : ∀ j, |z j - s j| ≤ c) : |y i - s i| ≤ θ * c := by
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc i)
  have hsi : A i i * s i + ∑ j ∈ univ.erase i, A i j * s j = b i := by
    rw [← hs]
    exact add_sum_erase _ (fun j => A i j * s j) (mem_univ i)
  have hd : A i i * (y i - s i) = -∑ j ∈ univ.erase i, A i j * (z j - s j) := by
    simp only [mul_sub, sum_sub_distrib]
    linarith
  have h1 : |A i i| * |y i - s i| ≤ |A i i| * (θ * c) := calc
    |A i i| * |y i - s i| = |∑ j ∈ univ.erase i, A i j * (z j - s j)| := by
        rw [← abs_mul, hd, abs_neg]
    _ ≤ ∑ j ∈ univ.erase i, |A i j| * c := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hc j) (abs_nonneg _)
    _ = (∑ j ∈ univ.erase i, |A i j|) * c := (sum_mul _ _ _).symm
    _ ≤ θ * |A i i| * c := by gcongr
    _ = |A i i| * (θ * c) := by ring
  exact le_of_mul_le_mul_left h1 (abs_pos.mpr hii)

/-- Jacobi: error factor `θ` per step. -/
theorem IsJacobiStep.norm_sub_le {A : Matrix ι ι ℝ} {b s x y : ι → ℝ} {θ : ℝ} (hθ : 0 ≤ θ)
    (hii : ∀ i, A i i ≠ 0) (hA : ∀ i, ∑ j ∈ univ.erase i, |A i j| ≤ θ * |A i i|)
    (hs : A *ᵥ s = b) (h : IsJacobiStep A b x y) : ‖y - s‖ ≤ θ * ‖x - s‖ :=
  (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
    abs_step_sub_le (hii i) (hA i) hs (h i) fun j => norm_le_pi_norm (x - s) j

/-- Gauss-Seidel: error factor `θ` per step, for `θ < 1`. -/
theorem IsGaussSeidelStep.norm_sub_le [LinearOrder ι] {A : Matrix ι ι ℝ} {b s x y : ι → ℝ} {θ : ℝ}
    (hθ : 0 ≤ θ) (hθ1 : θ < 1) (hii : ∀ i, A i i ≠ 0)
    (hA : ∀ i, ∑ j ∈ univ.erase i, |A i j| ≤ θ * |A i i|) (hs : A *ᵥ s = b)
    (h : IsGaussSeidelStep A b x y) : ‖y - s‖ ≤ θ * ‖x - s‖ := by
  have hstep : ‖y - s‖ ≤ θ * max ‖y - s‖ ‖x - s‖ :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
      abs_step_sub_le (hii i) (hA i) hs (h i) fun j => by
        split_ifs
        · exact (norm_le_pi_norm (y - s) j).trans (le_max_left _ _)
        · exact (norm_le_pi_norm (x - s) j).trans (le_max_right _ _)
  rcases le_total ‖y - s‖ ‖x - s‖ with hle | hle
  · rwa [max_eq_right hle] at hstep
  · -- the new error cannot be the larger one, unless both vanish
    rw [max_eq_left hle] at hstep
    have h0 : ‖y - s‖ = 0 := by nlinarith [norm_nonneg (y - s)]
    rw [h0]
    positivity

end NumericalAnalysis
