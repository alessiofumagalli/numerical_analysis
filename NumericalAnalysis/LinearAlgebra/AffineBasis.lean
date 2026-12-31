/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import Mathlib

/-!
# Derivatives of the barycentric coordinates

For an affine basis `b`, the derivatives `(b.coord i).linear` of the barycentric coordinates have
sum zero, and they recover a vector from its components along the edges.
-/

@[expose] public section

open Finset

namespace NumericalAnalysis

variable {ι X : Type*} [Fintype ι] [NormedAddCommGroup X] [NormedSpace ℝ X]

variable (b : AffineBasis ι ℝ X)

omit [Fintype ι] in
theorem coord_linear_sub (i : ι) (x y : X) :
    (b.coord i).linear (x - y) = b.coord i x - b.coord i y :=
  (b.coord i).linear_apply_vsub x y

theorem sum_coord_linear (w : X) : ∑ i, (b.coord i).linear w = 0 := by
  have h := fun i => coord_linear_sub b i w 0
  simp only [sub_zero] at h
  simp only [h, sum_sub_distrib, b.sum_coord_apply_eq_one, sub_self]

/-- A vector is recovered from its derivatives along the barycentric coordinates. -/
theorem sum_coord_linear_smul_sub (w p : X) : ∑ i, (b.coord i).linear w • (b i - p) = w := by
  have h := fun i => coord_linear_sub b i w 0
  simp only [sub_zero] at h
  simp only [smul_sub, sum_sub_distrib, ← sum_smul, sum_coord_linear, zero_smul, sub_zero]
  simp only [h, sub_smul, sum_sub_distrib, b.linear_combination_coord_eq_self, sub_zero]

omit [Fintype ι] in
/-- An affine map preserves the combinations with coefficients of sum one. -/
theorem affine_sum_smul {Y : Type*} [AddCommGroup Y] [Module ℝ Y] (f : X →ᵃ[ℝ] Y) {s : Finset ι}
    {t : ι → ℝ} (ht : ∑ i ∈ s, t i = 1) (p : ι → X) :
    f (∑ i ∈ s, t i • p i) = ∑ i ∈ s, t i • f (p i) := by
  have h : ∀ y, f y = f.linear y + f 0 := fun y => congrFun f.decomp y
  rw [h]
  simp only [h (p _), smul_add, sum_add_distrib, ← sum_smul, ht, one_smul, map_sum, map_smul]

/-- An affine map is the combination of its values at the vertices. -/
theorem affine_apply_eq_sum {Y : Type*} [AddCommGroup Y] [Module ℝ Y] (f : X →ᵃ[ℝ] Y) (x : X) :
    f x = ∑ j, b.coord j x • f (b j) := by
  have h : ∀ y, f y = f.linear y + f 0 := fun y => congrFun f.decomp y
  simp only [h (b _), smul_add, sum_add_distrib, ← sum_smul, b.sum_coord_apply_eq_one, one_smul,
    ← map_smul, ← map_sum, b.linear_combination_coord_eq_self]
  exact h x

end NumericalAnalysis
