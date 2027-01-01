/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.MeasureTheory.Poincare
public import NumericalAnalysis.MeasureTheory.StokesSimplex
public import NumericalAnalysisTest.Reference

/-!
# Integrals on simplices with exact numbers

Areas, averages, traces and the inequality of Poincaré on the reference triangle and on segments.
-/

@[expose] public section

open Finset MeasureTheory
open scoped Nat InnerProductSpace

namespace NumericalAnalysis.Test

/-! ## The simplex of the coordinates -/

theorem volume_triangle : volume.real (cornerSimplex 2) = 1 / 2 := by
  rw [volume_real_cornerSimplex]
  norm_num [Nat.factorial]

theorem volume_tetrahedron : volume.real (cornerSimplex 3) = 1 / 6 := by
  rw [volume_real_cornerSimplex]
  norm_num [Nat.factorial]

theorem barycentre_mem_corner : ![1 / 3, 1 / 3] ∈ cornerSimplex 2 :=
  ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_two]⟩

theorem notMem_corner : ![2 / 3, 1 / 2] ∉ cornerSimplex 2 := fun h => by
  have h1 := h.2
  norm_num [Fin.sum_univ_two] at h1

theorem bary_barycentre : bary ![1 / 3, 1 / 3] = ![1 / 3, 1 / 3, 1 / 3] := by
  ext i
  fin_cases i <;> norm_num [bary, Fin.sum_univ_two]

theorem bary_vertex : bary ![0, 1] = ![0, 0, 1] := by
  ext i
  fin_cases i <;> norm_num [bary, Fin.sum_univ_two]

/-- The exchange of the first two vertices. -/
theorem permCorner_swap (x y : ℝ) :
    permCorner (Equiv.swap 0 1) ![x, y] = ![1 - (x + y), y] := by
  ext i
  fin_cases i
  · change bary ![x, y] (Equiv.swap 0 1 1) = _
    rw [Equiv.swap_apply_right]
    simp [bary, Fin.sum_univ_two]
  · change bary ![x, y] (Equiv.swap 0 1 2) = _
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
    rfl

/-- It preserves the areas: the integral of `1 - x - y` is the one of `x`. -/
theorem measurePreserving_swap :
    MeasurePreserving (permCorner (Equiv.swap (0 : Fin 3) 1)) ∧
      ∀ y, permCorner (Equiv.swap (0 : Fin 3) 1) (permCorner (Equiv.swap 0 1) y) = y :=
  ⟨measurePreserving_permCorner _, fun y => by
    conv_lhs => rw [← Equiv.symm_swap]
    exact permCorner_symm _ y⟩

/-- The integral of `x y (1 - x - y)` on the triangle. -/
theorem integral_cubic :
    ∫ y in cornerSimplex 2, ∏ i, bary y i ^ 1 = 1 / 120 := by
  rw [integral_prod_bary_pow fun _ => 1]
  norm_num [Nat.factorial]

/-- The volume of a pyramid. -/
theorem integral_height : ∫ y in cornerSimplex 2, (1 - ∑ i, y i) ^ 1 = 1 / 6 := by
  rw [integral_one_sub_sum_pow]
  norm_num [Nat.factorial]

/-! ## Points and averages -/

theorem simplexPoint_ref (a b : ℝ) : simplexPoint (ref 2) ![a, b] = !₂[a, b] := by
  ext i
  refine (sum_smul_refPoint (bary ![a, b]) i).trans ?_
  fin_cases i <;> rfl

/-- The midpoint of a segment of the line. -/
theorem simplexPoint_midpoint (a b : ℝ) : simplexPoint ![a, b] ![1 / 2] = (a + b) / 2 := by
  rw [simplexPoint, Fin.sum_univ_two]
  norm_num [bary]
  ring

/-- **The average of a linear function** is its value in the barycentre. -/
theorem average_linear (a b : ℝ) :
    simplexAverage (ref 2) (fun x => a * x 0 + b * x 1) = (a + b) / 3 := by
  have h := average_quadratic 0 a b 0 0 0
  simpa using h

/-- The average of `x y` is not the product `1 / 9` of the averages. -/
theorem average_mul : simplexAverage (ref 2) (fun x => x 0 * x 1) = 1 / 12 := by
  have h := average_quadratic 0 0 0 0 1 0
  simpa using h

/-- The average does not depend on the order of the vertices. -/
theorem average_rotated (f : Plane → ℝ) :
    simplexAverage ![ref 2 1, ref 2 2, ref 2 0] f = simplexAverage (ref 2) f := by
  have h : ![ref 2 1, ref 2 2, ref 2 0] = ref 2 ∘ finRotate 3 := by
    ext i : 1
    fin_cases i <;> rfl
  rw [h, simplexAverage_comp_perm]

/-- It depends only on the set of the vertices. -/
theorem average_reversed (f : ℝ → ℝ) (a : ℝ) (ha : a ≠ 0) :
    simplexAverage ![0, a] f = simplexAverage ![a, 0] f :=
  simplexAverage_eq_of_range_eq (by simp [Function.Injective, Fin.forall_fin_two, ha, ha.symm])
    (by simp [Function.Injective, Fin.forall_fin_two, ha, ha.symm])
    (by simp [Matrix.range_cons, Set.pair_comm]) f

/-- On a segment the average is an integral. -/
theorem average_segment_sq : simplexAverage ![0, 1] (fun x : ℝ => x ^ 2) = 1 / 3 := by
  rw [simplexAverage_segment _ (by fun_prop)]
  norm_num [integral_pow]

/-- **The variance** of `x` on the reference triangle. -/
theorem variance_triangle :
    simplexAverage (ref 2) (fun x => (x 0 - 1 / 3) * (x 0 - 1 / 3)) = 1 / 18 := by
  have h1 := average_linear 1 0
  have h2 := average_quadratic 0 0 0 1 0 0
  simp only [one_mul, zero_mul, add_zero, zero_add, pow_two] at h1 h2
  have h := simplexAverage_sub_mul_sub (p := ref 2) (f := fun x => x 0) (g := fun x => x 0)
    (continuous_coe 0).continuousOn (continuous_coe 0).continuousOn
  rw [h1, h2] at h
  rw [h]
  norm_num

/-- The best constant in the mean square is the average, `1 / 3`: with `0` the value is larger of
its square. -/
theorem average_sq_of_variance :
    simplexAverage (ref 2) (fun x => ‖x 0 - 0‖ ^ 2) =
      simplexAverage (ref 2) (fun x => ‖x 0 - 1 / 3‖ ^ 2) + 1 / 9 := by
  have h1 := average_linear 1 0
  simp only [one_mul, zero_mul, add_zero] at h1
  have h := simplexAverage_norm_sub_sq (p := ref 2) (f := fun x => x 0)
    (continuous_coe 0).continuousOn 0
  rw [h1] at h
  rw [h]
  norm_num

/-- **Cauchy-Schwarz on the averages**: `1 / 144 ≤ 1 / 36` for `x` and `y`. -/
theorem average_cauchy_schwarz :
    simplexAverage (ref 2) (fun x => x 0 * x 1) ^ 2 = 1 / 144 ∧
      simplexAverage (ref 2) (fun x => x 0 ^ 2) * simplexAverage (ref 2) (fun x => x 1 ^ 2) =
        1 / 36 ∧ (1 / 144 : ℝ) ≤ 1 / 36 := by
  have h1 := average_quadratic 0 0 0 1 0 0
  have h2 := average_quadratic 0 0 0 0 0 1
  simp only [one_mul, zero_mul, add_zero, zero_add] at h1 h2
  have h3 := simplexAverage_mul_sq_le (p := ref 2) (f := fun x => x 0) (g := fun x => x 1)
    (continuous_coe 0).continuousOn (continuous_coe 1).continuousOn
  rw [average_mul, h1, h2] at h3
  rw [average_mul, h1, h2]
  norm_num at h3 ⊢

/-- A nonnegative continuous function with average zero is zero. -/
theorem eq_zero_of_average (a : ℝ) (h : simplexAverage (ref 2) (fun x => (a * x 0) ^ 2) = 0) :
    a = 0 := by
  have h1 := eq_zero_of_simplexAverage_eq_zero (Continuous.continuousOn (by fun_prop))
    (fun x _ => sq_nonneg (a * x 0)) h (subset_convexHull ℝ _ ⟨1, rfl⟩)
  simpa using h1

/-- **The probability measure** of a simplex: its barycentre. -/
theorem integral_measure_triangle : ∫ x, x 0 ∂simplexMeasure (ref 2) = 1 / 3 := by
  rw [integral_simplexMeasure (continuous_coe 0).continuousOn]
  simpa using average_linear 1 0

/-- If all the vertices are equal, it is the mass in that point. -/
theorem integral_measure_point (a : ℝ) (f : ℝ → ℝ) (hf : Continuous f) :
    ∫ x, f x ∂simplexMeasure (fun _ : Fin 3 => a) = f a := by
  rw [integral_simplexMeasure hf.continuousOn, simplexAverage_congr (g := fun _ => f a),
    simplexAverage_const]
  simp

theorem isProbabilityMeasure_triangle : simplexMeasure (ref 2) Set.univ = 1 :=
  haveI := isProbabilityMeasure_simplexMeasure (ref 2)
  measure_univ

/-- **The average of a square** with the formula of the vertices. -/
theorem average_affine_sq : simplexAverage ![0, 3] (fun x : ℝ => x ^ 2) = 3 := by
  have h := simplexAverage_affine_sq ![0, 3] (AffineMap.id ℝ ℝ)
  rw [Fin.sum_univ_two, Fin.sum_univ_two] at h
  norm_num at h
  exact h

end NumericalAnalysis.Test
