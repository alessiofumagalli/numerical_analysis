/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Analysis.ConvexCombination

/-!
# Linear interpolation on a simplex

The simplex has any dimension: its vertices are an affine basis `b` of the space, and the
barycentric coordinates `b.coord i` are the shape functions of the linear Lagrange element.

## Main results

* `norm_sub_p1Interp_le`: error `M / 4 (1 - 1 / n) h²` with `n` vertices and diameter `h`.
* `norm_fderiv_sub_p1Interp_le`: error of the derivative, `M / 2 h²` times the sum of the moduli of
  the derivatives of the shape functions.
-/

@[expose] public section

open Finset

namespace NumericalAnalysis

variable {X E ι : Type*} [Fintype ι] [NormedAddCommGroup X] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

section NormedSpace

variable [NormedSpace ℝ X]

/-- The affine function with the values of `g` at the vertices. -/
noncomputable def p1Interp (b : AffineBasis ι ℝ X) (g : X → E) (x : X) : E :=
  ∑ i, b.coord i x • g (b i)

/-- The interpolant has the values of `g` at the vertices. -/
theorem p1Interp_vertex (b : AffineBasis ι ℝ X) (g : X → E) (i : ι) :
    p1Interp b g (b i) = g (b i) := by
  classical
  simp [p1Interp, b.coord_apply]

end NormedSpace

variable [InnerProductSpace ℝ X]

variable {b : AffineBasis ι ℝ X} {g : X → E} {g' : X → X →L[ℝ] E} {M h : ℝ}

/-- **Interpolation error in the maximum norm**: `M` is a Lipschitz constant of the derivative and
`h` bounds the edges. With two vertices the constant is `M / 8`. -/
theorem norm_sub_p1Interp_le (hM0 : 0 ≤ M)
    (hg : ∀ x ∈ convexHull ℝ (Set.range b),
      HasFDerivWithinAt g (g' x) (convexHull ℝ (Set.range b)) x)
    (hM : ∀ x ∈ convexHull ℝ (Set.range b), ∀ y ∈ convexHull ℝ (Set.range b),
      ‖g' y - g' x‖ ≤ M * ‖y - x‖) (hh : ∀ i j, ‖b i - b j‖ ≤ h) {x : X}
    (hx : x ∈ convexHull ℝ (Set.range b)) :
    ‖p1Interp b g x - g x‖ ≤ M / 4 * (1 - 1 / Fintype.card ι) * h ^ 2 := by
  have hw : ∀ i, 0 ≤ b.coord i x := by
    rw [AffineBasis.convexHull_eq_nonneg_coord] at hx
    exact hx
  have hz := b.linear_combination_coord_eq_self x
  have hw1 := b.sum_coord_apply_eq_one x
  refine (norm_sum_smul_sub_le (convex_convexHull ℝ _) hg hM hw hw1 hz fun i =>
    subset_convexHull ℝ _ (Set.mem_range_self i)).trans ?_
  have h1 := mul_le_mul_of_nonneg_left (sum_mul_norm_sub_sq_le hw hw1 hz hh)
    (by positivity : 0 ≤ M / 2)
  exact h1.trans (le_of_eq (by ring))

/-- **Error of the derivative** of the interpolant in the direction `v`. The factors
`(b.coord i).linear v` are the derivatives of the shape functions, at most `‖v‖` over the height of
the vertex `i`. -/
theorem norm_fderiv_sub_p1Interp_le
    (hM0 : 0 ≤ M) (hg : ∀ x ∈ convexHull ℝ (Set.range b),
      HasFDerivWithinAt g (g' x) (convexHull ℝ (Set.range b)) x)
    (hM : ∀ x ∈ convexHull ℝ (Set.range b), ∀ y ∈ convexHull ℝ (Set.range b),
      ‖g' y - g' x‖ ≤ M * ‖y - x‖) (hh : ∀ i j, ‖b i - b j‖ ≤ h) {x : X}
    (hx : x ∈ convexHull ℝ (Set.range b)) (v : X) :
    ‖∑ i, (b.coord i).linear v • g (b i) - g' x v‖ ≤
      M / 2 * h ^ 2 * ∑ i, |(b.coord i).linear v| := by
  have hdiff : ∀ i, (b.coord i).linear v = b.coord i (x + v) - b.coord i x := fun i => by
    rw [add_comm x v, ← vadd_eq_add, AffineMap.map_vadd, vadd_eq_add, add_sub_cancel_right]
  have h0 : ∑ i, (b.coord i).linear v = 0 := by
    simp only [hdiff, sum_sub_distrib, b.sum_coord_apply_eq_one, sub_self]
  have h1 : ∑ i, (b.coord i).linear v • (b i - x) = v := by
    simp only [smul_sub, sum_sub_distrib, ← sum_smul, h0, zero_smul, sub_zero]
    simp only [hdiff, sub_smul, sum_sub_distrib, b.linear_combination_coord_eq_self,
      add_sub_cancel_left]
  have h2 : ∑ i, (b.coord i).linear v • g (b i) - g' x v =
      ∑ i, (b.coord i).linear v • (g (b i) - g x - g' x (b i - x)) := by
    have h3 : ∑ i, (b.coord i).linear v • g' x (b i - x) = g' x v := by
      simp only [← map_smul, ← map_sum, h1]
    simp only [smul_sub (_ : ℝ) (_ - g x), h3, sum_sub_distrib]
    simp only [smul_sub, sum_sub_distrib, ← sum_smul, h0, zero_smul, sub_zero]
  have hball : ∀ i, ‖b i - x‖ ≤ h := fun i => by
    have h4 : x ∈ Metric.closedBall (b i) h := by
      refine convexHull_min ?_ (convex_closedBall _ _) hx
      rintro _ ⟨j, rfl⟩
      rw [mem_closedBall_iff_norm]
      exact hh j i
    rw [← norm_neg, neg_sub]
    exact mem_closedBall_iff_norm.mp h4
  rw [h2, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [norm_smul, Real.norm_eq_abs, mul_comm]
  gcongr
  refine (norm_sub_sub_fderiv_le (convex_convexHull ℝ _) hg hM hx
    (subset_convexHull ℝ _ (Set.mem_range_self i))).trans ?_
  gcongr
  exact hball i

end NumericalAnalysis
