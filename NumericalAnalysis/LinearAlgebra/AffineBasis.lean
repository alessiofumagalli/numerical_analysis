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
sum zero, and they recover a vector from its components along the edges. In a Euclidean space they
are the products with the gradients `affineGrad`, normal to the faces.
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

/-- The coordinates of a combination of vectors from a point to the vertices. -/
theorem coord_linear_sum_smul_sub (a : ι → ℝ) (p : X) (i : ι) :
    (b.coord i).linear (∑ l, a l • (b l - p)) = a i - b.coord i p * ∑ l, a l := by
  classical
  simp only [map_sum, map_smul, coord_linear_sub, smul_eq_mul, mul_sub, sum_sub_distrib,
    b.coord_apply, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true, mul_sum]
  exact congrArg _ (sum_congr rfl fun l _ => mul_comm _ _)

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

omit [Fintype ι] in
variable {b} in
/-- The barycentric coordinates are not negative on the simplex. -/
theorem coord_nonneg_of_mem {x : X} (hx : x ∈ convexHull ℝ (Set.range b)) (i : ι) :
    0 ≤ b.coord i x := by
  rw [AffineBasis.convexHull_eq_nonneg_coord] at hx
  exact hx i

/-- The affine map with given values at the vertices. -/
noncomputable def vertexAffine {Y : Type*} [AddCommGroup Y] [Module ℝ Y] (c : ι → Y) : X →ᵃ[ℝ] Y :=
  ∑ i, (LinearMap.toSpanSingleton ℝ Y (c i)).toAffineMap.comp (b.coord i)

theorem vertexAffine_apply {Y : Type*} [AddCommGroup Y] [Module ℝ Y] (c : ι → Y) (x : X) :
    vertexAffine b c x = ∑ i, b.coord i x • c i := by
  simp [vertexAffine]

theorem vertexAffine_vertex {Y : Type*} [AddCommGroup Y] [Module ℝ Y] (c : ι → Y) (i : ι) :
    vertexAffine b c (b i) = c i := by
  classical
  simp [vertexAffine_apply, AffineBasis.coord_apply, ite_smul]

theorem vertexAffine_linear {Y : Type*} [AddCommGroup Y] [Module ℝ Y] (c : ι → Y) (w : X) :
    (vertexAffine b c).linear w = ∑ i, (b.coord i).linear w • c i := by
  have h := fun x => (vertexAffine b c).linear_apply_vsub x 0
  have h1 := fun i => coord_linear_sub b i w 0
  simp only [vsub_eq_sub, sub_zero] at h h1
  rw [h, vertexAffine_apply, vertexAffine_apply, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by rw [h1, sub_smul]

variable {b} in
/-- **The distance from the values of an affine map** is at most the largest one from its values at
the vertices, also in a seminorm. -/
theorem norm_map_sub_vertexAffine_le {Y Z : Type*} [AddCommGroup Y] [Module ℝ Y]
    [SeminormedAddCommGroup Z] [NormedSpace ℝ Z] (L : Y →ₗ[ℝ] Z) {c : ι → Y} {y : Y} {R : ℝ}
    (h : ∀ i, ‖L (y - c i)‖ ≤ R) {x : X} (hx : x ∈ convexHull ℝ (Set.range b)) :
    ‖L (y - vertexAffine b c x)‖ ≤ R := by
  have h1 : y - vertexAffine b c x = ∑ i, b.coord i x • (y - c i) := by
    simp only [vertexAffine_apply, smul_sub, sum_sub_distrib]
    rw [← sum_smul, b.sum_coord_apply_eq_one, one_smul]
  rw [h1, map_sum]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => ?_).trans_eq
    (by rw [← sum_mul, b.sum_coord_apply_eq_one, one_mul] : ∑ i, b.coord i x * R = R))
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (coord_nonneg_of_mem hx i)]
  exact mul_le_mul_of_nonneg_left (h i) (coord_nonneg_of_mem hx i)

omit [Fintype ι] in
/-- An affine map is determined by its values at the vertices. -/
theorem affine_ext [Finite ι] {Y : Type*} [AddCommGroup Y] [Module ℝ Y] {f g : X →ᵃ[ℝ] Y}
    (h : ∀ i, f (b i) = g (b i)) : f = g := by
  cases nonempty_fintype ι
  ext x
  rw [affine_apply_eq_sum b f, affine_apply_eq_sum b g]
  exact sum_congr rfl fun i _ => by rw [h]

theorem contDiff_affineMap [FiniteDimensional ℝ X] {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {m : WithTop ℕ∞} (g : X →ᵃ[ℝ] Y) : ContDiff ℝ m g := by
  have h : (g : X → Y) = fun x => g.linear.toContinuousLinearMap x + g 0 := g.decomp
  rw [h]
  exact (ContinuousLinearMap.contDiff _).add contDiff_const

/-- The derivative of an affine map. -/
theorem hasFDerivAt_affineMap [FiniteDimensional ℝ X] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : X →ᵃ[ℝ] E) (x : X) :
    HasFDerivAt g g.linear.toContinuousLinearMap x := by
  have h1 : (g : X → E) = fun x => g.linear.toContinuousLinearMap x + g 0 := g.decomp
  rw [h1]
  exact (ContinuousLinearMap.hasFDerivAt _).add_const _

theorem fderiv_affineMap [FiniteDimensional ℝ X] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : X →ᵃ[ℝ] E) (x v : X) : fderiv ℝ g x v = g.linear v := by
  rw [(hasFDerivAt_affineMap g x).fderiv]
  rfl

omit [Fintype ι] in
/-- Two affine maps equal on a set are equal on its convex hull. -/
theorem affine_eqOn_convexHull {Y : Type*} [AddCommGroup Y] [Module ℝ Y] {f g : X →ᵃ[ℝ] Y}
    {s : Set X} (h : ∀ x ∈ s, f x = g x) {x : X} (hx : x ∈ convexHull ℝ s) : f x = g x :=
  AffineMap.eqOn_affineSpan h (convexHull_subset_affineSpan s hx)

omit [Fintype ι] in
/-- **Two simplices with a common face**, opposite to the vertex `k`, have the same barycentric
coordinates on its hyperplane. -/
theorem coord_eq_of_common_face [Finite ι] {b b' : AffineBasis ι ℝ X} {k : ι}
    (hb : ∀ i, i ≠ k → b' i = b i) {y : X}
    (hy : b.coord k y = 0) (i : ι) : b'.coord i y = b.coord i y := by
  classical
  cases nonempty_fintype ι
  have key : ∀ i, i ≠ k → b'.coord i y = b.coord i y := fun i hi => by
    have h1 : ∑ j ∈ univ.erase k, b.coord j y = 1 := by
      rw [sum_erase _ (f := fun j => b.coord j y) hy, b.sum_coord_apply_eq_one]
    have h2 : y = ∑ j ∈ univ.erase k, b.coord j y • b' j := by
      conv_lhs => rw [← b.linear_combination_coord_eq_self y]
      rw [← sum_erase _ (f := fun j => b.coord j y • b j) (a := k) (by rw [hy, zero_smul])]
      exact sum_congr rfl fun j hj => by rw [hb j (ne_of_mem_erase hj)]
    conv_lhs => rw [h2, affine_sum_smul _ h1]
    simp only [b'.coord_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq, ite_eq_left (mem_erase.2 ⟨hi, mem_univ _⟩)]
  rcases eq_or_ne i k with rfl | hi
  · have h1 := b'.sum_coord_apply_eq_one y
    have h2 := b.sum_coord_apply_eq_one y
    rw [← add_sum_erase _ _ (mem_univ i)] at h1 h2
    rw [sum_congr rfl fun j hj => key j (ne_of_mem_erase hj)] at h1
    linarith
  · exact key i hi

omit [Fintype ι] in
/-- The diameter of a simplex is the length of its longest edge. -/
theorem norm_sub_le_of_mem_convexHull {b : AffineBasis ι ℝ X} {h : ℝ}
    (hh : ∀ i j, ‖b i - b j‖ ≤ h) {x y : X} (hx : x ∈ convexHull ℝ (Set.range b))
    (hy : y ∈ convexHull ℝ (Set.range b)) : ‖x - y‖ ≤ h := by
  obtain ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, h1⟩ := convexHull_exists_dist_ge2 hx hy
  rw [dist_eq_norm, dist_eq_norm] at h1
  exact h1.trans (hh i j)

/-! ### Gradients -/

section Gradient

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The gradient of an affine function. -/
noncomputable def affineGrad (g : V →ᵃ[ℝ] ℝ) : V :=
  haveI := FiniteDimensional.completeSpace ℝ V
  (InnerProductSpace.toDual ℝ V).symm g.linear.toContinuousLinearMap

theorem inner_affineGrad (g : V →ᵃ[ℝ] ℝ) (v : V) : inner ℝ (affineGrad g) v = g.linear v :=
  haveI := FiniteDimensional.completeSpace ℝ V
  InnerProductSpace.toDual_symm_apply

theorem sum_affineGrad_coord (b : AffineBasis ι ℝ V) : ∑ a, affineGrad (b.coord a) = 0 :=
  ext_inner_right ℝ fun w => by
    simp only [sum_inner, inner_affineGrad, sum_coord_linear, inner_zero_left]

omit [Fintype ι] in
/-- The gradient of a coordinate is not zero. -/
theorem affineGrad_coord_ne_zero [Nontrivial ι] (b : AffineBasis ι ℝ V) (i : ι) :
    affineGrad (b.coord i) ≠ 0 := fun h => by
  obtain ⟨j, hj⟩ := exists_ne i
  have h1 := inner_affineGrad (b.coord i) (b i - b j)
  rw [h, inner_zero_left, coord_linear_sub, b.coord_apply_eq, b.coord_apply_ne hj.symm,
    sub_zero] at h1
  exact zero_ne_one h1

end Gradient

end NumericalAnalysis
