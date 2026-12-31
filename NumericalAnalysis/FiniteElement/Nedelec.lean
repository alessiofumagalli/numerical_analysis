/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import Mathlib.LinearAlgebra.CrossProduct
public import NumericalAnalysis.FiniteElement.BDMQuadrilateral
public import NumericalAnalysis.FiniteElement.Simplex
public import NumericalAnalysis.FiniteElement.WhitneyInterpolation

/-!
# Nédélec's edge elements

The two elements of lowest order on a simplex of any dimension, with degrees of freedom on the
edges. A field is a function `E : X → X →L[ℝ] ℝ`: `E x v` is the component of the field along `v`,
and no inner product is needed. The second kind has all the affine fields, and two degrees of
freedom on every edge; the first kind has the fields `α + B x` with `B` skew-symmetric, that is
`a + c × x` in three dimensions, whose tangential component is constant on every line.

## Main results

* `existsUnique_edgeField`, `existsUnique_nedelec`: unisolvence of the two elements.
* `edgeField_trace_eq`: the tangential trace on a face depends only on the edges of the face.
* `edgeField_gradient`: the gradients of the linear elements.
* `mem_nedelec_iff_cross`: the first kind in three dimensions.
-/

@[expose] public section

open Finset
open scoped Matrix

namespace NumericalAnalysis

variable {ι X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Nédélec's space of the first kind**, of lowest order. -/
def nedelec (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    Submodule ℝ (X → X →L[ℝ] ℝ) where
  carrier := {E | ∃ (α : X →L[ℝ] ℝ) (B : X →L[ℝ] X →L[ℝ] ℝ), (∀ x, B x x = 0) ∧ ∀ x, E x = α + B x}
  zero_mem' := ⟨0, 0, by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨α, B, h, h'⟩ ⟨β, C, g, g'⟩
    refine ⟨α + β, B + C, fun x => ?_, fun x => ?_⟩
    · rw [add_apply, add_apply, h, g, add_zero]
    · rw [Pi.add_apply, h', g', add_apply]
      abel
  smul_mem' := by
    rintro c _ ⟨α, B, h, h'⟩
    refine ⟨c • α, c • B, fun x => ?_, fun x => ?_⟩
    · rw [smul_apply, smul_apply, h, smul_zero]
    · rw [Pi.smul_apply, h', smul_apply, smul_add]

/-- **The tangential component of a field of the first kind is constant on every line.** -/
theorem nedelec_tangent {E : X → X →L[ℝ] ℝ} (hE : E ∈ nedelec X) (x w : X) (t : ℝ) :
    E (x + t • w) w = E x w := by
  obtain ⟨α, B, h, h'⟩ := hE
  rw [h', h', map_add, map_smul, add_apply, add_apply, add_apply, smul_apply, h, smul_zero,
    add_zero]

variable [FiniteDimensional ℝ X] [Fintype ι]

/-- The field with component `τ i j` in the vertex `i` along the edge from `i` to `j`. -/
noncomputable def edgeField (b : AffineBasis ι ℝ X) (τ : ι → ι → ℝ) (x : X) : X →L[ℝ] ℝ :=
  ∑ i, b.coord i x • ∑ j, τ i j • (b.coord j).linear.toContinuousLinearMap

theorem edgeField_apply (b : AffineBasis ι ℝ X) (τ : ι → ι → ℝ) (x v : X) :
    edgeField b τ x v = ∑ i, b.coord i x * ∑ j, τ i j * (b.coord j).linear v := by
  simp [edgeField, sum_apply]

/-- `edgeField` as an affine map. -/
noncomputable def edgeAffine (b : AffineBasis ι ℝ X) (τ : ι → ι → ℝ) : X →ᵃ[ℝ] X →L[ℝ] ℝ :=
  ∑ i, (LinearMap.toSpanSingleton ℝ (X →L[ℝ] ℝ)
    (∑ j, τ i j • (b.coord j).linear.toContinuousLinearMap)).toAffineMap.comp (b.coord i)

theorem edgeAffine_apply (b : AffineBasis ι ℝ X) (τ : ι → ι → ℝ) (x : X) :
    edgeAffine b τ x = edgeField b τ x := by
  simp [edgeAffine, edgeField]

variable {b : AffineBasis ι ℝ X}

theorem edgeField_vertex {τ : ι → ι → ℝ} (hτ : ∀ i, τ i i = 0) (i j : ι) :
    edgeField b τ (b i) (b j - b i) = τ i j := by
  classical
  simp only [edgeField_apply, coord_linear_sub, b.coord_apply, mul_sub, sum_sub_distrib]
  simp [hτ]

/-- An affine field is determined by its components along the edges in the vertices. -/
theorem eq_edgeField (E : X →ᵃ[ℝ] X →L[ℝ] ℝ) (x : X) :
    E x = edgeField b (fun i j => E (b i) (b j - b i)) x := by
  ext v
  rw [affine_apply_eq_sum b E x, edgeField_apply, sum_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_apply, smul_eq_mul]
  congr 1
  conv_lhs => rw [← sum_coord_linear_smul_sub b v (b i), map_sum]
  simp only [map_smul, smul_eq_mul]
  exact sum_congr rfl fun j _ => mul_comm _ _

omit [Fintype ι] in
/-- **Unisolvence of the element of the second kind**: all the affine fields, with two degrees of
freedom on every edge. -/
theorem existsUnique_edgeField [Finite ι] (b : AffineBasis ι ℝ X) {τ : ι → ι → ℝ}
    (hτ : ∀ i, τ i i = 0) :
    ∃! E : X →ᵃ[ℝ] X →L[ℝ] ℝ, ∀ i j, E (b i) (b j - b i) = τ i j := by
  cases nonempty_fintype ι
  refine ⟨edgeAffine b τ, fun i j => ?_, fun E hE => ?_⟩
  · rw [edgeAffine_apply, edgeField_vertex hτ]
  · ext1 x
    rw [eq_edgeField (b := b) E x, edgeAffine_apply]
    simp only [hE]

/-- The derivative of `edgeField`. -/
noncomputable def edgeFieldDeriv (b : AffineBasis ι ℝ X) (τ : ι → ι → ℝ) :
    X →L[ℝ] X →L[ℝ] ℝ :=
  ∑ i, (b.coord i).linear.toContinuousLinearMap.smulRight
    (∑ j, τ i j • (b.coord j).linear.toContinuousLinearMap)

theorem edgeFieldDeriv_apply (τ : ι → ι → ℝ) (u v : X) :
    edgeFieldDeriv b τ u v =
      ∑ i, (b.coord i).linear u * ∑ j, τ i j * (b.coord j).linear v := by
  simp [edgeFieldDeriv, sum_apply]

theorem edgeField_eq (τ : ι → ι → ℝ) (x : X) :
    edgeField b τ x = edgeField b τ 0 + edgeFieldDeriv b τ x := by
  ext v
  rw [add_apply, edgeField_apply, edgeField_apply, edgeFieldDeriv_apply, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← add_mul, add_comm (b.coord i 0)]
  exact congrArg (· * _) (congrFun (b.coord i).decomp x)

theorem hasFDerivAt_edgeField (τ : ι → ι → ℝ) (x : X) :
    HasFDerivAt (edgeField b τ) (edgeFieldDeriv b τ) x := by
  rw [show edgeField b τ = fun x => edgeField b τ 0 + edgeFieldDeriv b τ x from
    funext (edgeField_eq τ)]
  exact (edgeFieldDeriv b τ).hasFDerivAt.const_add _

theorem edgeFieldDeriv_self {τ : ι → ι → ℝ} (hτ : ∀ i j, τ j i = -τ i j) (x : X) :
    edgeFieldDeriv b τ x x = 0 := by
  have h : edgeFieldDeriv b τ x x = -edgeFieldDeriv b τ x x := by
    conv_lhs => rw [edgeFieldDeriv_apply]
    rw [edgeFieldDeriv_apply, ← sum_neg_distrib]
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [hτ i j]
    ring
  linarith

/-- The fields with opposite components in the ends of every edge are those of the first kind. -/
theorem edgeField_mem_nedelec {τ : ι → ι → ℝ} (hτ : ∀ i j, τ j i = -τ i j) :
    edgeField b τ ∈ nedelec X :=
  ⟨edgeField b τ 0, edgeFieldDeriv b τ, edgeFieldDeriv_self hτ, edgeField_eq τ⟩

theorem eq_edgeField_of_mem_nedelec {E : X → X →L[ℝ] ℝ} (hE : E ∈ nedelec X) (x : X) :
    E x = edgeField b (fun i j => E (b i) (b j - b i)) x := by
  obtain ⟨α, B, -, h⟩ := hE
  let A : X →ᵃ[ℝ] X →L[ℝ] ℝ := B.toLinearMap.toAffineMap + AffineMap.const ℝ X α
  have hA : ∀ x, A x = E x := fun x => by rw [h, add_comm]; rfl
  simp only [← hA]
  exact eq_edgeField A x

omit [Fintype ι] in
/-- **Unisolvence of the element of the first kind**, with one degree of freedom on every edge. -/
theorem existsUnique_nedelec [Finite ι] (b : AffineBasis ι ℝ X) {σ : ι → ι → ℝ}
    (hσ : ∀ i j, σ j i = -σ i j) :
    ∃! E, E ∈ nedelec X ∧ ∀ i j, E (b i) (b j - b i) = σ i j := by
  cases nonempty_fintype ι
  have h0 : ∀ i, σ i i = 0 := fun i => by linarith [hσ i i]
  refine ⟨edgeField b σ, ⟨edgeField_mem_nedelec hσ, edgeField_vertex h0⟩, fun E hE => ?_⟩
  ext1 x
  rw [eq_edgeField_of_mem_nedelec (b := b) hE.1 x]
  simp only [hE.2]

/-- **Conformity**: two elements with a common face, opposite to the vertex `k`, and with the same
degrees of freedom on the edges of the face have the same tangential trace on it. -/
theorem edgeField_trace_eq {b' : AffineBasis ι ℝ X} {k : ι}
    (hb : ∀ i, i ≠ k → b' i = b i) {τ τ' : ι → ι → ℝ} (hτ : ∀ i j, i ≠ k → j ≠ k → τ' i j = τ i j)
    {y v : X} (hy : b.coord k y = 0) (hv : (b.coord k).linear v = 0) :
    edgeField b' τ' y v = edgeField b τ y v := by
  classical
  -- the coordinates of the two elements are the same on the face
  have key : ∀ i, i ≠ k → ∀ z, b.coord k z = 0 → b'.coord i z = b.coord i z := fun i hi z hz => by
    have h1 : ∑ j ∈ univ.erase k, b.coord j z = 1 := by
      rw [sum_erase _ (f := fun j => b.coord j z) hz, b.sum_coord_apply_eq_one]
    have h2 : z = ∑ j ∈ univ.erase k, b.coord j z • b' j := by
      conv_lhs => rw [← b.linear_combination_coord_eq_self z]
      rw [← sum_erase _ (f := fun j => b.coord j z • b j) (a := k) (by rw [hz, zero_smul])]
      exact sum_congr rfl fun j hj => by rw [hb j (ne_of_mem_erase hj)]
    conv_lhs => rw [h2, affine_sum_smul _ h1]
    simp only [b'.coord_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq, ite_eq_left (mem_erase.2 ⟨hi, mem_univ _⟩)]
  have key0 : ∀ z, b.coord k z = 0 → b'.coord k z = 0 := fun z hz => by
    have h1 := b'.sum_coord_apply_eq_one z
    have h2 := b.sum_coord_apply_eq_one z
    rw [← add_sum_erase _ _ (mem_univ k)] at h1 h2
    rw [sum_congr rfl fun i hi => key i (ne_of_mem_erase hi) z hz] at h1
    linarith
  have hyv : b.coord k (y + v) = 0 := by
    have h1 := coord_linear_sub b k (y + v) y
    rw [add_sub_cancel_left, hv, hy] at h1
    linarith
  have hlin : ∀ i, i ≠ k → (b'.coord i).linear v = (b.coord i).linear v := fun i hi => by
    have h1 := coord_linear_sub b' i (y + v) y
    have h2 := coord_linear_sub b i (y + v) y
    rw [add_sub_cancel_left] at h1 h2
    rw [h1, h2, key i hi _ hyv, key i hi _ hy]
  have hlin0 : (b'.coord k).linear v = 0 := by
    have h1 := coord_linear_sub b' k (y + v) y
    rw [add_sub_cancel_left, key0 _ hyv, key0 _ hy, sub_zero] at h1
    exact h1
  rw [edgeField_apply, edgeField_apply]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i = k
  · rw [hi, hy, key0 y hy, zero_mul, zero_mul]
  · rw [key i hi y hy]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : j = k
    · rw [hj, hv, hlin0, mul_zero, mul_zero]
    · rw [hlin j hj, hτ i j hi hj]

/-- **The curl on a triangle is twice the circulation**: the exterior derivative on two edges
of the triangle with vertices `i`, `j`, `k`. The integral of the tangential component on the edge
from `i` to `j` is `(τ i j - τ j i) / 2`. -/
theorem edgeFieldDeriv_circulation {τ : ι → ι → ℝ} (i j k : ι) :
    edgeFieldDeriv b τ (b j - b i) (b k - b i) - edgeFieldDeriv b τ (b k - b i) (b j - b i) =
      (τ i j - τ j i) + (τ j k - τ k j) + (τ k i - τ i k) := by
  classical
  simp only [edgeFieldDeriv_apply, coord_linear_sub, b.coord_apply, mul_sub, sub_mul,
    sum_sub_distrib]
  simp
  ring

/-- **The gradient of a linear element is an edge element**, with the differences of the values in
the vertices as degrees of freedom. -/
theorem edgeField_gradient (g : X → ℝ) (x : X) :
    HasFDerivAt (p1Interp b g) (edgeField b (fun i j => g (b j) - g (b i)) x) x := by
  have h1 : edgeField b (fun i j => g (b j) - g (b i)) x =
      ∑ j, (b.coord j).linear.toContinuousLinearMap.smulRight (g (b j)) := by
    ext v
    rw [edgeField_apply, sum_apply]
    simp only [sub_mul, sum_sub_distrib, ← mul_sum, sum_coord_linear, mul_zero, sub_zero]
    rw [← sum_mul, b.sum_coord_apply_eq_one, one_mul]
    exact sum_congr rfl fun j _ => mul_comm _ _
  rw [h1]
  refine HasFDerivAt.fun_sum fun i _ => ?_
  have h2 : HasFDerivAt (b.coord i) (b.coord i).linear.toContinuousLinearMap x := by
    have h3 : (b.coord i : X → ℝ) = fun x => (b.coord i).linear.toContinuousLinearMap x +
        b.coord i 0 := (b.coord i).decomp
    rw [h3]
    exact ((b.coord i).linear.toContinuousLinearMap.hasFDerivAt).add_const _
  exact h2.smul_const _

/-! ### Three dimensions -/

/-- **The first kind in three dimensions**: the fields `a + c × x`. -/
theorem mem_nedelec_iff_cross {E : (Fin 3 → ℝ) → (Fin 3 → ℝ) →L[ℝ] ℝ} :
    E ∈ nedelec (Fin 3 → ℝ) ↔ ∃ a c : Fin 3 → ℝ, ∀ x v, E x v = (a + c ⨯₃ x) ⬝ᵥ v := by
  constructor
  · rintro ⟨α, B, h, h'⟩
    let e : Fin 3 → Fin 3 → ℝ := fun i j => if i = j then 1 else 0
    have hskew : ∀ u v, B u v = -B v u := fun u v => by
      have h1 := h (u + v)
      simp only [map_add, add_apply, h] at h1
      linarith
    refine ⟨fun i => α (e i), ![B (e 1) (e 2), B (e 2) (e 0), B (e 0) (e 1)], fun x v => ?_⟩
    have h1 : ∀ (f : (Fin 3 → ℝ) →L[ℝ] ℝ) (v : Fin 3 → ℝ), f v = ∑ i, v i * f (e i) := fun f v =>
      LinearMap.pi_apply_eq_sum_univ f.toLinearMap v
    have h2 : ∀ v, B x v = ∑ i, x i * B (e i) v := fun v => h1 (B.flip v) x
    rw [h', add_apply, h1 α, h2]
    simp only [h1 (B (e _)) v, Fin.sum_univ_three, h, hskew (e 1) (e 0), hskew (e 2) (e 1),
      hskew (e 0) (e 2), dotProduct, cross_apply, Pi.add_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  · rintro ⟨a, c, h⟩
    let B : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
      (dotProductBilin ℝ ℝ ∘ₗ crossProduct c)
    refine ⟨(dotProductBilin ℝ ℝ a).toContinuousLinearMap, B.toContinuousLinearMap, fun x => ?_,
      fun x => ?_⟩
    · change (c ⨯₃ x) ⬝ᵥ x = 0
      rw [dotProduct_comm, dot_cross_self]
    · ext1 v
      rw [h, add_dotProduct]
      rfl

/-- The curl of `a + c × x` is `2 c`: the exterior derivative on `u` and `v` is the flux of the curl
through the parallelogram. -/
theorem cross_circulation (c u v : Fin 3 → ℝ) :
    (c ⨯₃ u) ⬝ᵥ v - (c ⨯₃ v) ⬝ᵥ u = (2 • c) ⬝ᵥ (u ⨯₃ v) := by
  simp only [dotProduct, cross_apply, Fin.sum_univ_three, Pi.smul_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, nsmul_eq_mul]
  push_cast
  ring

end NumericalAnalysis
