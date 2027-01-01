/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FiniteElement.FaceStress

/-!
# Symmetric matrices with given normal-normal components

On a simplex the gradients `g k` of the barycentric coordinates are normal to the faces. A symmetric
matrix is determined by the components `⟪g i, S (g j)⟫`, `i ≠ j`, as in the element of Hellan,
Herrmann and Johnson of lowest order. It is determined also by the components for the faces that
contain a vertex: this gives the stresses of degree one of the element of Pechstein and Schöberl,
with given normal-normal components on the faces and given mean value.

## Main results

* `eq_sum_edges`: a symmetric matrix from the components for two different faces.
* `existsUnique_normalNormal`: **unisolvence** for the constant matrices.
* `exists_edgeMatrix`: **a constant matrix** with given normal-normal components on the faces.
* `sum_frob_normalStress`: the mean value of the affine stresses `normalStress`.
* `exists_normalStress`: **an affine stress** with given normal-normal components and mean value.
-/

@[expose] public section

open Finset
open scoped InnerProductSpace

namespace NumericalAnalysis

variable {ι κ V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [Fintype ι] [Fintype κ] {o : OrthonormalBasis κ ℝ V} {b : AffineBasis ι ℝ V} {S E : V →L[ℝ] V}
  {σ : ι → ι → ℝ}

/-- The matrix with components `σ` along the vectors from the point `p` to the vertices. -/
noncomputable def edgeTensor (b : AffineBasis ι ℝ V) (p : V) (σ : ι → ι → ℝ) : V →L[ℝ] V :=
  ∑ k, ∑ l, σ k l • InnerProductSpace.rankOne ℝ (b k - p) (b l - p)

omit [FiniteDimensional ℝ V] in
theorem edgeTensor_apply (p : V) (w : V) :
    edgeTensor b p σ w = ∑ k, ∑ l, (σ k l * ⟪b l - p, w⟫_ℝ) • (b k - p) := by
  simp only [edgeTensor, _root_.sum_apply, _root_.smul_apply, InnerProductSpace.rankOne_apply,
    smul_smul]

/-- **Every matrix** has this form, with the components along the gradients of the coordinates. -/
theorem eq_edgeTensor (b : AffineBasis ι ℝ V) (p : V) (S : V →L[ℝ] V) :
    S = edgeTensor b p fun k l => ⟪affineGrad (b.coord k), S (affineGrad (b.coord l))⟫_ℝ := by
  refine ContinuousLinearMap.ext fun w => ?_
  have h1 : ∑ l, ⟪b l - p, w⟫_ℝ • affineGrad (b.coord l) = w := ext_inner_right ℝ fun v => by
    conv_rhs => rw [real_inner_comm, ← sum_coord_linear_smul_sub b v p]
    simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, inner_affineGrad,
      real_inner_comm w, mul_comm]
  have h2 : ∀ k, ∑ l, ⟪affineGrad (b.coord k), S (affineGrad (b.coord l))⟫_ℝ * ⟪b l - p, w⟫_ℝ =
      (b.coord k).linear (S w) := fun k => by
    conv_rhs => rw [← h1, map_sum, map_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [map_smul, map_smul, inner_affineGrad, smul_eq_mul, mul_comm]
  simp only [edgeTensor_apply, ← sum_smul, h2]
  exact (sum_coord_linear_smul_sub b (S w) p).symm

/-- The components of the faces that contain the vertex `a`. -/
theorem inner_edgeTensor {a k l : ι} (hk : k ≠ a) (hl : l ≠ a) :
    ⟪affineGrad (b.coord k), edgeTensor b (b a) σ (affineGrad (b.coord l))⟫_ℝ = σ k l := by
  classical
  have h1 : ∀ {k : ι} (_ : k ≠ a) (i : ι),
      (b.coord k).linear (b i - b a) = if k = i then 1 else 0 := fun hk i => by
     rw [coord_linear_sub, b.coord_apply, b.coord_apply_ne hk, sub_zero]
  rw [inner_affineGrad, edgeTensor_apply]
  simp only [map_sum, map_smul, real_inner_comm (affineGrad _), inner_affineGrad, h1 hk, h1 hl,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [sum_eq_single k (fun i _ hi => sum_eq_zero fun _ _ => ite_eq_right hi.symm) (by simp)]
  simp

theorem adjoint_edgeTensor (hσ : ∀ k l, σ k l = σ l k) (p : V) :
    ContinuousLinearMap.adjoint (edgeTensor b p σ) = edgeTensor b p σ := by
  simp only [edgeTensor, map_sum, LinearIsometryEquiv.map_smulₛₗ, InnerProductSpace.adjoint_rankOne]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  rw [hσ l k]
  rfl

omit [FiniteDimensional ℝ V] in
theorem frob_edgeTensor (p : V) :
    frob o (edgeTensor b p σ) E = ∑ k, ∑ l, σ k l * ⟪b k - p, E (b l - p)⟫_ℝ := by
  let ℓ : (V →L[ℝ] V) →ₗ[ℝ] ℝ :=
    { toFun A := frob o A E
      map_add' _ _ := frob_add_left _ _ _ _
      map_smul' _ _ := frob_smul_left _ _ _ _ }
  change ℓ _ = _
  simp only [edgeTensor, map_sum, map_smul, smul_eq_mul]
  exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => congrArg _ (frob_rankOne_left _ _)

/-! ### Constant matrices -/

/-- **A symmetric matrix from the components for two different faces**: for `i = j` the edge is
zero. -/
theorem eq_sum_edges (b : AffineBasis ι ℝ V) (hS : ContinuousLinearMap.adjoint S = S) :
    S = (-2⁻¹ : ℝ) • ∑ i, ∑ j, ⟪affineGrad (b.coord i), S (affineGrad (b.coord j))⟫_ℝ •
      InnerProductSpace.rankOne ℝ (b i - b j) (b i - b j) := by
  set s : ι → ι → ℝ := fun i j => ⟪affineGrad (b.coord i), S (affineGrad (b.coord j))⟫_ℝ
  have hs : ∀ i j, s i j = s j i := fun i j => by
    simp only [s]
    rw [← ContinuousLinearMap.adjoint_inner_left, hS, real_inner_comm]
  have h0 : ∀ i, ∑ j, s i j = 0 := fun i => by
    simp only [s, ← inner_sum, ← map_sum]
    rw [sum_affineGrad_coord, map_zero, inner_zero_right]
  have h1 : ∀ i j, s i j • InnerProductSpace.rankOne ℝ (b i - b j) (b i - b j) =
      s i j • InnerProductSpace.rankOne ℝ (b i) (b i) + s j i • InnerProductSpace.rankOne ℝ (b j)
        (b j) - (s i j • InnerProductSpace.rankOne ℝ (b i - 0) (b j - 0) +
          s j i • InnerProductSpace.rankOne ℝ (b j - 0) (b i - 0)) := fun i j => by
    rw [hs j i]
    simp only [map_sub, _root_.sub_apply, sub_zero, smul_sub]
    abel
  have h2 : ∑ i, ∑ j, s i j • InnerProductSpace.rankOne ℝ (b i) (b i) = 0 :=
    sum_eq_zero fun i _ => by rw [← sum_smul, h0, zero_smul]
  have h3 : ∑ i, ∑ j, s j i • InnerProductSpace.rankOne ℝ (b j) (b j) = 0 := by
    rw [sum_comm, h2]
  have h4 : ∑ i, ∑ j, s i j • InnerProductSpace.rankOne ℝ (b i - 0) (b j - 0) = S :=
    (eq_edgeTensor b 0 S).symm
  have h5 : ∑ i, ∑ j, s j i • InnerProductSpace.rankOne ℝ (b j - 0) (b i - 0) = S := by
    rw [sum_comm, h4]
  rw [sum_congr rfl fun i _ => sum_congr rfl fun j _ => h1 i j]
  simp only [sum_sub_distrib, sum_add_distrib]
  rw [h2, h3, h4, h5]
  module

/-- The symmetric matrix with the component `σ i j` for the faces opposite to the vertices `i` and
`j`, `i ≠ j`. -/
noncomputable def edgeMatrix (b : AffineBasis ι ℝ V) (σ : ι → ι → ℝ) : V →L[ℝ] V :=
  (-2⁻¹ : ℝ) • ∑ i, ∑ j, σ i j • InnerProductSpace.rankOne ℝ (b i - b j) (b i - b j)

theorem adjoint_edgeMatrix : ContinuousLinearMap.adjoint (edgeMatrix b σ) = edgeMatrix b σ := by
  simp only [edgeMatrix, map_sum, LinearIsometryEquiv.map_smulₛₗ,
    InnerProductSpace.adjoint_rankOne]
  rfl

theorem inner_edgeMatrix [DecidableEq ι] (hσ : ∀ i j, σ i j = σ j i) (k l : ι) :
    ⟪affineGrad (b.coord k), edgeMatrix b σ (affineGrad (b.coord l))⟫_ℝ =
      σ k l - if k = l then ∑ j, σ k j else 0 := by
  have h1 : ∀ k i j : ι, (b.coord k).linear (b i - b j) =
      (if k = i then 1 else 0) - if k = j then 1 else 0 := fun k i j => by
    rw [coord_linear_sub, b.coord_apply, b.coord_apply]
  have h2 : ∑ i, ∑ j, σ i j * (((if l = i then 1 else 0) - if l = j then 1 else 0) *
      ((if k = i then 1 else 0) - if k = j then 1 else 0)) =
        2 * (if k = l then ∑ j, σ k j else 0) - 2 * σ k l := by
    have h3 : ∀ i j, σ i j * (((if l = i then 1 else 0) - if l = j then 1 else 0) *
        ((if k = i then 1 else 0) - if k = j then 1 else 0)) =
          (if k = i then if l = i then σ i j else 0 else 0) +
            (if k = j then if l = j then σ i j else 0 else 0) -
              ((if k = i then if l = j then σ i j else 0 else 0) +
                if l = i then if k = j then σ i j else 0 else 0) := fun i j => by
      split_ifs <;> ring
    simp only [h3, sum_add_distrib, sum_sub_distrib]
    have h4 : ∑ i, ∑ j, (if k = i then if l = i then σ i j else 0 else 0) =
        if k = l then ∑ j, σ k j else 0 := by
      rw [sum_eq_single k (fun i _ hi => sum_eq_zero fun _ _ => ite_eq_right hi.symm) (by simp)]
      simp only [ite_true, eq_comm (a := l)]
      split_ifs <;> simp
    have h5 : ∑ i, ∑ j, (if k = j then if l = j then σ i j else 0 else 0) =
        if k = l then ∑ j, σ k j else 0 := by
      rw [sum_comm, ← h4]
      simp only [hσ]
    have h6 : ∀ k l, ∑ i, ∑ j, (if k = i then if l = j then σ i j else 0 else 0) = σ k l :=
      fun k l => by
        rw [sum_eq_single k (fun i _ hi => sum_eq_zero fun _ _ => ite_eq_right hi.symm) (by simp)]
        simp
    rw [h4, h5, h6 k l, h6 l k, hσ l k]
    ring
  rw [edgeMatrix, _root_.smul_apply, inner_smul_right, inner_affineGrad]
  simp only [_root_.sum_apply, _root_.smul_apply, InnerProductSpace.rankOne_apply, map_sum,
    map_smul, real_inner_comm (affineGrad _), inner_affineGrad, h1, smul_eq_mul]
  rw [h2]
  ring

omit [Fintype ι] in
/-- **Unisolvence** of the element of Hellan, Herrmann and Johnson of lowest order: one and only one
symmetric matrix has given components for the pairs of different faces. -/
theorem existsUnique_normalNormal (b : AffineBasis ι ℝ V) (hσ : ∀ i j, σ i j = σ j i) :
    ∃! S : V →L[ℝ] V, ContinuousLinearMap.adjoint S = S ∧
      ∀ i j, i ≠ j → ⟪affineGrad (b.coord i), S (affineGrad (b.coord j))⟫_ℝ = σ i j := by
  classical
  have := (finite_vectorSpan_iff_finite ℝ b.ind).1 inferInstance
  have := Fintype.ofFinite ι
  refine ⟨edgeMatrix b σ, ⟨adjoint_edgeMatrix, fun i j h => by
    rw [inner_edgeMatrix hσ, ite_eq_right h, sub_zero]⟩, fun S ⟨h1, h2⟩ => ?_⟩
  rw [eq_sum_edges b h1, edgeMatrix]
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rcases eq_or_ne i j with rfl | h
  · simp
  · rw [h2 i j h]

/-- **A constant matrix with given normal-normal components** `m` on the faces, in dimension at
least two. -/
theorem exists_edgeMatrix (b : AffineBasis ι ℝ V) (hι : 3 ≤ Fintype.card ι) (m : ι → ℝ) :
    let N : ℝ := Fintype.card ι
    ∀ k, ⟪affineGrad (b.coord k), edgeMatrix b (fun i j => ((∑ l, m l) / (N - 1) - (m i + m j)) /
      (N - 2)) (affineGrad (b.coord k))⟫_ℝ = m k := by
  classical
  intro N k
  have hN : (3 : ℝ) ≤ N := by
    simp only [N]
    exact_mod_cast hι
  have h1 : N - 1 ≠ 0 := by linarith
  have h2 : N - 2 ≠ 0 := by linarith
  rw [inner_edgeMatrix (fun i j => by rw [add_comm (m i)]), ite_eq_left rfl, ← sum_div,
    sum_sub_distrib, sum_add_distrib, sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul]
  change _ - (N * _ - (N * _ + _)) / _ = _
  field_simp
  ring

/-! ### Affine matrices -/

/-- **The affine stress** with normal-normal component `m a k` in the vertex `a` of the face
opposite to `k`, and component `c a k + c a l` for two different faces that contain `a`. -/
noncomputable def normalStress [DecidableEq ι] (b : AffineBasis ι ℝ V) (m c : ι → ι → ℝ) :
    V →ᵃ[ℝ] V →L[ℝ] V :=
  vertexAffine b fun a => edgeTensor b (b a) fun k l => if k = l then m a k else c a k + c a l

variable [DecidableEq ι] {m c : ι → ι → ℝ}

theorem adjoint_normalStress (x : V) :
    ContinuousLinearMap.adjoint (normalStress b m c x) = normalStress b m c x := by
  have h1 : ∀ a k l, (if k = l then m a k else c a k + c a l) =
      if l = k then m a l else c a l + c a k := fun a k l => by
    rcases eq_or_ne k l with rfl | h
    · rfl
    · rw [ite_eq_right h, ite_eq_right h.symm, add_comm]
  rw [normalStress, vertexAffine_apply, map_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [LinearIsometryEquiv.map_smulₛₗ, adjoint_edgeTensor (h1 a)]
  rfl

theorem inner_normalStress {a k : ι} (h : k ≠ a) :
    ⟪affineGrad (b.coord k), normalStress b m c (b a) (affineGrad (b.coord k))⟫_ℝ = m a k := by
  rw [normalStress, vertexAffine_vertex, inner_edgeTensor h h, ite_eq_left rfl]

omit [FiniteDimensional ℝ V] in
/-- **The sum on the vertices** of the products with a symmetric matrix. -/
theorem sum_frob_normalStress (hc : ∀ a k, c a k = c k a) (hE : ∀ v w, ⟪v, E w⟫_ℝ = ⟪w, E v⟫_ℝ) :
    ∑ a, frob o (normalStress b m c (b a)) E =
      ∑ a, ∑ k, (m a k + (Fintype.card ι - 2) * c a k) * ⟪b k - b a, E (b k - b a)⟫_ℝ := by
  set F : ι → ι → ι → ℝ := fun a k l => ⟪b k - b a, E (b l - b a)⟫_ℝ
  have hF : ∀ a k l, F a k l + F k a l = F a k k := fun a k l => by
    have h1 : b a - b k = -(b k - b a) := (neg_sub _ _).symm
    simp only [F]
    rw [h1, inner_neg_left, ← sub_eq_add_neg, ← inner_sub_right, ← map_sub E,
      sub_sub_sub_cancel_left]
  have hFs : ∀ a k l, F a k l = F a l k := fun a k l => hE _ _
  have h1 : ∀ a, frob o (normalStress b m c (b a)) E =
      ∑ k, (m a k * F a k k + 2 * (c a k * ((∑ l, F a k l) - F a k k))) := fun a => by
    rw [normalStress, vertexAffine_vertex, frob_edgeTensor]
    have h2 : ∀ k l, (if k = l then m a k else c a k + c a l) * ⟪b k - b a, E (b l - b a)⟫_ℝ =
        (if k = l then m a k * F a k k - 2 * (c a k * F a k k) else 0) +
          (c a k * F a k l + c a l * F a k l) := fun k l => by
      rcases eq_or_ne k l with rfl | h
      · simp only [ite_true, F]
        ring
      · rw [ite_eq_right h, ite_eq_right h]
        simp only [F]
        ring
    have h3 : ∑ k, ∑ l, c a l * F a k l = ∑ k, ∑ l, c a k * F a k l := by
      rw [sum_comm]
      exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by rw [hFs]
    simp only [h2, sum_add_distrib, h3, sum_ite_eq, mem_univ, ite_true, mul_sub, sum_sub_distrib,
      ← mul_sum]
    ring
  have h4 : ∑ a, ∑ k, c a k * ∑ l, F a k l = ∑ a, ∑ k, c a k * ∑ l, F k a l := by
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun a _ => by rw [hc]
  have h5 : ∑ a, ∑ k, 2 * (c a k * ∑ l, F a k l) =
      ∑ a, ∑ k, Fintype.card ι * (c a k * F a k k) := by
    have h6 : ∀ a k, c a k * ∑ l, F a k l + c a k * ∑ l, F k a l =
        Fintype.card ι * (c a k * F a k k) := fun a k => by
      rw [← mul_add, ← sum_add_distrib, sum_congr rfl fun l _ => hF a k l, sum_const, card_univ,
        nsmul_eq_mul]
      ring
    simp only [← h6, sum_add_distrib, ← h4, ← mul_sum]
    ring
  rw [sum_congr rfl fun a _ => h1 a]
  simp only [mul_sub, sum_add_distrib, sum_sub_distrib, h5, add_mul, sub_mul]
  simp only [F, ← mul_assoc]

/-! ### Given normal-normal components and mean value -/

omit [FiniteDimensional ℝ V] [DecidableEq ι] in
theorem norm_gradL_edgeTensor_le {h : ℝ} {p : V} (hp : ∀ i, ‖b i - p‖ ≤ h) :
    ‖gradL o 1 (edgeTensor b p σ)‖ ≤ h ^ 2 * ∑ k, ∑ l, |σ k l| := by
  rw [edgeTensor, map_sum, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
  rw [map_sum, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun l _ => ?_)
  rw [map_smul, norm_smul, norm_gradL_rankOne, Real.norm_eq_abs, mul_comm, sq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (hp k) (hp l) (norm_nonneg _)
    ((norm_nonneg _).trans (hp k))) (abs_nonneg _)

omit [FiniteDimensional ℝ V] [Fintype ι] [DecidableEq ι] in
theorem abs_inner_apply_le (S : V →L[ℝ] V) (q v : V) :
    |⟪q, S v⟫_ℝ| ≤ ‖gradL o 1 S‖ * (‖q‖ * ‖v‖) := by
  rw [← frob_rankOne_left (o := o), ← inner_gradL_one, ← norm_gradL_rankOne (o := o), mul_comm]
  exact abs_real_inner_le_norm _ _

omit [DecidableEq ι] in
/-- **An affine symmetric stress** on a simplex of dimension `d = n + 2`, with given normal-normal
components `m` on the faces and with the mean value `M`. -/
theorem exists_normalStress {n : ℕ} (b : AffineBasis (Fin (n + 3)) ℝ V) {h : ℝ}
    (hh : ∀ i j, ‖b i - b j‖ ≤ h) {M : V →L[ℝ] V} (hM : ContinuousLinearMap.adjoint M = M)
    (m : Fin (n + 3) → Fin (n + 3) → ℝ) :
    ∃ S : V →ᵃ[ℝ] V →L[ℝ] V, (∀ x, ContinuousLinearMap.adjoint (S x) = S x) ∧
      (∀ a k, k ≠ a → ⟪affineGrad (b.coord k), S (b a) (affineGrad (b.coord k))⟫_ℝ = m a k) ∧
      (∀ E : V →L[ℝ] V, ContinuousLinearMap.adjoint E = E →
        simplexAverage b (fun x => frob o (S x) E) = frob o M E) ∧
      ∀ x ∈ convexHull ℝ (Set.range b), ‖gradL o 1 (S x)‖ ≤ (n + 3) / (n + 1) * h ^ 2 *
        ((n + 3) ^ 2 * (∑ k, ‖affineGrad (b.coord k)‖ ^ 2) * ‖gradL o 1 M‖ +
          3 * ∑ a, ∑ k, |m a k|) := by
  have := FiniteDimensional.completeSpace ℝ V
  set g := fun k => affineGrad (b.coord k)
  set s : Fin (n + 3) → Fin (n + 3) → ℝ := fun a k => ⟪g a, M (g k)⟫_ℝ
  have hs : ∀ a k, s a k = s k a := fun a k => by
    simp only [s]
    rw [← ContinuousLinearMap.adjoint_inner_left, hM, real_inner_comm]
  set c : Fin (n + 3) → Fin (n + 3) → ℝ := fun a k =>
    -((n + 3) * s a k + m a k + m k a) / (2 * (n + 1))
  have hc : ∀ a k, c a k = c k a := fun a k => by
    simp only [c]
    rw [hs, add_right_comm]
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  refine ⟨normalStress b m c, adjoint_normalStress, fun a k h => inner_normalStress h,
    fun E hE => ?_, ?_⟩
  · have hE' : ∀ v w, ⟪v, E w⟫_ℝ = ⟪w, E v⟫_ℝ := fun v w => by
      rw [← ContinuousLinearMap.adjoint_inner_left, hE, real_inner_comm]
    let ℓ : (V →L[ℝ] V) →ₗ[ℝ] ℝ :=
      { toFun A := frob o A E
        map_add' _ _ := frob_add_left _ _ _ _
        map_smul' _ _ := frob_smul_left _ _ _ _ }
    have h1 : simplexAverage b (fun x => frob o (normalStress b m c x) E) =
        1 / ((n + 2 : ℕ) + 1) * ∑ a, frob o (normalStress b m c (b a)) E :=
      simplexAverage_affine b (ℓ.toAffineMap.comp (normalStress b m c))
    have h2 : frob o M E = -2⁻¹ * ∑ a, ∑ k, s a k * ⟪b k - b a, E (b k - b a)⟫_ℝ := by
      change ℓ M = _
      rw [eq_sum_edges b hM]
      simp only [map_smul, map_sum, smul_eq_mul]
      refine congrArg _ (sum_congr rfl fun a _ => sum_congr rfl fun k _ => congrArg _ ?_)
      refine (frob_rankOne_left _ _).trans ?_
      rw [← neg_sub, map_neg, inner_neg_neg]
    have h3 : ∑ a, ∑ k, m k a * ⟪b k - b a, E (b k - b a)⟫_ℝ =
        ∑ a, ∑ k, m a k * ⟪b k - b a, E (b k - b a)⟫_ℝ := by
      rw [sum_comm]
      refine sum_congr rfl fun a _ => sum_congr rfl fun k _ => congrArg _ ?_
      rw [← neg_sub, map_neg, inner_neg_neg]
    have h4 : ∀ a k, (m a k + ((Fintype.card (Fin (n + 3)) : ℝ) - 2) * c a k) *
        ⟪b k - b a, E (b k - b a)⟫_ℝ = 2⁻¹ * (m a k * ⟪b k - b a, E (b k - b a)⟫_ℝ) -
          2⁻¹ * (m k a * ⟪b k - b a, E (b k - b a)⟫_ℝ) -
            (n + 3) / 2 * (s a k * ⟪b k - b a, E (b k - b a)⟫_ℝ) := fun a k => by
      simp only [c, Fintype.card_fin]
      push_cast
      field_simp
      ring
    rw [h1, sum_frob_normalStress hc hE', h2]
    simp only [h4, sum_sub_distrib, ← mul_sum, h3]
    push_cast
    field_simp
    ring
  · intro x hx
    have hh0 : 0 ≤ h := (norm_nonneg _).trans (hh 0 0)
    set T := ∑ a, ∑ k, |m a k|
    set G := ∑ k, ‖g k‖ ^ 2
    have hT1 : ∀ a, ∑ k, |m a k| ≤ T := fun a => single_le_sum (f := fun a => ∑ k, |m a k|)
      (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ a)
    have hT2 : ∀ a, ∑ k, |m k a| ≤ T := fun a => by
      refine sum_le_sum fun k _ => ?_
      exact single_le_sum (f := fun a => |m k a|) (fun _ _ => abs_nonneg _) (mem_univ a)
    have hT0 : 0 ≤ T := sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
    have hG : ∀ a, ∑ k, ‖g a‖ * ‖g k‖ ≤ (n + 3) * G := fun a => by
      rw [← mul_sum]
      have h1 : ‖g a‖ ≤ ∑ k, ‖g k‖ := single_le_sum (f := fun k => ‖g k‖)
        (fun _ _ => norm_nonneg _) (mem_univ a)
      have h2 : (∑ k, ‖g k‖) ^ 2 ≤ (n + 3) * G := by
        refine sq_sum_le_card_mul_sum_sq.trans_eq ?_
        rw [card_univ, Fintype.card_fin]
        push_cast
        rfl
      refine (mul_le_mul_of_nonneg_right h1 (sum_nonneg fun _ _ => norm_nonneg _)).trans ?_
      rw [← sq]
      exact h2
    have hC : ∀ a, ∑ k, |c a k| ≤ ((n + 3) ^ 2 * G * ‖gradL o 1 M‖ + 2 * T) / (2 * (n + 1)) :=
      fun a => by
        have h1 : ∀ k, |c a k| ≤ ((n + 3) * (‖gradL o 1 M‖ * (‖g a‖ * ‖g k‖)) + |m a k| +
            |m k a|) / (2 * (n + 1)) := fun k => by
          simp only [c]
          rw [abs_div, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (n + 1))]
          refine div_le_div_of_nonneg_right ((abs_add_three _ _ _).trans ?_) (by positivity)
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ n + 3)]
          have := abs_inner_apply_le (o := o) M (g a) (g k)
          gcongr
        refine (sum_le_sum fun k _ => h1 k).trans ?_
        rw [← sum_div, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have h2 := mul_le_mul_of_nonneg_left (hG a)
          (by positivity : 0 ≤ ((n : ℝ) + 3) * ‖gradL o 1 M‖)
        linarith [hT1 a, hT2 a]
    have h1 : ∀ a, ‖gradL o 1 (normalStress b m c (b a))‖ ≤ (n + 3) / (n + 1) * h ^ 2 *
        ((n + 3) ^ 2 * G * ‖gradL o 1 M‖ + 3 * T) := fun a => by
      rw [normalStress, vertexAffine_vertex]
      refine (norm_gradL_edgeTensor_le fun i => hh i a).trans ?_
      have h2 : ∑ k, ∑ l, |if k = l then m a k else c a k + c a l| ≤
          T + (n + 3) * (2 * ∑ k, |c a k|) := by
        have h3 : ∀ k l, |if k = l then m a k else c a k + c a l| ≤
            (if k = l then |m a k| else 0) + (|c a k| + |c a l|) := fun k l => by
          split_ifs
          · exact le_add_of_nonneg_right (by positivity)
          · rw [zero_add]
            exact abs_add_le _ _
        refine (sum_le_sum fun k _ => sum_le_sum fun l _ => h3 k l).trans ?_
        simp only [sum_add_distrib, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ,
          Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
        push_cast
        linarith [hT1 a]
      have h4 : T ≤ (n + 3) / (n + 1) * T :=
        le_mul_of_one_le_left hT0 ((one_le_div (by positivity)).2 (by linarith))
      have h5 := mul_le_mul_of_nonneg_left (hC a) (by positivity : 0 ≤ 2 * ((n : ℝ) + 3))
      rw [mul_comm ((n + 3) / (n + 1) : ℝ), mul_assoc]
      refine mul_le_mul_of_nonneg_left (h2.trans ?_) (sq_nonneg h)
      have h6 : 2 * ((n : ℝ) + 3) * (((n + 3) ^ 2 * G * ‖gradL o 1 M‖ + 2 * T) / (2 * (n + 1))) =
          (n + 3) / (n + 1) * ((n + 3) ^ 2 * G * ‖gradL o 1 M‖ + 2 * T) := by
        field_simp
      rw [h6] at h5
      linarith
    have h3 := convexHull_min (s := Set.range b)
      (t := ((gradL o 1).toLinearMap.toAffineMap.comp (normalStress b m c)) ⁻¹'
        Metric.closedBall 0 ((n + 3) / (n + 1) * h ^ 2 *
          ((n + 3) ^ 2 * G * ‖gradL o 1 M‖ + 3 * T))) (by
      rintro _ ⟨a, rfl⟩
      exact mem_closedBall_zero_iff.2 (h1 a)) ((convex_closedBall _ _).affine_preimage _)
    exact mem_closedBall_zero_iff.1 (h3 hx)

end NumericalAnalysis
