/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FiniteElement.CrouzeixRaviartMixed
public import NumericalAnalysis.FiniteElement.StressStability

/-!
# Stresses on a simplex from rotations of its faces

For a skew-symmetric `Ω` and the gradient `g` of a coordinate, `faceRotation Ω g` has the same
skew-symmetric part as `Ω` and it is zero on `g`. With one number for each face it gives a stress
with linear rows and no divergence on the simplex. Its normal components on a face depend only on
the number of that face, and the skew-symmetric part of its mean is `Ω` times the sum of the
numbers. These are the correctors of the element of Arnold, Falk and Winther, in any dimension.

## Main definitions

* `faceRotation`: the rotation of a face.
* `faceStress`: the stress of the numbers of the faces.

## Main results

* `frob_faceRotation`: the skew-symmetric part.
* `trace_rowL_faceStress`: no divergence.
* `coord_rowL_faceStress`: the normal components on a face.
* `simplexAverage_frob_faceStress`: the mean of the skew-symmetric part.
* `norm_gradL_faceStress_sq_le`: the norm.
-/

@[expose] public section

open Finset
open scoped InnerProductSpace

namespace NumericalAnalysis

variable {n : ℕ} {κ V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Fintype κ] {o : OrthonormalBasis κ ℝ V} {Ω R : V →L[ℝ] V} {g : V}

/-- **The rotation of a face** with normal `g`: zero on `g`, and equal to `Ω` up to a symmetric
map. -/
noncomputable def faceRotation (Ω : V →L[ℝ] V) (g : V) : V →L[ℝ] V :=
  Ω - (‖g‖ ^ 2)⁻¹ • (InnerProductSpace.rankOne ℝ g (Ω g) + InnerProductSpace.rankOne ℝ (Ω g) g)

omit [FiniteDimensional ℝ V] in
theorem faceRotation_apply (v : V) : faceRotation Ω g v =
    Ω v - (‖g‖ ^ 2)⁻¹ • (⟪Ω g, v⟫_ℝ • g + ⟪g, v⟫_ℝ • Ω g) := rfl

theorem faceRotation_self (hΩ : ContinuousLinearMap.adjoint Ω = -Ω) (g : V) :
    faceRotation Ω g g = 0 := by
  have h1 : ⟪Ω g, g⟫_ℝ = 0 := by
    have h2 := inner_skew hΩ g g
    rw [real_inner_comm (Ω g) g] at h2
    linarith
  rcases eq_or_ne g 0 with rfl | hg
  · exact map_zero _
  have h3 : ‖g‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hg)
  rw [faceRotation_apply, h1, zero_smul, zero_add, real_inner_self_eq_norm_sq, inv_smul_smul₀ h3,
    sub_self]

omit [FiniteDimensional ℝ V] in
/-- It depends only on the direction of the normal. -/
theorem faceRotation_smul {c : ℝ} (hc : c ≠ 0) (g : V) :
    faceRotation Ω (c • g) = faceRotation Ω g := by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [faceRotation_apply, faceRotation_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    map_smul, real_inner_smul_left, real_inner_smul_left, mul_inv]
  match_scalars <;> field_simp

/-- **The skew-symmetric part** of the rotation of a face is `Ω`. -/
theorem frob_faceRotation (hR : ContinuousLinearMap.adjoint R = -R) (g : V) :
    frob o (faceRotation Ω g) R = frob o Ω R := by
  have h1 : ContinuousLinearMap.adjoint (InnerProductSpace.rankOne ℝ g (Ω g) +
      InnerProductSpace.rankOne ℝ (Ω g) g) =
        InnerProductSpace.rankOne ℝ g (Ω g) + InnerProductSpace.rankOne ℝ (Ω g) g := by
    rw [map_add, InnerProductSpace.adjoint_rankOne, InnerProductSpace.adjoint_rankOne, add_comm]
  rw [faceRotation, sub_eq_add_neg, ← neg_smul, frob_add_left, frob_smul_left,
    frob_eq_zero_of_skew o h1 hR, mul_zero, add_zero]

omit [FiniteDimensional ℝ V] in
theorem norm_faceRotation_apply_le (Ω : V →L[ℝ] V) (g v : V) :
    ‖faceRotation Ω g v‖ ≤ 3 * ‖Ω‖ * ‖v‖ := by
  rcases eq_or_ne g 0 with rfl | hg
  · rw [faceRotation_apply, map_zero, smul_zero, add_zero, smul_zero, sub_zero]
    refine (Ω.le_opNorm v).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v))
    linarith [norm_nonneg Ω]
  have h0 : 0 < ‖g‖ := norm_pos_iff.2 hg
  have h1 := Ω.le_opNorm g
  have h2 : ‖⟪Ω g, v⟫_ℝ • g + ⟪g, v⟫_ℝ • Ω g‖ ≤ ‖g‖ ^ 2 * (2 * ‖Ω‖ * ‖v‖) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul]
    have h3 := (norm_inner_le_norm (𝕜 := ℝ) (Ω g) v).trans
      (mul_le_mul_of_nonneg_right h1 (norm_nonneg v))
    have h4 := mul_le_mul_of_nonneg_right h3 h0.le
    have h5 := mul_le_mul (norm_inner_le_norm (𝕜 := ℝ) g v) h1 (norm_nonneg _) (by positivity)
    linarith
  have h3 : ‖(‖g‖ ^ 2)⁻¹ • (⟪Ω g, v⟫_ℝ • g + ⟪g, v⟫_ℝ • Ω g)‖ ≤ 2 * ‖Ω‖ * ‖v‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]
    exact h2
  rw [faceRotation_apply]
  refine (norm_sub_le _ _).trans ?_
  linarith [Ω.le_opNorm v]

/-! ### The stress of a simplex -/

/-- The row of a map of rank one. -/
theorem rowL_rankOne (e q v : V) : rowL e (InnerProductSpace.rankOne ℝ q v) = ⟪q, e⟫_ℝ • v := by
  change ContinuousLinearMap.adjoint (InnerProductSpace.rankOne ℝ q v) e = _
  rw [InnerProductSpace.adjoint_rankOne, InnerProductSpace.rankOne_apply]

omit [FiniteDimensional ℝ V] in
theorem frob_rankOne_left (q v : V) :
    frob o (InnerProductSpace.rankOne ℝ q v) R = ⟪q, R v⟫_ℝ := by
  conv_rhs => rw [← o.sum_repr v, map_sum, inner_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [InnerProductSpace.rankOne_apply, map_smul, real_inner_smul_left, real_inner_smul_right,
    o.repr_apply_apply, real_inner_comm]

omit [FiniteDimensional ℝ V] in
theorem norm_gradL_rankOne (q v : V) :
    ‖gradL o 1 (InnerProductSpace.rankOne ℝ q v)‖ = ‖q‖ * ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [← real_inner_self_eq_norm_sq, inner_gradL_one, frob_rankOne_left,
    InnerProductSpace.rankOne_apply, real_inner_self_eq_norm_sq, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  ring

/-- **The stress of a simplex** from the numbers `m` of its faces. -/
noncomputable def faceStress (b : AffineBasis (Fin (n + 2)) ℝ V) (Ω : V →L[ℝ] V)
    (m : Fin (n + 2) → ℝ) : V →ᵃ[ℝ] V →L[ℝ] V :=
  vertexAffine b fun a => ∑ i, m i • InnerProductSpace.rankOne ℝ
    (faceRotation Ω (affineGrad (b.coord i)) (affineGrad (b.coord a))) (b a - b i)

variable {b : AffineBasis (Fin (n + 2)) ℝ V} {m : Fin (n + 2) → ℝ}

theorem sum_affineGrad_coord (b : AffineBasis (Fin (n + 2)) ℝ V) :
    ∑ a, affineGrad (b.coord a) = 0 := ext_inner_right ℝ fun w => by
  simp only [sum_inner, inner_affineGrad, sum_coord_linear, inner_zero_left]

/-- The component of a row along the gradient of a coordinate, in a vertex. -/
theorem coord_rowL_faceStress_vertex (e : V) (j a : Fin (n + 2)) :
    (b.coord j).linear (rowL e (faceStress b Ω m (b a))) =
      ∑ i, m i * (⟪faceRotation Ω (affineGrad (b.coord i)) (affineGrad (b.coord a)), e⟫_ℝ *
        ((if j = a then 1 else 0) - if j = i then 1 else 0)) := by
  rw [faceStress, vertexAffine_vertex, map_sum, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, rowL_rankOne, map_smul, coord_linear_sub, b.coord_apply, b.coord_apply,
    smul_eq_mul, smul_eq_mul]

/-- **The normal components on a face** depend only on the number of the face: here in the vertices
of the face. -/
theorem coord_rowL_faceStress (e : V) {j a : Fin (n + 2)} (h : a ≠ j) :
    (b.coord j).linear (rowL e (faceStress b Ω m (b a))) =
      -(m j * ⟪faceRotation Ω (affineGrad (b.coord j)) (affineGrad (b.coord a)), e⟫_ℝ) := by
  rw [coord_rowL_faceStress_vertex, sum_eq_single j (fun i _ hi => by
    rw [ite_eq_right h.symm, ite_eq_right hi.symm, sub_zero, mul_zero, mul_zero]) (by simp),
    ite_eq_right h.symm, ite_eq_left rfl]
  ring

/-- **The rows have no divergence.** -/
theorem trace_rowL_faceStress (hΩ : ContinuousLinearMap.adjoint Ω = -Ω) (e : V) :
    LinearMap.trace ℝ V ((rowL e : (V →L[ℝ] V) →ₗ[ℝ] V) ∘ₗ (faceStress b Ω m).linear) = 0 := by
  have h1 : ∀ a, (b.coord a).linear (((rowL e : (V →L[ℝ] V) →ₗ[ℝ] V) ∘ₗ (faceStress b Ω m).linear)
      (b a - b 0)) = (b.coord a).linear (rowL e (faceStress b Ω m (b a))) -
        (b.coord a).linear (rowL e (faceStress b Ω m (b 0))) := fun a => by
    have h0 : (faceStress b Ω m).linear (b a - b 0) = faceStress b Ω m (b a) -
      faceStress b Ω m (b 0) := (faceStress b Ω m).linear_apply_vsub _ _
    change (b.coord a).linear (rowL e ((faceStress b Ω m).linear (b a - b 0))) = _
    rw [h0, map_sub, map_sub]
  rw [trace_eq_sum_coord b 0, sum_congr rfl fun a _ => h1 a, sum_sub_distrib, sum_coord_linear,
    sub_zero]
  simp only [coord_rowL_faceStress_vertex, ite_true]
  rw [sum_comm]
  refine sum_eq_zero fun i _ => ?_
  have h2 : ∀ a, m i * (⟪faceRotation Ω (affineGrad (b.coord i)) (affineGrad (b.coord a)), e⟫_ℝ *
      (1 - if a = i then 1 else 0)) =
        m i * ⟪faceRotation Ω (affineGrad (b.coord i)) (affineGrad (b.coord a)), e⟫_ℝ := fun a => by
    split_ifs with h
    · rw [h, faceRotation_self hΩ, inner_zero_left, zero_mul]
    · rw [sub_zero, mul_one]
  rw [sum_congr rfl fun a _ => h2 a, ← mul_sum, ← sum_inner, ← map_sum, sum_affineGrad_coord,
    map_zero, inner_zero_left, mul_zero]

/-- **The mean of the skew-symmetric part**: the sum of the numbers, times `Ω`. -/
theorem simplexAverage_frob_faceStress (hR : ContinuousLinearMap.adjoint R = -R) :
    simplexAverage b (fun x => frob o (faceStress b Ω m x) R) =
      (∑ i, m i) / (n + 2) * frob o Ω R := by
  let ℓ : (V →L[ℝ] V) →ₗ[ℝ] ℝ :=
    { toFun A := frob o A R
      map_add' _ _ := frob_add_left _ _ _ _
      map_smul' _ _ := frob_smul_left _ _ _ _ }
  have h1 : ∀ i, ∑ a, ⟪faceRotation Ω (affineGrad (b.coord i)) (affineGrad (b.coord a)),
      R (b a - b i)⟫_ℝ = frob o Ω R := fun i => by
    rw [← frob_faceRotation hR (affineGrad (b.coord i)), frob_eq_trace, trace_eq_sum_coord b i]
    refine sum_congr rfl fun a _ => ?_
    rw [← inner_affineGrad]
    exact (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
  have h2 : ∀ a, ℓ (faceStress b Ω m (b a)) = ∑ i, m i * ⟪faceRotation Ω (affineGrad (b.coord i))
      (affineGrad (b.coord a)), R (b a - b i)⟫_ℝ := fun a => by
    rw [faceStress, vertexAffine_vertex, map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul]
    exact congrArg _ (frob_rankOne_left _ _)
  refine (simplexAverage_affine (b : Fin (n + 2) → V)
    (ℓ.toAffineMap.comp (faceStress b Ω m))).trans ?_
  change _ • ∑ a, ℓ (faceStress b Ω m (b a)) = _
  rw [sum_congr rfl fun a _ => h2 a, sum_comm]
  simp only [← mul_sum, h1]
  rw [← sum_mul, smul_eq_mul]
  push_cast
  ring

/-- **The norm of the stress**, if the edges are at most `h`. -/
theorem norm_gradL_faceStress_sq_le {h : ℝ} (hh : ∀ i j, ‖b i - b j‖ ≤ h) {x : V}
    (hx : x ∈ convexHull ℝ (Set.range b)) :
    ‖gradL o 1 (faceStress b Ω m x)‖ ^ 2 ≤ 9 * ‖Ω‖ ^ 2 * (n + 2) *
      ((∑ k, ∑ i, (b.coord i).linear (o k) ^ 2) * h ^ 2) * ∑ i, m i ^ 2 := by
  have hh0 : 0 ≤ h := (norm_nonneg _).trans (hh 0 0)
  set s := ∑ k, ∑ i, (b.coord i).linear (o k) ^ 2
  have hs : 0 ≤ s := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hg : ∀ a, ‖affineGrad (b.coord a)‖ ≤ √s := fun a => by
    refine Real.le_sqrt_of_sq_le ?_
    rw [← o.sum_sq_inner_right]
    refine sum_le_sum fun k _ => ?_
    rw [real_inner_comm, inner_affineGrad]
    exact single_le_sum (f := fun i => (b.coord i).linear (o k) ^ 2) (fun _ _ => sq_nonneg _)
      (mem_univ a)
  have h1 : ∀ a, ‖gradL o 1 (faceStress b Ω m (b a))‖ ≤
      ∑ i, |m i| * (3 * ‖Ω‖ * √s * h) := fun a => by
    rw [faceStress, vertexAffine_vertex, map_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    rw [map_smul, norm_smul, norm_gradL_rankOne, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ (hh a i) (norm_nonneg _) (by positivity))
      (abs_nonneg _)
    exact (norm_faceRotation_apply_le _ _ _).trans
      (mul_le_mul_of_nonneg_left (hg a) (by positivity))
  have h2 : ‖gradL o 1 (faceStress b Ω m x)‖ ≤ ∑ i, |m i| * (3 * ‖Ω‖ * √s * h) := by
    have h3 := convexHull_min (s := Set.range b)
      (t := ((gradL o 1).toLinearMap.toAffineMap.comp (faceStress b Ω m)) ⁻¹'
        Metric.closedBall 0 (∑ i, |m i| * (3 * ‖Ω‖ * √s * h))) (by
      rintro _ ⟨a, rfl⟩
      exact mem_closedBall_zero_iff.2 (h1 a)) ((convex_closedBall _ _).affine_preimage _)
    exact mem_closedBall_zero_iff.1 (h3 hx)
  refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans ?_
  rw [← sum_mul, mul_pow]
  have h3 : (∑ i, |m i|) ^ 2 ≤ (n + 2) * ∑ i, m i ^ 2 := by
    refine sq_sum_le_card_mul_sum_sq.trans_eq ?_
    simp only [sq_abs, card_univ, Fintype.card_fin]
    push_cast
    rfl
  refine (mul_le_mul_of_nonneg_right h3 (sq_nonneg _)).trans_eq ?_
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hs]
  ring

end NumericalAnalysis
