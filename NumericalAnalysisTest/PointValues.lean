/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FiniteElement.BernardiRaugel
public import NumericalAnalysis.FiniteElement.ElasticityError
public import NumericalAnalysis.FiniteElement.FaceStress
public import NumericalAnalysis.FiniteElement.Locking
public import NumericalAnalysis.FiniteElement.NormalNormal
public import NumericalAnalysis.FiniteElement.ScottVogelius
public import NumericalAnalysis.FiniteElement.StressStability
public import NumericalAnalysis.FiniteElement.TaylorHood
public import NumericalAnalysisTest.PoissonMesh
public import NumericalAnalysisTest.ScalarElements
public import NumericalAnalysisTest.Simplices
public import NumericalAnalysisTest.StokesLine
public import NumericalAnalysisTest.Tensors
public import NumericalAnalysisTest.Traces

/-!
# Values of the definitions on one simplex

The functions of the elements on the interval `(0, 1)` and on the reference triangle, as
polynomials computed by hand: bubbles of the faces and of the edges, matrices of the edges, stresses
of the faces, the velocity on the barycentric split with given divergence; the constants of the
estimates as numbers.
-/

@[expose] public section

open Finset MeasureTheory
open scoped InnerProductSpace

namespace NumericalAnalysis.Test

attribute [-simp] AffineBasis.linear_eq_sumCoords

theorem sum_two {E : Type*} [AddCommMonoid E] (f : Fin (0 + 2) → E) : ∑ i, f i = f 0 + f 1 :=
  Fin.sum_univ_two f

theorem sum_three {E : Type*} [AddCommMonoid E] (f : Fin (1 + 2) → E) :
    ∑ i, f i = f 0 + f 1 + f 2 := Fin.sum_univ_three f

/-! ## The bubbles of the faces -/

section FaceBubbles

theorem faceBubble_line (x : ℝ) : faceBubble (n := 0) unitSeg 0 x = x ∧
    faceBubble (n := 0) unitSeg 1 x = 1 - x := by
  constructor
  · rw [faceBubble, Fin.prod_univ_one]
    exact coord_unitSeg_one x
  · rw [faceBubble, Fin.prod_univ_one]
    exact coord_unitSeg_zero x

theorem faceBubble_plane (x : Space 2) : faceBubble (n := 1) (ref 2) 0 x = x 0 * x 1 ∧
    faceBubble (n := 1) (ref 2) 1 x = (1 - x 0 - x 1) * x 1 ∧
      faceBubble (n := 1) (ref 2) 2 x = (1 - x 0 - x 1) * x 0 := by
  have h0 : (ref 2).coord 0 x = 1 - x 0 - x 1 := by
    rw [coord_ref_zero, Fin.sum_univ_two]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [faceBubble, Fin.prod_univ_two]
    exact congrArg₂ (· * ·) (coord_ref_one x) (coord_ref_two x)
  · rw [faceBubble, Fin.prod_univ_two]
    exact congrArg₂ (· * ·) h0 (coord_ref_two x)
  · rw [faceBubble, Fin.prod_univ_two]
    exact congrArg₂ (· * ·) h0 (coord_ref_one x)

theorem faceBubbleDeriv_line (w x : ℝ) : faceBubbleDeriv (n := 0) unitSeg 0 w x = w := by
  rw [faceBubbleDeriv, Fin.sum_univ_one]
  refine (congrArg₂ (· * ·) (linear_coord_unitSeg_one w) ?_).trans (mul_one w)
  rfl

/-- The derivative of `x₀ x₁`. -/
theorem faceBubbleDeriv_plane (w x : Space 2) :
    faceBubbleDeriv (n := 1) (ref 2) 0 w x = w 0 * x 1 + w 1 * x 0 := by
  rw [faceBubbleDeriv, Fin.sum_univ_two, show (univ : Finset (Fin 2)).erase 0 = {1} by decide,
    show (univ : Finset (Fin 2)).erase 1 = {0} by decide, prod_singleton, prod_singleton]
  exact congrArg₂ (· + ·) (congrArg₂ (· * ·) (linear_coord_ref_one w) (coord_ref_two x))
    (congrArg₂ (· * ·) (linear_coord_ref_two w) (coord_ref_one x))

theorem brField_line (ν : Fin 2 → ℝ) (g : ℝ →ᵃ[ℝ] ℝ) (e : Fin 2 → ℝ) (x : ℝ) :
    brField (n := 0) unitSeg ν g e x = g x + (e 0 * x * ν 0 + e 1 * (1 - x) * ν 1) := by
  rw [brField, sum_two, (faceBubble_line x).1, (faceBubble_line x).2]
  rfl

theorem brField_plane (v : Space 2) (x : Space 2) :
    brField (n := 1) (ref 2) (fun _ => v) 0 (fun _ => 1) x =
      (x 0 * x 1 + (1 - x 0 - x 1) * (x 0 + x 1)) • v := by
  rw [brField, sum_three, (faceBubble_plane x).1, (faceBubble_plane x).2.1,
    (faceBubble_plane x).2.2, ← add_smul, ← add_smul]
  change 0 + _ = _
  rw [zero_add]
  congr 1
  ring

/-- **On an interval the correction is the linear interpolant.** -/
theorem brCorrection_line (u : ℝ → ℝ) (x : ℝ) : brCorrection (n := 0) unitSeg (fun _ => 1)
    (fun _ => .id ℝ ℝ) u x = u 1 * x + u 0 * (1 - x) := by
  have h (p : Fin 1 → ℝ) (f : ℝ → ℝ) : simplexAverage p f = f (p 0) := by
    have h1 : Set.range p = {p 0} := by
      ext x
      simp [eq_comm]
    rw [simplexAverage_congr (g := fun _ => f (p 0)), simplexAverage_const]
    intro x hx
    rw [h1, convexHull_singleton, Set.mem_singleton_iff] at hx
    rw [hx]
  rw [brCorrection, brField_line, h, h]
  change 0 + (((2 * 0 + 1).factorial / (0).factorial : ℝ) * u 1 * x * 1 +
    ((2 * 0 + 1).factorial / (0).factorial : ℝ) * u 0 * (1 - x) * 1) = _
  norm_num

/-- For a constant field the coefficients are `6`, the inverse of the average of `s (1 - s)`. -/
theorem brCorrection_plane {ℓ : Space 2 →L[ℝ] ℝ} (v a x : Space 2) :
    brCorrection (n := 1) (ref 2) (fun _ => v) (fun _ => ℓ) (fun _ => a) x =
      (6 * ℓ a * (x 0 * x 1 + (1 - x 0 - x 1) * (x 0 + x 1))) • v := by
  rw [brCorrection, brField, sum_three, (faceBubble_plane x).1, (faceBubble_plane x).2.1,
    (faceBubble_plane x).2.2, ← add_smul, ← add_smul]
  simp only [simplexAverage_const]
  change 0 + _ = _
  rw [zero_add]
  congr 1
  norm_num [Nat.factorial]
  ring

/-- The constants in dimension two and three. -/
theorem brConstant_plane : brConstant 0 = 9 := by norm_num [brConstant, Nat.factorial]

theorem brConstant_space : brConstant 1 = 240 / 7 := by norm_num [brConstant, Nat.factorial]

end FaceBubbles

/-! ## The bubbles of the edges -/

section EdgeBubbles

/-- On an interval there is one edge: the field is `2 (q₀ - q₁) x (1 - x)`. -/
theorem edgeBubbleField_line (q : Fin 2 → ℝ) (x : ℝ) :
    edgeBubbleField (n := 0) unitSeg (fun _ _ => 1) q x = 2 * (q 0 - q 1) * (x * (1 - x)) := by
  change -∑ i : Fin 2, ∑ j : Fin 2, (1 * (q i - q j) * (unitSeg.coord i x *
    unitSeg.coord j x)) • (unitSeg i - unitSeg j) = _
  simp only [Fin.sum_univ_two, unitSeg_zero, unitSeg_one, coord_unitSeg_zero, coord_unitSeg_one,
    smul_eq_mul]
  ring

theorem edgeBubbleDeriv_line (q : Fin 2 → ℝ) (w x : ℝ) :
    edgeBubbleDeriv (n := 0) unitSeg (fun _ _ => 1) q w x =
      2 * (q 0 - q 1) * ((1 - 2 * x) * w) := by
  change ∑ j : Fin 2, unitSeg.coord j x • ∑ i : Fin 2, (-2 * 1 * (q i - q j) *
    (unitSeg.coord i).linear w) • (unitSeg i - unitSeg j) = _
  simp only [Fin.sum_univ_two, unitSeg_zero, unitSeg_one, coord_unitSeg_zero, coord_unitSeg_one,
    linear_coord_unitSeg_zero, linear_coord_unitSeg_one, smul_eq_mul]
  ring

/-- **On the triangle**, for the pressure `x₀`: the field is `(-2 x₀ (1 - x₀), 2 x₀ x₁)`. -/
theorem edgeBubbleField_plane (x : Space 2) :
    edgeBubbleField (n := 1) (ref 2) (fun _ _ => 1) ![0, 1, 0] x =
      !₂[-2 * x 0 * (1 - x 0), 2 * x 0 * x 1] := by
  rw [edgeBubbleField]
  simp only [sum_three, ref_zero, ref_one, ref_two, coord_ref_zero, coord_ref_one, coord_ref_two,
    Fin.sum_univ_two]
  refine ext_plane ?_ ?_ <;> simp <;> ring

/-- Its derivative along the first axis. -/
theorem edgeBubbleDeriv_plane (x : Space 2) :
    edgeBubbleDeriv (n := 1) (ref 2) (fun _ _ => 1) ![0, 1, 0] (EuclideanSpace.single 0 1) x =
      !₂[-2 + 4 * x 0, 2 * x 1] := by
  rw [edgeBubbleDeriv]
  simp only [sum_three, ref_zero, ref_one, ref_two, coord_ref_zero, coord_ref_one, coord_ref_two,
    linear_coord_ref_zero, linear_coord_ref_one, linear_coord_ref_two, Fin.sum_univ_two]
  refine ext_plane ?_ ?_ <;> simp <;> ring

theorem edgeSum_line (χ : Fin 2 → Fin 2 → ℝ) (q : Fin 2 → ℝ) :
    edgeSum (n := 0) χ q = (χ 0 1 + χ 1 0) * (q 0 - q 1) ^ 2 := by
  rw [edgeSum]
  simp only [sum_two]
  ring

theorem edgeSum_plane : edgeSum (n := 1) (fun _ _ => 1) ![0, 1, 2] = 12 := by
  rw [edgeSum]
  simp only [sum_three]
  norm_num

end EdgeBubbles

/-! ## Matrices -/

section Matrices

theorem rankOne_plane (x y : Plane) : InnerProductSpace.rankOne ℝ x y =
    mat (x 0 * y 0) (x 0 * y 1) (x 1 * y 0) (x 1 * y 1) := by
  refine ext_mat (fun z => ?_) fun z => ?_ <;>
    rw [InnerProductSpace.rankOne_apply, inner_plane, PiLp.smul_apply, smul_eq_mul] <;> ring

/-- With the origin in the vertex `0` the vectors to the others are the canonical basis. -/
theorem edgeTensor_plane (σ : Fin 3 → Fin 3 → ℝ) :
    edgeTensor (ref 2) 0 σ = mat (σ 1 1) (σ 1 2) (σ 2 1) (σ 2 2) := by
  rw [edgeTensor]
  refine (Fin.sum_univ_three _).trans ?_
  have h (k : Fin 3) := Fin.sum_univ_three fun l =>
    σ k l • InnerProductSpace.rankOne ℝ (ref 2 k - 0) (ref 2 l - 0)
  refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) (h 0) (h 1)) (h 2)).trans ?_
  simp only [rankOne_plane, ref_zero, ref_one, ref_two, sub_zero]
  refine ext_mat (fun x => ?_) fun x => ?_ <;> simp

theorem edgeTensor_line (σ : Fin 2 → Fin 2 → ℝ) (w : ℝ) :
    edgeTensor unitSeg 0 σ w = σ 1 1 * w := by
  rw [edgeTensor_apply]
  simp [Fin.sum_univ_two]

/-- **The matrix with given components for the pairs of faces.** -/
theorem edgeMatrix_plane (σ : Fin 3 → Fin 3 → ℝ) (hσ : ∀ i j, σ i j = σ j i) :
    edgeMatrix (ref 2) σ = mat (-(σ 0 1 + σ 1 2)) (σ 1 2) (σ 1 2) (-(σ 0 2 + σ 1 2)) := by
  rw [edgeMatrix]
  have h (k : Fin 3) := Fin.sum_univ_three fun l =>
    σ k l • InnerProductSpace.rankOne ℝ (ref 2 k - ref 2 l) (ref 2 k - ref 2 l)
  have h1 := (Fin.sum_univ_three fun k => ∑ l : Fin 3,
    σ k l • InnerProductSpace.rankOne ℝ (ref 2 k - ref 2 l) (ref 2 k - ref 2 l)).trans
    (congrArg₂ (· + ·) (congrArg₂ (· + ·) (h 0) (h 1)) (h 2))
  refine (congrArg ((-2⁻¹ : ℝ) • ·) h1).trans ?_
  simp only [rankOne_plane, ref_zero, ref_one, ref_two, hσ 1 0, hσ 2 0, hσ 2 1]
  refine ext_mat (fun x => ?_) fun x => ?_ <;> simp <;> ring

/-- Its components, for two different faces, and the symmetry. -/
theorem edgeMatrix_components :
    ⟪affineGrad ((ref 2).coord 1), edgeMatrix (ref 2) ![![0, 5, 7], ![5, 0, 3], ![7, 3, 0]]
      (affineGrad ((ref 2).coord 2))⟫_ℝ = 3 ∧
      ContinuousLinearMap.adjoint (edgeMatrix (ref 2) ![![0, 5, 7], ![5, 0, 3], ![7, 3, 0]]) =
        edgeMatrix (ref 2) ![![0, 5, 7], ![5, 0, 3], ![7, 3, 0]] := by
  refine ⟨?_, adjoint_edgeMatrix⟩
  rw [inner_edgeMatrix (fun i j => by fin_cases i <;> fin_cases j <;> rfl)]
  simp

/-- **Only one symmetric matrix** has the components of the identity, on any simplex. -/
theorem eq_id_of_components {ι V : Type*} [Finite ι] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (b : AffineBasis ι ℝ V) {S : V →L[ℝ] V}
    (hS : ContinuousLinearMap.adjoint S = S) (h : ∀ i j, i ≠ j →
      ⟪affineGrad (b.coord i), S (affineGrad (b.coord j))⟫_ℝ =
        ⟪affineGrad (b.coord i), affineGrad (b.coord j)⟫_ℝ) : S = .id ℝ V := by
  have := Fintype.ofFinite ι
  obtain ⟨T, -, hT⟩ := existsUnique_normalNormal b
    (σ := fun i j => ⟪affineGrad (b.coord i), affineGrad (b.coord j)⟫_ℝ)
    fun i j => real_inner_comm _ _
  rw [hT S ⟨hS, h⟩, hT (.id ℝ V) ⟨ContinuousLinearMap.adjoint_id, fun _ _ _ => rfl⟩]

/-- On the triangle, by entries: no normal-normal component is zero only for the zero matrix. -/
theorem eq_zero_of_components {a b d : ℝ}
    (h : ∀ i j, i ≠ j → ⟪affineGrad ((ref 2).coord i), mat a b b d
      (affineGrad ((ref 2).coord j))⟫_ℝ = 0) : mat a b b d = 0 := by
  obtain ⟨T, -, hT⟩ := existsUnique_normalNormal (ref 2) (σ := fun _ _ => 0) fun _ _ => rfl
  rw [hT _ ⟨adjoint_mat a b b d, h⟩, hT 0 ⟨map_zero _, fun _ _ _ => by simp⟩]

/-- **The matrix with the normal-normal components** of the three faces, `1`, `2` and `3`. -/
theorem edgeMatrix_normal (k : Fin 3) :
    let m : Fin 3 → ℝ := ![1, 2, 3]
    ⟪affineGrad ((ref 2).coord k), edgeMatrix (ref 2) (fun i j => 3 - (m i + m j))
      (affineGrad ((ref 2).coord k))⟫_ℝ = m k := by
  have h := exists_edgeMatrix (ref 2) (by simp) ![1, 2, 3] k
  simp only [Fintype.card_fin] at h
  refine Eq.trans ?_ h
  congr 4
  ext i j
  rw [show ∑ l, (![1, 2, 3] : Fin 3 → ℝ) l = 6 by norm_num [Fin.sum_univ_three]]
  norm_num

/-- The affine stress in the vertex `0`. -/
theorem normalStress_plane (m c : Fin 3 → Fin 3 → ℝ) : normalStress (ref 2) m c 0 =
    mat (m 0 1) (c 0 1 + c 0 2) (c 0 2 + c 0 1) (m 0 2) := by
  have h : normalStress (ref 2) m c (ref 2 0) = _ := vertexAffine_vertex (ref 2) _ 0
  rw [ref_zero] at h
  rw [h, edgeTensor_plane]
  simp

theorem normalStress_line (m c : Fin 2 → Fin 2 → ℝ) (w : ℝ) :
    normalStress unitSeg m c 0 w = m 0 1 * w := by
  have h : normalStress unitSeg m c (unitSeg 0) = _ := vertexAffine_vertex unitSeg _ 0
  rw [unitSeg_zero] at h
  rw [h, edgeTensor_line]
  simp

/-- The rotation of a face with normal `(1, 0)`: it is zero on the normal. -/
theorem faceRotation_plane :
    faceRotation (mat 0 (-1) 1 0) (EuclideanSpace.single 0 1) = mat 0 (-2) 0 0 := by
  rw [faceRotation, rankOne_plane, rankOne_plane]
  refine ext_mat (fun x => ?_) fun x => ?_ <;> simp
  ring

/-- In dimension one the symmetric part is removed twice. -/
theorem faceRotation_line {g : ℝ} (hg : g ≠ 0) (t w : ℝ) :
    faceRotation (toMap t) g w = -t * w := by
  rw [faceRotation_apply]
  simp
  field_simp
  ring

/-- **The stress of a triangle** with the number one on the first face, in the vertices. -/
theorem faceStress_plane :
    faceStress (n := 1) (ref 2) (mat 0 (-1) 1 0) ![1, 0, 0] 0 = 0 ∧
      faceStress (n := 1) (ref 2) (mat 0 (-1) 1 0) ![1, 0, 0] (ref 2 1) = mat 1 0 1 0 := by
  have h (a : Fin 3) : faceStress (n := 1) (ref 2) (mat 0 (-1) 1 0) ![1, 0, 0] (ref 2 a) = _ :=
    vertexAffine_vertex (ref 2) _ a
  constructor
  · rw [← ref_zero, h]
    refine (sum_three _).trans ?_
    simp
  · rw [h]
    refine (sum_three _).trans ?_
    have h1 : faceRotation (mat 0 (-1) 1 0) (affineGrad ((ref 2).coord 0))
        (affineGrad ((ref 2).coord 1)) = !₂[1, 1] := by
      rw [faceRotation_apply, norm_sq_plane, inner_plane, inner_plane, affineGrad_ref.1,
        affineGrad_ref.2.1]
      refine ext_plane ?_ ?_
      · simp
        norm_num
      · simp
    simp only [h1, ref_zero, ref_one, sub_zero, rankOne_plane]
    simp

theorem faceStress_line (t : ℝ) (m : Fin 2 → ℝ) (w : ℝ) :
    faceStress (n := 0) unitSeg (toMap t) m 1 w = -t * m 0 * w := by
  have h : faceStress (n := 0) unitSeg (toMap t) m (unitSeg 1) = _ :=
    vertexAffine_vertex unitSeg _ 1
  have h1 : faceRotation (toMap t) (affineGrad (unitSeg.coord 0)) (affineGrad (unitSeg.coord 1)) =
      -t := by
    have h2 (i : Fin 2) : affineGrad (unitSeg.coord i) = (unitSeg.coord i).linear 1 := by
      rw [← inner_affineGrad (unitSeg.coord i) 1]
      simp
    rw [h2, h2, linear_coord_unitSeg_zero, linear_coord_unitSeg_one,
      faceRotation_line (by norm_num), mul_one]
  rw [unitSeg_one] at h
  rw [h, sum_two, h1]
  simp
  ring

/-- The partial derivatives with the weight `√ν`. -/
theorem gradL_plane (a b c d : ℝ) :
    gradL e 4 (mat a b c d) 0 = (2 : ℝ) • !₂[a, c] ∧
      gradL e 4 (mat a b c d) 1 = (2 : ℝ) • !₂[b, d] := by
  have h : √(4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  constructor
  · change √4 • mat a b c d (e 0) = _
    rw [h]
    exact congrArg _ (ext_plane (by simp) (by simp))
  · change √4 • mat a b c d (e 1) = _
    rw [h]
    exact congrArg _ (ext_plane (by simp) (by simp))

theorem gradL_norm (a b c d : ℝ) {ν : ℝ} (hν : 0 ≤ ν) :
    ‖gradL e ν (mat a b c d)‖ ^ 2 = ν * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  have h (k : Fin 2) : gradL e ν (mat a b c d) k = √ν • mat a b c d (e k) := rfl
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, h, h, norm_smul, norm_smul, mul_pow, mul_pow,
    norm_sq_plane, norm_sq_plane, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hν]
  simp
  ring

theorem symPartL_plane (a b c d : ℝ) :
    symPartL Plane (mat a b c d) = mat a ((b + c) / 2) ((b + c) / 2) d := symPart_mat a b c d

theorem symPartL_line (c : ℝ) : symPartL ℝ (toMap c) = toMap c := by
  change symPart (toMap c) = _
  have h : ContinuousLinearMap.adjoint (toMap c) = toMap c :=
    ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x y => by simp; ring).symm
  rw [symPart, h, ← two_smul ℝ, smul_smul]
  norm_num

theorem traceL_plane (a b c d : ℝ) : traceL Plane (mat a b c d) = a + d := trace_mat a b c d

theorem traceL_line (c : ℝ) : traceL ℝ (toMap c) = c := trace_toMap c

theorem devL_plane (a b c d : ℝ) :
    devL Plane (mat a b c d) = mat ((a - d) / 2) b c ((d - a) / 2) := by
  change mat a b c d - ((Module.finrank ℝ Plane : ℝ)⁻¹ • traceL Plane (mat a b c d)) • .id ℝ _ = _
  rw [traceL_plane, mat_id, finrank_euclideanSpace_fin]
  refine ext_mat (fun x => ?_) fun x => ?_ <;>
    simp only [_root_.smul_apply, _root_.sub_apply, PiLp.smul_apply, PiLp.sub_apply, mat_zero,
      mat_one, smul_eq_mul] <;> push_cast <;> ring

/-- In dimension one there is no deviatoric part. -/
theorem devL_line (c : ℝ) : devL ℝ (toMap c) = 0 := by
  ext
  simp [devL, traceL_line]

theorem rowMap_plane (a b c d : ℝ) : rowMap e ![!₂[a, b], !₂[c, d]] = mat a b c d := by
  rw [rowMap, Fin.sum_univ_two, rankOne_plane, rankOne_plane]
  refine ext_mat (fun x => ?_) fun x => ?_ <;> simp

/-- The norm by rows. -/
theorem frob_rowMap_plane (a b c d : ℝ) :
    frob e (rowMap e ![!₂[a, b], !₂[c, d]]) (rowMap e ![!₂[a, b], !₂[c, d]]) =
      (a ^ 2 + b ^ 2) + (c ^ 2 + d ^ 2) := by
  rw [frob_rowMap, Fin.sum_univ_two, norm_sq_plane, norm_sq_plane]
  simp

/-- With one row of length one and the others zero the norm is one, in any dimension. -/
theorem frob_rowMap_single {n : ℕ} (i : Fin n) :
    frob (EuclideanSpace.basisFun (Fin n) ℝ)
      (rowMap (EuclideanSpace.basisFun (Fin n) ℝ) (Pi.single i (EuclideanSpace.single i 1)))
      (rowMap (EuclideanSpace.basisFun (Fin n) ℝ) (Pi.single i (EuclideanSpace.single i 1))) =
        1 := by
  rw [frob_rowMap, sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj]; simp) (by simp),
    Pi.single_eq_same]
  simp

end Matrices

/-! ## The velocity on the barycentric split -/

section Split

theorem centroid_eq_smul_sum {ι V : Type*} [Fintype ι] [Nonempty ι] [AddCommGroup V] [Module ℝ V]
    (p : ι → V) : univ.centroid ℝ p = (Fintype.card ι : ℝ)⁻¹ • ∑ i, p i := by
  rw [centroid_def, affineCombination_eq_linear_combination _ _ _
    (univ.sum_centroidWeights_eq_one_of_nonempty ℝ univ_nonempty), smul_sum]
  exact sum_congr rfl fun i _ => by rw [centroidWeights_apply, card_univ]

theorem centroid_unitSeg : univ.centroid ℝ unitSeg = 1 / 2 := by
  rw [centroid_eq_smul_sum]
  simp [Fin.sum_univ_two]

theorem centroid_ref_two : univ.centroid ℝ (ref 2) = !₂[1 / 3, 1 / 3] := by
  rw [centroid_eq_smul_sum]
  change ((Fintype.card (Fin 3) : ℝ))⁻¹ • ∑ i : Fin 3, ref 2 i = _
  rw [Fin.sum_univ_three, ref_zero, ref_one, ref_two]
  refine ext_plane ?_ ?_ <;> simp

theorem splitBasis_line : splitBasis (n := 0) unitSeg 0 0 = 1 / 2 ∧
    splitBasis (n := 0) unitSeg 0 1 = 1 ∧ splitBasis (n := 0) unitSeg 1 0 = 0 ∧
      splitBasis (n := 0) unitSeg 1 1 = 1 / 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (splitBasis_self (n := 0) unitSeg 0).trans centroid_unitSeg
  · exact (splitBasis_of_ne (n := 0) unitSeg one_ne_zero).trans unitSeg_one
  · exact (splitBasis_of_ne (n := 0) unitSeg zero_ne_one).trans unitSeg_zero
  · exact (splitBasis_self (n := 0) unitSeg 1).trans centroid_unitSeg

theorem splitBasis_plane (i : Fin 3) : splitBasis (n := 1) (ref 2) i i = !₂[1 / 3, 1 / 3] :=
  (splitBasis_self (n := 1) (ref 2) i).trans centroid_ref_two

/-- The pressures `a` and `-a` on the two halves of the interval. -/
noncomputable def halves (a : ℝ) (i : Fin (0 + 2)) : ℝ →ᵃ[ℝ] ℝ :=
  AffineMap.const ℝ ℝ (if i = 0 then a else -a)

theorem halves_apply (a x : ℝ) : halves a 0 x = a ∧ halves a 1 x = -a := ⟨rfl, rfl⟩

theorem splitEdge_line (a : ℝ) (m : Fin (0 + 2)) :
    splitEdge (n := 0) unitSeg (halves a) m = -a / 2 := by
  rw [splitEdge, sum_two]
  change (((0 : ℕ) : ℝ) + 2)⁻¹ * (a * (unitSeg 0 - unitSeg m) + -a * (unitSeg 1 - unitSeg m)) = _
  rw [unitSeg_zero, unitSeg_one]
  norm_num
  ring

theorem splitCoef_line (a : ℝ) : splitCoef (n := 0) unitSeg (halves a) 0 = 4 * a ∧
    splitCoef (n := 0) unitSeg (halves a) 1 = -4 * a := by
  rw [splitCoef, splitCoef]
  simp only [sum_two, (halves_apply a _).1, (halves_apply a _).2]
  constructor <;> ring

theorem splitShift_line (a : ℝ) : splitShift (n := 0) unitSeg (halves a) = -a / 2 := by
  rw [splitShift, sum_two, (splitCoef_line a).1, (splitCoef_line a).2]
  change (2 * (((0 : ℕ) : ℝ) + 2) ^ 2)⁻¹ * (4 * a * (unitSeg 0 - unitSeg 0) +
    -4 * a * (unitSeg 1 - unitSeg 0)) = _
  rw [unitSeg_zero, unitSeg_one]
  norm_num
  ring

/-- **The velocity** is the primitive of the pressure: `-a x` on the first half, `-a (1 - x)` on the
second. -/
theorem splitVelocity_line (a x : ℝ) :
    splitVelocity (n := 0) unitSeg (halves a) 0 x = -a * (1 - x) ∧
      splitVelocity (n := 0) unitSeg (halves a) 1 x = -a * x := by
  have h0 : unitSeg.coord (0 : Fin (0 + 2)) x = 1 - x := coord_unitSeg_zero x
  have h1 : unitSeg.coord (1 : Fin (0 + 2)) x = x := coord_unitSeg_one x
  constructor
  · rw [splitVelocity, sum_two, splitEdge_line, splitEdge_line, splitShift_line, h0, h1]
    simp only [smul_eq_mul]
    push_cast
    ring
  · rw [splitVelocity, sum_two, splitEdge_line, splitEdge_line, splitShift_line, h0, h1]
    simp only [smul_eq_mul]
    push_cast
    ring

/-- Its derivative is the pressure. -/
theorem splitVelocityDeriv_line (a x : ℝ) :
    splitVelocityDeriv (n := 0) unitSeg (halves a) 0 x = toMap a ∧
      splitVelocityDeriv (n := 0) unitSeg (halves a) 1 x = toMap (-a) := by
  have h (i : Fin (0 + 2)) := hasFDerivAt_splitVelocity (n := 0) unitSeg (halves a) i x
  constructor
  · refine (h 0).unique ?_
    rw [show splitVelocity (n := 0) unitSeg (halves a) 0 = fun x => -a * (1 - x) from
      funext fun x => (splitVelocity_line a x).1]
    exact (((hasDerivAt_id x).const_sub 1).const_mul (-a)).hasFDerivAt.congr_fderiv
      (by ext; simp)
  · refine (h 1).unique ?_
    rw [show splitVelocity (n := 0) unitSeg (halves a) 1 = fun x => -a * x from
      funext fun x => (splitVelocity_line a x).2]
    exact ((hasDerivAt_id x).const_mul (-a)).hasFDerivAt.congr_fderiv (by ext; simp)

theorem splitSum_line (a : ℝ) : splitSum (n := 0) unitSeg (halves a) = 4 * a ^ 2 := by
  rw [splitSum]
  simp only [sum_two, (halves_apply a _).1, (halves_apply a _).2]
  ring

section Simplex

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (b : AffineBasis (Fin (n + 2)) ℝ V) {a : Fin (n + 2) → ℝ}

/-- Constant pressures on the simplices of the split. -/
noncomputable abbrev pieces (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (a : Fin (n + 2) → ℝ) (i : Fin (n + 2)) : V →ᵃ[ℝ] ℝ := AffineMap.const ℝ V (a i)

theorem splitEdge_pieces (ha : ∑ i, a i = 0) (m : Fin (n + 2)) :
    splitEdge b (pieces V a) m = ((n : ℝ) + 2)⁻¹ • ∑ l, a l • b l := by
  rw [splitEdge]
  simp only [AffineMap.const_apply, smul_sub, sum_sub_distrib, ← sum_smul, ha, zero_smul, sub_zero]

theorem splitCoef_pieces (ha : ∑ i, a i = 0) (i : Fin (n + 2)) :
    splitCoef b (pieces V a) i = 2 * (n + 2) * a i := by
  rw [splitCoef]
  simp only [AffineMap.const_apply, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ha,
    ← mul_sum]
  push_cast
  ring

theorem splitShift_pieces (ha : ∑ i, a i = 0) :
    splitShift b (pieces V a) = ((n : ℝ) + 2)⁻¹ • ∑ l, a l • b l := by
  rw [splitShift]
  simp only [splitCoef_pieces b ha, smul_sub, sum_sub_distrib, ← sum_smul, ← mul_sum, ha, mul_zero,
    zero_smul, sub_zero]
  rw [smul_sum, smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_smul, smul_smul]
  congr 1
  field_simp

/-- **In the barycentre** the velocity is the mean of the vertices with the pressures as
weights. -/
theorem splitVelocity_centroid (ha : ∑ i, a i = 0) (i : Fin (n + 2)) :
    splitVelocity b (pieces V a) i (univ.centroid ℝ b) = ((n : ℝ) + 2)⁻¹ • ∑ l, a l • b l := by
  rw [splitVelocity, splitShift_pieces b ha]
  simp only [coord_centroid, sub_self, zero_smul, sum_const_zero, smul_zero, zero_add]
  rw [mul_inv_cancel₀ (by positivity), one_pow, one_smul]

/-- **The divergence is the pressure** on each simplex of the split. -/
theorem trace_splitVelocityDeriv_pieces [FiniteDimensional ℝ V] (ha : ∑ i, a i = 0)
    (i : Fin (n + 2)) (x : V) :
    LinearMap.trace ℝ V (splitVelocityDeriv b (pieces V a) i x) = a i :=
  trace_splitVelocityDeriv b _
    ((sum_congr rfl fun i _ => simplexAverage_const _ (a i)).trans ha) i x

theorem splitSum_pieces : splitSum b (pieces V a) = (n + 2) * ∑ i, a i ^ 2 := by
  rw [splitSum]
  simp only [AffineMap.const_apply, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_sum]
  push_cast
  ring

end Simplex

end Split

/-! ## The element of Bernardi and Raugel -/

section BernardiRaugel

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **The values at the vertices and the fluxes** identify the field on a triangle: with zero data
it is zero. -/
theorem br_eq_zero {ℓ : Space 2 →L[ℝ] ℝ} {v : Space 2} (hv : ℓ v = 1)
    {g : Space 2 →ᵃ[ℝ] Space 2} {e : Fin 3 → ℝ}
    (h0 : ∀ i, brField (n := 1) (ref 2) (fun _ => v) g e (ref 2 i) = 0)
    (h1 : ∀ i : Fin 3, simplexAverage (ref 2 ∘ i.succAbove) (fun x =>
      ℓ (brField (n := 1) (ref 2) (fun _ => v) g e x)) = 0) : g = 0 ∧ e = 0 := by
  obtain ⟨p, -, hp⟩ := existsUnique_br (n := 0) (ref 2) (ν := fun _ => v) (ℓ := fun _ => ℓ)
    (fun _ => hv) 0 0
  have h2 := hp (g, e) ⟨h0, h1⟩
  have h3 := hp (0, 0) ⟨fun i => by simp [brField],
    fun i => by simp [brField, simplexAverage_const]⟩
  rw [← h3] at h2
  exact ⟨congrArg Prod.fst h2, congrArg Prod.snd h2⟩

/-- There is one field with given data, in any dimension. -/
theorem br_exists (b : AffineBasis (Fin (n + 3)) ℝ V) {v : V} {ℓ : V →L[ℝ] ℝ} (hv : ℓ v = 1)
    (c : Fin (n + 3) → V) : ∃ g e, (∀ i, brField b (fun _ => v) g e (b i) = c i) ∧
      ∀ i : Fin (n + 3), simplexAverage (b ∘ i.succAbove) (fun x =>
        ℓ (brField b (fun _ => v) g e x)) = 1 := by
  obtain ⟨p, hp, -⟩ := existsUnique_br b (ν := fun _ => v) (ℓ := fun _ => ℓ) (fun _ => hv) c 1
  exact ⟨p.1, p.2, hp⟩

/-- At the vertices the bubbles are zero. -/
theorem brField_at_vertex (b : AffineBasis (Fin (n + 3)) ℝ V) (v : V) (e : Fin (n + 3) → ℝ)
    (k : Fin (n + 3)) : brField b (fun _ => v) (AffineMap.id ℝ V) e (b k) = b k :=
  brField_vertex b _ _ e k

/-- **On two simplices** the fields with the same affine part on the face and the same coefficient
of its bubble are equal there, for any other coefficient. -/
theorem br_trace_twoMesh (c : AffineBasis (Fin (n + 3)) ℝ V) {v : V} {ℓ : V →L[ℝ] ℝ} (hv : ℓ v = 1)
    (g : V →ᵃ[ℝ] V) {e e' : Fin (n + 3) → ℝ} (he : e' 0 = e 0) {y : V} (hy : c.coord 0 y = 0) :
    brField (twoMesh c true) (fun _ => v) g e' y =
      brField (twoMesh c false) (fun _ => v) g e y := by
  have h1 : twoMesh c true ∘ Fin.succAbove 0 = twoMesh c false ∘ Fin.succAbove 0 :=
    funext fun l => by
      rw [Function.comp_apply, Function.comp_apply, twoMesh_of_ne c _ (Fin.succAbove_ne _ l),
        twoMesh_of_ne c _ (Fin.succAbove_ne _ l)]
  refine br_trace_eq (k := 0) (ν := fun _ => v) (ν' := fun _ => v) (ℓ := fun _ => ℓ)
    (ℓ' := fun _ => ℓ) (fun i hi => ?_) rfl rfl hv (fun i hi => ?_) ?_ hy
  · rw [twoMesh_of_ne c _ hi, twoMesh_of_ne c _ hi]
  · have h2 : twoMesh c true i = twoMesh c false i := by
      rw [twoMesh_of_ne c _ hi, twoMesh_of_ne c _ hi]
    rw [brField_vertex, ← h2, brField_vertex]
  · rw [simplexAverage_brField (ℓ := fun _ => ℓ) g e' hv,
      simplexAverage_brField (ℓ := fun _ => ℓ) g e hv, h1, he]

/-- The flux of the correction is the one of the field: for `x₀ ^ 2` on the face `x₀ + x₁ = 1` it is
`1 / 3`. -/
theorem brCorrection_flux : simplexAverage (ref 2 ∘ (0 : Fin 3).succAbove) (fun x =>
    (EuclideanSpace.proj 0 : Space 2 →L[ℝ] ℝ) (brCorrection (n := 1) (ref 2)
      (fun _ => EuclideanSpace.single 0 1) (fun _ => EuclideanSpace.proj 0)
        (fun x => EuclideanSpace.single 0 (x 0 ^ 2)) x)) = 1 / 3 := by
  refine (simplexAverage_brCorrection (n := 1) (b := ref 2)
    (ℓ := fun _ => (EuclideanSpace.proj 0 : Space 2 →L[ℝ] ℝ))
    (ν := fun _ => EuclideanSpace.single 0 1) _ (i := 0) (by simp)).trans ?_
  have h (x : Space 2) : (EuclideanSpace.proj 0 : Space 2 →L[ℝ] ℝ)
      (EuclideanSpace.single 0 (x 0 ^ 2) : Space 2) = x 0 ^ 2 := by simp
  simp only [h]
  refine (simplexAverage_segment _ (by fun_prop)).trans ?_
  have h1 (t : ℝ) : (((ref 2 ∘ (0 : Fin 3).succAbove) 0 + t • ((ref 2 ∘ (0 : Fin 3).succAbove) 1 -
      (ref 2 ∘ (0 : Fin 3).succAbove) 0) : Space 2) 0) ^ 2 = (fun s : ℝ => s ^ 2) (1 - t) := by
    change ((ref 2 1 + t • (ref 2 2 - ref 2 1) : Space 2) 0) ^ 2 = _
    rw [ref_one, ref_two]
    simp
    ring
  simp only [h1]
  rw [intervalIntegral.integral_comp_sub_left (fun s : ℝ => s ^ 2)]
  norm_num [integral_pow]

end BernardiRaugel

/-! ## The product of two spaces -/

section Product

theorem norm_prodL2 {Y Z : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] (y : Y) (z : Z) :
    ‖prodL2 Y Z (y, z)‖ ^ 2 = ‖y‖ ^ 2 + ‖z‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_prodL2, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]

/-- The two factors are orthogonal. -/
theorem prodL2_orthogonal (y z : ℝ) : ⟪prodL2 ℝ ℝ (y, 0), prodL2 ℝ ℝ (0, z)⟫_ℝ = 0 ∧
    ‖prodL2 ℝ ℝ (3, 4)‖ = 5 := by
  refine ⟨by rw [inner_prodL2]; simp, ?_⟩
  rw [← Real.sqrt_sq (norm_nonneg (prodL2 ℝ ℝ (3, 4))), norm_prodL2,
    show ‖(3 : ℝ)‖ ^ 2 + ‖(4 : ℝ)‖ ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

end Product

/-! ## The grid of the locking -/

section Grid

theorem gridNode_plane (h : ℝ) (i j : ℕ) : gridNode e 0 h i j = !₂[h * i, h * j] := by
  refine ext_plane ?_ ?_ <;> simp [gridNode]

/-- **Zero on two sides of a cell, and without divergence**: the last node is zero. -/
theorem grid_cell {h : ℝ} {w : Plane} {A B : Plane →ᵃ[ℝ] Plane}
    (hA : A (gridNode e 0 h 0 0) = 0 ∧ A (gridNode e 0 h 1 0) = 0 ∧ A (gridNode e 0 h 1 1) = w)
    (hB : B (gridNode e 0 h 0 0) = 0 ∧ B (gridNode e 0 h 0 1) = 0 ∧ B (gridNode e 0 h 1 1) = w)
    (hA0 : LinearMap.trace ℝ Plane A.linear = 0) (hB0 : LinearMap.trace ℝ Plane B.linear = 0) :
    w = 0 := by
  refine eq_zero_of_divergence_eq_zero e 0 (h := h) (N := 1)
    (w := fun i j => if i = 1 ∧ j = 1 then w else 0) (A := fun _ _ => A) (B := fun _ _ => B)
    (fun i hi j hj => ?_) (fun i hi j hj => ?_) (fun _ _ _ _ => hA0) (fun _ _ _ _ => hB0)
    (fun j _ => by simp) (fun i _ => by simp) 1 le_rfl 1 le_rfl
  · obtain rfl : i = 0 := by omega
    obtain rfl : j = 0 := by omega
    simpa using hA
  · obtain rfl : i = 0 := by omega
    obtain rfl : j = 0 := by omega
    simpa using hB

/-- On a grid with two cells in each direction the value in the centre is zero: there is no velocity
without divergence, except zero. -/
theorem grid_center {h : ℝ} {w : Plane} {A B : ℕ → ℕ → Plane →ᵃ[ℝ] Plane}
    (hA : ∀ i < 2, ∀ j < 2, A i j (gridNode e 0 h i j) = (if i = 1 ∧ j = 1 then w else 0) ∧
      A i j (gridNode e 0 h (i + 1) j) = (if i + 1 = 1 ∧ j = 1 then w else 0) ∧
      A i j (gridNode e 0 h (i + 1) (j + 1)) = if i + 1 = 1 ∧ j + 1 = 1 then w else 0)
    (hB : ∀ i < 2, ∀ j < 2, B i j (gridNode e 0 h i j) = (if i = 1 ∧ j = 1 then w else 0) ∧
      B i j (gridNode e 0 h i (j + 1)) = (if i = 1 ∧ j + 1 = 1 then w else 0) ∧
      B i j (gridNode e 0 h (i + 1) (j + 1)) = if i + 1 = 1 ∧ j + 1 = 1 then w else 0)
    (hA0 : ∀ i < 2, ∀ j < 2, LinearMap.trace ℝ Plane (A i j).linear = 0)
    (hB0 : ∀ i < 2, ∀ j < 2, LinearMap.trace ℝ Plane (B i j).linear = 0) : w = 0 :=
  eq_zero_of_divergence_eq_zero e 0 (w := fun i j => if i = 1 ∧ j = 1 then w else 0) hA hB hA0 hB0
    (fun j _ => by simp) (fun i _ => by simp) 1 one_le_two 1 one_le_two

/-- The rotation has no divergence and it is not zero: it does not vanish on the sides. -/
theorem grid_rotation (h : ℝ) (i j : ℕ) :
    mat 0 (-1) 1 0 (gridNode e 0 h i j) = !₂[-(h * j), h * i] ∧
      LinearMap.trace ℝ Plane (mat 0 (-1) 1 0) = 0 := by
  rw [gridNode_plane, trace_mat]
  exact ⟨ext_plane (by simp) (by simp), by norm_num⟩

end Grid

/-! ## Constants -/

section Constants

theorem quasiInterpStability_values : quasiInterpStability 0 1 1 1 = 8 ∧
    quasiInterpStability 1 2 1 1 = 12 := by
  norm_num [quasiInterpStability]

theorem quasiInterpStability_linear (n N : ℕ) (ρ γ : ℝ) :
    quasiInterpStability n N ρ (2 * γ) = 2 * quasiInterpStability n N ρ γ := by
  rw [quasiInterpStability, quasiInterpStability]
  ring

theorem quasiInterpError_plane : quasiInterpError 1 1 1 1 = 4 := by
  rw [quasiInterpError, poincareConstant_plane]
  norm_num

theorem quasiInterpError_line : quasiInterpError 0 1 1 1 = 2 * Real.log 2 + 8 := by
  rw [quasiInterpError, zero_add, poincareConstant_line]
  norm_num

theorem quasiInterpTrace_plane : quasiInterpTrace 1 1 1 1 = 10 := by
  rw [quasiInterpTrace, quasiInterpError_plane]
  norm_num [quasiInterpStability]

theorem quasiInterpTrace_line : quasiInterpTrace 0 1 1 1 = 4 * Real.log 2 + 34 := by
  rw [quasiInterpTrace, quasiInterpError_line, quasiInterpStability_values.1]
  norm_num
  ring

theorem splitStability_plane : splitStability 1 1 = 15876 := by norm_num [splitStability]

theorem splitStability_line : splitStability 0 1 = 2352 := by norm_num [splitStability]

end Constants

/-- **The matrix on the tetrahedron** with the normal-normal components `1`, `2`, `3` and `4`. -/
theorem edgeMatrix_tetrahedron (k : Fin 4) :
    let m : Fin 4 → ℝ := ![1, 2, 3, 4]
    ⟪affineGrad ((ref 3).coord k), edgeMatrix (ref 3) (fun i j => (10 / 3 - (m i + m j)) / 2)
      (affineGrad ((ref 3).coord k))⟫_ℝ = m k := by
  have h := exists_edgeMatrix (ref 3) (by simp) ![1, 2, 3, 4] k
  simp only [Fintype.card_fin] at h
  refine Eq.trans ?_ h
  congr 4
  ext i j
  rw [show ∑ l, (![1, 2, 3, 4] : Fin 4 → ℝ) l = 10 by norm_num [Fin.sum_univ_four]]
  norm_num

section BR

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **On a face of one simplex** only the coefficient of its bubble matters. -/
theorem br_trace_one (c : AffineBasis (Fin (n + 3)) ℝ V) {v : V} {ℓ : V →L[ℝ] ℝ} (hv : ℓ v = 1)
    (g : V →ᵃ[ℝ] V) {e e' : Fin (n + 3) → ℝ} {k : Fin (n + 3)} (he : e' k = e k) {y : V}
    (hy : c.coord k y = 0) : brField c (fun _ => v) g e' y = brField c (fun _ => v) g e y := by
  refine br_trace_eq (k := k) (ν := fun _ => v) (ν' := fun _ => v) (ℓ := fun _ => ℓ)
    (ℓ' := fun _ => ℓ) (fun _ _ => rfl) rfl rfl hv (fun i _ => ?_) ?_ hy
  · rw [brField_vertex, brField_vertex]
  · rw [simplexAverage_brField (ℓ := fun _ => ℓ) g e' hv,
      simplexAverage_brField (ℓ := fun _ => ℓ) g e hv, he]

/-- The correction of a constant has the same flux as the constant. -/
theorem brCorrection_flux_const [FiniteDimensional ℝ V] (c : AffineBasis (Fin (n + 2)) ℝ V) {v : V}
    {ℓ : V →L[ℝ] ℝ} (hv : ℓ v = 1) (w : V) (i : Fin (n + 2)) :
    simplexAverage (c ∘ i.succAbove)
      (fun x => ℓ (brCorrection c (fun _ => v) (fun _ => ℓ) (fun _ => w) x)) = ℓ w :=
  (simplexAverage_brCorrection (b := c) (ν := fun _ => v) (ℓ := fun _ => ℓ) (fun _ => w)
    (i := i) hv).trans (simplexAverage_const _ _)

end BR

end NumericalAnalysis.Test
