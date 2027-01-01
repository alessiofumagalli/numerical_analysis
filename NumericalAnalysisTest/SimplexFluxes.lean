/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FiniteElement.MimeticSimplex
public import NumericalAnalysisTest.FaceElements
public import NumericalAnalysisTest.Mimetic

/-!
# Fluxes and mass matrix of Raviart and Thomas on a simplex

On the interval `(0, 1)` all the quantities are numbers. On every simplex: the faces close, the
centroid has distance `h / (d + 1)` from the faces, the mass matrix is exact for the constants.
-/

@[expose] public section

open Finset MeasureTheory Module
open scoped RealInnerProductSpace

namespace NumericalAnalysis.Test

attribute [-simp] AffineBasis.linear_eq_sumCoords

/-! ### The mean value of the fields -/

theorem average_rt0Field_line (s t : ℝ) :
    simplexAverage (n := 1) unitSeg (rt0Field unitSeg ![s, t]) = (s - t) / 2 := by
  rw [simplexAverage_rt0Field, Fin.sum_univ_two, Fin.sum_univ_two]
  simp
  ring

/-- The mean of the identity on the triangle is the centroid. -/
theorem average_rt0Field_plane :
    simplexAverage (n := 2) (ref 2) (rt0Field (ref 2) ![1, 0, 0]) = !₂[1 / 3, 1 / 3] := by
  rw [simplexAverage_rt0Field, Fin.sum_univ_three, Fin.sum_univ_three]
  refine ext_plane ?_ ?_ <;> simp [ref_zero, ref_one, ref_two] <;> norm_num

/-! ### The interval -/

/-- The interval `(0, 1)` as a simplex. -/
noncomputable def segment01 : Affine.Simplex ℝ ℝ 1 := ⟨unitSeg, unitSeg.ind⟩

/-- **Heights and normals** of the interval. -/
theorem segment01_normal : outwardNormal (n := 0) segment01 0 = 1 ∧ segment01.height 0 = 1 ∧
    outwardNormal (n := 0) segment01 1 = -1 ∧ segment01.height 1 = 1 := by
  have h (i : Fin 2) : -(unitSeg.coord i).linear 1 * segment01.height i =
      outwardNormal (n := 0) segment01 i := by
    have h1 := coord_linear_eq_inner_outwardNormal (n := 0) segment01 unitSeg rfl i 1
    rw [eq_div_iff (segment01.height_pos i).ne'] at h1
    rw [h1, RCLike.inner_apply, conj_trivial, mul_one]
  have hn (i : Fin 2) : |outwardNormal (n := 0) segment01 i| = 1 :=
    norm_outwardNormal (n := 0) segment01 i
  have h0 := h 0
  have h1 := h 1
  have hp (i : Fin 2) := segment01.height_pos i
  rw [linear_coord_unitSeg_zero, neg_neg, one_mul] at h0
  rw [linear_coord_unitSeg_one, neg_one_mul] at h1
  have h2 := hn 0
  have h3 := hn 1
  rw [← h0, abs_of_pos (hp 0)] at h2
  rw [← h1, abs_neg, abs_of_pos (hp 1)] at h3
  exact ⟨by rw [← h0, h2], h2, by rw [← h1, h3], h3⟩

/-- **The field with normal components `s` and `t`** at the ends `1` and `0`. -/
theorem rt0Lift_segment (s t p : ℝ) :
    rt0Lift (n := 0) segment01 !₂[s, t] p = s * p + t * (p - 1) := by
  rw [rt0Lift]
  refine (Fin.sum_univ_two _).trans ?_
  rw [segment01_normal.2.1, segment01_normal.2.2.2]
  change (s / 1) • (p - unitSeg 0) + (t / 1) • (p - unitSeg 1) = _
  rw [unitSeg_zero, unitSeg_one]
  simp

/-! ### Every simplex -/

section Any

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (s : Affine.Simplex ℝ V (n + 1))

/-- **The faces close**: the sum of the normals, with the areas, is zero. -/
theorem sum_volume_normal (b : AffineBasis (Fin (n + 2)) ℝ V) (hb : ⇑b = s.points) :
    ∑ i, (s.faceOpposite i).volume • outwardNormal s i = 0 := by
  refine ext_inner_right ℝ fun y => ?_
  rw [sum_inner, inner_zero_left]
  simp only [real_inner_smul_left, volume_faceOpposite_mul_inner s b hb]
  rw [sum_neg_distrib, ← mul_sum, sum_coord_linear, mul_zero, neg_zero]

/-- **The area of a face** is `d |T| / h`. -/
theorem volume_face_eq (b : AffineBasis (Fin (n + 2)) ℝ V) (hb : ⇑b = s.points)
    (i : Fin (n + 2)) : (s.faceOpposite i).volume = (n + 1 : ℕ) * s.volume / s.height i := by
  have h := volume_faceOpposite_mul_inner s b hb i (outwardNormal s i)
  have h1 := coord_linear_eq_inner_outwardNormal s b hb i (outwardNormal s i)
  rw [real_inner_self_eq_norm_sq, norm_outwardNormal, one_pow] at h h1
  rw [mul_one, ← mul_neg, h1] at h
  rw [h]
  ring

/-- **The same normal component on every face**, in units of the height: the field is radial from
the centroid. -/
theorem rt0Lift_height (t : ℝ) (p : V) :
    rt0Lift s (WithLp.toLp 2 fun i => t * s.height i) p =
      ((n + 2 : ℕ) * t) • (p - s.centroid) := by
  have h (i : Fin (n + 2)) : t * s.height i / s.height i = t :=
    mul_div_cancel_right₀ _ (s.height_pos i).ne'
  have h1 : s.centroid = ((n + 1 : ℕ) + 1 : ℝ)⁻¹ • ∑ j, s.points j := by
    have h2 := s.centroid_vsub_eq (0 : V)
    simpa only [vsub_eq_sub, sub_zero] using h2
  have h2 : ∑ j, s.points j = (n + 2 : ℝ) • s.centroid := by
    rw [h1, smul_smul]
    push_cast
    rw [show ((n : ℝ) + 2) * ((n : ℝ) + 1 + 1)⁻¹ = 1 by field_simp; ring, one_smul]
  rw [rt0Lift]
  simp only [h]
  rw [← smul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, h2,
    ← Nat.cast_smul_eq_nsmul ℝ]
  push_cast
  rw [← smul_sub, smul_smul, mul_comm]

variable [FiniteDimensional ℝ V] (hdim : finrank ℝ V = n + 1)

include hdim

/-- **The distance of the centroid from a face** is `h / (d + 1)`. -/
theorem inner_centroid {i : Fin (n + 2)} {p : V} (hp : p ∈ (s.faceOpposite i).closedInterior) :
    ⟪outwardNormal s i, p - s.centroid⟫ = s.height i / (n + 2 : ℕ) := by
  have h := inner_rt0Lift hdim s (WithLp.toLp 2 fun i => 1 * s.height i) hp
  rw [rt0Lift_height, real_inner_smul_right, mul_one] at h
  rw [eq_div_iff (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)), mul_comm, h]
  exact one_mul _

/-- Unit normal components on all the faces. -/
theorem rt0Lift_one {i : Fin (n + 2)} {p : V} (hp : p ∈ (s.faceOpposite i).closedInterior) :
    ⟪outwardNormal s i, rt0Lift s (WithLp.toLp 2 fun _ => 1) p⟫ = 1 :=
  inner_rt0Lift hdim s _ hp

/-- **The area from the distances of the faces**: the trace of the geometric identity. -/
theorem geometry_trace {κ : Type*} [Fintype κ] (o : OrthonormalBasis κ ℝ V) :
    ∑ i, (s.faceOpposite i).volume * ⟪outwardNormal s i, s.faceOppositeCentroid i - s.centroid⟫ =
      (n + 1 : ℕ) * s.volume := by
  have h (k : κ) := congrArg (⟪·, o k⟫) (simplex_geometry hdim s (o k))
  simp only [sum_inner, real_inner_smul_left, real_inner_self_eq_norm_sq, o.orthonormal.1,
    one_pow, mul_one] at h
  have h1 := Finset.sum_congr (rfl : (univ : Finset κ) = univ) fun k _ => h k
  rw [sum_comm, sum_const, card_univ, ← finrank_eq_card_basis o.toBasis, hdim, nsmul_eq_mul] at h1
  rw [← h1]
  refine sum_congr rfl fun i _ => ?_
  rw [← o.sum_inner_mul_inner, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [real_inner_comm (o k) (s.faceOppositeCentroid i - s.centroid)]
  ring

variable [MeasurableSpace V] [BorelSpace V]

/-- **The mass matrix is exact for the constants.** -/
theorem rt0Lift_mass (y z : V) : ∫ p in s.closedInterior,
    ⟪rt0Lift s (cellNormal (.refl ℝ V) (outwardNormal s) y) p,
      rt0Lift s (cellNormal (.refl ℝ V) (outwardNormal s) z) p⟫ = s.volume * ⟪y, z⟫ := by
  refine (rt0Lift_consistent hdim s (.refl ℝ V) y _).trans ?_
  rw [cellMoment_cellNormal (v := s.volume) (fun y => simplex_geometry hdim s y),
    real_inner_smul_right]
  rfl

/-- **With a tensor** `k`: the product with a constant field is `k⁻¹` times the one of above. -/
theorem rt0Lift_mass_smul {k : ℝ} (hk : k ≠ 0) (y z : V) : ∫ p in s.closedInterior,
    ⟪(LinearEquiv.smulOfNeZero ℝ V k hk).symm
      (rt0Lift s (cellNormal (.smulOfNeZero ℝ V k hk) (outwardNormal s) y) p),
        rt0Lift s (cellNormal (.refl ℝ V) (outwardNormal s) z) p⟫ = s.volume * ⟪y, z⟫ := by
  refine (rt0Lift_consistent hdim s (.smulOfNeZero ℝ V k hk) y _).trans ?_
  rw [cellMoment_cellNormal (v := s.volume) (fun y => simplex_geometry hdim s y),
    real_inner_smul_right]
  rfl

end Any

/-! ### The consistency of the mimetic product -/

/-- **On the interval**, with the projector: the product with the constant flux one is the mean. -/
theorem mimeticForm_segment {γ : ℝ} (hγ : 0 ≤ γ) (x : Plane) :
    mimeticForm (LinearEquiv.refl ℝ ℝ) (cellMoment (fun _ => 1) segArm)
      (projStabilization (cellNormal (LinearEquiv.refl ℝ ℝ) segNormal) γ) !₂[-1, 1] x =
        (x 1 - x 0) / 2 := by
  rw [← segNormal_apply, mimeticForm_consistent segMoment_normal (projStabilization_spec _ hγ).2.1,
    segMoment_apply]
  simp

/-- **On the square**, with the tensor `diag(1, 4)`. -/
theorem mimeticForm_square {γ : ℝ} (hγ : 0 ≤ γ) (y : Plane) (x : EuclideanSpace ℝ (Fin 4)) :
    mimeticForm tensorDiag (cellMoment (fun _ => 1) sqArm)
      (projStabilization (cellNormal tensorDiag sqNormal) γ) (cellNormal tensorDiag sqNormal y) x =
        ⟪y, cellMoment (fun _ => 1) sqArm x⟫ :=
  mimeticForm_consistent
    (fun y => (cellMoment_cellNormal (v := 1) sq_geo y).trans (one_smul ℝ _))
      (projStabilization_spec _ hγ).2.1 y x

end NumericalAnalysis.Test
