/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FiniteElement.RaviartThomas
public import NumericalAnalysis.LinearAlgebra.MimeticInnerProduct

/-!
# Simplices as mimetic cells

The geometric identity that the mimetic inner products need holds on simplices of any dimension, and
the mass matrix of the lowest order Raviart-Thomas element is one of them.
-/

@[expose] public section

namespace NumericalAnalysis

open Finset MeasureTheory Module
open scoped RealInnerProductSpace Nat

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
  [BorelSpace V] {n : ℕ}

omit [MeasurableSpace V] [BorelSpace V] in
/-- The mean of the field of RT0 with given values on the faces. -/
theorem simplexAverage_rt0Field (b : AffineBasis (Fin (n + 1)) ℝ V) (τ : Fin (n + 1) → ℝ) :
    simplexAverage b (rt0Field b τ) = ∑ i, τ i • ((n + 1 : ℝ)⁻¹ • ∑ j, b j - b i) := by
  have := b.finiteDimensional
  have hint : ∀ j, IntegrableOn (fun y => bary y j • b j) (cornerSimplex n) := fun j =>
    (((continuous_apply j).comp continuous_bary).smul
      continuous_const).continuousOn.integrableOn_compact (isCompact_cornerSimplex n)
  have hid : simplexAverage b (fun x : V => x) = (n + 1 : ℝ)⁻¹ • ∑ j, b j := by
    simp only [simplexAverage, simplexPoint]
    rw [integral_finsetSum _ fun j _ => hint j, smul_sum, smul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [integral_smul_const, smul_smul, integral_bary, one_div]
  have hc : ∀ i, ContinuousOn (fun x : V => τ i • (x - b i)) (convexHull ℝ (Set.range b)) :=
    fun i => by fun_prop
  have h : rt0Field (b : AffineBasis (Fin (n + 1)) ℝ V) τ = fun x => ∑ i, τ i • (x - b i) := rfl
  rw [h, simplexAverage_sum _ fun i _ => hc i]
  refine sum_congr rfl fun i _ => ?_
  rw [simplexAverage_smul, ← hid]
  congr 1
  simp only [sub_eq_add_neg]
  exact (simplexAverage_add (f := fun x : V => x) continuousOn_id continuousOn_const).trans
    (by rw [simplexAverage_const])

omit [MeasurableSpace V] [BorelSpace V] in
/-- The area of a face times the normal component is the derivative of the barycentric
coordinate. -/
theorem volume_faceOpposite_mul_inner (s : Affine.Simplex ℝ V (n + 1))
    (b : AffineBasis (Fin (n + 2)) ℝ V) (hb : ⇑b = s.points) (i : Fin (n + 2)) (y : V) :
    (s.faceOpposite i).volume * ⟪outwardNormal s i, y⟫ =
      -((n + 1 : ℕ) * s.volume * (b.coord i).linear y) := by
  have hH := s.height_pos i
  have h := coord_linear_eq_inner_outwardNormal s b hb i y
  rw [real_inner_comm, eq_div_iff hH.ne'] at h
  rw [s.volume_eq i, ← h]
  field_simp

variable [FiniteDimensional ℝ V]

omit [MeasurableSpace V] [BorelSpace V] in
/-- **The geometric identity on a simplex**: `∑ |f| (n_f · y) (x_f - x_T) = |T| y`. -/
theorem simplex_geometry (hdim : finrank ℝ V = n + 1) (s : Affine.Simplex ℝ V (n + 1)) (y : V) :
    ∑ i, ((s.faceOpposite i).volume * ⟪outwardNormal s i, y⟫) •
      (s.faceOppositeCentroid i - s.centroid) = s.volume • y := by
  let b : AffineBasis (Fin (n + 2)) ℝ V := ⟨s.points, s.independent,
    s.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [hdim])⟩
  have h : ∀ i, ((s.faceOpposite i).volume * ⟪outwardNormal s i, y⟫) •
      (s.faceOppositeCentroid i - s.centroid) =
        s.volume • ((b.coord i).linear y • (b i - s.centroid)) := fun i => by
    have h1 := s.faceOppositeCentroid_vsub_centroid_eq_smul_vsub i
    rw [vsub_eq_sub, vsub_eq_sub] at h1
    rw [volume_faceOpposite_mul_inner s b rfl, h1, smul_smul, smul_smul, ← neg_sub (s.points i),
      smul_neg, ← neg_smul]
    congr 1
    have : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  rw [sum_congr rfl fun i _ => h i, ← smul_sum, sum_coord_linear_smul_sub]

/-- The field of RT0 with normal component `x i` on the face `i`. -/
noncomputable def rt0Lift (s : Affine.Simplex ℝ V (n + 1)) (x : EuclideanSpace ℝ (Fin (n + 2)))
    (p : V) : V :=
  ∑ i, (x i / s.height i) • (p - s.points i)

/-- **The mass matrix of RT0 is a mimetic inner product**, for a constant tensor `K`. -/
theorem rt0Lift_consistent (hdim : finrank ℝ V = n + 1) (s : Affine.Simplex ℝ V (n + 1))
    (K : V ≃ₗ[ℝ] V) (y : V) (x : EuclideanSpace ℝ (Fin (n + 2))) :
    ∫ p in s.closedInterior,
        ⟪K.symm (rt0Lift s (cellNormal K (outwardNormal s) y) p), rt0Lift s x p⟫ =
      ⟪y, cellMoment (fun i => (s.faceOpposite i).volume)
        (fun i => s.faceOppositeCentroid i - s.centroid) x⟫ := by
  let b : AffineBasis (Fin (n + 2)) ℝ V := ⟨s.points, s.independent,
    s.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [hdim])⟩
  have hH := fun i => s.height_pos i
  refine lifting_consistent (F := EuclideanSpace ℝ (Fin (n + 2))) (ℓ := rt0Lift s)
    (N := cellNormal K (outwardNormal s)) (fun y => Filter.Eventually.of_forall fun p => ?_)
    (fun x => ?_) (fun x => ?_) y x
  · -- the constants are reproduced
    have h : ∀ i, cellNormal K (outwardNormal s) y i / s.height i =
        -(b.coord i).linear (K y) := fun i => by
      rw [cellNormal_apply, coord_linear_eq_inner_outwardNormal s b rfl, real_inner_comm]
    simp only [rt0Lift, h, neg_smul, ← smul_neg, neg_sub]
    exact sum_coord_linear_smul_sub (b := b) (K y) p
  · have hc : Continuous (rt0Lift s x) := by unfold rt0Lift; fun_prop
    rw [← s.convexHull_eq_closedInterior]
    exact hc.continuousOn.integrableOn_compact ((Set.finite_range _).isCompact_convexHull ℝ)
  · have h1 := setIntegral_convexHull_eq b volume (rt0Lift s x)
    have h2 : convexHull ℝ (Set.range b) = s.closedInterior := s.convexHull_eq_closedInterior
    rw [h2, ← s.volume_eq_volume_real_closedInterior hdim] at h1
    rw [h1, show rt0Lift s x = rt0Field b fun i => x i / s.height i from rfl,
      simplexAverage_rt0Field, cellMoment_apply, smul_sum]
    refine sum_congr rfl fun i _ => ?_
    have h3 : ((n + 1 : ℕ) + 1 : ℝ)⁻¹ • ∑ j, b j = s.centroid := by
      have := s.centroid_vsub_eq (0 : V)
      simp only [vsub_eq_sub, sub_zero] at this
      exact this.symm
    have h4 := s.faceOppositeCentroid_vsub_centroid_eq_smul_vsub i
    rw [vsub_eq_sub, vsub_eq_sub] at h4
    rw [h3, h4, smul_smul, smul_smul, s.volume_eq i]
    congr 1
    have := (hH i).ne'
    field_simp

omit [MeasurableSpace V] [BorelSpace V] in
/-- The unknowns of the lifted field are the normal components on the faces. -/
theorem inner_rt0Lift (hdim : finrank ℝ V = n + 1) (s : Affine.Simplex ℝ V (n + 1))
    (x : EuclideanSpace ℝ (Fin (n + 2))) {i : Fin (n + 2)} {p : V}
    (hp : p ∈ (s.faceOpposite i).closedInterior) : ⟪outwardNormal s i, rt0Lift s x p⟫ = x i := by
  let b : AffineBasis (Fin (n + 2)) ℝ V := ⟨s.points, s.independent,
    s.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [hdim])⟩
  have h0 : b.coord i p = 0 := by
    rw [← convexHull_range_comp_succAbove] at hp
    have h1 : convexHull ℝ (Set.range (s.points ∘ i.succAbove)) ⊆ (b.coord i) ⁻¹' {0} := by
      refine convexHull_min ?_ ((convex_singleton 0).affine_preimage (b.coord i))
      rintro _ ⟨j, rfl⟩
      exact b.coord_apply_ne (i.succAbove_ne j).symm
    exact h1 hp
  have h1 := rt0_normal_eq (b := b) (fun i => x i / s.height i) h0
  rw [coord_linear_eq_inner_outwardNormal s b rfl, div_left_inj₀ (s.height_pos i).ne'] at h1
  rw [real_inner_comm]
  exact h1

end NumericalAnalysis
