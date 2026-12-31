/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.LinearAlgebra.AffineBasis
public import NumericalAnalysis.MeasureTheory.SimplexIntegral

/-!
# The divergence theorem on a simplex

## Main results

* `simplexAverage_trace_fderiv`: affine form, in any normed space of finite dimension, with averages
  on the simplex and on its faces and the derivatives of the barycentric coordinates.
* `setIntegral_convexHull_eq`, `setIntegral_hausdorff_convexHull_eq`: the average is the integral
  over the measure, for a Haar measure and for the surface measure in a Euclidean space.
* `integral_trace_fderiv_simplex`: Euclidean form, with the outward unit normals and the surface
  measure: the integral of the divergence is the flux through the boundary.
-/

@[expose] public section

open Finset MeasureTheory Module
open scoped Nat InnerProductSpace

namespace NumericalAnalysis

variable {n : ℕ}

section Affine

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- The trace through the barycentric coordinates. -/
theorem trace_eq_sum_coord {ι : Type*} [Fintype ι] (b : AffineBasis ι ℝ X) (j : ι) (A : X →ₗ[ℝ] X) :
    LinearMap.trace ℝ X A = ∑ i, (b.coord i).linear (A (b i - b j)) := by
  have := b.finiteDimensional
  have h : A = ∑ i, (b.coord i).linear.smulRight (A (b i - b j)) := by
    ext w
    conv_lhs => rw [← sum_coord_linear_smul_sub b w (b j)]
    simp
  conv_lhs => rw [h]
  simp only [map_sum, LinearMap.trace_smulRight]

/-- **The divergence theorem on a simplex, affine form.** The normal component on the face opposite
to `b i` is `-(b.coord i).linear (v x)`, up to the height. -/
theorem simplexAverage_trace_fderiv (b : AffineBasis (Fin (n + 2)) ℝ X) {v : X → X}
    {v' : X → X →L[ℝ] X} (hv : ∀ x ∈ convexHull ℝ (Set.range b),
      HasFDerivWithinAt v (v' x) (convexHull ℝ (Set.range b)) x)
    (hv' : ContinuousOn v' (convexHull ℝ (Set.range b))) :
    simplexAverage b (fun x => LinearMap.trace ℝ X (v' x)) = ((n + 1 : ℕ) : ℝ) *
      ∑ i, simplexAverage (b ∘ i.succAbove) (fun x => -(b.coord i).linear (v x)) := by
  have := b.finiteDimensional
  set K := convexHull ℝ (Set.range b)
  set l : Fin (n + 2) → X →L[ℝ] ℝ := fun i => (b.coord i).linear.toContinuousLinearMap
  have hvc : ContinuousOn v K := fun x hx => (hv x hx).continuousWithinAt
  have hsub : ∀ j : Fin (n + 2), convexHull ℝ (Set.range (b ∘ j.succAbove)) ⊆ K := fun j =>
    convexHull_mono (Set.range_comp_subset_range _ _)
  have hface : ∀ i, simplexAverage b (fun x => l i (v' x (b i - b 0))) = ((n + 1 : ℕ) : ℝ) *
      (simplexAverage (b ∘ Fin.succAbove 0) (fun x => l i (v x)) -
        simplexAverage (b ∘ i.succAbove) fun x => l i (v x)) := fun i =>
    simplexAverage_fderiv_sub (f' := fun x => (l i).comp (v' x))
      (fun x hx => (l i).hasFDerivAt.comp_hasFDerivWithinAt x (hv x hx))
      (continuousOn_const.clm_comp hv') i 0
  have h0 : ∑ i, simplexAverage (b ∘ Fin.succAbove 0) (fun x => l i (v x)) = 0 := by
    rw [← simplexAverage_sum _ (f := fun i x => l i (v x))
      fun i _ => (l i).continuous.comp_continuousOn (hvc.mono (hsub 0))]
    have h : ∀ x, ∑ i, l i (v x) = 0 := fun x => sum_coord_linear b (v x)
    simp only [h, simplexAverage_const]
  have hneg : ∀ i, simplexAverage (b ∘ i.succAbove) (fun x => -(b.coord i).linear (v x)) =
      -simplexAverage (b ∘ i.succAbove) (fun x => l i (v x)) := fun i => by
    have h := simplexAverage_smul (b ∘ i.succAbove) (-1) fun x => l i (v x)
    simp only [neg_smul, one_smul] at h
    exact h
  have htr : ∀ x, LinearMap.trace ℝ X (v' x) = ∑ i, l i (v' x (b i - b 0)) := fun x =>
    trace_eq_sum_coord b 0 (v' x)
  simp only [htr, hneg]
  rw [simplexAverage_sum _ (f := fun i x => l i (v' x (b i - b 0)))
    fun i _ => (l i).continuous.comp_continuousOn (hv'.clm_apply continuousOn_const)]
  simp only [hface, ← mul_sum, sum_sub_distrib, h0, zero_sub, sum_neg_distrib]

/-- **The average is the integral over the measure**, for any Haar measure. -/
theorem setIntegral_convexHull_eq [MeasurableSpace X] [BorelSpace X]
    (b : AffineBasis (Fin (n + 1)) ℝ X) (μ : Measure X) [μ.IsAddHaarMeasure] (f : X → E) :
    ∫ x in convexHull ℝ (Set.range b), f x ∂μ =
      μ.real (convexHull ℝ (Set.range b)) • simplexAverage b f := by
  have := b.finiteDimensional
  set K := convexHull ℝ (Set.range b) with hK
  -- the parametrization is an affine isomorphism
  let L : (Fin n → ℝ) ≃ₗ[ℝ] X := LinearEquiv.ofLinearMap
    (Fintype.linearCombination ℝ fun i : Fin n => b i.succ - b 0)
    (LinearMap.pi fun i => (b.coord i.succ).linear)
    (by
      ext w
      have h := sum_coord_linear_smul_sub b w (b 0)
      rw [Fin.sum_univ_succ, sub_self, smul_zero, zero_add] at h
      simpa [Fintype.linearCombination_apply] using h)
    (by
      ext i j
      have h : ∀ k : Fin n, (b.coord j.succ).linear (b k.succ - b 0) = if j = k then 1 else 0 :=
        fun k => by rw [coord_linear_sub, b.coord_apply, b.coord_apply]; simp
      simp only [LinearMap.comp_apply, Fintype.linearCombination_apply, LinearMap.pi_apply, map_sum,
        map_smul, h]
      simp [Pi.single_apply, eq_comm])
  let e : (Fin n → ℝ) ≃ₜ X :=
    L.toContinuousLinearEquiv.toHomeomorph.trans (Homeomorph.addLeft (b 0))
  have he : ∀ y, e y = simplexPoint b y := fun y => by
    have h : e y = b 0 + ∑ i, y i • (b i.succ - b 0) := rfl
    rw [h, simplexPoint, Fin.sum_univ_succ]
    simp only [bary, Fin.cons_zero, Fin.cons_succ, smul_sub, sum_sub_distrib, sub_smul, one_smul,
      sum_smul]
    abel
  have hcoord : ∀ i y, b.coord i (simplexPoint b y) = bary y i := fun i y => by
    rw [simplexPoint, affine_sum_smul _ (sum_bary y)]
    simp [b.coord_apply]
  have hpre : e ⁻¹' K = cornerSimplex n := by
    ext y
    rw [Set.mem_preimage, he, hK, b.convexHull_eq_nonneg_coord, mem_cornerSimplex_iff]
    simp only [Set.mem_ofPred_eq, hcoord]
  obtain ⟨c, hc⟩ : ∃ c : NNReal, (volume : Measure (Fin n → ℝ)).map e = c • μ := by
    have h1 : (volume : Measure (Fin n → ℝ)).map e =
        ((volume : Measure (Fin n → ℝ)).map L.toContinuousLinearEquiv).map (b 0 + ·) := by
      rw [Measure.map_map (measurable_const_add _) L.toContinuousLinearEquiv.continuous.measurable]
      rfl
    rw [h1, map_add_left_eq_self]
    exact ⟨_, Measure.isAddLeftInvariant_eq_smul _ μ⟩
  have hmain := e.measurableEmbedding.setIntegral_map (μ := volume) f K
  have h1 := e.measurableEmbedding.setIntegral_map (μ := volume) (fun _ => (1 : ℝ)) K
  rw [hc, hpre, Measure.restrict_smul, integral_smul_nnreal_measure, NNReal.smul_def] at hmain h1
  simp only [he] at hmain
  simp only [setIntegral_const, smul_eq_mul, mul_one, volume_real_cornerSimplex] at h1
  have hf : (n ! : ℝ) ≠ 0 := by positivity
  have hc0 : (c : ℝ) ≠ 0 := fun h => by
    rw [h, zero_mul] at h1
    exact inv_ne_zero hf h1.symm
  rw [simplexAverage, ← hmain, smul_smul, smul_smul]
  have h2 : μ.real K * ((n ! : ℝ) * c) = 1 := by
    rw [mul_comm (n ! : ℝ), ← mul_assoc, mul_comm (μ.real K), h1, inv_mul_cancel₀ hf]
  rw [mul_assoc, h2, one_smul]

end Affine

section Euclidean

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
  [BorelSpace V] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The average is the integral over the measure**, for the measure of dimension `n` on a simplex
of dimension `n` in a Euclidean space of any dimension. -/
theorem setIntegral_hausdorff_convexHull_eq {p : Fin (n + 1) → V} (hp : AffineIndependent ℝ p)
    (f : V → E) :
    ∫ x in convexHull ℝ (Set.range p), f x ∂μHE[n] =
      μHE[n].real (convexHull ℝ (Set.range p)) • simplexAverage p f := by
  -- the simplex seen in the direction of its affine span
  let W := vectorSpan ℝ (Set.range p)
  have hdim : finrank ℝ W = n := hp.finrank_vectorSpan (by simp)
  let q : Fin (n + 1) → W := fun i => ⟨p i - p 0, vsub_mem_vectorSpan ℝ (Set.mem_range_self i)
    (Set.mem_range_self 0)⟩
  let g : W → V := fun w => p 0 + w
  have hg : Isometry g := (IsometryEquiv.addLeft (p 0)).isometry.comp isometry_subtypeVal
  let G : W →ᵃ[ℝ] V := W.subtype.toAffineMap + AffineMap.const ℝ W (p 0)
  have hG : ⇑G = g := by ext w; simp [G, g, add_comm]
  have hgq : g ∘ q = p := by ext i; simp [g, q]
  have hq : AffineIndependent ℝ q := by
    refine AffineIndependent.of_comp G ?_
    rwa [hG, hgq]
  let b : AffineBasis (Fin (n + 1)) ℝ W :=
    ⟨q, hq, hq.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [hdim])⟩
  have himage : g '' convexHull ℝ (Set.range q) = convexHull ℝ (Set.range p) := by
    rw [← hG, G.image_convexHull, ← Set.range_comp, hG, hgq]
  have hint : ∫ x in convexHull ℝ (Set.range p), f x ∂μHE[n] =
      ∫ w in convexHull ℝ (Set.range q), f (g w) ∂μHE[n] := by
    have h := hg.isClosedEmbedding.measurableEmbedding.setIntegral_map (μ := μHE[n]) f
      (convexHull ℝ (Set.range p))
    rw [hg.map_euclideanHausdorffMeasure, Measure.restrict_restrict_of_subset
      (himage ▸ Set.image_subset_range _ _), ← himage, hg.injective.preimage_image] at h
    rw [← himage, h]
  have hpoint : ∀ y, g (simplexPoint q y) = simplexPoint p y := fun y => by
    have h : g (simplexPoint q y) = p 0 + ∑ i, bary y i • (p i - p 0) := by
      simp [g, q, simplexPoint]
    rw [h]
    simp only [smul_sub, sum_sub_distrib, ← sum_smul, sum_bary, one_smul, simplexPoint]
    abel
  have hHaar : (μHE[n] : Measure W).IsAddHaarMeasure := by
    have h := isAddHaarMeasure_euclideanHausdorffMeasure (E := W)
    rwa [hdim] at h
  have h1 := setIntegral_convexHull_eq b μHE[n] (fun w => f (g w))
  have h2 : (μHE[n] : Measure W).real (convexHull ℝ (Set.range q)) =
      (μHE[n] : Measure V).real (convexHull ℝ (Set.range p)) := by
    rw [Measure.real, Measure.real, ← himage, hg.euclideanHausdorffMeasure_image]
  rw [hint]
  refine h1.trans ?_
  change (μHE[n] : Measure W).real (convexHull ℝ (Set.range q)) • _ = _
  rw [h2]
  congr 1
  simp only [simplexAverage]
  congr 2
  ext y
  exact congrArg f (hpoint y)

/-- The outward unit normal of the face opposite to the vertex `i`. -/
noncomputable def outwardNormal (s : Affine.Simplex ℝ V (n + 1)) (i : Fin (n + 2)) : V :=
  (s.height i)⁻¹ • (s.altitudeFoot i - s.points i)

omit [MeasurableSpace V] [BorelSpace V] in
theorem norm_outwardNormal (s : Affine.Simplex ℝ V (n + 1)) (i : Fin (n + 2)) :
    ‖outwardNormal s i‖ = 1 := by
  have h := s.height_pos i
  rw [outwardNormal, norm_smul, norm_inv, Real.norm_of_nonneg h.le, ← dist_eq_norm, dist_comm]
  exact inv_mul_cancel₀ h.ne'

omit [MeasurableSpace V] [BorelSpace V] in
/-- **The derivative of a barycentric coordinate** is the inward normal over the height. -/
theorem coord_linear_eq_inner_outwardNormal (s : Affine.Simplex ℝ V (n + 1))
    (b : AffineBasis (Fin (n + 2)) ℝ V) (hb : ⇑b = s.points) (i : Fin (n + 2)) (w : V) :
    -(b.coord i).linear w = ⟪w, outwardNormal s i⟫_ℝ / s.height i := by
  have hH := s.height_pos i
  set z := s.points i - s.altitudeFoot i with hz
  have hzn : ⟪z, z⟫_ℝ = s.height i ^ 2 := by
    rw [real_inner_self_eq_norm_sq, hz, ← dist_eq_norm]; rfl
  -- the affine function with derivative `⟪·, z⟫ / H²` that vanishes at the foot
  let g₀ : V →ᵃ[ℝ] ℝ := ((s.height i ^ 2)⁻¹ • (innerSL ℝ z).toLinearMap).toAffineMap -
    AffineMap.const ℝ V ((s.height i ^ 2)⁻¹ * ⟪z, s.altitudeFoot i⟫_ℝ)
  have hg₀ : ∀ x, g₀ x = (s.height i ^ 2)⁻¹ * ⟪z, x - s.altitudeFoot i⟫_ℝ := fun x => by
    simp [g₀, inner_sub_right, mul_sub]
  have hcoord : b.coord i = g₀ := by
    refine AffineMap.ext_on (s := Set.range b) b.tot ?_
    rintro _ ⟨j, rfl⟩
    rw [b.coord_apply, hg₀, hb]
    rcases eq_or_ne i j with rfl | hij
    · rw [ite_eq_left rfl, ← hz, hzn, inv_mul_cancel₀ (by positivity)]
    · have h1 : s.points j ∈ affineSpan ℝ (Set.range (s.faceOpposite i).points) := by
        rw [s.range_faceOpposite_points]
        exact mem_affineSpan ℝ ⟨j, by simpa using hij.symm, rfl⟩
      have h2 := EuclideanGeometry.vsub_orthogonalProjection_mem_direction_orthogonal
        (affineSpan ℝ (Set.range (s.faceOpposite i).points)) (s.points i)
      have h3 := (Submodule.mem_orthogonal' _ _).mp h2 (s.points j - s.altitudeFoot i)
        (AffineSubspace.vsub_mem_direction h1
          (s.altitudeFoot_mem_affineSpan_faceOpposite i))
      rw [ite_eq_right hij]
      have h4 : ⟪z, s.points j - s.altitudeFoot i⟫_ℝ = 0 := h3
      rw [h4, mul_zero]
  have h5 : (b.coord i).linear w = (s.height i ^ 2)⁻¹ * ⟪z, w⟫_ℝ := by
    rw [hcoord]; simp [g₀]
  have h6 : outwardNormal s i = -((s.height i)⁻¹ • z) := by
    rw [outwardNormal, hz, ← smul_neg, neg_sub]
  rw [h5, h6, inner_neg_right, real_inner_smul_right, real_inner_comm]
  field_simp

omit [MeasurableSpace V] [BorelSpace V] in
theorem convexHull_range_comp_succAbove (s : Affine.Simplex ℝ V (n + 1)) (i : Fin (n + 2)) :
    convexHull ℝ (Set.range (s.points ∘ i.succAbove)) = (s.faceOpposite i).closedInterior := by
  rw [← Affine.Simplex.convexHull_eq_closedInterior, s.range_faceOpposite_points, Set.range_comp,
    Fin.range_succAbove]

/-- **The divergence theorem on a simplex** of a Euclidean space of dimension `n + 1`. -/
theorem integral_trace_fderiv_simplex [FiniteDimensional ℝ V] (hdim : finrank ℝ V = n + 1)
    (s : Affine.Simplex ℝ V (n + 1)) {v : V → V} {v' : V → V →L[ℝ] V}
    (hv : ∀ x ∈ s.closedInterior, HasFDerivWithinAt v (v' x) s.closedInterior x)
    (hv' : ContinuousOn v' s.closedInterior) :
    ∫ x in s.closedInterior, LinearMap.trace ℝ V (v' x) =
      ∑ i, ∫ x in (s.faceOpposite i).closedInterior, ⟪v x, outwardNormal s i⟫_ℝ ∂μHE[n] := by
  let b : AffineBasis (Fin (n + 2)) ℝ V := ⟨s.points, s.independent,
    s.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [hdim])⟩
  have hK : convexHull ℝ (Set.range b) = s.closedInterior := s.convexHull_eq_closedInterior
  have h1 := simplexAverage_trace_fderiv b (v := v) (v' := v') (by rwa [hK]) (by rwa [hK])
  have h2 := setIntegral_convexHull_eq b volume fun x => LinearMap.trace ℝ V (v' x)
  rw [hK] at h2
  rw [h2, h1, ← s.volume_eq_volume_real_closedInterior hdim, smul_eq_mul, mul_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hH := s.height_pos i
  have h3 := setIntegral_hausdorff_convexHull_eq
    (s.independent.comp_embedding ⟨_, Fin.succAbove_right_injective (p := i)⟩)
    fun x => ⟪v x, outwardNormal s i⟫_ℝ
  change ∫ x in convexHull ℝ (Set.range (s.points ∘ i.succAbove)), _ ∂μHE[n] =
    μHE[n].real (convexHull ℝ (Set.range (s.points ∘ i.succAbove))) •
      simplexAverage (s.points ∘ i.succAbove) _ at h3
  rw [convexHull_range_comp_succAbove] at h3
  rw [h3, s.volume_eq_euclideanHausdorffMeasure_real_closedInterior,
    s.euclideanHausdorffMeasure_real_closedInterior i]
  have h4 : simplexAverage (b ∘ i.succAbove) (fun x => -(b.coord i).linear (v x)) =
      (s.height i)⁻¹ • simplexAverage (s.points ∘ i.succAbove)
        fun x => ⟪v x, outwardNormal s i⟫_ℝ := by
    rw [← simplexAverage_smul]
    refine simplexAverage_congr fun x _ => ?_
    rw [coord_linear_eq_inner_outwardNormal s b rfl, smul_eq_mul, div_eq_inv_mul]
  rw [h4, smul_eq_mul, smul_eq_mul]
  have h5 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

end Euclidean

end NumericalAnalysis
