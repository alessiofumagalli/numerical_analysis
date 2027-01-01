/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FiniteElement.QuasiInterpolation

/-!
# Integration by parts on a mesh

On an interior face the fluxes of the two simplices cancel, because the volume times the derivative
of the coordinate opposite to the face is the same, up to the sign.

## Main results

* `measureReal_convexHull_eq_of_face_eq`: the ratio of their volumes.
* `IsConformingMesh`: interior faces belong to two simplices, on opposite sides.
* `IsConformingMesh.sum_eq_zero`: cancellation on the common faces.
* `sum_divergence_eq_zero`: **the divergence theorem on a mesh**, for piecewise `C¹` fields with
  continuous normal averages.
* `sum_integral_divergence_smul`, `sum_integral_mul_divergence`: **integration by parts**.
-/

@[expose] public section

open Finset MeasureTheory

namespace NumericalAnalysis

variable {n : ℕ} {𝒯 V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V}

theorem coord_mul_coord_of_face_eq {K L : 𝒯} {i j : Fin (n + 2)}
    (h : meshFace b K i = meshFace b L j) :
    (b L).coord j (b K i) * (b K).coord i (b L j) = 1 := by
  have h1 := coord_linear_eq_of_face_eq h (b L j - b K i)
  rw [coord_linear_sub, coord_linear_sub, (b L).coord_apply_eq, (b K).coord_apply_eq] at h1
  linarith

variable [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]

omit [BorelSpace V] in
/-- The volume of a simplex is positive. -/
theorem measureReal_convexHull_pos (b : AffineBasis (Fin (n + 2)) ℝ V) :
    0 < μ.real (convexHull ℝ (Set.range b)) :=
  ENNReal.toReal_pos (Measure.measure_pos_of_nonempty_interior _
    ⟨_, b.centroid_mem_interior_convexHull⟩).ne'
      ((Set.finite_range b).isCompact_convexHull (𝕜 := ℝ)).measure_lt_top.ne

/-- **The ratio of the volumes** of two simplices with a common face. -/
theorem measureReal_convexHull_eq_of_face_eq {K L : 𝒯} {i j : Fin (n + 2)}
    (h : meshFace b K i = meshFace b L j) :
    μ.real (convexHull ℝ (Set.range (b L))) =
      |(b K).coord i (b L j)| * μ.real (convexHull ℝ (Set.range (b K))) := by
  have := (b K).finiteDimensional
  -- the affine map that fixes the face and moves the opposite vertex
  set A : V →ₗ[ℝ] V := LinearMap.transvection ((b K).coord i).linear (b L j - b K i)
  set c : V := (b K).coord i 0 • (b L j - b K i)
  have hT : ∀ x, A x + c = x + (b K).coord i x • (b L j - b K i) := fun x => by
    have h1 := coord_linear_sub (b K) i x 0
    rw [sub_zero] at h1
    simp only [A, c, LinearMap.transvection.apply, h1, sub_smul]
    abel
  have hrange : ∀ K i, Set.range (b K) = insert (b K i) (meshFace b K i) := fun K i => by
    ext x
    constructor
    · rintro ⟨k, rfl⟩
      rcases eq_or_ne k i with rfl | hk
      · exact Or.inl rfl
      · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hk
        exact Set.mem_insert_of_mem _ ⟨l, rfl⟩
    · rintro (rfl | ⟨l, rfl⟩)
      · exact ⟨i, rfl⟩
      · exact ⟨_, rfl⟩
  have himg : (fun x => A x + c) '' Set.range (b K) = Set.range (b L) := by
    rw [hrange K i, hrange L j, Set.image_insert_eq, ← h]
    congr 1
    · rw [hT, (b K).coord_apply_eq, one_smul, add_sub_cancel]
    · refine (Set.image_congr fun x hx => ?_).trans (Set.image_id _)
      rw [hT, coord_eq_zero_of_mem_meshFace (subset_convexHull ℝ _ hx), zero_smul, add_zero]
      rfl
  have hdet : LinearMap.det A = (b K).coord i (b L j) := by
    rw [LinearMap.transvection.det, coord_linear_sub, (b K).coord_apply_eq, add_sub_cancel]
  have h2 : convexHull ℝ (Set.range (b L)) =
      (fun x => x + c) '' (A '' convexHull ℝ (Set.range (b K))) := by
    rw [← himg, Set.image_image]
    exact ((A.toAffineMap + AffineMap.const ℝ V c).image_convexHull _).symm
  rw [h2, Measure.real, Set.image_add_right, measure_preimage_add_right,
    Measure.addHaar_image_linearMap, hdet, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _)]
  rfl

/-- **A conforming mesh** with boundary faces `𝓑`: every other face belongs to exactly one other
simplex, and two simplices with a common face are on opposite sides. -/
structure IsConformingMesh (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) (𝓑 : Set (Set V)) : Prop where
  existsUnique : ∀ K i, meshFace b K i ∉ 𝓑 →
    ∃! p : 𝒯 × Fin (n + 2), p ≠ (K, i) ∧ meshFace b p.1 p.2 = meshFace b K i
  opposite : ∀ K L i j, (K, i) ≠ (L, j) → meshFace b K i = meshFace b L j →
    (b K).coord i (b L j) < 0

/-- **The fluxes cancel**: the volumes times the derivatives of the coordinates are opposite. -/
theorem IsConformingMesh.volume_mul_coord {𝓑 : Set (Set V)} (hb : IsConformingMesh b 𝓑) {K L : 𝒯}
    {i j : Fin (n + 2)} (hne : (K, i) ≠ (L, j)) (h : meshFace b K i = meshFace b L j) (w : V) :
    μ.real (convexHull ℝ (Set.range (b L))) * ((b L).coord j).linear w =
      -(μ.real (convexHull ℝ (Set.range (b K))) * ((b K).coord i).linear w) := by
  have h1 := coord_mul_coord_of_face_eq h
  rw [measureReal_convexHull_eq_of_face_eq μ h, abs_of_neg (hb.opposite K L i j hne h),
    coord_linear_eq_of_face_eq h]
  linear_combination (-μ.real (convexHull ℝ (Set.range (b K))) * ((b K).coord i).linear w) * h1

omit [MeasurableSpace V] [BorelSpace V] in
/-- **Cancellation on the common faces**: a sum on all the faces of all the simplices is zero, if
the terms of the two sides of a face are opposite, and zero on the boundary. -/
theorem IsConformingMesh.sum_eq_zero [Fintype 𝒯] {𝓑 : Set (Set V)} (hb : IsConformingMesh b 𝓑)
    {f : 𝒯 × Fin (n + 2) → ℝ}
    (hpair : ∀ p q, q ≠ p → meshFace b q.1 q.2 = meshFace b p.1 p.2 → f p + f q = 0)
    (hbd : ∀ p, meshFace b p.1 p.2 ∈ 𝓑 → f p = 0) : ∑ p, f p = 0 := by
  classical
  rw [← sum_filter_add_sum_filter_not univ fun p => meshFace b p.1 p.2 ∈ 𝓑]
  rw [Finset.sum_eq_zero fun p hp => hbd p (mem_filter.1 hp).2, zero_add]
  have hS : ∀ p ∈ univ.filter fun p : 𝒯 × Fin (n + 2) => ¬meshFace b p.1 p.2 ∈ 𝓑,
      ∃ q : 𝒯 × Fin (n + 2), (q ≠ p ∧ meshFace b q.1 q.2 = meshFace b p.1 p.2) ∧
        ∀ q', q' ≠ p ∧ meshFace b q'.1 q'.2 = meshFace b p.1 p.2 → q' = q := fun p hp =>
    hb.existsUnique p.1 p.2 (mem_filter.1 hp).2
  choose! g hg hgu using hS
  have hmem : ∀ p ∈ univ.filter fun p : 𝒯 × Fin (n + 2) => ¬meshFace b p.1 p.2 ∈ 𝓑,
      g p ∈ univ.filter fun p : 𝒯 × Fin (n + 2) => ¬meshFace b p.1 p.2 ∈ 𝓑 := fun p hp => by
    rw [mem_filter, (hg p hp).2]
    exact ⟨mem_univ _, (mem_filter.1 hp).2⟩
  exact sum_involution (fun p _ => g p) (fun p hp => hpair p _ (hg p hp).1 (hg p hp).2)
    (fun p hp _ => (hg p hp).1) hmem
    fun p hp => (hgu _ (hmem p hp) p ⟨(hg p hp).1.symm, (hg p hp).2.symm⟩).symm

/-- **The divergence theorem on a mesh**: the fields have the same normal averages on the two sides
of a face, and zero on the boundary. -/
theorem sum_divergence_eq_zero [Fintype 𝒯] {𝓑 : Set (Set V)} (hb : IsConformingMesh b 𝓑)
    {v : 𝒯 → V → V} {v' : 𝒯 → V → V →L[ℝ] V} (hv : ∀ K, ∀ x ∈ convexHull ℝ (Set.range (b K)),
      HasFDerivWithinAt (v K) (v' K x) (convexHull ℝ (Set.range (b K))) x)
    (hv' : ∀ K, ContinuousOn (v' K) (convexHull ℝ (Set.range (b K))))
    (hint : ∀ K L i j, meshFace b K i = meshFace b L j →
      simplexAverage (b K ∘ i.succAbove) (fun x => ((b K).coord i).linear (v L x)) =
        simplexAverage (b K ∘ i.succAbove) fun x => ((b K).coord i).linear (v K x))
    (hbd : ∀ K i, meshFace b K i ∈ 𝓑 →
      simplexAverage (b K ∘ i.succAbove) (fun x => ((b K).coord i).linear (v K x)) = 0) :
    ∑ K, μ.real (convexHull ℝ (Set.range (b K))) *
      simplexAverage (b K) (fun x => LinearMap.trace ℝ V (v' K x)) = 0 := by
  classical
  set f : 𝒯 × Fin (n + 2) → ℝ := fun p => μ.real (convexHull ℝ (Set.range (b p.1))) *
    simplexAverage (b p.1 ∘ p.2.succAbove) fun x => ((b p.1).coord p.2).linear (v p.1 x)
  have h1 : ∀ K, μ.real (convexHull ℝ (Set.range (b K))) *
      simplexAverage (b K) (fun x => LinearMap.trace ℝ V (v' K x)) =
      -((n + 1 : ℕ) : ℝ) * ∑ i, f (K, i) := fun K => by
    have h2 : ∀ i : Fin (n + 2), simplexAverage (b K ∘ i.succAbove)
        (fun x => -((b K).coord i).linear (v K x)) =
        -simplexAverage (b K ∘ i.succAbove) fun x => ((b K).coord i).linear (v K x) := fun i => by
      have h3 := simplexAverage_smul (b K ∘ i.succAbove) (-1)
        fun x => ((b K).coord i).linear (v K x)
      simpa only [neg_smul, one_smul] using h3
    rw [simplexAverage_trace_fderiv (b K) (hv K) (hv' K)]
    simp only [h2, f, sum_neg_distrib, ← mul_sum]
    ring
  simp only [h1]
  rw [← mul_sum, ← Fintype.sum_prod_type f]
  refine mul_eq_zero_of_right _ ?_
  have hpair : ∀ p q : 𝒯 × Fin (n + 2), q ≠ p → meshFace b q.1 q.2 = meshFace b p.1 p.2 →
      f p + f q = 0 := fun ⟨K, i⟩ ⟨L, j⟩ hne h => by
    have h2 : f (L, j) = -f (K, i) := by
      simp only [f]
      rw [← smul_eq_mul, ← simplexAverage_smul]
      simp only [smul_eq_mul, hb.volume_mul_coord μ (Ne.symm hne) h.symm]
      rw [← hint K L i j h.symm, simplexAverage_eq_of_range_eq
        ((b L).ind.injective.comp Fin.succAbove_right_injective)
        ((b K).ind.injective.comp Fin.succAbove_right_injective) h]
      have h3 := simplexAverage_smul (b K ∘ i.succAbove)
        (-μ.real (convexHull ℝ (Set.range (b K)))) fun x => ((b K).coord i).linear (v L x)
      simpa only [smul_eq_mul, neg_mul] using h3
    rw [h2, add_neg_cancel]
  exact hb.sum_eq_zero hpair fun p hp => by
    simp only [f]
    rw [hbd p.1 p.2 hp, mul_zero]

/-- **Integration by parts on a mesh**, with one integral: only the normal components of the field
`v` are continuous across the faces, and `q v · n` is zero on the boundary. -/
theorem sum_integral_divergence_smul [Fintype 𝒯] {𝓑 : Set (Set V)} (hb : IsConformingMesh b 𝓑)
    {v : 𝒯 → V → V} {v' : 𝒯 → V → V →L[ℝ] V} (hv : ∀ K, ∀ x ∈ convexHull ℝ (Set.range (b K)),
      HasFDerivWithinAt (v K) (v' K x) (convexHull ℝ (Set.range (b K))) x)
    (hv' : ∀ K, ContinuousOn (v' K) (convexHull ℝ (Set.range (b K))))
    {q : 𝒯 → V → ℝ} {q' : 𝒯 → V → V →L[ℝ] ℝ} (hq : ∀ K, ∀ x ∈ convexHull ℝ (Set.range (b K)),
      HasFDerivWithinAt (q K) (q' K x) (convexHull ℝ (Set.range (b K))) x)
    (hq' : ∀ K, ContinuousOn (q' K) (convexHull ℝ (Set.range (b K))))
    (hvq : ∀ K L i j, meshFace b K i = meshFace b L j → ∀ x ∈ convexHull ℝ (meshFace b K i),
      q K x = q L x ∧ ((b K).coord i).linear (v K x) = ((b K).coord i).linear (v L x))
    (hbd : ∀ K i, meshFace b K i ∈ 𝓑 → ∀ x ∈ convexHull ℝ (meshFace b K i),
      q K x * ((b K).coord i).linear (v K x) = 0) :
    ∑ K, μ.real (convexHull ℝ (Set.range (b K))) * simplexAverage (b K)
      (fun x => q K x * LinearMap.trace ℝ V (v' K x) + q' K x (v K x)) = 0 := by
  have hvc : ∀ K, ContinuousOn (v K) (convexHull ℝ (Set.range (b K))) := fun K x hx =>
    (hv K x hx).continuousWithinAt
  have hqc : ∀ K, ContinuousOn (q K) (convexHull ℝ (Set.range (b K))) := fun K x hx =>
    (hq K x hx).continuousWithinAt
  rw [← sum_divergence_eq_zero μ hb (v := fun K x => q K x • v K x)
    (v' := fun K x => q K x • v' K x + (q' K x).smulRight (v K x))
    (fun K x hx => (hq K x hx).smul (hv K x hx))
    (fun K => ((hqc K).smul (hv' K)).add (((StrongDual.smulRightL ℝ V V).continuous
      |>.comp_continuousOn (hq' K)).clm_apply (hvc K)))
    (fun K L i j h => simplexAverage_congr fun x hx => by
      rw [map_smul, map_smul, (hvq K L i j h x hx).1, (hvq K L i j h x hx).2])
    fun K i h => by
      rw [simplexAverage_congr (g := fun _ => (0 : ℝ)) fun x hx => by
        rw [map_smul, smul_eq_mul, hbd K i h x hx], simplexAverage_const]]
  refine sum_congr rfl fun K _ => congrArg _ (simplexAverage_congr fun x _ => ?_)
  have h3 : ((q K x • v' K x + (q' K x).smulRight (v K x) : V →L[ℝ] V) : V →ₗ[ℝ] V) =
      q K x • (v' K x : V →ₗ[ℝ] V) + (q' K x : V →ₗ[ℝ] ℝ).smulRight (v K x) := by
    ext w
    simp
  have := (b K).finiteDimensional
  rw [h3, map_add, map_smul, LinearMap.trace_smulRight, smul_eq_mul]
  rfl

/-- **Integration by parts on a mesh** for a scalar `q` and a field `v`, both piecewise `C¹`. -/
theorem sum_integral_mul_divergence [Fintype 𝒯] {𝓑 : Set (Set V)} (hb : IsConformingMesh b 𝓑)
    {v : 𝒯 → V → V} {v' : 𝒯 → V → V →L[ℝ] V} (hv : ∀ K, ∀ x ∈ convexHull ℝ (Set.range (b K)),
      HasFDerivWithinAt (v K) (v' K x) (convexHull ℝ (Set.range (b K))) x)
    (hv' : ∀ K, ContinuousOn (v' K) (convexHull ℝ (Set.range (b K))))
    {q : 𝒯 → V → ℝ} {q' : 𝒯 → V → V →L[ℝ] ℝ} (hq : ∀ K, ∀ x ∈ convexHull ℝ (Set.range (b K)),
      HasFDerivWithinAt (q K) (q' K x) (convexHull ℝ (Set.range (b K))) x)
    (hq' : ∀ K, ContinuousOn (q' K) (convexHull ℝ (Set.range (b K))))
    (hvq : ∀ K L i j, meshFace b K i = meshFace b L j → ∀ x ∈ convexHull ℝ (meshFace b K i),
      v K x = v L x ∧ q K x = q L x)
    (hbd : ∀ K i, meshFace b K i ∈ 𝓑 → ∀ x ∈ convexHull ℝ (meshFace b K i), v K x = 0) :
    ∑ K, μ.real (convexHull ℝ (Set.range (b K))) *
        simplexAverage (b K) (fun x => q K x * LinearMap.trace ℝ V (v' K x)) =
      -∑ K, μ.real (convexHull ℝ (Set.range (b K))) *
        simplexAverage (b K) fun x => q' K x (v K x) := by
  have hvc : ∀ K, ContinuousOn (v K) (convexHull ℝ (Set.range (b K))) := fun K x hx =>
    (hv K x hx).continuousWithinAt
  have hqc : ∀ K, ContinuousOn (q K) (convexHull ℝ (Set.range (b K))) := fun K x hx =>
    (hq K x hx).continuousWithinAt
  rw [eq_neg_iff_add_eq_zero, ← sum_add_distrib, ← sum_integral_divergence_smul μ hb hv hv' hq hq'
    (fun K L i j h x hx => ⟨(hvq K L i j h x hx).2, by rw [(hvq K L i j h x hx).1]⟩)
    fun K i h x hx => by rw [hbd K i h x hx, map_zero, mul_zero]]
  refine sum_congr rfl fun K _ => ?_
  have := (b K).finiteDimensional
  have h4 : ContinuousOn (fun x => q K x * LinearMap.trace ℝ V (v' K x))
      (convexHull ℝ (Set.range (b K))) := by
    refine (hqc K).fun_mul ?_
    simp only [trace_eq_sum_coord (b K) 0]
    exact continuousOn_finsetSum _ fun i _ =>
      ((b K).coord i).linear.continuous_of_finiteDimensional.comp_continuousOn
        ((hv' K).clm_apply continuousOn_const)
  have h5 : ContinuousOn (fun x => q' K x (v K x)) (convexHull ℝ (Set.range (b K))) :=
    (hq' K).clm_apply (hvc K)
  rw [simplexAverage_add h4 h5, mul_add]

end NumericalAnalysis
