/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Analysis.InnerProductSpace.FiniteDimensional
public import NumericalAnalysis.FiniteElement.BarycentricSplit
public import NumericalAnalysis.FiniteElement.StokesStability

/-!
# The inf-sup condition for the piecewise polynomials, on a given mesh

On every conforming and connected mesh the hypothesis `HasInfSup` of the stable pairs holds for the
piecewise polynomials of degree `k`, with a positive constant. Thus for one mesh the discrete
problems have no hypothesis left. That the constant does not depend on the size of the mesh is the
inf-sup condition of the continuous problem, and it is not proved here.

A pressure that is orthogonal to all the divergences is constant on each simplex, by the field
`bubble · ∂_w q · w`, and has one value on the two sides of a face, by the bubble of the face. Then
the constant exists because the space has finite dimension.

## Main definitions

* `IsFaceToFace`: two simplices meet in a common face, of any dimension.

## Main results

* `exists_hasInfSup`: the inf-sup condition.
* `exists_hasInfSup_splitMesh`: the same on the barycentric split of a mesh.

## References

* D. Boffi, F. Brezzi, M. Fortin, *Mixed finite element methods and applications*, §8.4-8.5
-/

@[expose] public section

open Finset MeasureTheory
open scoped InnerProductSpace Nat

namespace NumericalAnalysis

variable {n : ℕ} {𝒯 V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **The simplices meet face to face**: a vertex of `K` with a positive coordinate at a common
point is a vertex of `L`. -/
def IsFaceToFace (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) : Prop :=
  ∀ K L, ∀ x ∈ convexHull ℝ (Set.range (b K)), x ∈ convexHull ℝ (Set.range (b L)) →
    ∀ i, (b K).coord i x ≠ 0 → b K i ∈ Set.range (b L)

variable {b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V} {𝓑 : Set (Set V)}

/-- A face whose vertices belong to a simplex is a face of that simplex. -/
theorem exists_meshFace_eq {K M : 𝒯} {i : Fin (n + 2)}
    (h : ∀ k, b K (i.succAbove k) ∈ Set.range (b M)) : ∃ m, meshFace b M m = meshFace b K i := by
  choose σ hσ using h
  have hinj : Function.Injective σ := fun k l hkl => Fin.succAbove_right_injective
    ((b K).ind.injective (by rw [← hσ, ← hσ, hkl]))
  obtain ⟨m, hm⟩ : ∃ m, m ∉ Set.range σ := by
    by_contra! h1
    have h2 := Fintype.card_le_of_surjective σ h1
    simp at h2
  refine ⟨m, ?_⟩
  have h1 : Set.range σ = Set.range m.succAbove := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
    · rintro _ ⟨k, rfl⟩
      rw [Fin.range_succAbove]
      exact fun h2 => hm ⟨k, h2⟩
    · rw [Set.ncard_range_of_injective Fin.succAbove_right_injective,
        Set.ncard_range_of_injective hinj]
  change Set.range (b M ∘ m.succAbove) = Set.range (b K ∘ i.succAbove)
  rw [Set.range_comp, ← h1, ← Set.range_comp]
  exact congrArg Set.range (funext hσ)

/-- The bubble of a simplex is zero on the other ones. -/
theorem IsFaceToFace.bubble_eq_zero (hg : IsFaceToFace b) (hb : IsConformingMesh b 𝓑) {K M : 𝒯}
    (hKM : M ≠ K) {x : V} (hx : x ∈ convexHull ℝ (Set.range (b K)))
    (hx' : x ∈ convexHull ℝ (Set.range (b M))) : bubble (b K) x = 0 := by
  by_contra h
  have h1 : ∀ i, b K i ∈ Set.range (b M) := fun i =>
    hg K M x hx hx' i fun h2 => h (NumericalAnalysis.bubble_eq_zero h2)
  obtain ⟨m, hm⟩ := exists_meshFace_eq (i := 0) fun k => h1 (Fin.succAbove 0 k)
  obtain ⟨l, hl⟩ := h1 0
  have h2 : l = m := by
    by_contra h3
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq h3
    have h4 : b K 0 ∈ meshFace b K 0 := hm ▸ ⟨k, (congrArg (b M) hk).trans hl⟩
    have h5 := coord_eq_zero_of_mem_meshFace (subset_convexHull ℝ _ h4)
    rw [AffineBasis.coord_apply_eq] at h5
    exact one_ne_zero h5
  have h3 := hb.opposite K M 0 m (fun h4 => hKM (congrArg Prod.fst h4).symm) hm.symm
  rw [← h2, hl, AffineBasis.coord_apply_eq] at h3
  exact absurd h3 (by norm_num)

/-- The bubble of a face is zero on the simplices that do not have that face. -/
theorem IsFaceToFace.faceBubble_eq_zero (hg : IsFaceToFace b) {K M : 𝒯} {i : Fin (n + 2)}
    (h : ∀ m, meshFace b M m ≠ meshFace b K i) {x : V} (hx : x ∈ convexHull ℝ (Set.range (b K)))
    (hx' : x ∈ convexHull ℝ (Set.range (b M))) : faceBubble (b K) i x = 0 := by
  by_contra h1
  obtain ⟨m, hm⟩ := exists_meshFace_eq (K := K) (M := M) (i := i) fun k =>
    hg K M x hx hx' _ fun h2 => h1 (NumericalAnalysis.faceBubble_eq_zero (Fin.succAbove_ne i k) h2)
  exact h m hm

/-! ### One simplex -/

section Simplex

variable {b : AffineBasis (Fin (n + 2)) ℝ V}

/-- The points of a simplex with a coordinate equal to zero are in the face. -/
theorem mem_face_of_coord_eq_zero {i : Fin (n + 2)} {x : V} (hx : x ∈ convexHull ℝ (Set.range b))
    (h : b.coord i x = 0) : x ∈ convexHull ℝ (Set.range (b ∘ i.succAbove)) := by
  rw [b.convexHull_eq_nonneg_coord] at hx
  have h1 := b.sum_coord_apply_eq_one x
  have h2 := b.linear_combination_coord_eq_self x
  rw [Fin.sum_univ_succAbove _ i, h, zero_add] at h1
  rw [Fin.sum_univ_succAbove _ i, h, zero_smul, zero_add] at h2
  rw [← h2]
  exact (convex_convexHull ℝ _).sum_mem (fun l _ => hx _) h1
    fun l _ => subset_convexHull ℝ _ ⟨l, rfl⟩

/-- The integral of a derivative of a function that is zero on the other faces. -/
theorem simplexAverage_fderiv_apply [FiniteDimensional ℝ V] {g : V → ℝ} (hg : ContDiff ℝ 1 g)
    (i : Fin (n + 2)) (h : ∀ m ≠ i, ∀ x, b.coord m x = 0 → g x = 0) (w : V) :
    simplexAverage b (fun x => fderiv ℝ g x w) =
      -((n + 1) * (b.coord i).linear w * simplexAverage (b ∘ i.succAbove) g) := by
  have h1 := simplexAverage_trace_fderiv b (v := fun x => g x • w)
    (v' := fun x => (fderiv ℝ g x).smulRight w)
    (fun x _ => ((hg.differentiable one_ne_zero x).hasFDerivAt.smul_const w).hasFDerivWithinAt)
    ((StrongDual.smulRightL ℝ V V).flip w |>.continuous.comp
      (hg.continuous_fderiv one_ne_zero)).continuousOn
  have h2 : ∀ x, LinearMap.trace ℝ V ((fderiv ℝ g x).smulRight w : V →L[ℝ] V) =
      fderiv ℝ g x w := fun x => LinearMap.trace_smulRight (fderiv ℝ g x : V →ₗ[ℝ] ℝ) w
  simp only [h2] at h1
  rw [h1, sum_eq_single i]
  · have h3 := simplexAverage_smul (b ∘ i.succAbove) (-(b.coord i).linear w) g
    simp only [smul_eq_mul] at h3
    rw [show (fun x => -(b.coord i).linear (g x • w)) = fun x => -(b.coord i).linear w * g x from
      funext fun x => by rw [map_smul, smul_eq_mul]; ring, h3]
    push_cast
    ring
  · intro m _ hm
    refine (simplexAverage_congr (g := fun _ => (0 : ℝ)) fun x hx => ?_).trans
      (simplexAverage_const _ _)
    rw [h m hm x (coord_eq_zero_of_mem_meshFace (b := fun _ : Unit => b) (K := ()) hx), zero_smul,
      map_zero, neg_zero]
  · exact fun h3 => absurd (mem_univ i) h3

/-- The flux of the bubble of a face. -/
theorem simplexAverage_fderiv_faceBubble [FiniteDimensional ℝ V]
    (b : AffineBasis (Fin (n + 2)) ℝ V) (i : Fin (n + 2)) (w : V) :
    simplexAverage b (fun x => fderiv ℝ (faceBubble b i) x w) =
      -((n + 1) * (b.coord i).linear w * (n ! / (2 * n + 1)!)) := by
  rw [simplexAverage_fderiv_apply (contDiff_faceBubble b i) i
    (fun m hm x hx => faceBubble_eq_zero hm hx) w, simplexAverage_faceBubble]

/-- **A function is constant on a simplex** if its derivatives are zero where the bubble is not. -/
theorem eq_centroid_of_bubble_mul_fderiv [FiniteDimensional ℝ V] {q : V → ℝ} (hq : ContDiff ℝ 1 q)
    (h : ∀ x ∈ convexHull ℝ (Set.range b), ∀ w, bubble b x * fderiv ℝ q x w ^ 2 = 0) {x : V}
    (hx : x ∈ convexHull ℝ (Set.range b)) : q x = q (univ.centroid ℝ b) := by
  set z := univ.centroid ℝ b
  have hz0 : ∀ i, 0 < b.coord i z := fun i => by
    have h1 : b.coord i z = (univ.card : ℝ)⁻¹ :=
      b.coord_apply_centroid (mem_univ i)
    rw [h1, card_univ, Fintype.card_fin]
    positivity
  have hz : z ∈ convexHull ℝ (Set.range b) := by
    rw [b.convexHull_eq_nonneg_coord]
    exact fun i => (hz0 i).le
  have hxc : ∀ i, 0 ≤ b.coord i x := by
    rw [b.convexHull_eq_nonneg_coord] at hx
    exact hx
  have h1 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      q (AffineMap.lineMap z x t) = q (AffineMap.lineMap z x (0 : ℝ)) := by
    refine constant_of_has_deriv_right_zero
      (hq.continuous.comp AffineMap.lineMap_continuous).continuousOn fun t ht => ?_
    have hm : AffineMap.lineMap z x t ∈ convexHull ℝ (Set.range b) :=
      (convex_convexHull ℝ _).lineMap_mem hz hx ⟨ht.1, ht.2.le⟩
    have hb : bubble b (AffineMap.lineMap z x t) ≠ 0 := prod_ne_zero_iff.2 fun i _ => by
      rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul]
      have h2 := hz0 i
      have h3 := mul_nonneg ht.1 (hxc i)
      have h4 := mul_pos (sub_pos.2 ht.2) h2
      exact (by nlinarith : (0 : ℝ) < _).ne'
    have h2 := pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 (h _ hm (x - z))).resolve_left hb)
    have h3 := (hq.differentiable one_ne_zero (AffineMap.lineMap z x t)).hasFDerivAt
      |>.comp_hasDerivAt t (AffineMap.hasDerivAt_lineMap (a := z) (b := x))
    rw [h2] at h3
    exact h3.hasDerivWithinAt
  have h2 := h1 1 ⟨zero_le_one, le_rfl⟩
  rwa [AffineMap.lineMap_apply_one, AffineMap.lineMap_apply_zero] at h2

end Simplex

/-! ### The orthogonal of the divergences -/

section Kernel

variable [Fintype 𝒯] [FiniteDimensional ℝ V] [MeasurableSpace V] {μ : Measure V}
  {q : 𝒯 → V → ℝ}

/-- The pressure `q` is orthogonal to the divergences of all the velocities. -/
def IsOrthogonalToDivergence (μ : Measure V) (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V)
    (𝓑 : Set (Set V)) (q : 𝒯 → V → ℝ) : Prop :=
  ∀ (u : V → V) (u' : 𝒯 → V → V →L[ℝ] V), IsPiecewiseC1 b u u' →
    (∀ F ∈ 𝓑, ∀ x ∈ convexHull ℝ F, u x = 0) →
    ∑ K, μ.real (convexHull ℝ (Set.range (b K))) *
      simplexAverage (b K) (fun x => q K x * LinearMap.trace ℝ V (u' K x)) = 0

variable [BorelSpace V] [μ.IsAddHaarMeasure]

omit [BorelSpace V] in
/-- **It is constant on each simplex**. -/
theorem IsOrthogonalToDivergence.eq_centroid (h : IsOrthogonalToDivergence μ b 𝓑 q)
    (hb : IsConformingMesh b 𝓑) (hg : IsFaceToFace b) (h𝓑 : ∀ F ∈ 𝓑, ∃ K i, F = meshFace b K i)
    (hq : ∀ K, ContDiff ℝ 2 (q K)) (K : 𝒯) {x : V} (hx : x ∈ convexHull ℝ (Set.range (b K))) :
    q K x = q K (univ.centroid ℝ (b K)) := by
  classical
  refine eq_centroid_of_bubble_mul_fderiv ((hq K).of_le one_le_two) (fun x hx w => ?_) hx
  set g : V → ℝ := fun x => bubble (b K) x * fderiv ℝ (q K) x w
  have hB : ContDiff ℝ 1 (bubble (b K)) := contDiff_prod fun i _ => contDiff_affineMap _
  have hg1 : ContDiff ℝ 1 g := hB.mul (((hq K).fderiv_right (m := 1) le_rfl).clm_apply
    contDiff_const)
  -- the velocity is `g w` on `K`, and zero elsewhere
  have hu : ∀ M ≠ K, ∀ x ∈ convexHull ℝ (Set.range (b M)),
      x ∈ convexHull ℝ (Set.range (b K)) → g x = 0 := fun M hM x hx hx' => by
    simp only [g]
    rw [hg.bubble_eq_zero hb hM hx' hx, zero_mul]
  have h1 := h (fun x => if x ∈ convexHull ℝ (Set.range (b K)) then g x • w else 0)
    (fun M x => if M = K then (fderiv ℝ g x).smulRight w else 0) ⟨fun M y hy => ?_, fun M => ?_⟩
    fun F hF y hy => ?_
  · rw [Fintype.sum_eq_single K fun M hM => by
      simp only [ite_eq_right hM]
      refine mul_eq_zero_of_right _ ((simplexAverage_congr (g := fun _ => (0 : ℝ))
        fun x _ => ?_).trans (simplexAverage_const _ _))
      exact mul_eq_zero_of_right _ (map_zero (LinearMap.trace ℝ V))] at h1
    simp only [ite_true] at h1
    have h2 := (mul_eq_zero.1 h1).resolve_left (measureReal_convexHull_pos μ (b K)).ne'
    have h3 : ∀ x, LinearMap.trace ℝ V ((fderiv ℝ g x).smulRight w : V →L[ℝ] V) =
        fderiv ℝ g x w := fun x => LinearMap.trace_smulRight (fderiv ℝ g x : V →ₗ[ℝ] ℝ) w
    simp only [h3] at h2
    -- integration by parts on `K`
    have hqd := ((hq K).of_le one_le_two).differentiable (n := 1) one_ne_zero
    have h4 := simplexAverage_fderiv_apply (b := b K) (((hq K).of_le one_le_two).mul hg1) 0
      (fun m _ x hx => by
        simp only [g]
        rw [NumericalAnalysis.bubble_eq_zero hx, zero_mul, mul_zero]) w
    have h6 : simplexAverage (b K ∘ Fin.succAbove 0) (fun x => q K x * g x) = 0 :=
      (simplexAverage_congr (g := fun _ => (0 : ℝ)) fun x hx => by
        simp only [g]
        rw [NumericalAnalysis.bubble_eq_zero (coord_eq_zero_of_mem_meshFace (b := b) hx), zero_mul,
          mul_zero]).trans (simplexAverage_const _ _)
    rw [h6, mul_zero, neg_zero] at h4
    have h5 : ∀ x, fderiv ℝ (fun x => q K x * g x) x w = q K x * fderiv ℝ g x w +
        bubble (b K) x * fderiv ℝ (q K) x w ^ 2 := fun x => by
      rw [fderiv_fun_mul (hqd x) (hg1.differentiable one_ne_zero x)]
      change q K x * fderiv ℝ g x w + bubble (b K) x * fderiv ℝ (q K) x w * fderiv ℝ (q K) x w = _
      ring
    have hc1 : Continuous fun x => q K x * fderiv ℝ g x w :=
      (hq K).continuous.mul ((hg1.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    have hc2 : Continuous fun x => bubble (b K) x * fderiv ℝ (q K) x w ^ 2 :=
      hB.continuous.mul ((((hq K).continuous_fderiv two_ne_zero).clm_apply continuous_const).pow 2)
    simp only [h5] at h4
    rw [simplexAverage_add hc1.continuousOn hc2.continuousOn, h2, zero_add] at h4
    refine eq_zero_of_simplexAverage_eq_zero hc2.continuousOn (fun y hy => ?_) h4 hx
    rw [(b K).convexHull_eq_nonneg_coord] at hy
    exact mul_nonneg (prod_nonneg fun i _ => hy i) (sq_nonneg _)
  · by_cases hM : M = K
    · subst hM
      simp only [ite_true]
      exact (((hg1.differentiable one_ne_zero y).hasFDerivAt.smul_const
        w).hasFDerivWithinAt).congr (fun y hy => ite_eq_left hy) (ite_eq_left hy)
    · simp only [ite_eq_right hM]
      have h2 : ∀ y ∈ convexHull ℝ (Set.range (b M)),
          (if y ∈ convexHull ℝ (Set.range (b K)) then g y • w else 0) = 0 := fun y hy => by
        split_ifs with h3
        · rw [hu M hM y hy h3, zero_smul]
        · rfl
      exact (hasFDerivWithinAt_const (0 : V) _ _).congr h2 (h2 y hy)
  · by_cases hM : M = K
    · simp only [ite_eq_left hM]
      exact ((StrongDual.smulRightL ℝ V V).flip w |>.continuous.comp
        (hg1.continuous_fderiv one_ne_zero)).continuousOn
    · simp only [ite_eq_right hM]
      exact continuousOn_const
  · obtain ⟨M, m, rfl⟩ := h𝓑 F hF
    split_ifs with h2
    · by_cases hM : M = K
      · subst hM
        simp only [g]
        rw [NumericalAnalysis.bubble_eq_zero (coord_eq_zero_of_mem_meshFace hy), zero_mul,
          zero_smul]
      · rw [hu M hM y (convexHull_mono (Set.range_comp_subset_range _ _) hy) h2, zero_smul]
    · rfl

/-- **It has one value on the two sides of a face** that is not on the boundary. -/
theorem IsOrthogonalToDivergence.eq_of_adj (h : IsOrthogonalToDivergence μ b 𝓑 q)
    (hb : IsConformingMesh b 𝓑) (hg : IsFaceToFace b) (h𝓑 : ∀ F ∈ 𝓑, ∃ K i, F = meshFace b K i)
    {c : 𝒯 → ℝ} (hc : ∀ K, ∀ x ∈ convexHull ℝ (Set.range (b K)), q K x = c K) {K L : 𝒯}
    {i j : Fin (n + 2)} (hKL : K ≠ L) (hf : meshFace b K i = meshFace b L j)
    (hi : meshFace b K i ∉ 𝓑) : c K = c L := by
  classical
  have hne : (K, i) ≠ (L, j) := fun h1 => hKL (congrArg Prod.fst h1)
  obtain ⟨k, hk⟩ := exists_ne i
  -- a direction that crosses the face
  obtain ⟨w, hw⟩ : ∃ w, ((b K).coord i).linear w ≠ 0 := by
    refine ⟨b K i - b K k, ?_⟩
    rw [coord_linear_sub, AffineBasis.coord_apply_eq, AffineBasis.coord_apply_ne _ hk.symm]
    norm_num
  -- the other simplices do not have this face
  have hM : ∀ M ≠ K, M ≠ L → ∀ m, meshFace b M m ≠ meshFace b K i := fun M hMK hML m h1 => by
    obtain ⟨p, -, hp⟩ := hb.existsUnique K i hi
    have h2 := hp (M, m) ⟨fun h3 => hMK (congrArg Prod.fst h3), h1⟩
    have h3 := hp (L, j) ⟨hne.symm, hf.symm⟩
    exact hML (congrArg Prod.fst (h2.trans h3.symm))
  have hsub : ∀ M m, convexHull ℝ (meshFace b M m) ⊆ convexHull ℝ (Set.range (b M)) := fun M m =>
    convexHull_mono (Set.range_comp_subset_range _ _)
  -- at the common points of `K` and `L` the two bubbles are equal
  have hcom : ∀ x ∈ convexHull ℝ (Set.range (b K)), x ∈ convexHull ℝ (Set.range (b L)) →
      faceBubble (b K) i x = faceBubble (b L) j x := fun x hx hx' => by
    have h1 : (b K).coord i x = 0 := by
      refine le_antisymm ?_ ?_
      · refine convexHull_min (s := Set.range (b L)) (t := {y | (b K).coord i y ≤ 0}) ?_
          ((convex_Iic (0 : ℝ)).affine_preimage ((b K).coord i)) hx'
        rintro _ ⟨m, rfl⟩
        by_cases hm : m = j
        · subst hm
          exact (hb.opposite K L i m hne hf).le
        · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hm
          have h2 : b L (j.succAbove l) ∈ meshFace b K i := hf ▸ ⟨l, rfl⟩
          exact (coord_eq_zero_of_mem_meshFace (subset_convexHull ℝ _ h2)).le
      · rw [(b K).convexHull_eq_nonneg_coord] at hx
        exact hx i
    exact faceBubble_eq_of_face_eq hf (mem_face_of_coord_eq_zero hx h1)
  -- the velocity is the bubble of the face, in the direction `w`
  set g : 𝒯 → V → ℝ := fun M =>
    if M = K then faceBubble (b K) i else if M = L then faceBubble (b L) j else 0
  have hgK : g K = faceBubble (b K) i := ite_eq_left rfl
  have hgL : g L = faceBubble (b L) j := (ite_eq_right hKL.symm).trans (ite_eq_left rfl)
  have hg0 : ∀ M, M ≠ K → M ≠ L → g M = 0 := fun M h1 h2 =>
    (ite_eq_right h1).trans (ite_eq_right h2)
  have hg1 : ∀ M, ContDiff ℝ 1 (g M) := fun M => by
    by_cases h1 : M = K
    · rw [h1, hgK]
      exact contDiff_faceBubble _ _
    · by_cases h2 : M = L
      · rw [h2, hgL]
        exact contDiff_faceBubble _ _
      · rw [hg0 M h1 h2]
        exact contDiff_const
  set u : V → V := fun x => if x ∈ convexHull ℝ (Set.range (b K)) then faceBubble (b K) i x • w else
    if x ∈ convexHull ℝ (Set.range (b L)) then faceBubble (b L) j x • w else 0
  have hu : ∀ M, ∀ x ∈ convexHull ℝ (Set.range (b M)), u x = g M x • w := fun M x hx => by
    by_cases h1 : M = K
    · subst h1
      rw [hgK]
      exact ite_eq_left hx
    · by_cases h2 : M = L
      · subst h2
        rw [hgL]
        by_cases h3 : x ∈ convexHull ℝ (Set.range (b K))
        · rw [← hcom x h3 hx]
          exact ite_eq_left h3
        · exact (ite_eq_right h3).trans (ite_eq_left hx)
      · rw [hg0 M h1 h2, Pi.zero_apply, zero_smul]
        simp only [u]
        split_ifs with h3 h4
        · rw [hg.faceBubble_eq_zero (hM M h1 h2) h3 hx, zero_smul]
        · rw [hg.faceBubble_eq_zero (fun m => hf ▸ hM M h1 h2 m) h4 hx, zero_smul]
        · rfl
  have h1 := h u (fun M x => (fderiv ℝ (g M) x).smulRight w) ⟨fun M x hx => ?_, fun M => ?_⟩
    fun F hF x hx => ?_
  · have h2 : ∀ M, simplexAverage (b M) (fun x => q M x *
        LinearMap.trace ℝ V ((fderiv ℝ (g M) x).smulRight w : V →L[ℝ] V)) =
          c M * simplexAverage (b M) fun x => fderiv ℝ (g M) x w := fun M => by
      rw [← smul_eq_mul, ← simplexAverage_smul]
      refine simplexAverage_congr fun x hx => ?_
      rw [hc M x hx, smul_eq_mul]
      exact congrArg _ (LinearMap.trace_smulRight (fderiv ℝ (g M) x : V →ₗ[ℝ] ℝ) w)
    simp only [h2] at h1
    rw [Fintype.sum_eq_add K L hKL fun M hM' => by
        rw [hg0 M hM'.1 hM'.2, fderiv_zero]
        exact mul_eq_zero_of_right _ (mul_eq_zero_of_right _ (simplexAverage_const (b M) (0 : ℝ))),
      hgK, hgL, simplexAverage_fderiv_faceBubble, simplexAverage_fderiv_faceBubble] at h1
    have h3 := hb.volume_mul_coord μ hne hf w
    have h4 := measureReal_convexHull_pos μ (b K)
    have h5 : (0 : ℝ) < n ! / (2 * n + 1)! := by positivity
    have h6 : μ.real (convexHull ℝ (Set.range (b K))) * ((b K).coord i).linear w * ((n : ℝ) + 1) *
        (n ! / (2 * n + 1)!) * (c L - c K) = 0 := by
      linear_combination h1 + c L * ((n : ℝ) + 1) * (n ! / (2 * n + 1)!) * h3
    have h7 := (mul_eq_zero.1 h6).resolve_left (by positivity)
    linarith
  · have h2 := ((hg1 M).differentiable one_ne_zero x).hasFDerivAt.smul_const w
    exact h2.hasFDerivWithinAt.congr (hu M) (hu M x hx)
  · exact ((StrongDual.smulRightL ℝ V V).flip w |>.continuous.comp
      ((hg1 M).continuous_fderiv one_ne_zero)).continuousOn
  · obtain ⟨M, m, rfl⟩ := h𝓑 F hF
    rw [hu M x (hsub M m hx)]
    have h2 := coord_eq_zero_of_mem_meshFace hx
    by_cases h3 : M = K
    · subst h3
      rw [hgK, NumericalAnalysis.faceBubble_eq_zero (fun h4 : m = i => hi (h4 ▸ hF)) h2, zero_smul]
    · by_cases h4 : M = L
      · subst h4
        rw [hgL, NumericalAnalysis.faceBubble_eq_zero (fun h5 : m = j => hi (hf ▸ h5 ▸ hF)) h2,
          zero_smul]
      · rw [hg0 M h3 h4, Pi.zero_apply, zero_smul]

/-- **Only the constants are orthogonal to the divergences**, on a connected mesh. -/
theorem IsOrthogonalToDivergence.exists_eq [Nonempty 𝒯] (h : IsOrthogonalToDivergence μ b 𝓑 q)
    (hb : IsConformingMesh b 𝓑) (hg : IsFaceToFace b) (h𝓑 : ∀ F ∈ 𝓑, ∃ K i, F = meshFace b K i)
    (hs : ∀ K L i j, (K, i) ≠ (L, j) → meshFace b K i = meshFace b L j → meshFace b K i ∉ 𝓑)
    (hc : (faceGraph b).Preconnected) (hq : ∀ K, ContDiff ℝ 2 (q K)) :
    ∃ c, ∀ K, ∀ x ∈ convexHull ℝ (Set.range (b K)), q K x = c := by
  have h1 : ∀ K, ∀ x ∈ convexHull ℝ (Set.range (b K)), q K x = q K (univ.centroid ℝ (b K)) :=
    fun K _ hx => h.eq_centroid hb hg h𝓑 hq K hx
  have h2 : ∀ K L, (faceGraph b).Reachable K L →
      q K (univ.centroid ℝ (b K)) = q L (univ.centroid ℝ (b L)) := fun K L h3 => by
    obtain ⟨p⟩ := h3
    induction p with
    | nil => rfl
    | cons hadj _ ih =>
      obtain ⟨hKL, i, j, hij⟩ := hadj
      exact (h.eq_of_adj hb hg h𝓑 h1 hKL hij
        (hs _ _ i j (fun h4 => hKL (congrArg Prod.fst h4)) hij)).trans ih
  inhabit 𝒯
  exact ⟨_, fun K x hx => (h1 K x hx).trans (h2 K default (hc K default))⟩

end Kernel

/-! ### The constant -/

instance finiteDimensional_brokenPoly [Finite 𝒯] (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) (k : ℕ) :
    FiniteDimensional ℝ (brokenPoly b k) := by
  let E : brokenPoly b k →ₗ[ℝ] (K : 𝒯) → polySimplex (b K) k :=
    { toFun q K := ⟨_, q.property K⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  exact FiniteDimensional.of_injective E fun q r h => Subtype.ext (Subtype.ext (funext fun K =>
    congrArg Subtype.val (congrFun h K)))

/-- **The inf-sup condition holds on every conforming and connected mesh**, for the piecewise
polynomials of degree `k`, with a constant that depends on the mesh. -/
theorem exists_hasInfSup [Fintype 𝒯] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (μ : Measure V) [μ.IsAddHaarMeasure] (hb : IsConformingMesh b 𝓑) (hg : IsFaceToFace b)
    (h𝓑 : ∀ F ∈ 𝓑, ∃ K i, F = meshFace b K i)
    (hs : ∀ K L i j, (K, i) ≠ (L, j) → meshFace b K i = meshFace b L j → meshFace b K i ∉ 𝓑)
    (hc : (faceGraph b).Preconnected) (k : ℕ) :
    ∃ β > 0, HasInfSup μ b 𝓑 (brokenPoly b k) β := by
  set o := stdOrthonormalBasis ℝ V
  -- the pressures, and the velocities with their derivatives
  let 𝓜 := brokenPoly b k ⊓ LinearMap.ker (BrokenL2.integral μ)
  let A : Submodule ℝ ((V → V) × brokenContinuous b (V →L[ℝ] V)) :=
    { carrier := {a | IsPiecewiseC1 b a.1 a.2.val ∧ ∀ F ∈ 𝓑, ∀ x ∈ convexHull ℝ F, a.1 x = 0}
      add_mem' := fun h h' => ⟨⟨fun K x hx => (h.1.hasFDerivWithinAt K x hx).add
        (h'.1.hasFDerivWithinAt K x hx), fun K => (h.1.continuousOn K).add (h'.1.continuousOn K)⟩,
        fun F hF x hx => (congrArg₂ (· + ·) (h.2 F hF x hx) (h'.2 F hF x hx)).trans (add_zero 0)⟩
      zero_mem' := ⟨⟨fun _ _ _ => hasFDerivWithinAt_const _ _ _, fun _ => continuousOn_const⟩,
        fun _ _ _ _ => rfl⟩
      smul_mem' := fun r _ h => ⟨⟨fun K x hx => (h.1.hasFDerivWithinAt K x hx).const_smul r,
        fun K => (h.1.continuousOn K).const_smul r⟩,
        fun F hF x hx => (congrArg (r • ·) (h.2 F hF x hx)).trans (smul_zero r)⟩ }
  let P : 𝓜 →ₗ[ℝ] BrokenL2 μ b ℝ := 𝓜.subtype
  let D : A →ₗ[ℝ] BrokenL2 μ b ℝ := divOp μ b ∘ₗ LinearMap.snd ℝ _ _ ∘ₗ A.subtype
  let B : A →ₗ[ℝ] BrokenL2 μ b (PiLp 2 fun _ => V) := gradOp μ b o 1 ∘ₗ LinearMap.snd ℝ _ _ ∘ₗ
    A.subtype
  have hfin : FiniteDimensional ℝ 𝓜 := Submodule.finiteDimensional_inf_left _ _
  -- a pressure orthogonal to the divergences is zero
  have hker : ∀ q : 𝓜, (∀ a, ⟪P q, D a⟫_ℝ = 0) → ‖P q‖ = 0 := fun q hq => by
    rcases isEmpty_or_nonempty 𝒯 with h𝒯 | h𝒯
    · exact pow_eq_zero_iff two_ne_zero |>.1
        ((BrokenL2.norm_sq_eq (P q)).trans (Fintype.sum_empty _))
    have h1 : IsOrthogonalToDivergence μ b 𝓑 q.val.val := fun u u' hu hu0 =>
      (sum_congr rfl fun K _ => congrArg _ (simplexAverage_congr fun x _ => mul_comm _ _)).trans
        (hq ⟨(u, ⟨u', hu.continuousOn⟩), hu, hu0⟩)
    obtain ⟨c, h2⟩ := h1.exists_eq hb hg h𝓑 hs hc fun K =>
      contDiff_of_mem_polySimplex (q.property.1 K)
    have h3 : c * ∑ K, μ.real (convexHull ℝ (Set.range (b K))) = 0 := by
      have h4 : ∑ K, μ.real (convexHull ℝ (Set.range (b K))) *
          simplexAverage (b K) (q.val.val K) = 0 := q.property.2
      rw [← h4, mul_sum]
      refine sum_congr rfl fun K _ => ?_
      rw [simplexAverage_congr (h2 K), simplexAverage_const, mul_comm]
    have h4 : 0 < ∑ K, μ.real (convexHull ℝ (Set.range (b K))) :=
      sum_pos (fun K _ => measureReal_convexHull_pos μ (b K)) univ_nonempty
    have h5 := (mul_eq_zero.1 h3).resolve_right h4.ne'
    refine pow_eq_zero_iff two_ne_zero |>.1 ((BrokenL2.norm_sq_eq (P q)).trans
      (sum_eq_zero fun K _ => mul_eq_zero_of_right _ ?_))
    refine (simplexAverage_congr (g := fun _ => (0 : ℝ)) fun x hx => ?_).trans
      (simplexAverage_const _ _)
    change ‖q.val.val K x‖ ^ 2 = 0
    rw [h2 K x hx, h5, norm_zero, zero_pow two_ne_zero]
  obtain ⟨C, hC, h⟩ := exists_forall_inner_eq_norm_sq P D B hker
  refine ⟨C⁻¹, inv_pos.2 hC, fun q hq hq0 => ?_⟩
  set q' : 𝓜 := ⟨q, hq, hq0⟩
  obtain ⟨⟨⟨u, u'⟩, h1, h2⟩, h5, h6⟩ := h q'
  have h4 : ‖P q'‖ ^ 2 = ∑ K, μ.real (convexHull ℝ (Set.range (b K))) *
      simplexAverage (b K) fun x => q.val K x ^ 2 := by
    rw [BrokenL2.norm_sq_eq]
    exact sum_congr rfl fun K _ => congrArg _ (simplexAverage_congr fun x _ => sq_abs _)
  refine ⟨u, u'.val, h1, h2, ?_, ?_⟩
  · exact h5.trans h4
  · have h3 : ∑ K, μ.real (convexHull ℝ (Set.range (b K))) *
        simplexAverage (b K) (fun x => ‖u'.val K x‖ ^ 2) ≤ ‖gradOp μ b o 1 u'‖ ^ 2 := by
      rw [norm_gradOp zero_le_one, Real.sqrt_one, one_mul, gradNorm_sq]
      refine sum_le_sum fun K _ => mul_le_mul_of_nonneg_left (simplexAverage_mono
        ((h1.continuousOn K).norm.pow 2) (continuousOn_finsetSum _ fun i _ =>
          ((h1.continuousOn K).clm_apply continuousOn_const).norm.pow 2)
        fun x _ => norm_sq_le_sum_norm_sq o _) measureReal_nonneg
    rw [← h4, inv_pow, inv_mul_le_iff₀ (by positivity), ← mul_pow]
    exact h3.trans (pow_le_pow_left₀ (norm_nonneg _) h6 2)

section Split

variable {n : ℕ} {𝒯 V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V} {𝓑 : Set (Set V)}

/-- The simplices of the split of `K` are neighbours. -/
theorem faceGraph_splitMesh_adj (K : 𝒯) {i j : Fin (n + 2)} (h : i ≠ j) :
    (faceGraph (splitMesh b)).Adj (K, i) (K, j) :=
  ⟨fun h1 => h (congrArg Prod.snd h1), j, i, by
    rw [meshFace_splitMesh_of_ne h.symm, meshFace_splitMesh_of_ne h, Set.pair_comm]⟩

/-- **The split of a connected mesh is connected**. -/
theorem preconnected_faceGraph_splitMesh (hc : (faceGraph b).Preconnected) :
    (faceGraph (splitMesh b)).Preconnected := by
  have h1 (K : 𝒯) (i j : Fin (n + 2)) : (faceGraph (splitMesh b)).Reachable (K, i) (K, j) := by
    by_cases h : i = j
    · rw [h]
    · exact (faceGraph_splitMesh_adj K h).reachable
  rintro ⟨K, i⟩ ⟨L, l⟩
  obtain ⟨w⟩ := hc K L
  induction w generalizing i with
  | nil => exact h1 _ i l
  | @cons K M L h _ ih =>
    obtain ⟨hne, k, m, h2⟩ := h
    refine (h1 K i k).trans (SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable ?_) (ih m))
    refine ⟨fun h3 => hne (congrArg Prod.fst h3), k, m, ?_⟩
    rw [meshFace_splitMesh_self, meshFace_splitMesh_self, h2]

/-- A point of two simplices `K` and `L` is on the face `i` of `K`, if it is in the simplex `i` of
the split of `K`. -/
theorem IsFaceToFace.coord_eq_zero_of_mem_split (hg : IsFaceToFace b) {K L : 𝒯}
    (hz : univ.centroid ℝ (b K) ∉ convexHull ℝ (Set.range (b L))) {i : Fin (n + 2)} {x : V}
    (hx : x ∈ convexHull ℝ (Set.range (splitBasis (b K) i)))
    (hxL : x ∈ convexHull ℝ (Set.range (b L))) : (b K).coord i x = 0 := by
  have hxK := convexHull_splitBasis_subset (b K) i hx
  rw [mem_convexHull_splitBasis] at hx
  by_contra h
  refine hz (convexHull_mono ?_ (splitBasis_self (b K) i ▸ splitBasis_mem_convexHull (b K) i i))
  rintro _ ⟨m, rfl⟩
  exact hg K L x hxK hxL m ((lt_of_le_of_ne hx.1 (Ne.symm h)).trans_le (hx.2 m)).ne'

/-- **The simplices of the split meet face to face**. -/
theorem IsFaceToFace.split (hg : IsFaceToFace b)
    (hz : ∀ K L, K ≠ L → univ.centroid ℝ (b K) ∉ convexHull ℝ (Set.range (b L))) :
    IsFaceToFace (splitMesh b) := by
  rintro ⟨K, i⟩ ⟨L, l⟩ x hx hy j hj
  change x ∈ convexHull ℝ (Set.range (splitBasis (b K) i)) at hx
  change x ∈ convexHull ℝ (Set.range (splitBasis (b L) l)) at hy
  change (splitBasis (b K) i).coord j x ≠ 0 at hj
  change splitBasis (b K) i j ∈ Set.range (splitBasis (b L) l)
  have hxK := convexHull_splitBasis_subset (b K) i hx
  have hxL := convexHull_splitBasis_subset (b L) l hy
  by_cases hKL : K = L
  · subst hKL
    rw [mem_convexHull_splitBasis] at hx hy
    by_cases hji : j = i
    · subst hji
      exact ⟨l, by rw [splitBasis_self, splitBasis_self]⟩
    · rw [coord_splitBasis_of_ne _ hji] at hj
      have hjl : j ≠ l := by
        rintro rfl
        exact hj (sub_eq_zero.2 (le_antisymm (hy.2 i) (hx.2 j)))
      exact ⟨j, by rw [splitBasis_of_ne _ hjl, splitBasis_of_ne _ hji]⟩
  · have h0 := hg.coord_eq_zero_of_mem_split (hz K L hKL) hx hxL
    rw [mem_convexHull_splitBasis] at hx
    have hji : j ≠ i := by
      rintro rfl
      exact hj (by rw [coord_splitBasis_self, h0, mul_zero])
    rw [coord_splitBasis_of_ne _ hji, h0, sub_zero] at hj
    obtain ⟨m, hm⟩ := hg K L x hxK hxL j hj
    have hml : m ≠ l := by
      rintro rfl
      have h2 := hg.coord_eq_zero_of_mem_split (hz L K (Ne.symm hKL)) hy hxK
      have h3 : (b L).coord m x = ∑ k, (b K).coord k x * (b L).coord m (b K k) :=
        affine_apply_eq_sum (b K) ((b L).coord m) x
      have h4 : ∀ k ∈ univ, 0 ≤ (b K).coord k x * (b L).coord m (b K k) := fun k _ => by
        by_cases hk : (b K).coord k x = 0
        · rw [hk, zero_mul]
        · obtain ⟨r, hr⟩ := hg K L x hxK hxL k hk
          rw [← hr, AffineBasis.coord_apply]
          exact mul_nonneg (hx.1.trans (hx.2 k)) (by split_ifs <;> norm_num)
      rw [h2] at h3
      have h5 := (sum_eq_zero_iff_of_nonneg h4).1 h3.symm j (mem_univ j)
      rw [← hm, AffineBasis.coord_apply_eq, mul_one] at h5
      exact hj h5
    exact ⟨m, by rw [splitBasis_of_ne _ hml, splitBasis_of_ne _ hji, hm]⟩

variable [Fintype 𝒯] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (μ : Measure V)
  [μ.IsAddHaarMeasure]

/-- **The inf-sup condition on the split** of a mesh. -/
theorem exists_hasInfSup_splitMesh (hb : IsConformingMesh b 𝓑) (hg : IsFaceToFace b)
    (h𝓑 : ∀ F ∈ 𝓑, ∃ K i, F = meshFace b K i)
    (hs : ∀ K L i j, (K, i) ≠ (L, j) → meshFace b K i = meshFace b L j → meshFace b K i ∉ 𝓑)
    (hz : ∀ K L, K ≠ L → univ.centroid ℝ (b K) ∉ convexHull ℝ (Set.range (b L)))
    (hc : (faceGraph b).Preconnected) (k : ℕ) :
    ∃ β > 0, HasInfSup μ (splitMesh b) 𝓑 (brokenPoly (splitMesh b) k) β := by
  refine exists_hasInfSup μ (hb.split hz) (hg.split hz) (fun F hF => ?_) ?_
    (preconnected_faceGraph_splitMesh hc) k
  · obtain ⟨K, i, h⟩ := h𝓑 F hF
    exact ⟨(K, i), i, by rw [meshFace_splitMesh_self, h]⟩
  · rintro ⟨K, i⟩ ⟨L, l⟩ j m hne h h1
    rcases meshFace_splitMesh_eq hz hne h with ⟨rfl, rfl, h2, h3⟩ | ⟨h2, -, -, -⟩
    · rw [meshFace_splitMesh_self] at h1
      exact hs K L _ _ h3 h2 h1
    · obtain ⟨M, r, h3⟩ := h𝓑 _ h1
      have h4 : univ.centroid ℝ (b K) ∈ meshFace b M r := by
        rw [← h3, meshFace_splitMesh_of_ne h2]
        exact Set.mem_insert _ _
      have h5 : meshFace b M r ⊆ Set.range (b M) := Set.range_comp_subset_range _ _
      by_cases h6 : K = M
      · exact centroid_notMem_range (b := b K) (by rw [h6] at h4 ⊢; exact h5 h4)
      · exact hz K M h6 (subset_convexHull ℝ _ (h5 h4))

end Split

end NumericalAnalysis
