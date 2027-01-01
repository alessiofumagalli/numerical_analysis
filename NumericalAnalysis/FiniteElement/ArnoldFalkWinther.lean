/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FiniteElement.FaceStress
public import NumericalAnalysis.FiniteElement.PolynomialStress
public import NumericalAnalysis.FiniteElement.ScottVogelius

/-!
# The element of Arnold, Falk and Winther in any dimension

Stresses with linear rows, piecewise constant displacements and piecewise constant rotations. The
velocity of the continuous problem is replaced by its quasi-interpolant, and the fluxes of the
difference through the faces give the stresses `faceStress`, that correct the mean of the
skew-symmetric part on each simplex.

## Main results

* `coord_rowL_faceStress_eq`: the normal components are continuous on the mesh.
* `exists_afwStress`: a stress without divergence, with the skew-symmetric part of a given pressure.
* `afw_inf_sup`: the inf-sup condition for the rotations.
* `isStableStress_afw`: **the stability**, with constants that do not depend on `l`.
-/

@[expose] public section

open Finset MeasureTheory
open scoped InnerProductSpace

namespace NumericalAnalysis

variable {n : ℕ} {𝒯 κ V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Fintype κ] {o : OrthonormalBasis κ ℝ V}
  {b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V} {Ω : V →L[ℝ] V}

/-! ### Continuity of the normal components -/

/-- **The normal components of the stresses of the faces are continuous**, if the numbers of a
common face are proportional as the gradients of its coordinates. -/
theorem coord_rowL_faceStress_eq (hΩ : ContinuousLinearMap.adjoint Ω = -Ω) {K L : 𝒯}
    {i j : Fin (n + 2)} {m m' : Fin (n + 2) → ℝ} (h : meshFace b K i = meshFace b L j)
    (hm : m' j = (b L).coord j (b K i) * m i) (e : V) {x : V}
    (hx : x ∈ convexHull ℝ (meshFace b K i)) :
    ((b K).coord i).linear (rowL e (faceStress (b K) Ω m x)) =
      ((b K).coord i).linear (rowL e (faceStress (b L) Ω m' x)) := by
  let ℓ : (V →L[ℝ] V) →ᵃ[ℝ] ℝ := (((b K).coord i).linear ∘ₗ (rowL e).toLinearMap).toAffineMap
  refine affine_eqOn_convexHull (f := ℓ.comp (faceStress (b K) Ω m))
    (g := ℓ.comp (faceStress (b L) Ω m')) (fun a ha => ?_) hx
  change ((b K).coord i).linear (rowL e (faceStress (b K) Ω m a)) =
    ((b K).coord i).linear (rowL e (faceStress (b L) Ω m' a))
  obtain ⟨l, hl⟩ := ha
  obtain ⟨l', hl'⟩ := (h ▸ ⟨l, hl⟩ : a ∈ meshFace b L j)
  set k := i.succAbove l
  set k' := j.succAbove l'
  have hk : k ≠ i := Fin.succAbove_ne i l
  have hk' : k' ≠ j := Fin.succAbove_ne j l'
  have hKL : b K k = b L k' := hl.trans hl'.symm
  set c := (b L).coord j (b K i)
  have hc := coord_linear_eq_of_face_eq h
  have hc0 : c ≠ 0 := fun h0 => by
    have h1 := hc (b L j - b L k')
    rw [coord_linear_sub, (b L).coord_apply_eq, (b L).coord_apply_ne hk'.symm] at h1
    change _ = c * _ at h1
    rw [h0, zero_mul] at h1
    norm_num at h1
  -- the gradients of the two coordinates of the face, and of a vertex of the face
  have hg : affineGrad ((b L).coord j) = c • affineGrad ((b K).coord i) :=
    ext_inner_right ℝ fun w => by
      rw [real_inner_smul_left, inner_affineGrad, inner_affineGrad, hc]
  obtain ⟨t, ht⟩ : ∃ t : ℝ, affineGrad ((b L).coord k') =
      affineGrad ((b K).coord k) + t • affineGrad ((b K).coord i) := by
    refine ⟨((b L).coord k' - (b K).coord k) (b K i), ext_inner_right ℝ fun w => ?_⟩
    have h1 := linear_eq_of_eq_zero_on_face (b K) (i := i) (g := (b L).coord k' - (b K).coord k)
      (fun a ha => ?_) w
    · rw [inner_add_left, real_inner_smul_left, inner_affineGrad, inner_affineGrad,
        inner_affineGrad, mul_comm]
      exact sub_eq_iff_eq_add'.1 h1
    · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq ha
      obtain ⟨r', hr'⟩ := (h ▸ ⟨r, rfl⟩ : b K (i.succAbove r) ∈ meshFace b L j)
      have hr : b L (j.succAbove r') = b K (i.succAbove r) := hr'
      change (b L).coord k' (b K (i.succAbove r)) - (b K).coord k (b K (i.succAbove r)) = 0
      have h2 : k' = j.succAbove r' ↔ k = i.succAbove r := by
        rw [← (b L).ind.injective.eq_iff, ← (b K).ind.injective.eq_iff, hr, hKL]
      rw [← hr, (b L).coord_apply, hr, (b K).coord_apply, sub_eq_zero]
      exact if_congr h2 rfl rfl
  have h1 := coord_rowL_faceStress (b := b L) (Ω := Ω) (m := m') e hk'
  rw [hc, hg, faceRotation_smul hc0, ht, map_add, map_smul, faceRotation_self hΩ, smul_zero,
    add_zero, hm, mul_assoc, ← mul_neg] at h1
  have h2 := mul_left_cancel₀ hc0 h1
  have hKa : a = b K k := hl.symm
  have hLa : a = b L k' := hl'.symm
  conv_lhs => rw [hKa]
  conv_rhs => rw [hLa]
  rw [h2, coord_rowL_faceStress e hk]

/-! ### Affine stresses -/

section Mesh

variable [Fintype 𝒯] [MeasurableSpace V] {μ : Measure V} {𝓑 : Set (Set V)}

/-- **An affine stress without divergence**, with continuous normal components, gives a stress of
degree one: it is enough to subtract the mean of the trace. -/
theorem exists_polyStress_of_affine {A : 𝒯 → V →ᵃ[ℝ] V →L[ℝ] V}
    (hn : ∀ (e : V) K L i j, meshFace b K i = meshFace b L j → ∀ x ∈ convexHull ℝ (meshFace b K i),
      ((b K).coord i).linear (rowL e (A K x)) = ((b K).coord i).linear (rowL e (A L x)))
    (hd : ∀ (e : V) K, LinearMap.trace ℝ V ((rowL e : (V →L[ℝ] V) →ₗ[ℝ] V) ∘ₗ (A K).linear) = 0) :
    ∃ S : brokenContinuous b (V →L[ℝ] V), (S, 0) ∈ polyStress μ b o 1 ∧
      ‖gradOp μ b o 1 S‖ ≤ ‖gradOp μ b o 1 (affineFamily b _ A)‖ ∧
      ∀ K x, ∀ R : V →L[ℝ] V, ContinuousLinearMap.adjoint R = -R →
        frob o (S.val K x) R = frob o (A K x) R := by
  let I : brokenContinuous b (V →L[ℝ] V) :=
    ⟨fun _ _ => ContinuousLinearMap.id ℝ V, fun _ => continuousOn_const⟩
  obtain ⟨c, hc, hc'⟩ := exists_sub_smul_orthogonal (gradOp μ b o 1 (affineFamily b _ A))
    (gradOp μ b o 1 I)
  rw [← map_smul, ← map_sub] at hc hc'
  have hS : ∀ K x, (affineFamily b _ A - c • I).val K x = A K x - c • ContinuousLinearMap.id ℝ V :=
    fun _ _ => rfl
  have hrow : ∀ i K x, stressRow o (affineFamily b _ A - c • I).val i K x =
      rowL (o i) (A K x) - rowL (o i) (c • ContinuousLinearMap.id ℝ V) := fun i K x =>
    (congrArg (rowL (o i)) (hS K x)).trans (map_sub _ _ _)
  refine ⟨affineFamily b _ A - c • I, ⟨fun K i j => ?_, fun l K L i j h x hx => ?_,
    fun i K x => ?_, fun _ _ => rfl, ?_⟩, hc', fun K x R hR => ?_⟩
  · exact affineMap_mem_polySimplex (((innerSL ℝ (o i)).toLinearMap ∘ₗ
      (ContinuousLinearMap.apply ℝ V (o j)).toLinearMap).toAffineMap.comp
        (A K - AffineMap.const ℝ V (c • ContinuousLinearMap.id ℝ V)))
  · rw [hrow, hrow, map_sub, map_sub, hn (o l) K L i j h x hx]
  · have h1 : (A K : V → V →L[ℝ] V) =
        fun x => (A K).linear.toContinuousLinearMap x + A K 0 := (A K).decomp
    have h2 : stressRow o (affineFamily b _ A - c • I).val i K = fun x =>
        (rowL (o i) ∘L (A K).linear.toContinuousLinearMap) x + (rowL (o i) (A K 0) -
          rowL (o i) (c • ContinuousLinearMap.id ℝ V)) := funext fun x => by
      rw [hrow, h1, map_add, add_sub_assoc]
      simp
    rw [h2, fderiv_add_const, ContinuousLinearMap.fderiv]
    exact (hd (o i) K).trans (inner_zero_right (o i)).symm
  · exact (inner_gradOp_id _).symm.trans hc
  · rw [hS, sub_eq_add_neg, ← neg_smul, frob_add_left, frob_smul_left,
      frob_eq_zero_of_skew o ContinuousLinearMap.adjoint_id hR, mul_zero, add_zero]

/-! ### The stresses of a pressure -/

/-- The constant of the stresses of a pressure, in dimension `d = n + 1`. -/
noncomputable def afwStability (n d N : ℕ) (ρ γ : ℝ) : ℝ :=
  (d + 2) * √(quasiInterpStability n N ρ γ) +
    3 * (n + 1) * (n + 2) * √((n + 2) * γ * quasiInterpTrace n N ρ γ)

theorem afwStability_nonneg (n d N : ℕ) (ρ γ : ℝ) : 0 ≤ afwStability n d N ρ γ := by
  unfold afwStability
  positivity

variable [BorelSpace V] [μ.IsAddHaarMeasure] {h : 𝒯 → ℝ} {N : ℕ} {ρ γ β R : ℝ} {x₀ : V}

/-- The numbers of the faces: the fluxes of the difference between a field and its
quasi-interpolant. -/
noncomputable def afwFlux (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) (Γ : Set V) (σ : V → 𝒯)
    (u : V → V) (K : 𝒯) (i : Fin (n + 2)) : ℝ :=
  -((n + 1) * (n + 2)) * ((b K).coord i).linear
    (simplexAverage (b K ∘ i.succAbove) fun x => u x - quasiInterp b Γ σ u K x)

omit [FiniteDimensional ℝ V] [Fintype κ] [Fintype 𝒯] [MeasurableSpace V] [BorelSpace V] in
/-- The numbers of a common face are proportional as the gradients of its coordinates. -/
theorem afwFlux_eq {Γ : Set V} {σ : V → 𝒯} {u : V → V} {K L : 𝒯} {i j : Fin (n + 2)}
    (hf : meshFace b K i = meshFace b L j) :
    afwFlux b Γ σ u L j = (b L).coord j (b K i) * afwFlux b Γ σ u K i := by
  rw [afwFlux, afwFlux, coord_linear_eq_of_face_eq hf, mul_left_comm]
  congr 3
  rw [← simplexAverage_eq_of_range_eq ((b K).ind.injective.comp Fin.succAbove_right_injective)
    ((b L).ind.injective.comp Fin.succAbove_right_injective) hf]
  exact simplexAverage_congr fun x hx => by rw [quasiInterp_eq_of_face_eq hf hx]

omit [Fintype κ] [Fintype 𝒯] [MeasurableSpace V] [BorelSpace V] in
/-- **The sum of the numbers** is the mean of the divergence of the difference. -/
theorem sum_afwFlux {Γ : Set V} {σ : V → 𝒯} {u : V → V} {u' : 𝒯 → V → V →L[ℝ] V}
    (hu : IsPiecewiseC1 b u u') (K : 𝒯) : (∑ i, afwFlux b Γ σ u K i) / (n + 2) +
      LinearMap.trace ℝ V (quasiInterp b Γ σ u K).linear =
        simplexAverage (b K) fun x => LinearMap.trace ℝ V (u' K x) := by
  have := FiniteDimensional.completeSpace ℝ V
  set P := quasiInterp b Γ σ u K
  let G : V →L[ℝ] V := P.linear.toContinuousLinearMap
  have hP : ∀ x, HasFDerivAt P G x := fun x => by
    have h2 : (P : V → V) = fun x => G x + P 0 := P.decomp
    rw [h2]
    exact G.hasFDerivAt.add_const _
  have h1 := simplexAverage_trace_fderiv (b K) (v := fun x => u x - P x)
    (v' := fun x => u' K x - G)
    (fun x hx => (hu.hasFDerivWithinAt K x hx).sub (hP x).hasFDerivWithinAt)
    ((hu.continuousOn K).sub continuousOn_const)
  have h2 : ∀ i : Fin (n + 2), simplexAverage (b K ∘ i.succAbove)
      (fun x => -((b K).coord i).linear (u x - P x)) =
        afwFlux b Γ σ u K i / ((n + 1) * (n + 2)) := fun i => by
    have h3 : ContinuousOn (fun x => u x - P x) (convexHull ℝ (Set.range (b K ∘ i.succAbove))) :=
      ContinuousOn.mono (fun x hx => ((hu.hasFDerivWithinAt K x hx).continuousWithinAt).sub
        (hP x).continuousAt.continuousWithinAt) (convexHull_mono (Set.range_comp_subset_range _ _))
    refine (simplexAverage_clm (-((b K).coord i).linear.toContinuousLinearMap) h3).trans ?_
    rw [afwFlux, neg_mul, neg_div, mul_div_cancel_left₀ _ (by positivity)]
    rfl
  have h3 : simplexAverage (b K) (fun x => LinearMap.trace ℝ V (u' K x - G : V →L[ℝ] V)) =
      simplexAverage (b K) (fun x => LinearMap.trace ℝ V (u' K x)) - LinearMap.trace ℝ V G := by
    have h4 : ContinuousOn (fun x => LinearMap.trace ℝ V (u' K x))
      (convexHull ℝ (Set.range (b K))) :=
        (traceL V).continuous.comp_continuousOn (hu.continuousOn K)
    rw [← simplexAverage_const (b K) (LinearMap.trace ℝ V (G : V →ₗ[ℝ] V)),
      ← simplexAverage_sub h4 continuousOn_const]
    exact simplexAverage_congr fun x _ => map_sub (traceL V) _ _
  rw [h3, sum_congr rfl fun i _ => h2 i, ← sum_div] at h1
  change _ + LinearMap.trace ℝ V (G : V →ₗ[ℝ] V) = _
  rw [sub_eq_iff_eq_add.1 h1]
  push_cast
  field_simp

/-- The stresses of the faces. -/
noncomputable def afwFaceStress (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) (Γ : Set V) (σ : V → 𝒯)
    (u : V → V) (Ω : V →L[ℝ] V) (K : 𝒯) : V →ᵃ[ℝ] V →L[ℝ] V :=
  faceStress (b K) Ω (afwFlux b Γ σ u K)

omit [BorelSpace V] [μ.IsAddHaarMeasure] in
/-- The stresses of the faces, minus the mean of the trace, are stresses of degree one. -/
theorem exists_polyStress_afwFace (hΩ : ContinuousLinearMap.adjoint Ω = -Ω) (Γ : Set V)
    (σ : V → 𝒯) (u : V → V) :
    ∃ S : brokenContinuous b (V →L[ℝ] V), (S, 0) ∈ polyStress μ b o 1 ∧
      ‖gradOp μ b o 1 S‖ ≤ ‖gradOp μ b o 1 (affineFamily b _ (afwFaceStress b Γ σ u Ω))‖ ∧
      ∀ K x, ∀ R : V →L[ℝ] V, ContinuousLinearMap.adjoint R = -R →
        frob o (S.val K x) R = frob o (afwFaceStress b Γ σ u Ω K x) R := by
  refine exists_polyStress_of_affine (fun e K L i j hf x hx => ?_) fun e K => ?_
  · unfold afwFaceStress
    exact coord_rowL_faceStress_eq hΩ hf (afwFlux_eq hf) e hx
  · unfold afwFaceStress
    exact trace_rowL_faceStress hΩ e

omit [Fintype 𝒯] [MeasurableSpace V] [BorelSpace V] in
/-- **The mean of the skew-symmetric part** of the two stresses is the mean of the divergence. -/
theorem simplexAverage_frob_afw {Γ : Set V} {σ : V → 𝒯} {u : V → V} {u' : 𝒯 → V → V →L[ℝ] V}
    (hu : IsPiecewiseC1 b u u') (hΩ : ContinuousLinearMap.adjoint Ω = -Ω) (K : 𝒯)
    {R : V →L[ℝ] V} (hR : ContinuousLinearMap.adjoint R = -R) :
    simplexAverage (b K) (fun x => frob o (velocityStress Ω
      (quasiInterp b Γ σ u K).linear.toContinuousLinearMap) R +
        frob o (afwFaceStress b Γ σ u Ω K x) R) =
      simplexAverage (b K) (fun x => LinearMap.trace ℝ V (u' K x)) * frob o Ω R := by
  have h2 : Continuous fun x => frob o (afwFaceStress b Γ σ u Ω K x) R := continuous_finsetSum _
    fun k _ => ((AffineMap.continuous_of_finiteDimensional _).clm_apply continuous_const).inner
      continuous_const
  have h3 : simplexAverage (b K) (fun x => frob o (afwFaceStress b Γ σ u Ω K x) R) = _ :=
    simplexAverage_frob_faceStress hR
  rw [simplexAverage_add continuousOn_const h2.continuousOn, simplexAverage_const,
    frob_velocityStress hΩ hR, ← sum_afwFlux hu K, h3, ← add_mul, add_comm]
  rfl

omit [BorelSpace V] [μ.IsAddHaarMeasure] in
/-- **The norm of the stresses of the faces**, for a rotation `Ω` of norm at most one. -/
theorem norm_afwFaceStress_le
    (hr : IsRegularMesh b o (fun K => μ.real (convexHull ℝ (Set.range (b K)))) h N ρ γ)
    {Γ : Set V} {σ : V → 𝒯} {u : V → V} {u' : 𝒯 → V → V →L[ℝ] V} (hu : IsPiecewiseC1 b u u')
    (hσ : IsNodal b Γ σ u) (hΩ1 : ‖Ω‖ ≤ 1) :
    ‖gradOp μ b o 1 (affineFamily b _ (afwFaceStress b Γ σ u Ω))‖ ≤
      3 * (n + 1) * (n + 2) * √((n + 2) * γ * quasiInterpTrace n N ρ γ) *
        √(∑ K, μ.real (convexHull ℝ (Set.range (b K))) *
          simplexAverage (b K) fun x => ‖u' K x‖ ^ 2) := by
  have := FiniteDimensional.completeSpace ℝ V
  set U := ∑ K, μ.real (convexHull ℝ (Set.range (b K))) *
    simplexAverage (b K) fun x => ‖u' K x‖ ^ 2
  have hU : 0 ≤ U := sum_nonneg fun K _ =>
    mul_nonneg measureReal_nonneg (simplexAverage_sq_nonneg hu K)
  have hγ := hr.shape_nonneg
  have hT : 0 ≤ quasiInterpTrace n N ρ γ := by
    have h1 := hr.ratio_nonneg
    have h2 := poincareConstant_nonneg (n + 1)
    unfold quasiInterpTrace quasiInterpStability quasiInterpError
    positivity
  let G : 𝒯 → V →L[ℝ] V := fun K => (quasiInterp b Γ σ u K).linear.toContinuousLinearMap
  have hGP : ∀ K x, HasFDerivAt (quasiInterp b Γ σ u K) (G K) x := fun K x => by
    have h2 : (quasiInterp b Γ σ u K : V → V) = fun x => G K x + quasiInterp b Γ σ u K 0 :=
      (quasiInterp b Γ σ u K).decomp
    rw [h2]
    exact (G K).hasFDerivAt.add_const _
  have hh : ∀ K i j, ‖b K i - b K j‖ ≤ h K := fun K => hr.edge_le K 0 K (mem_meshStar.2 ⟨0, rfl⟩)
  set s : 𝒯 → ℝ := fun K => ∑ k, ∑ i, ((b K).coord i).linear (o k) ^ 2
  have hs : ∀ K, 0 ≤ s K := fun K => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  set t : 𝒯 → ℝ := fun K => (1 + 1 / (n + 1 : ℝ)) *
    simplexAverage (b K) (fun x => ‖u x - quasiInterp b Γ σ u K x‖ ^ 2) +
      h K ^ 2 / (n + 1) * simplexAverage (b K) fun x => ‖u' K x - G K‖ ^ 2
  have h1 : ∀ K, ∑ i, afwFlux b Γ σ u K i ^ 2 ≤ ((n + 1) * (n + 2)) ^ 2 * (s K * t K) := fun K => by
    have h2 : s K = ∑ i, ∑ k, ((b K).coord i).linear (o k) ^ 2 := sum_comm
    rw [h2, sum_mul, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [afwFlux, mul_pow, neg_sq]
    exact mul_le_mul_of_nonneg_left (sq_flux_simplexAverage_le (b K)
      (fun x hx => (hu.hasFDerivWithinAt K x hx).sub (hGP K x).hasFDerivWithinAt)
      ((hu.continuousOn K).sub continuousOn_const) (hh K) i) (sq_nonneg _)
  have h2 : ∀ K, simplexAverage (b K) (fun x => ‖gradL o 1 (afwFaceStress b Γ σ u Ω K x)‖ ^ 2) ≤
      9 * (n + 2) * γ * (((n + 1) * (n + 2)) ^ 2 * (s K * t K)) := fun K => by
    have h3 : Continuous fun x => ‖gradL o 1 (afwFaceStress b Γ σ u Ω K x)‖ ^ 2 :=
      ((gradL o 1).continuous.comp (AffineMap.continuous_of_finiteDimensional _)).norm.pow 2
    refine (simplexAverage_mono h3.continuousOn continuousOn_const fun x hx =>
      norm_gradL_faceStress_sq_le (hh K) hx).trans ?_
    rw [simplexAverage_const]
    have h4 : 0 ≤ ∑ i, afwFlux b Γ σ u K i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have h5 : ‖Ω‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hΩ1
    have h6 : 9 * ‖Ω‖ ^ 2 * (n + 2) * (s K * h K ^ 2) ≤ 9 * 1 * (n + 2) * γ := by
      have := hr.height_le K
      gcongr
    refine (mul_le_mul h6 (h1 K) h4 (by positivity)).trans_eq (by ring)
  have h3 := sum_quasiInterp_trace_le hr hu hσ (G := G) fun _ _ => rfl
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [BrokenL2.norm_sq_eq, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hU]
  refine (sum_le_sum fun K _ => mul_le_mul_of_nonneg_left (h2 K) measureReal_nonneg).trans ?_
  have h5 : ∑ K, μ.real (convexHull ℝ (Set.range (b K))) *
      (9 * (n + 2) * γ * (((n + 1) * (n + 2)) ^ 2 * (s K * t K))) = 9 * (n + 2) * γ *
        (((n + 1) * (n + 2)) ^ 2 * ∑ K, μ.real (convexHull ℝ (Set.range (b K))) * (s K * t K)) := by
    rw [mul_sum, mul_sum]
    exact sum_congr rfl fun K _ => by ring
  rw [h5]
  have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3
    (sq_nonneg (((n : ℝ) + 1) * (n + 2)))) (by positivity : 0 ≤ 9 * ((n : ℝ) + 2) * γ)
  refine h4.trans_eq ?_
  ring

/-- **The stress of a piecewise constant pressure** `q`: linear rows, no divergence, and the mean of
the skew-symmetric part is `g Ω`, where `g` has mean zero and the product of `q` with itself. -/
theorem exists_afwStress [Nonempty κ] (hb : IsConformingMesh b 𝓑)
    (hr : IsRegularMesh b o (fun K => μ.real (convexHull ℝ (Set.range (b K)))) h N ρ γ)
    (hc : ∀ K i, ((faceGraph b).induce {L | b K i ∈ Set.range (b L)}).Preconnected)
    (h𝓑 : ∀ F ∈ 𝓑, ∃ K i, F = meshFace b K i) (hβ : 0 ≤ β) {q : 𝒯 → ℝ}
    (hl : HasVelocityLift μ b 𝓑 (fun K _ => q K) β) (hΩ : ContinuousLinearMap.adjoint Ω = -Ω)
    (hΩ1 : ‖Ω‖ ≤ 1) :
    ∃ (S : brokenContinuous b (V →L[ℝ] V)) (g : 𝒯 → ℝ), (S, 0) ∈ polyStress μ b o 1 ∧
      ∑ K, μ.real (convexHull ℝ (Set.range (b K))) * g K = 0 ∧
      ∑ K, μ.real (convexHull ℝ (Set.range (b K))) * (q K * g K) =
        ∑ K, μ.real (convexHull ℝ (Set.range (b K))) * q K ^ 2 ∧
      (∀ K, ∀ R : V →L[ℝ] V, ContinuousLinearMap.adjoint R = -R →
        simplexAverage (b K) (fun x => frob o (S.val K x) R) = g K * frob o Ω R) ∧
      β * ‖gradOp μ b o 1 S‖ ≤ afwStability n (Fintype.card κ) N ρ γ *
        √(∑ K, μ.real (convexHull ℝ (Set.range (b K))) * q K ^ 2) := by
  rcases isEmpty_or_nonempty 𝒯 with h𝒯 | h𝒯
  · refine ⟨0, 0, Submodule.zero_mem _, by simp, by simp, fun K => h𝒯.elim K, ?_⟩
    rw [map_zero, norm_zero, mul_zero]
    exact mul_nonneg (afwStability_nonneg _ _ _ _ _) (Real.sqrt_nonneg _)
  have := FiniteDimensional.completeSpace ℝ V
  obtain ⟨u, u', hu, hu0, hdiv, hU⟩ := hl
  obtain ⟨σ, hσ⟩ := exists_isNodal hc h𝓑 hu0
  set ω : 𝒯 → ℝ := fun K => μ.real (convexHull ℝ (Set.range (b K)))
  set P := quasiInterp b (⋃₀ 𝓑) σ u
  let G : 𝒯 → V →L[ℝ] V := fun K => (P K).linear.toContinuousLinearMap
  have hGP : ∀ K x, HasFDerivAt (P K) (G K) x := fun K x => by
    have h2 : (P K : V → V) = fun x => G K x + P K 0 := (P K).decomp
    rw [h2]
    exact (G K).hasFDerivAt.add_const _
  -- the two stresses
  obtain ⟨S₂, hS₂, hS₂n, hS₂s⟩ := exists_polyStress_afwFace (μ := μ) (b := b) (o := o) hΩ
    (⋃₀ 𝓑) σ u
  let G' : brokenContinuous b (V →L[ℝ] V) := ⟨fun K _ => G K, fun _ => continuousOn_const⟩
  let S₁ : brokenContinuous b (V →L[ℝ] V) :=
    ⟨fun K _ => velocityStress Ω (G K), fun _ => continuousOn_const⟩
  have hS₁ : (S₁, 0) ∈ polyStress μ b o 1 :=
    (isStressSpace_polyStress (𝓥 := lagrangeVelocity b 𝓑 2) le_rfl hb le_rfl).velocity_mem
      (fun K => P K) (isLagrangeFamily_quasiInterp one_le_two σ u) Ω hΩ S₁ fun K x => by
        rw [(hGP K x).fderiv]
  refine ⟨S₁ + S₂, fun K => simplexAverage (b K) fun x => LinearMap.trace ℝ V (u' K x), ?_,
    (hu.isDisplacement hu0).sum_divergence_eq_zero μ hb, ?_, fun K R hR => ?_, ?_⟩
  · have h1 := Submodule.add_mem _ hS₁ hS₂
    rwa [Prod.mk_add_mk, add_zero] at h1
  · simp only [simplexAverage_const, ← smul_eq_mul (q _), simplexAverage_smul] at hdiv ⊢
    exact hdiv
  · rw [← simplexAverage_frob_afw (Γ := ⋃₀ 𝓑) (σ := σ) hu hΩ K hR]
    refine simplexAverage_congr fun x _ => ?_
    rw [← hS₂s K x R hR]
    exact frob_add_left _ _ _ _
  · set U := ∑ K, ω K * simplexAverage (b K) fun x => ‖u' K x‖ ^ 2
    have h1 : ‖gradOp μ b o 1 S₁‖ ≤
        (Fintype.card κ + 2) * (√(quasiInterpStability n N ρ γ) * √U) := by
      refine (norm_gradOp_velocityStress_le (G := G') hΩ hΩ1 fun _ _ => rfl).trans
        (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have hCs : 0 ≤ quasiInterpStability n N ρ γ := by
        have h1 := hr.ratio_nonneg
        have h2 := hr.shape_nonneg
        unfold quasiInterpStability
        positivity
      rw [← Real.sqrt_mul hCs, norm_gradOp zero_le_one, Real.sqrt_one, one_mul]
      refine Real.sqrt_le_sqrt ((sum_congr rfl fun K _ => congrArg _
        (simplexAverage_const (b K) _)).trans_le (sum_quasiInterp_linear_sq_le hr hu hσ))
    have h2 := hS₂n.trans (norm_afwFaceStress_le hr hu hσ hΩ1)
    have h3 : β * √U ≤ √(∑ K, ω K * q K ^ 2) := by
      simp only [simplexAverage_const] at hU
      refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow, Real.sq_sqrt (sum_nonneg fun K _ => mul_nonneg measureReal_nonneg
        (simplexAverage_sq_nonneg hu K))]
      exact hU
    have h4 := mul_le_mul_of_nonneg_left h3 (afwStability_nonneg n (Fintype.card κ) N ρ γ)
    rw [map_add]
    refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h1 h2)) hβ).trans
      (le_of_eq_of_le ?_ h4)
    rw [afwStability]
    ring

/-! ### Stability -/

/-- **The inf-sup condition of the rotations** for the stresses with linear rows, in any
dimension. -/
theorem afw_inf_sup [Nonempty κ] (hb : IsConformingMesh b 𝓑)
    (hr : IsRegularMesh b o (fun K => μ.real (convexHull ℝ (Set.range (b K)))) h N ρ γ)
    (hc : ∀ K i, ((faceGraph b).induce {L | b K i ∈ Set.range (b L)}).Preconnected)
    (h𝓑 : ∀ F ∈ 𝓑, ∃ K i, F = meshFace b K i) (hβ : 0 < β)
    (hl : HasVelocityLifting μ b 𝓑 (p0Pressure μ b) β) {A : 𝒯 → V →ᵃ[ℝ] V →L[ℝ] V}
    (hA : A ∈ skewFamily (p0Pressure μ b)) :
    ∃ S : brokenContinuous b (V →L[ℝ] V), (S, 0) ∈ polyStress μ b o 1 ∧
      ‖gradOp μ b o 1 (affineFamily b _ A)‖ ^ 2 ≤
        ⟪gradOp μ b o 1 (affineFamily b _ A), gradOp μ b o 1 S⟫_ℝ ∧
      ‖gradOp μ b o 1 S‖ ≤ Fintype.card κ *
        (afwStability n (Fintype.card κ) N ρ γ / β + √2) / 2 *
          ‖gradOp μ b o 1 (affineFamily b _ A)‖ := by
  refine exists_stress_of_entries (𝓠 := p0Pressure μ b)
    (𝓦 := (polyStress μ b o 1).comap (LinearMap.inl ℝ _ _))
    (div_nonneg (afwStability_nonneg _ _ _ _ _) hβ.le) (fun q hq => hq.1) (fun q hq i j => ?_)
    (fun Ω hΩ S hS => (isStressSpace_polyStress (𝓥 := lagrangeVelocity b 𝓑 2) le_rfl hb
      le_rfl).const_mem hΩ hS) hA
  choose c hc' using hq.2
  have hqc : (fun K => (q K : V → ℝ)) = fun K _ => c K := funext fun K => by
    rw [hc']
    rfl
  have hl' := hl q hq
  rw [hqc] at hl' ⊢
  have hΩ := adjoint_wedge (o i) (o j)
  obtain ⟨S, g, hS, hg, hqg, hSg, hSn⟩ := exists_afwStress hb hr hc h𝓑 hβ.le hl' hΩ
    (norm_wedge_le_one _ _)
  have hn : meshNorm μ b (fun K _ => c K) ^ 2 =
      ∑ K, μ.real (convexHull ℝ (Set.range (b K))) * c K ^ 2 := by
    rw [meshNorm_sq]
    exact sum_congr rfl fun K _ => congrArg _ (simplexAverage_const (b K) (c K ^ 2))
  refine ⟨S, hS, fun B hB a ha => ?_, ?_⟩
  · -- the rotation is constant on each simplex
    have hB0 : ∀ K x, B K x = B K 0 := fun K x => ContinuousLinearMap.ext fun w =>
      ext_inner_left ℝ fun v => by
        obtain ⟨a, r, hr', h1⟩ := hB.2 v w
        obtain ⟨t, ht⟩ := hr'.2 K
        rw [h1, h1, ht]
        rfl
    rw [hn, ← hqg, BrokenL2.inner_def, mul_sum]
    have h1 : ∀ K, simplexAverage (b K) (fun x => ⟪(gradOp μ b o 1 (affineFamily b _ B)).val K x,
        (gradOp μ b o 1 S).val K x⟫_ℝ) = g K * (2 * (c K + a)) := fun K => by
      have h2 : frob o (wedge (o i) (o j)) (B K 0) = 2 * (c K + a) := by
        rw [frob_wedge_left, ha, real_inner_comm, inner_skew (hB.1 K 0), ha, hc']
        change c K + a - -(c K + a) = _
        ring
      rw [← h2, ← hSg K _ (hB.1 K 0)]
      refine simplexAverage_congr fun x _ => (inner_gradL_one (B K x) (S.val K x)).trans ?_
      rw [hB0, frob_comm]
    refine le_of_eq ?_
    rw [sum_congr rfl fun K _ => congrArg _ (h1 K), ← add_zero (∑ K, 2 * _), ← mul_zero (2 * a),
      ← hg, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun K _ => by ring
  · have h0 : 0 ≤ meshNorm μ b fun K _ => c K := Real.sqrt_nonneg _
    rw [div_mul_eq_mul_div, le_div_iff₀' hβ, ← Real.sqrt_sq h0, hn]
    exact hSn

/-- **The element of Arnold, Falk and Winther** of lowest order, in any dimension: linear rows, that
is in BDM1, piecewise constant displacements and rotations. The stresses can have a larger
degree `k`. -/
theorem isStableStress_afw [Nonempty κ] {k : ℕ} (hk : 1 ≤ k) (hb : IsConformingMesh b 𝓑)
    (hr : IsRegularMesh b o (fun K => μ.real (convexHull ℝ (Set.range (b K)))) h N ρ γ)
    (hc : ∀ K i, ((faceGraph b).induce {L | b K i ∈ Set.range (b L)}).Preconnected)
    (h𝓑 : ∀ F ∈ 𝓑, ∃ K i, F = meshFace b K i)
    (hR : ∀ K i, ‖b K i - x₀‖ ≤ R) (hβ : 0 < β)
    (hl : HasInfSup μ b 𝓑 (brokenPoly b k) β) :
    IsStableStress (devOp μ b o) (traceOp μ b) (stressDivOp μ b) (Fintype.card κ)
      (polyStress μ b o k) (LinearMap.range (constantOp μ b))
      (LinearMap.range (rotationOp μ b o (p0Pressure μ b))) (Fintype.card κ * √(Fintype.card κ) / β)
      (√(rt0Stability n γ R / β ^ 2 + (R / (n + 1)) ^ 2) * (1 + Fintype.card κ *
        (afwStability n (Fintype.card κ) N ρ γ / β + √2) / 2))
      (Fintype.card κ * (afwStability n (Fintype.card κ) N ρ γ / β + √2) / 2) := by
  have h0 := afwStability_nonneg n (Fintype.card κ) N ρ γ
  refine isStableStress_of_rotations (𝓥 := lagrangeVelocity b 𝓑 (k + 1)) (by positivity)
    (isStressSpace_polyStress hk hb le_rfl) hb hR
    (fun K => hr.edge_le K 0 K (mem_meshStar.2 ⟨0, rfl⟩)) hr.height_le hβ hl
    (brokenPoly_mono k.zero_le) (fun _ hτ => hτ.trace_mem) fun A hA => ?_
  obtain ⟨S, hS, h1⟩ := afw_inf_sup hb hr hc h𝓑 hβ
    (fun q hq => hl (affineFamily b ℝ q)
      (brokenPoly_mono k.zero_le (affineFamily_mem_brokenPoly_zero hq)) hq.1) hA
  exact ⟨S, polyStress_mono hk hS, h1⟩

end Mesh

end NumericalAnalysis
