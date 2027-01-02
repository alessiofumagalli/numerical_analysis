/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FiniteElement.MeshIntegration
public import NumericalAnalysis.LinearAlgebra.Strain

/-!
# Stresses in equilibrium on a mesh

A stress is a linear map `S K x` at every point of the mesh, its rows are fields with continuous
normal components, and its divergence is `-f`. The principle of virtual work is the weak form of
the Stokes problem and of linear elasticity.

## Main definitions

* `IsVelocity`: velocities or displacements that are continuous, and zero on some faces.
* `IsDisplacement`: piecewise smooth functions with the same conditions on the faces, more general.
* `IsEquilibrated`: the stress is in equilibrium with `f`, without traction on some faces.

## Main results

* `IsEquilibrated.weak`: the principle of virtual work.
-/

@[expose] public section

open Finset MeasureTheory
open scoped InnerProductSpace

namespace NumericalAnalysis

variable {n : ℕ} {𝒯 κ V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **Conforming velocities or displacements**: smooth on each simplex, continuous, and zero on the
faces in `𝓑`. -/
structure IsVelocity (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) (𝓑 : Set (Set V)) (v : 𝒯 → V → V) :
    Prop where
  contDiff : ∀ K, ContDiff ℝ 1 (v K)
  trace_eq : ∀ K L i j, meshFace b K i = meshFace b L j →
    ∀ x ∈ convexHull ℝ (meshFace b K i), v K x = v L x
  trace_eq_zero : ∀ K i, meshFace b K i ∈ 𝓑 → ∀ x ∈ convexHull ℝ (meshFace b K i), v K x = 0

/-- **Piecewise smooth displacements**: of class `C¹` on each simplex, with derivatives `w'`, with
one value on every face, and zero on the faces in `𝓓`. -/
structure IsDisplacement (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) (𝓓 : Set (Set V))
    (w : 𝒯 → V → V) (w' : 𝒯 → V → V →L[ℝ] V) : Prop where
  hasFDerivWithinAt : ∀ K, ∀ x ∈ convexHull ℝ (Set.range (b K)),
    HasFDerivWithinAt (w K) (w' K x) (convexHull ℝ (Set.range (b K))) x
  continuousOn : ∀ K, ContinuousOn (w' K) (convexHull ℝ (Set.range (b K)))
  trace_eq : ∀ K L i j, meshFace b K i = meshFace b L j →
    ∀ x ∈ convexHull ℝ (meshFace b K i), w K x = w L x
  trace_eq_zero : ∀ K i, meshFace b K i ∈ 𝓓 → ∀ x ∈ convexHull ℝ (meshFace b K i), w K x = 0

theorem IsDisplacement.sub {b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V} {𝓓 : Set (Set V)}
    {v w : 𝒯 → V → V} {v' w' : 𝒯 → V → V →L[ℝ] V} (hv : IsDisplacement b 𝓓 v v')
    (hw : IsDisplacement b 𝓓 w w') : IsDisplacement b 𝓓 (v - w) (v' - w') where
  hasFDerivWithinAt K x hx := (hv.hasFDerivWithinAt K x hx).sub (hw.hasFDerivWithinAt K x hx)
  continuousOn K := (hv.continuousOn K).sub (hw.continuousOn K)
  trace_eq K L i j hf x hx := congrArg₂ (· - ·) (hv.trace_eq K L i j hf x hx)
    (hw.trace_eq K L i j hf x hx)
  trace_eq_zero K i hf x hx := (congrArg₂ (· - ·) (hv.trace_eq_zero K i hf x hx)
    (hw.trace_eq_zero K i hf x hx)).trans (sub_zero 0)

theorem IsVelocity.isDisplacement {b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V} {𝓓 : Set (Set V)}
    {w : 𝒯 → V → V} (h : IsVelocity b 𝓓 w) : IsDisplacement b 𝓓 w fun K => fderiv ℝ (w K) where
  hasFDerivWithinAt K x _ :=
    ((h.contDiff K).differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt
  continuousOn K := ((h.contDiff K).continuous_fderiv one_ne_zero).continuousOn
  trace_eq := h.trace_eq
  trace_eq_zero := h.trace_eq_zero

theorem IsPiecewiseC1.isDisplacement {b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V} {𝓓 : Set (Set V)}
    {u : V → V} {u' : 𝒯 → V → V →L[ℝ] V} (h : IsPiecewiseC1 b u u')
    (h0 : ∀ F ∈ 𝓓, ∀ x ∈ convexHull ℝ F, u x = 0) : IsDisplacement b 𝓓 (fun _ => u) u' where
  hasFDerivWithinAt := h.hasFDerivWithinAt
  continuousOn := h.continuousOn
  trace_eq _ _ _ _ _ _ _ := rfl
  trace_eq_zero _ _ hF := h0 _ hF

variable [Fintype κ]

/-- **The stress `S` is in equilibrium** with the force `f`: `s i` is the row `i` of `S` in the
basis `o`, its normal components are continuous and zero on the faces in `𝓝`, and its divergence
is `-f i`. -/
structure IsEquilibrated (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) (𝓝 : Set (Set V))
    (o : OrthonormalBasis κ ℝ V) (f : 𝒯 → V → V) (S : 𝒯 → V → V →L[ℝ] V) (s : κ → 𝒯 → V → V)
    (s' : κ → 𝒯 → V → V →L[ℝ] V) : Prop where
  row : ∀ i K, ∀ x ∈ convexHull ℝ (Set.range (b K)), ∀ w, ⟪s i K x, w⟫_ℝ = ⟪o i, S K x w⟫_ℝ
  hasFDerivWithinAt : ∀ i K, ∀ x ∈ convexHull ℝ (Set.range (b K)),
    HasFDerivWithinAt (s i K) (s' i K x) (convexHull ℝ (Set.range (b K))) x
  continuousOn : ∀ i K, ContinuousOn (s' i K) (convexHull ℝ (Set.range (b K)))
  normal : ∀ i K L k l, meshFace b K k = meshFace b L l → ∀ x ∈ convexHull ℝ (meshFace b K k),
    ((b K).coord k).linear (s i K x) = ((b K).coord k).linear (s i L x)
  normal_eq_zero : ∀ i K k, meshFace b K k ∈ 𝓝 → ∀ x ∈ convexHull ℝ (meshFace b K k),
    ((b K).coord k).linear (s i K x) = 0
  eq : ∀ i K, ∀ x ∈ convexHull ℝ (Set.range (b K)),
    -LinearMap.trace ℝ V (s' i K x) = ⟪o i, f K x⟫_ℝ

/-- The trace as a continuous linear map. -/
noncomputable def traceL (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] : (V →L[ℝ] V) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ((LinearMap.trace ℝ V).comp (ContinuousLinearMap.coeLM ℝ))

variable [FiniteDimensional ℝ V] {o : OrthonormalBasis κ ℝ V}
  {b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V} {𝓓 𝓝 : Set (Set V)} {f : 𝒯 → V → V}
  {S : 𝒯 → V → V →L[ℝ] V} {s : κ → 𝒯 → V → V} {s' : κ → 𝒯 → V → V →L[ℝ] V} {w : 𝒯 → V → V}
  {w' : 𝒯 → V → V →L[ℝ] V}

/-- The force is continuous on each simplex. -/
theorem IsEquilibrated.continuousOn_force (h : IsEquilibrated b 𝓝 o f S s s') (K : 𝒯) :
    ContinuousOn (f K) (convexHull ℝ (Set.range (b K))) := by
  have h1 : ContinuousOn (fun x => ∑ i, (-traceL V (s' i K x)) • o i)
      (convexHull ℝ (Set.range (b K))) := continuousOn_finsetSum _ fun i _ =>
    (((traceL V).continuous.comp_continuousOn (h.continuousOn i K)).fun_neg).smul
      continuousOn_const
  refine h1.congr fun x hx => ?_
  rw [← o.sum_repr (f K x)]
  refine sum_congr rfl fun i _ => ?_
  rw [o.repr_apply_apply, ← h.eq i K x hx]
  rfl

/-- A stress that is zero on a simplex is in equilibrium only without forces. -/
theorem IsEquilibrated.force_eq_zero (h : IsEquilibrated b 𝓝 o f S s s') {K : 𝒯}
    (hS : ∀ x ∈ convexHull ℝ (Set.range (b K)), S K x = 0) {x : V}
    (hx : x ∈ convexHull ℝ (Set.range (b K))) : f K x = 0 := by
  have h1 : ∀ i, ∀ y ∈ convexHull ℝ (Set.range (b K)), s i K y = 0 := fun i y hy =>
    ext_inner_right ℝ fun w => by
      rw [h.row i K y hy, hS y hy, _root_.zero_apply, inner_zero_right, inner_zero_left]
  have h2 : UniqueDiffWithinAt ℝ (convexHull ℝ (Set.range (b K))) x :=
    uniqueDiffWithinAt_convex (convex_convexHull ℝ _)
      (interior_convexHull_nonempty_iff_affineSpan_eq_top.2 (b K).tot) (subset_closure hx)
  refine InnerProductSpace.ext_inner_left_basis o.toBasis fun i => ?_
  have h3 := h2.eq (h.hasFDerivWithinAt i K x hx)
    ((hasFDerivWithinAt_const (0 : V) x _).congr (h1 i) (h1 i x hx))
  rw [o.coe_toBasis, ← h.eq i K x hx, h3, inner_zero_right]
  exact neg_eq_zero.2 (map_zero _)

omit [FiniteDimensional ℝ V] in
/-- The stress is continuous on each simplex. -/
theorem IsEquilibrated.continuousOn_stress (h : IsEquilibrated b 𝓝 o f S s s') (K : 𝒯) :
    ContinuousOn (S K) (convexHull ℝ (Set.range (b K))) := by
  have h1 : ContinuousOn (fun x => ∑ i, (innerSL ℝ (s i K x)).smulRight (o i))
      (convexHull ℝ (Set.range (b K))) := continuousOn_finsetSum _ fun i _ =>
    (((StrongDual.smulRightL ℝ V V).flip (o i)).continuous.comp
      (innerSL ℝ).continuous).comp_continuousOn fun x hx =>
        (h.hasFDerivWithinAt i K x hx).continuousWithinAt
  refine h1.congr fun x hx => ContinuousLinearMap.ext fun w => ?_
  rw [← o.sum_repr (S K x w)]
  refine Eq.trans (sum_congr rfl fun i _ => ?_)
    (map_sum (ContinuousLinearMap.apply ℝ V w) _ univ).symm
  rw [o.repr_apply_apply, ← h.row i K x hx]
  rfl

/-- The traction `S g` on a common face is continuous, where `g` is the gradient of the coordinate
of the face. -/
theorem IsEquilibrated.traction_eq (h : IsEquilibrated b 𝓝 o f S s s') {K L : 𝒯} {i j : Fin (n + 2)}
    (hf : meshFace b K i = meshFace b L j) {x : V} (hx : x ∈ convexHull ℝ (meshFace b K i)) :
    S K x (affineGrad ((b K).coord i)) = S L x (affineGrad ((b K).coord i)) := by
  have hK : x ∈ convexHull ℝ (Set.range (b K)) :=
    convexHull_mono (Set.range_comp_subset_range _ _) hx
  have hL : x ∈ convexHull ℝ (Set.range (b L)) :=
    convexHull_mono (Set.range_comp_subset_range _ _) (hf ▸ hx)
  refine InnerProductSpace.ext_inner_left_basis o.toBasis fun k => ?_
  have h1 := h.normal k K L i j hf x hx
  rw [← inner_affineGrad, ← inner_affineGrad, real_inner_comm (s k K x), h.row k K x hK,
    real_inner_comm (s k L x), h.row k L x hL] at h1
  rwa [o.coe_toBasis]

theorem IsEquilibrated.traction_eq_zero (h : IsEquilibrated b 𝓝 o f S s s') {K : 𝒯}
    {i : Fin (n + 2)} (hf : meshFace b K i ∈ 𝓝) {x : V} (hx : x ∈ convexHull ℝ (meshFace b K i)) :
    S K x (affineGrad ((b K).coord i)) = 0 := by
  have hK : x ∈ convexHull ℝ (Set.range (b K)) :=
    convexHull_mono (Set.range_comp_subset_range _ _) hx
  refine InnerProductSpace.ext_inner_left_basis o.toBasis fun k => ?_
  have h1 := h.normal_eq_zero k K i hf x hx
  rw [← inner_affineGrad, real_inner_comm, h.row k K x hK] at h1
  rwa [o.coe_toBasis, inner_zero_right]

/-! ### Tangential displacements and normal-normal stresses -/

/-- **Displacements with continuous tangential components**, zero on the faces in `𝓓`; the normal
component can jump. They are of class `C¹` on each simplex, with derivatives `v'`. -/
structure IsTangential (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) (𝓓 : Set (Set V)) (v : 𝒯 → V → V)
    (v' : 𝒯 → V → V →L[ℝ] V) : Prop where
  hasFDerivWithinAt : ∀ K, ∀ x ∈ convexHull ℝ (Set.range (b K)),
    HasFDerivWithinAt (v K) (v' K x) (convexHull ℝ (Set.range (b K))) x
  continuousOn : ∀ K, ContinuousOn (v' K) (convexHull ℝ (Set.range (b K)))
  trace_eq : ∀ K L i j, meshFace b K i = meshFace b L j → ∀ x ∈ convexHull ℝ (meshFace b K i),
    ∀ w, ((b K).coord i).linear w = 0 → ⟪v K x, w⟫_ℝ = ⟪v L x, w⟫_ℝ
  trace_eq_zero : ∀ K i, meshFace b K i ∈ 𝓓 → ∀ x ∈ convexHull ℝ (meshFace b K i),
    ∀ w, ((b K).coord i).linear w = 0 → ⟪v K x, w⟫_ℝ = 0

omit [FiniteDimensional ℝ V] in
theorem IsDisplacement.isTangential (h : IsDisplacement b 𝓓 w w') : IsTangential b 𝓓 w w' where
  hasFDerivWithinAt := h.hasFDerivWithinAt
  continuousOn := h.continuousOn
  trace_eq K L i j hf x hx _ _ := by rw [h.trace_eq K L i j hf x hx]
  trace_eq_zero K i hf x hx _ _ := by rw [h.trace_eq_zero K i hf x hx, inner_zero_left]

/-- **Stresses with continuous normal-normal component**, zero on the faces in `𝓝`. -/
structure IsNormalNormal (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) (𝓝 : Set (Set V))
    (S : 𝒯 → V → V →L[ℝ] V) : Prop where
  normal : ∀ K L i j, meshFace b K i = meshFace b L j → ∀ x ∈ convexHull ℝ (meshFace b K i),
    ⟪affineGrad ((b K).coord i), S K x (affineGrad ((b K).coord i))⟫_ℝ =
      ⟪affineGrad ((b K).coord i), S L x (affineGrad ((b K).coord i))⟫_ℝ
  normal_eq_zero : ∀ K i, meshFace b K i ∈ 𝓝 → ∀ x ∈ convexHull ℝ (meshFace b K i),
    ⟪affineGrad ((b K).coord i), S K x (affineGrad ((b K).coord i))⟫_ℝ = 0

theorem IsEquilibrated.isNormalNormal (h : IsEquilibrated b 𝓝 o f S s s') :
    IsNormalNormal b 𝓝 S where
  normal _ _ _ _ hf _ hx := by rw [h.traction_eq hf hx]
  normal_eq_zero _ _ hf _ hx := by rw [h.traction_eq_zero hf hx, inner_zero_right]

theorem isNormalNormal_zero (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) (𝓝 : Set (Set V)) :
    IsNormalNormal b 𝓝 0 :=
  ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ => inner_zero_right _⟩

theorem IsNormalNormal.add {T : 𝒯 → V → V →L[ℝ] V} (hS : IsNormalNormal b 𝓝 S)
    (hT : IsNormalNormal b 𝓝 T) : IsNormalNormal b 𝓝 (S + T) where
  normal K L i j hf x hx := by
    simp only [Pi.add_apply, _root_.add_apply, inner_add_right, hS.normal K L i j hf x hx,
      hT.normal K L i j hf x hx]
  normal_eq_zero K i hf x hx := by
    simp only [Pi.add_apply, _root_.add_apply, inner_add_right, hS.normal_eq_zero K i hf x hx,
      hT.normal_eq_zero K i hf x hx, add_zero]

theorem IsNormalNormal.smul (hS : IsNormalNormal b 𝓝 S) (c : ℝ) : IsNormalNormal b 𝓝 (c • S) where
  normal K L i j hf x hx := by
    simp only [Pi.smul_apply, _root_.smul_apply, real_inner_smul_right, hS.normal K L i j hf x hx]
  normal_eq_zero K i hf x hx := by
    simp only [Pi.smul_apply, _root_.smul_apply, real_inner_smul_right,
      hS.normal_eq_zero K i hf x hx, mul_zero]

/-- On a common face the gradients of the two coordinates are proportional. -/
theorem affineGrad_coord_eq_of_face_eq {K L : 𝒯} {i j : Fin (n + 2)}
    (h : meshFace b K i = meshFace b L j) : affineGrad ((b L).coord j) =
      (b L).coord j (b K i) • affineGrad ((b K).coord i) := ext_inner_right ℝ fun w => by
  rw [real_inner_smul_left, inner_affineGrad, inner_affineGrad, coord_linear_eq_of_face_eq h]

variable [Fintype 𝒯] [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ V] in
/-- **The divergence has mean zero**, if the displacement is zero on the whole boundary. -/
theorem IsDisplacement.sum_divergence_eq_zero {𝓑 : Set (Set V)} (hw : IsDisplacement b 𝓑 w w')
    (hb : IsConformingMesh b 𝓑) : ∑ K, μ.real (convexHull ℝ (Set.range (b K))) *
      simplexAverage (b K) (fun x => LinearMap.trace ℝ V (w' K x)) = 0 := by
  have h := sum_integral_mul_divergence μ hb hw.hasFDerivWithinAt hw.continuousOn
    (q := fun _ _ => 1) (q' := fun _ _ => 0)
    (fun _ x _ => hasFDerivWithinAt_const _ x _) (fun _ => continuousOn_const)
    (fun K L i j h x hx => ⟨hw.trace_eq K L i j h x hx, rfl⟩) hw.trace_eq_zero
  have h0 : ∀ K, simplexAverage (b K) (fun x => (0 : V →L[ℝ] ℝ) (w K x)) = 0 := fun K =>
    simplexAverage_const (b K) (0 : ℝ)
  simpa only [h0, mul_zero, sum_const_zero, neg_zero, one_mul] using h

omit [FiniteDimensional ℝ V] [Fintype 𝒯] in
/-- The terms of the two sides of a common face are opposite, if they are proportional as the
gradients of the two coordinates. -/
theorem IsConformingMesh.add_face_eq_zero {𝓑 : Set (Set V)} (hb : IsConformingMesh b 𝓑) {K L : 𝒯}
    {i j : Fin (n + 2)} (hne : (L, j) ≠ (K, i)) (h : meshFace b L j = meshFace b K i) {φ ψ : V → ℝ}
    (hφ : ∀ x ∈ convexHull ℝ (meshFace b K i), ψ x = (b L).coord j (b K i) * φ x) :
    μ.real (convexHull ℝ (Set.range (b K))) * simplexAverage (b K ∘ i.succAbove) φ +
      μ.real (convexHull ℝ (Set.range (b L))) * simplexAverage (b L ∘ j.succAbove) ψ = 0 := by
  have h1 := hb.volume_mul_coord μ hne.symm h.symm (b K i - b K (i.succAbove 0))
  have h2 : ((b L).coord j).linear (b K i - b K (i.succAbove 0)) = (b L).coord j (b K i) := by
    rw [coord_linear_eq_of_face_eq h.symm, coord_linear_sub, (b K).coord_apply_eq,
      (b K).coord_apply_ne (Fin.succAbove_ne i 0).symm, sub_zero, mul_one]
  rw [h2, coord_linear_sub, (b K).coord_apply_eq, (b K).coord_apply_ne
    (Fin.succAbove_ne i 0).symm, sub_zero, mul_one] at h1
  have h3 : simplexAverage (b L ∘ j.succAbove) ψ =
      (b L).coord j (b K i) * simplexAverage (b K ∘ i.succAbove) φ := by
    rw [simplexAverage_eq_of_range_eq ((b L).ind.injective.comp Fin.succAbove_right_injective)
      ((b K).ind.injective.comp Fin.succAbove_right_injective) h, ← smul_eq_mul,
      ← simplexAverage_smul]
    exact simplexAverage_congr hφ
  rw [h3, ← mul_assoc, h1]
  ring

/-- **The work of a stress** with continuous normal-normal component on a displacement with
continuous tangential components: on each simplex the integral of `S : ∇v`, without the one of
`(ν ⬝ S ν) (v ⬝ ν)` on the boundary. The factor `‖g‖⁻²` is there because the gradient `g` of a
coordinate is normal to the face, but is not a unit vector. -/
noncomputable def normalWork (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) (o : OrthonormalBasis κ ℝ V)
    (S : 𝒯 → V → V →L[ℝ] V) (v : 𝒯 → V → V) (v' : 𝒯 → V → V →L[ℝ] V) : ℝ :=
  ∑ K, μ.real (convexHull ℝ (Set.range (b K))) * (simplexAverage (b K)
    (fun x => frob o (S K x) (v' K x)) + (n + 1) * ∑ i, simplexAverage (b K ∘ i.succAbove) fun x =>
      (‖affineGrad ((b K).coord i)‖ ^ 2)⁻¹ *
        (⟪affineGrad ((b K).coord i), S K x (affineGrad ((b K).coord i))⟫_ℝ *
          ⟪affineGrad ((b K).coord i), v K x⟫_ℝ))

/-- **For a continuous displacement** there are no terms on the faces. -/
theorem IsNormalNormal.work_eq (hS : IsNormalNormal b 𝓝 S) (hw : IsDisplacement b 𝓓 w w')
    (hb : IsConformingMesh b (𝓓 ∪ 𝓝)) : normalWork μ b o S w w' =
      ∑ K, μ.real (convexHull ℝ (Set.range (b K))) * simplexAverage (b K)
        fun x => frob o (S K x) (w' K x) := by
  have h1 := hb.sum_eq_zero (f := fun p => μ.real (convexHull ℝ (Set.range (b p.1))) *
    simplexAverage (b p.1 ∘ p.2.succAbove) fun x => (‖affineGrad ((b p.1).coord p.2)‖ ^ 2)⁻¹ *
      (⟪affineGrad ((b p.1).coord p.2), S p.1 x (affineGrad ((b p.1).coord p.2))⟫_ℝ *
        ⟪affineGrad ((b p.1).coord p.2), w p.1 x⟫_ℝ)) (fun ⟨K, i⟩ ⟨L, j⟩ hne hf => ?_)
    fun ⟨K, i⟩ hf => ?_
  · rw [Fintype.sum_prod_type] at h1
    simp only [normalWork, mul_add, sum_add_distrib]
    rw [add_eq_left]
    refine Eq.trans ?_ ((congrArg (((n : ℝ) + 1) * ·) h1).trans (mul_zero _))
    rw [mul_sum]
    refine sum_congr rfl fun K _ => ?_
    rw [mul_left_comm, mul_sum]
  · refine hb.add_face_eq_zero μ hne hf fun x hx => ?_
    have hc : (b L).coord j (b K i) ≠ 0 := left_ne_zero_of_mul_eq_one
      (coord_mul_coord_of_face_eq hf.symm)
    rw [affineGrad_coord_eq_of_face_eq hf.symm, map_smul, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      ← hS.normal K L i j hf.symm x hx, ← hw.trace_eq K L i j hf.symm x hx]
    field_simp
  · refine mul_eq_zero_of_right _ ((simplexAverage_congr fun x hx => ?_).trans
      (simplexAverage_const (b K ∘ i.succAbove) (0 : ℝ)))
    rcases hf with hf | hf
    · rw [hw.trace_eq_zero K i hf x hx, inner_zero_right, mul_zero, mul_zero]
    · rw [hS.normal_eq_zero K i hf x hx, zero_mul, mul_zero]

omit [Fintype 𝒯] [MeasurableSpace V] [BorelSpace V] in
/-- **The divergence theorem for the work of a stress** on one simplex. -/
theorem IsEquilibrated.simplexAverage_work (h : IsEquilibrated b 𝓝 o f S s s') (K : 𝒯) {v : V → V}
    {v' : V → V →L[ℝ] V} (hv : ∀ x ∈ convexHull ℝ (Set.range (b K)),
      HasFDerivWithinAt v (v' x) (convexHull ℝ (Set.range (b K))) x)
    (hv' : ContinuousOn v' (convexHull ℝ (Set.range (b K)))) :
    simplexAverage (b K) (fun x => frob o (S K x) (v' x)) -
      simplexAverage (b K) (fun x => ⟪f K x, v x⟫_ℝ) = -((n + 1) * ∑ i,
        simplexAverage (b K ∘ i.succAbove) fun x =>
          ⟪v x, S K x (affineGrad ((b K).coord i))⟫_ℝ) := by
  have hvc : ContinuousOn v (convexHull ℝ (Set.range (b K))) := fun x hx =>
    (hv x hx).continuousWithinAt
  have hsc : ∀ i, ContinuousOn (s i K) (convexHull ℝ (Set.range (b K))) := fun i x hx =>
    (h.hasFDerivWithinAt i K x hx).continuousWithinAt
  -- the field `Sᵀ v`
  have h1 := simplexAverage_trace_fderiv (b K) (v := fun x => ∑ i, ⟪o i, v x⟫_ℝ • s i K x)
    (v' := fun x => ∑ i, (⟪o i, v x⟫_ℝ • s' i K x +
      ((innerSL ℝ (o i)).comp (v' x)).smulRight (s i K x)))
    (fun x hx => HasFDerivWithinAt.fun_sum fun i _ =>
      ((innerSL ℝ (o i)).hasFDerivAt.comp_hasFDerivWithinAt x (hv x hx)).smul
        (h.hasFDerivWithinAt i K x hx))
    (continuousOn_finsetSum _ fun i _ => ((continuousOn_const.inner (𝕜 := ℝ) hvc).smul
      (h.continuousOn i K)).add (((StrongDual.smulRightL ℝ V V).continuous.comp_continuousOn
        (continuousOn_const.clm_comp hv')).clm_apply (hsc i)))
  have h2 : ∀ x ∈ convexHull ℝ (Set.range (b K)), ∀ q, ∑ i, ⟪o i, v x⟫_ℝ * ⟪q, s i K x⟫_ℝ =
      ⟪v x, S K x q⟫_ℝ := fun x hx q => by
    rw [← o.sum_inner_mul_inner (v x) (S K x q)]
    exact sum_congr rfl fun i _ => by rw [← h.row i K x hx, real_inner_comm, real_inner_comm q]
  have hfc : ContinuousOn (fun x => frob o (S K x) (v' x)) (convexHull ℝ (Set.range (b K))) :=
    continuousOn_finsetSum _ fun k _ => ((h.continuousOn_stress K).clm_apply
      continuousOn_const).inner (𝕜 := ℝ) (hv'.clm_apply continuousOn_const)
  rw [← simplexAverage_sub hfc ((h.continuousOn_force K).inner (𝕜 := ℝ) hvc)]
  refine Eq.trans (simplexAverage_congr fun x hx => ?_) (h1.trans ?_)
  · set A := v' x
    have h3 : LinearMap.trace ℝ V ((∑ i, (⟪o i, v x⟫_ℝ • s' i K x +
        ((innerSL ℝ (o i)).comp A).smulRight (s i K x)) : V →L[ℝ] V) : V →ₗ[ℝ] V) =
          ∑ i, (⟪o i, v x⟫_ℝ * LinearMap.trace ℝ V (s' i K x) + ⟪o i, A (s i K x)⟫_ℝ) := by
      change traceL V _ = _
      rw [map_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [map_add, map_smul, smul_eq_mul]
      exact congrArg _ (LinearMap.trace_smulRight _ _)
    rw [h3, sum_add_distrib]
    have h4 : ∑ i, ⟪o i, v x⟫_ℝ * LinearMap.trace ℝ V (s' i K x) = -⟪f K x, v x⟫_ℝ := by
      rw [← o.sum_inner_mul_inner (f K x) (v x), ← sum_neg_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [real_inner_comm (o i) (f K x), ← h.eq i K x hx]
      ring
    have h5 : ∑ i, ⟪o i, A (s i K x)⟫_ℝ = frob o (S K x) A := by
      have h6 : ∀ i, ⟪o i, A (s i K x)⟫_ℝ = ∑ k, ⟪S K x (o k), o i⟫_ℝ * ⟪o i, A (o k)⟫_ℝ :=
        fun i => by
          conv_lhs => rw [← o.sum_repr (s i K x), map_sum, inner_sum]
          refine sum_congr rfl fun k _ => ?_
          rw [map_smul, real_inner_smul_right, o.repr_apply_apply, real_inner_comm, h.row i K x hx,
            real_inner_comm (o i)]
      simp only [h6]
      rw [sum_comm]
      exact sum_congr rfl fun k _ => o.sum_inner_mul_inner _ _
    rw [h4, h5]
    ring
  · rw [← mul_neg, ← sum_neg_distrib]
    push_cast
    refine congrArg _ (sum_congr rfl fun i _ => ?_)
    have h3 := simplexAverage_smul (b K ∘ i.succAbove) (-1) fun x =>
      ⟪v x, S K x (affineGrad ((b K).coord i))⟫_ℝ
    rw [neg_one_smul] at h3
    rw [← h3]
    refine simplexAverage_congr fun x hx => ?_
    rw [neg_one_smul, ← h2 x (convexHull_mono (Set.range_comp_subset_range _ _) hx), map_sum]
    exact congrArg _ (sum_congr rfl fun k _ => by rw [map_smul, inner_affineGrad, smul_eq_mul])

/-- **The principle of virtual work with tangential displacements**: the work of a stress in
equilibrium is the one of the force also if the normal component of the displacement jumps across
the faces. -/
theorem IsEquilibrated.normalWork_eq (h : IsEquilibrated b 𝓝 o f S s s')
    (hb : IsConformingMesh b (𝓓 ∪ 𝓝)) {v : 𝒯 → V → V} {v' : 𝒯 → V → V →L[ℝ] V}
    (hv : IsTangential b 𝓓 v v') : normalWork μ b o S v v' =
      ∑ K, μ.real (convexHull ℝ (Set.range (b K))) * simplexAverage (b K)
        fun x => ⟪f K x, v K x⟫_ℝ := by
  -- the tangential part of the traction
  set t : 𝒯 × Fin (n + 2) → V → V := fun p x => S p.1 x (affineGrad ((b p.1).coord p.2)) -
    ((‖affineGrad ((b p.1).coord p.2)‖ ^ 2)⁻¹ *
      ⟪affineGrad ((b p.1).coord p.2), S p.1 x (affineGrad ((b p.1).coord p.2))⟫_ℝ) •
        affineGrad ((b p.1).coord p.2)
  have ht : ∀ p x, ((b p.1).coord p.2).linear (t p x) = 0 := fun p x => by
    have h1 : ‖affineGrad ((b p.1).coord p.2)‖ ^ 2 ≠ 0 :=
      pow_ne_zero 2 (norm_ne_zero_iff.2 (affineGrad_coord_ne_zero _ _))
    simp only [t]
    rw [← inner_affineGrad, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      mul_right_comm, inv_mul_cancel₀ h1, one_mul, sub_self]
  have h1 := hb.sum_eq_zero (f := fun p => μ.real (convexHull ℝ (Set.range (b p.1))) *
    simplexAverage (b p.1 ∘ p.2.succAbove) fun x => ⟪v p.1 x, t p x⟫_ℝ)
    (fun ⟨K, i⟩ ⟨L, j⟩ hne hf => ?_) fun ⟨K, i⟩ hf => ?_
  · rw [Fintype.sum_prod_type] at h1
    rw [normalWork, ← sub_eq_zero, ← sum_sub_distrib]
    refine Eq.trans ?_ ((congrArg (-((n : ℝ) + 1) * ·) h1).trans (mul_zero _))
    rw [mul_sum]
    refine sum_congr rfl fun K _ => ?_
    have h2 := h.simplexAverage_work K (hv.hasFDerivWithinAt K) (hv.continuousOn K)
    have hvc : ContinuousOn (v K) (convexHull ℝ (Set.range (b K))) := fun x hx =>
      (hv.hasFDerivWithinAt K x hx).continuousWithinAt
    have h3 : ∀ i : Fin (n + 2),
        simplexAverage (b K ∘ i.succAbove) (fun x => ⟪v K x, t (K, i) x⟫_ℝ) =
        simplexAverage (b K ∘ i.succAbove) (fun x =>
          ⟪v K x, S K x (affineGrad ((b K).coord i))⟫_ℝ) -
        simplexAverage (b K ∘ i.succAbove) fun x => (‖affineGrad ((b K).coord i)‖ ^ 2)⁻¹ *
          (⟪affineGrad ((b K).coord i), S K x (affineGrad ((b K).coord i))⟫_ℝ *
            ⟪affineGrad ((b K).coord i), v K x⟫_ℝ) := fun i => by
      have hF : convexHull ℝ (Set.range (b K ∘ i.succAbove)) ⊆ convexHull ℝ (Set.range (b K)) :=
        convexHull_mono (Set.range_comp_subset_range _ _)
      have hSg := ((h.continuousOn_stress K).clm_apply
        (continuousOn_const (c := affineGrad ((b K).coord i)))).mono hF
      have hc1 := (hvc.mono hF).inner (𝕜 := ℝ) hSg
      have hc2 : ContinuousOn (fun x => (‖affineGrad ((b K).coord i)‖ ^ 2)⁻¹ *
          (⟪affineGrad ((b K).coord i), S K x (affineGrad ((b K).coord i))⟫_ℝ *
            ⟪affineGrad ((b K).coord i), v K x⟫_ℝ))
          (convexHull ℝ (Set.range (b K ∘ i.succAbove))) :=
        continuousOn_const.mul ((continuousOn_const.inner (𝕜 := ℝ) hSg).mul
          (continuousOn_const.inner (𝕜 := ℝ) (hvc.mono hF)))
      refine Eq.trans (simplexAverage_congr fun x _ => ?_) (simplexAverage_sub hc1 hc2)
      simp only [t]
      rw [inner_sub_right, real_inner_smul_right,
        real_inner_comm (affineGrad ((b K).coord i)) (v K x)]
      ring
    simp only [← mul_sum, h3, sum_sub_distrib]
    linear_combination μ.real (convexHull ℝ (Set.range (b K))) * h2
  · refine hb.add_face_eq_zero μ hne hf fun x hx => ?_
    have hc : (b L).coord j (b K i) ≠ 0 := left_ne_zero_of_mul_eq_one
      (coord_mul_coord_of_face_eq hf.symm)
    have h2 : t (L, j) x = (b L).coord j (b K i) • t (K, i) x := by
      simp only [t]
      rw [affineGrad_coord_eq_of_face_eq hf.symm, map_smul, real_inner_smul_left,
        real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
        ← h.traction_eq hf.symm hx, smul_sub, smul_smul, smul_smul]
      congr 2
      field_simp
    rw [h2, real_inner_smul_right, hv.trace_eq K L i j hf.symm x hx _ (ht (K, i) x)]
  · refine mul_eq_zero_of_right _ ((simplexAverage_congr fun x hx => ?_).trans
      (simplexAverage_const (b K ∘ i.succAbove) (0 : ℝ)))
    rcases hf with hf | hf
    · exact hv.trace_eq_zero K i hf x hx _ (ht (K, i) x)
    · simp only [t]
      rw [h.traction_eq_zero hf hx, inner_zero_right, mul_zero, zero_smul, sub_zero,
        inner_zero_right]

/-- **The principle of virtual work**: the work of the stress is the one of the force, for every
displacement that is zero on the faces in `𝓓`, if there is no traction on the other ones. -/
theorem IsEquilibrated.weak (h : IsEquilibrated b 𝓝 o f S s s') (hb : IsConformingMesh b (𝓓 ∪ 𝓝))
    (hw : IsDisplacement b 𝓓 w w') :
    ∑ K, μ.real (convexHull ℝ (Set.range (b K))) * simplexAverage (b K)
      (fun x => ∑ k, ⟪S K x (o k), w' K x (o k)⟫_ℝ - ⟪f K x, w K x⟫_ℝ) = 0 := by
  rw [← sub_eq_zero.2 ((h.isNormalNormal.work_eq (o := o) μ hw hb).symm.trans
    (h.normalWork_eq μ hb hw.isTangential)), ← sum_sub_distrib]
  refine sum_congr rfl fun K _ => ?_
  rw [← mul_sub, simplexAverage_sub (continuousOn_finsetSum _ fun k _ =>
    ((h.continuousOn_stress K).clm_apply continuousOn_const).inner (𝕜 := ℝ)
      ((hw.continuousOn K).clm_apply continuousOn_const)) ((h.continuousOn_force K).inner (𝕜 := ℝ)
        fun x hx => (hw.hasFDerivWithinAt K x hx).continuousWithinAt)]
  rfl

end NumericalAnalysis
