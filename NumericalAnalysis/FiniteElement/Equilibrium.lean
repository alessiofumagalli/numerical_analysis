/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FiniteElement.MeshIntegration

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

variable [Fintype 𝒯] [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ V] in
/-- **The divergence of a velocity has mean zero**, if the velocity is zero on the boundary. -/
theorem IsVelocity.sum_divergence_eq_zero {𝓑 : Set (Set V)} {v : 𝒯 → V → V}
    (hv : IsVelocity b 𝓑 v) (hb : IsConformingMesh b 𝓑) :
    ∑ K, μ.real (convexHull ℝ (Set.range (b K))) *
      simplexAverage (b K) (fun x => LinearMap.trace ℝ V (fderiv ℝ (v K) x)) = 0 := by
  have h := sum_integral_mul_divergence μ hb (v := v) (v' := fun K => fderiv ℝ (v K))
    (fun K x _ => ((hv.contDiff K).differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt)
    (fun K => ((hv.contDiff K).continuous_fderiv one_ne_zero).continuousOn)
    (q := fun _ _ => 1) (q' := fun _ _ => 0)
    (fun _ x _ => hasFDerivWithinAt_const _ x _) (fun _ => continuousOn_const)
    (fun K L i j h x hx => ⟨hv.trace_eq K L i j h x hx, rfl⟩) hv.trace_eq_zero
  have h0 : ∀ K, simplexAverage (b K) (fun x => (0 : V →L[ℝ] ℝ) (v K x)) = 0 := fun K =>
    simplexAverage_const (b K) (0 : ℝ)
  simpa only [h0, mul_zero, sum_const_zero, neg_zero, one_mul] using h

/-- **The principle of virtual work**: the work of the stress is the one of the force, for every
displacement that is zero on the faces in `𝓓`, if there is no traction on the other ones. -/
theorem IsEquilibrated.weak (h : IsEquilibrated b 𝓝 o f S s s') (hb : IsConformingMesh b (𝓓 ∪ 𝓝))
    (hw : IsDisplacement b 𝓓 w w') :
    ∑ K, μ.real (convexHull ℝ (Set.range (b K))) * simplexAverage (b K)
      (fun x => ∑ k, ⟪S K x (o k), w' K x (o k)⟫_ℝ - ⟪f K x, w K x⟫_ℝ) = 0 := by
  have hwc : ∀ K, ContinuousOn (w K) (convexHull ℝ (Set.range (b K))) := fun K x hx =>
    (hw.hasFDerivWithinAt K x hx).continuousWithinAt
  have h1 := fun i => sum_integral_divergence_smul μ hb (h.hasFDerivWithinAt i)
    (h.continuousOn i) (q := fun K x => ⟪o i, w K x⟫_ℝ)
    (q' := fun K x => (innerSL ℝ (o i)).comp (w' K x))
    (fun K x hx => (innerSL ℝ (o i)).hasFDerivAt.comp_hasFDerivWithinAt x
      (hw.hasFDerivWithinAt K x hx))
    (fun K => continuousOn_const.clm_comp (hw.continuousOn K))
    (fun K L k l e x hx => ⟨by rw [hw.trace_eq K L k l e x hx], h.normal i K L k l e x hx⟩)
    fun K k e x hx => e.elim
      (fun e => by rw [hw.trace_eq_zero K k e x hx, inner_zero_right, zero_mul])
      fun e => by rw [h.normal_eq_zero i K k e x hx, mul_zero]
  have hi : ∀ i K, ContinuousOn (fun x => ⟪o i, w K x⟫_ℝ * LinearMap.trace ℝ V (s' i K x) +
      ((innerSL ℝ (o i)).comp (w' K x)) (s i K x)) (convexHull ℝ (Set.range (b K))) :=
    fun i K => ((continuousOn_const (c := o i)).inner (𝕜 := ℝ) (hwc K) |>.fun_mul
      ((traceL V).continuous.comp_continuousOn (h.continuousOn i K))).fun_add
        (((continuousOn_const (c := innerSL ℝ (o i))).clm_comp (hw.continuousOn K)).clm_apply
          fun x hx => (h.hasFDerivWithinAt i K x hx).continuousWithinAt)
  rw [← sum_eq_zero (s := univ) fun i _ => h1 i, sum_comm]
  refine sum_congr rfl fun K _ => ?_
  rw [← mul_sum, ← simplexAverage_sum univ fun i _ => hi i K]
  refine congrArg _ (simplexAverage_congr fun x hx => ?_)
  change _ = ∑ i, (⟪o i, w K x⟫_ℝ * LinearMap.trace ℝ V (s' i K x) +
    ⟪o i, w' K x (s i K x)⟫_ℝ)
  set A := w' K x
  have h3 : ∀ i, ⟪o i, A (s i K x)⟫_ℝ = ∑ k, ⟪S K x (o k), o i⟫_ℝ * ⟪o i, A (o k)⟫_ℝ := fun i => by
    conv_lhs => rw [← o.sum_repr (s i K x), map_sum, inner_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [map_smul, real_inner_smul_right, o.repr_apply_apply, real_inner_comm, h.row i K x hx,
      real_inner_comm (o i)]
  have h4 : ∀ i, LinearMap.trace ℝ V (s' i K x) = -⟪f K x, o i⟫_ℝ := fun i => by
    rw [real_inner_comm, ← h.eq i K x hx, neg_neg]
  simp only [h3, h4, sum_add_distrib]
  rw [sum_comm]
  simp only [o.sum_inner_mul_inner]
  rw [← o.sum_inner_mul_inner (f K x) (w K x), ← sub_eq_zero]
  have h5 : ∑ i, ⟪o i, w K x⟫_ℝ * -⟪f K x, o i⟫_ℝ = -∑ i, ⟪f K x, o i⟫_ℝ * ⟪o i, w K x⟫_ℝ := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [h5]
  ring

end NumericalAnalysis
