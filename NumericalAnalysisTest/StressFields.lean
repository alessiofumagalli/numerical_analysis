/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysisTest.ElasticPairs
public import NumericalAnalysisTest.StokesOperators

/-!
# Stresses on a mesh: constant ones, rows, split mesh, energy

A constant stress is in the spaces of the mixed elements if and only if its trace is zero. The error
of the discrete displacement is not larger than the energy of the exact one.
-/

@[expose] public section

open Finset MeasureTheory
open scoped InnerProductSpace

namespace NumericalAnalysis.Test

attribute [-simp] AffineBasis.linear_eq_sumCoords

/-! ### The rows -/

/-- **The rows of a matrix.** -/
theorem stressRow_plane (S : Bool → Space 2 → Space 2 →L[ℝ] Space 2) (K : Bool) (x : Space 2)
    {a b c d : ℝ} (h : S K x = mat a b c d) :
    stressRow (EuclideanSpace.basisFun (Fin 2) ℝ) S 0 K x = !₂[a, b] ∧
      stressRow (EuclideanSpace.basisFun (Fin 2) ℝ) S 1 K x = !₂[c, d] := by
  constructor <;> refine ext_inner_right ℝ fun w => ?_ <;>
    rw [stressRow, h] <;> refine (ContinuousLinearMap.adjoint_inner_left _ _ _).trans ?_ <;>
      simp [inner_plane]

/-- The rows of the identity are the vectors of the basis. -/
theorem stressRow_id {𝒯 κ V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Fintype κ] (o : OrthonormalBasis κ ℝ V) (i : κ) (K : 𝒯) (x : V) :
    stressRow o (fun _ _ => .id ℝ V) i K x = o i := by
  refine ext_inner_right ℝ fun w => ?_
  rw [stressRow]
  exact ContinuousLinearMap.adjoint_inner_left _ _ _

/-! ### The constant stresses -/

section Any

variable {n : ℕ} {𝒯 κ V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Fintype κ] [Fintype 𝒯] [MeasurableSpace V] {μ : Measure V}
  {b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V} {o : OrthonormalBasis κ ℝ V} {k : ℕ}

/-- The mean of the trace of a constant stress. -/
theorem integral_trace_const (A : V →L[ℝ] V) :
    BrokenL2.integral μ (traceOp μ b (constField b fun _ => A, 0)) =
      size μ b * LinearMap.trace ℝ V A := by
  change ∑ K, μ.real (convexHull ℝ (Set.range (b K))) *
    simplexAverage (b K) (fun _ => LinearMap.trace ℝ V A) = _
  rw [size, sum_mul]
  exact sum_congr rfl fun K _ => by rw [simplexAverage_const]

/-- **A constant stress without trace** is in the space, for every degree. -/
theorem isPolyStress_const {A : V →L[ℝ] V} (hA : LinearMap.trace ℝ V A = 0) :
    IsPolyStress μ b o k (constField b fun _ => A, 0) where
  mem K i j := by
    have h := (polySimplex (b K) k).smul_mem ⟪o i, A (o j)⟫_ℝ
      (polySimplex_mono (Nat.zero_le k) (one_mem_polySimplex_zero (b := b K)))
    refine (congrArg (· ∈ polySimplex (b K) k) (funext fun x => ?_)).mpr h
    exact (mul_one _).symm
  normal _ _ _ _ _ _ _ _ := rfl
  div_eq i K x := by
    have h : stressRow o (constField b fun _ => A).val i K = fun _ => rowL (o i) A := rfl
    rw [h, fderiv_const_apply]
    exact (map_zero _).trans (inner_zero_right (o i)).symm
  div_const _ _ := rfl
  mean_trace := by rw [integral_trace_const, hA, mul_zero]

/-- **The identity is not in the space**: the trace has mean `d`. -/
theorem not_isPolyStress_id [Nonempty κ] (hb : 0 < size μ b) :
    ¬IsPolyStress μ b o k (constField b fun _ => .id ℝ V, 0) := fun h => by
  have h1 := h.mean_trace
  rw [integral_trace_const, ContinuousLinearMap.coe_id, LinearMap.trace_id,
    Module.finrank_eq_card_basis o.toBasis] at h1
  exact (mul_pos hb (Nat.cast_pos.2 Fintype.card_pos)).ne' h1

/-- **The spaces of the mixed elements** on one simplex, with the velocities of degree two and with
the stresses of any degree. -/
theorem isStressSpace_one [BorelSpace V] [μ.IsAddHaarMeasure] (c : AffineBasis (Fin (n + 2)) ℝ V)
    (hk : 1 ≤ k) : IsStressSpace μ (oneMesh c) o
      (lagrangeVelocity (oneMesh c) (oneBoundary c) (k + 1)) (polyStress μ (oneMesh c) o k) :=
  isStressSpace_polyStress hk (isConformingMesh_oneMesh c) le_rfl

/-- **The mean of the trace has to be zero**: all the stresses together are not a space of
stresses. -/
theorem not_isStressSpace_top [Nonempty κ] (hb : 0 < size μ b) (𝓥 : Submodule ℝ (𝒯 → V → V)) :
    ¬IsStressSpace μ b o 𝓥 ⊤ := fun h => by
  have h1 := h.mean_trace (constField b fun _ => .id ℝ V, 0) Submodule.mem_top
  rw [integral_trace_const, ContinuousLinearMap.coe_id, LinearMap.trace_id,
    Module.finrank_eq_card_basis o.toBasis] at h1
  exact (mul_pos hb (Nat.cast_pos.2 Fintype.card_pos)).ne' h1

omit [FiniteDimensional ℝ V] in
/-- **The integral on the split mesh** is the one on the mesh. -/
theorem integral_toSplit [BorelSpace V] [μ.IsAddHaarMeasure] (q : brokenContinuous b ℝ) :
    BrokenL2.integral μ (toSplit b ℝ q) = BrokenL2.integral μ q :=
  sum_splitMesh q.property

/-! ### The energy of the error -/

/-- **The energy of the error** is at most that of the exact solution: zero is a discrete
displacement. -/
theorem IsFixture.elastic_energy_le [BorelSpace V] [μ.IsAddHaarMeasure] {𝓑 : Set (Set V)}
    (hb : IsFixture b 𝓑) {G l : ℝ} (hG : 0 ≤ G) (hl : 0 ≤ l) {f : 𝒯 → V → V} {u : V → V}
    {u' : 𝒯 → V → V →L[ℝ] V} {s : κ → 𝒯 → V → V} {s' : κ → 𝒯 → V → V →L[ℝ] V}
    (hu : IsElasticSolution b 𝓑 ∅ o G l f u u' s s') {v : 𝒯 → V → V}
    (hv : IsElasticFEM μ b o G l f (lagrangeVelocity b 𝓑 k) v) :
    2 * G * strainNorm μ b o (fun K x => u' K x - fderiv ℝ (v K) x) ^ 2 +
        l * meshNorm μ b (fun K x => LinearMap.trace ℝ V (u' K x - fderiv ℝ (v K) x :
          V →L[ℝ] V)) ^ 2 ≤
      2 * G * strainNorm μ b o u' ^ 2 +
        l * meshNorm μ b (fun K x => LinearMap.trace ℝ V (u' K x)) ^ 2 := by
  have h := elastic_fem_energy hG hl hu ((Set.union_empty 𝓑).symm ▸ hb.conforming)
    (fun v hv => isVelocity_of_mem_lagrange hv) hv (Submodule.zero_mem _)
  have h1 (K : 𝒯) (x : V) : u' K x - fderiv ℝ ((0 : 𝒯 → V → V) K) x = u' K x := by
    rw [show (0 : 𝒯 → V → V) K = fun _ => 0 from rfl, fderiv_const_apply, sub_zero]
  simpa only [h1] using h

theorem elastic_energy_one [BorelSpace V] [μ.IsAddHaarMeasure] (c : AffineBasis (Fin (n + 2)) ℝ V)
    {G l : ℝ} (hG : 0 ≤ G) (hl : 0 ≤ l) {f : Unit → V → V} {u : V → V}
    {u' : Unit → V → V →L[ℝ] V} {s : κ → Unit → V → V} {s' : κ → Unit → V → V →L[ℝ] V}
    (hu : IsElasticSolution (oneMesh c) (oneBoundary c) ∅ o G l f u u' s s') {v : Unit → V → V}
    (hv : IsElasticFEM μ (oneMesh c) o G l f
      (lagrangeVelocity (oneMesh c) (oneBoundary c) k) v) :
    2 * G * strainNorm μ (oneMesh c) o (fun K x => u' K x - fderiv ℝ (v K) x) ^ 2 ≤
      2 * G * strainNorm μ (oneMesh c) o u' ^ 2 +
        l * meshNorm μ (oneMesh c) (fun K x => LinearMap.trace ℝ V (u' K x)) ^ 2 :=
  (le_add_of_nonneg_right (by positivity)).trans
    ((isFixture_oneMesh c).elastic_energy_le hG hl hu hv)

end Any

/-! ### The jets of the transport problem -/

/-- **The jet of a smooth solution**: gradient, value and divergence of the flux. -/
theorem transport_jet {n : ℕ} {𝒯 V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V} {𝓑 : Set (Set V)}
    {u : V → ℝ} (d : TransportData 𝒯 V) {ε : ℝ} (hε : 0 < ε) (hd : ∀ K, d.ε K = ε)
    (hu : ContDiff ℝ 2 u) (h0 : ∀ F ∈ 𝓑, ∀ x ∈ convexHull ℝ F, u x = 0) (K : 𝒯) (x : V) :
    (isTransportSolution_smooth (b := b) d hε hd hu h0).jet.val K x =
      (gradient u x, u x, -LinearMap.trace ℝ V (ε • hess u x)) := by
  change ((d.ε K)⁻¹ • d.ε K • gradient u x, u x, -LinearMap.trace ℝ V (d.ε K • hess u x)) = _
  rw [hd, inv_smul_smul₀ hε.ne']

/-- **The parabola**: `(2 - 2 x, x (2 - x), 2 ε)`. -/
theorem transport_jet_para (d : TransportData Bool ℝ) {ε : ℝ} (hε : 0 < ε) (hd : ∀ K, d.ε K = ε)
    (K : Bool) (x : ℝ) :
    (isTransportSolution_smooth (b := twoMesh unitSeg) d hε hd contDiff_para para_eq_zero).jet.val
      K x = (2 - 2 * x, para x, 2 * ε) := by
  have h (x : ℝ) : gradient para x = 2 - 2 * x := by
    refine ext_inner_right ℝ fun w => ?_
    have h1 : ⟪gradient para x, w⟫_ℝ = fderiv ℝ para x w :=
      InnerProductSpace.toDual_symm_apply
    rw [h1, fderiv_para]
    simp
  have h2 : hess para x = toMap (-2) := by
    refine (hasFDerivAt_gradient contDiff_para x).unique ?_
    rw [show gradient para = fun x => 2 - 2 * x from funext h]
    have h3 : HasDerivAt (fun x : ℝ => 2 - 2 * x) (-(2 * 1)) x :=
      ((hasDerivAt_id x).const_mul 2).const_sub 2
    rw [mul_one] at h3
    exact h3.hasFDerivAt
  refine (transport_jet d hε hd contDiff_para para_eq_zero K x).trans ?_
  rw [h, h2, map_smul, trace_toMap]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  rw [smul_eq_mul]
  ring

/-- **The norm of a stress on two intervals**: for the stress one the volume is `2`, and each one of
the four faces counts one. -/
theorem normalStressNorm_line {J : Type*} [Fintype J] (o : OrthonormalBasis J ℝ ℝ) :
    normalStressNorm volume (twoMesh unitSeg) o (fun _ _ => toMap 1) ^ 2 =
      2 + faceNorm volume (twoMesh unitSeg) (fun _ _ => 1) ^ 2 := by
  have h : normalNormal (twoMesh unitSeg) (fun _ _ => toMap 1) = fun _ _ => 1 :=
    funext₂ fun p x => normalNormal_line (fun _ => 1) p x
  have h1 : (Fintype.card J : ℝ) = 1 := by
    rw [← Module.finrank_eq_card_basis o.toBasis, Module.finrank_self, Nat.cast_one]
  rw [normalStressNorm, h, Real.sq_sqrt (by positivity), gradNorm_sq, Fintype.sum_bool, volume_two,
    volume_two]
  simp only [simplexAverage_const]
  norm_num [h1]

end NumericalAnalysis.Test
