/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FiniteElement.Korn
public import NumericalAnalysis.FiniteElement.StressTrace
public import NumericalAnalysis.LinearAlgebra.VelocityStress

/-!
# Stresses with weak symmetry on a mesh, from the velocities of the Stokes problem

## Main results

* `isEquilibrated_velocityStress`: the stress of a continuous velocity, smooth on each simplex, has
  continuous normal components and no divergence.
-/

@[expose] public section

open Finset MeasureTheory
open scoped InnerProductSpace

namespace NumericalAnalysis

variable {n : ℕ} {𝒯 κ V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Fintype κ] {o : OrthonormalBasis κ ℝ V}
  {b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V} {φ : 𝒯 → V → V} {Ω : V →L[ℝ] V}

/-- **The stress of a continuous velocity**, of class `C²` on each simplex, is in equilibrium
without forces. -/
theorem isEquilibrated_velocityStress (hΩ : ContinuousLinearMap.adjoint Ω = -Ω)
    (hφ : ∀ K, ContDiff ℝ 2 (φ K))
    (htr : ∀ K L i j, meshFace b K i = meshFace b L j → ∀ x ∈ convexHull ℝ (meshFace b K i),
      φ K x = φ L x) :
    IsEquilibrated b ∅ o 0 (fun K x => velocityStress Ω (fderiv ℝ (φ K) x))
      (fun i K x => velocityStressRow Ω (o i) (fderiv ℝ (φ K) x))
      fun i K x => velocityStressRow Ω (o i) ∘L fderiv ℝ (fderiv ℝ (φ K)) x where
  row i K x _ w := inner_velocityStressRow _ _
  hasFDerivWithinAt i K x _ := ((velocityStressRow Ω (o i)).hasFDerivAt.comp x
    (((hφ K).fderiv_right (m := 1) le_rfl).differentiable one_ne_zero x).hasFDerivAt)
      |>.hasFDerivWithinAt
  continuousOn i K := (continuous_const.clm_comp
    (((hφ K).fderiv_right (m := 1) le_rfl).continuous_fderiv one_ne_zero)).continuousOn
  normal i K L k l h x hx := by
    have h1 := fderiv_eq_of_eq_zero_on_face (b K) k
      (((hφ K).differentiable two_ne_zero x).hasFDerivAt.sub
        ((hφ L).differentiable two_ne_zero x).hasFDerivAt) hx
      fun y hy => sub_eq_zero.2 (htr K L k l h y hy)
    have h2 := velocityStress_normal hΩ ((b K).coord k).linear h1 (o i)
    rwa [map_sub, map_sub, sub_eq_zero] at h2
  normal_eq_zero _ _ _ h := h.elim
  eq i K x _ := by
    have h1 := trace_velocityStressRow hΩ (D := fderiv ℝ (fderiv ℝ (φ K)) x)
      (fun v w => (hφ K).contDiffAt.isSymmSndFDerivAt (by simp) v w) (o i)
    rw [h1, neg_zero]
    exact (inner_zero_right (o i)).symm

end NumericalAnalysis
