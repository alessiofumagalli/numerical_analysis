/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FiniteElement.PolynomialStress
public import NumericalAnalysisTest.Mesh

/-! The hypotheses on the discrete stresses can be satisfied, with a rotation that is not zero. -/

@[expose] public section

open scoped InnerProductSpace

namespace NumericalAnalysis.Test

/-- Stresses with two components: the first one is the deviatoric part and sees the rotation, the
second one is the trace and the divergence. -/
theorem isStableStress_example : IsStableStress (LinearMap.fst ℝ ℝ ℝ) (LinearMap.snd ℝ ℝ ℝ)
    (LinearMap.snd ℝ ℝ ℝ) 2 ⊤ ⊤ ⊤ 0 1 1 where
  trace_nonneg := le_rfl
  div_nonneg := zero_le_one
  asym_nonneg := zero_le_one
  div_mem _ _ := Submodule.mem_top
  trace_le τ _ h := by rw [zero_mul]; exact h.le
  exists_stress v _ r _ := ⟨(r, v), Submodule.mem_top, fun _ _ => rfl, fun _ _ => rfl, by
    have h : ‖r‖ ^ 2 + ‖v‖ ^ 2 / 2 ≤ (1 * ‖v‖ + 1 * ‖r‖) ^ 2 := by
      nlinarith [norm_nonneg r, norm_nonneg v, mul_nonneg (norm_nonneg r) (norm_nonneg v)]
    exact Real.sqrt_le_iff.2 ⟨by positivity, h⟩⟩

/-- **The hypotheses on the stresses on a mesh can be satisfied**, on two simplices of any
dimension, with the velocities of degree two. -/
theorem exists_isStressSpace {n : ℕ} {κ V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Fintype κ] [MeasurableSpace V] [BorelSpace V]
    (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure] (b : AffineBasis (Fin (n + 2)) ℝ V)
    (o : OrthonormalBasis κ ℝ V) :
    IsStressSpace μ (twoMesh b) o (lagrangeVelocity (twoMesh b) (twoBoundary b) 2)
      (polyStress μ (twoMesh b) o 1) :=
  isStressSpace_polyStress le_rfl (isConformingMesh_twoMesh b) le_rfl

end NumericalAnalysis.Test
