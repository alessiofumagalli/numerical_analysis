/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import Mathlib

/-!
# Linear projections and best approximation

`P` is a bounded linear operator that reproduces a subspace, such as an interpolation operator.
Its norm is the Lebesgue constant.
-/

@[expose] public section

namespace NumericalAnalysis

variable {𝕜 V : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- Quasi-optimality, constant `1 + ‖P‖`. -/
theorem norm_sub_projection_le (P : V →L[𝕜] V) {S : Submodule 𝕜 V} (hP : ∀ q ∈ S, P q = q) (f : V)
    {q : V} (hq : q ∈ S) : ‖f - P f‖ ≤ (1 + ‖P‖) * ‖f - q‖ := by
  have h : f - P f = (f - q) - P (f - q) := by
    rw [map_sub, hP q hq]
    abel
  rw [h, add_mul, one_mul]
  exact (norm_sub_le _ _).trans (by gcongr; exact P.le_opNorm _)

end NumericalAnalysis
