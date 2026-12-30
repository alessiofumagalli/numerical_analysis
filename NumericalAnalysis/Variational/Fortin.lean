module

public import Mathlib

@[expose] public section

namespace NumericalAnalysis

variable {V Q : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- Fortin operator for the form b and the pair (Vh, Qh), with continuity constant C. -/
structure IsFortin (b : V →L[ℝ] Q →L[ℝ] ℝ) (Vh : Submodule ℝ V)
    (Qh : Submodule ℝ Q) (Pi : V →L[ℝ] V) (C : ℝ) : Prop where
  mem : ∀ v, Pi v ∈ Vh
  commute : ∀ v, ∀ q ∈ Qh, b (Pi v) q = b v q
  bound : ∀ v, ‖Pi v‖ ≤ C * ‖v‖

end NumericalAnalysis
