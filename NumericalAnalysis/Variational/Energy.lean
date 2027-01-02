/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Tactic

/-!
# The energy of a bilinear form
-/

@[expose] public section

namespace NumericalAnalysis

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The energy `a (v, v) / 2 - f v`. -/
noncomputable def energy (a : V →L[ℝ] V →L[ℝ] ℝ) (f : V →L[ℝ] ℝ) (v : V) : ℝ :=
  a v v / 2 - f v

theorem energy_add (a : V →L[ℝ] V →L[ℝ] ℝ) (hsymm : ∀ v w, a v w = a w v) (f : V →L[ℝ] ℝ)
    (u w : V) : energy a f (u + w) = energy a f u + (a u w - f w) + a w w / 2 := by
  simp only [energy, map_add, add_apply, hsymm w u]
  ring

end NumericalAnalysis
