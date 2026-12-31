/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import Mathlib
public import NumericalAnalysis.Variational.InfSup

/-!
# Fortin operators and Fortin's criterion
-/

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

/-- Fortin's criterion: the discrete inf-sup constant is at least `β / C`. -/
theorem IsFortin.inf_sup {b : V →L[ℝ] Q →L[ℝ] ℝ} {Vh : Submodule ℝ V} {Qh : Submodule ℝ Q}
    {Pi : V →L[ℝ] V} {C β : ℝ} (h : IsFortin b Vh Qh Pi C) (hC : 0 < C)
    (hb : ∀ q ∈ Qh, β * ‖q‖ ≤ ‖b.flip q‖) :
    ∀ q ∈ Qh, β / C * ‖q‖ ≤ ‖(b.flip q).comp Vh.subtypeL‖ := by
  intro q hq
  have h1 : ‖b.flip q‖ ≤ ‖(b.flip q).comp Vh.subtypeL‖ * C := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    calc ‖b.flip q v‖ = ‖(b.flip q).comp Vh.subtypeL ⟨Pi v, h.mem v⟩‖ :=
          congrArg norm (h.commute v q hq).symm
      _ ≤ ‖(b.flip q).comp Vh.subtypeL‖ * ‖Pi v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖(b.flip q).comp Vh.subtypeL‖ * (C * ‖v‖) := by gcongr; exact h.bound v
      _ = _ := by ring
  rw [div_mul_eq_mul_div, div_le_iff₀ hC]
  exact (hb q hq).trans h1

/-- Fortin operators bounded uniformly in `h` give the uniform inf-sup condition. -/
theorem uniformInfSup_of_isFortin {ι : Type*} {b : V →L[ℝ] Q →L[ℝ] ℝ} {Vh : ι → Submodule ℝ V}
    {Qh : ι → Submodule ℝ Q} {Pi : ι → V →L[ℝ] V} {C β : ℝ} (hC : 0 < C) (hβ : 0 < β)
    (hb : ∀ q, β * ‖q‖ ≤ ‖b.flip q‖) (h : ∀ i, IsFortin b (Vh i) (Qh i) (Pi i) C) :
    UniformInfSup b Vh Qh :=
  ⟨β / C, div_pos hβ hC, fun i => (h i).inf_sup hC fun q _ => hb q⟩

/-- **Construction in two steps**: a stable operator `P`, corrected by an operator `R` that
preserves the form `b` and is stable on the error of `P`. -/
theorem isFortin_add_correction {b : V →L[ℝ] Q →L[ℝ] ℝ} {Vh : Submodule ℝ V}
    {Qh : Submodule ℝ Q} {P R : V →L[ℝ] V} {c₁ c₂ : ℝ} (hP : ∀ v, P v ∈ Vh) (hR : ∀ v, R v ∈ Vh)
    (hb : ∀ v, ∀ q ∈ Qh, b (R v) q = b v q) (h₁ : ∀ v, ‖P v‖ ≤ c₁ * ‖v‖)
    (h₂ : ∀ v, ‖R (v - P v)‖ ≤ c₂ * ‖v‖) :
    IsFortin b Vh Qh (P + R.comp (ContinuousLinearMap.id ℝ V - P)) (c₁ + c₂) where
  mem v := Vh.add_mem (hP v) (hR _)
  commute v q hq := by
    change b (P v + R (v - P v)) q = b v q
    rw [map_add, add_apply, hb _ q hq, ← add_apply, ← map_add, add_sub_cancel]
  bound v := by
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h₁ v) (h₂ v))

end NumericalAnalysis
