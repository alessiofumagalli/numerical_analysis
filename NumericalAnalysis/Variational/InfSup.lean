/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import Mathlib

/-!
# Inf-sup conditions and quasi-optimality
-/

@[expose] public section

namespace NumericalAnalysis

variable {V W Q : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- Discrete inf-sup condition with a constant independent of h. -/
def UniformInfSup {ι : Type*} (b : V →L[ℝ] Q →L[ℝ] ℝ)
    (Vh : ι → Submodule ℝ V) (Qh : ι → Submodule ℝ Q) : Prop :=
  ∃ β > 0, ∀ h, ∀ q ∈ Qh h, β * ‖q‖ ≤ ‖(b.flip q).comp (Vh h).subtypeL‖

/-- Quasi-optimality under a discrete inf-sup condition. -/
theorem quasi_optimal (a : V →L[ℝ] W →L[ℝ] ℝ)
    (Vh : Submodule ℝ V) (Wh : Submodule ℝ W) {u uh : V} {β : ℝ} (hβ : 0 < β)
    (hinfsup : ∀ v ∈ Vh, β * ‖v‖ ≤ ‖(a v).comp Wh.subtypeL‖)
    (huh_mem : uh ∈ Vh) (horth : ∀ w ∈ Wh, a (u - uh) w = 0) :
    ∀ vh ∈ Vh, ‖u - uh‖ ≤ (1 + ‖a‖ / β) * ‖u - vh‖ := by
  intro vh hvh
  -- by orthogonality, a(uh - vh, ·) and a(u - vh, ·) agree on Wh
  have hcomp : (a (uh - vh)).comp Wh.subtypeL = (a (u - vh)).comp Wh.subtypeL := by
    ext w
    have h := horth w w.property
    simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
    rw [← sub_add_sub_cancel u uh vh, map_add, add_apply, h, zero_add]
  have hbound : β * ‖uh - vh‖ ≤ ‖a‖ * ‖u - vh‖ := calc
    β * ‖uh - vh‖ ≤ ‖(a (uh - vh)).comp Wh.subtypeL‖ := hinfsup _ (Vh.sub_mem huh_mem hvh)
    _ = ‖(a (u - vh)).comp Wh.subtypeL‖ := by rw [hcomp]
    _ ≤ ‖a (u - vh)‖ * ‖Wh.subtypeL‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖a (u - vh)‖ * 1 :=
        mul_le_mul_of_nonneg_left (Submodule.norm_subtypeL_le Wh) (norm_nonneg _)
    _ ≤ ‖a‖ * ‖u - vh‖ := by rw [mul_one]; exact a.le_opNorm _
  have hdiv : ‖uh - vh‖ ≤ ‖a‖ / β * ‖u - vh‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hβ]
    linarith
  have htri : ‖u - uh‖ ≤ ‖u - vh‖ + ‖uh - vh‖ := by
    rw [norm_sub_rev uh vh]
    exact norm_sub_le_norm_sub_add_norm_sub u vh uh
  rw [add_mul, one_mul]
  linarith

end NumericalAnalysis
