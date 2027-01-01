/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import Mathlib

/-!
# Well-posedness and condition numbers

A problem is given through its resolvent `G : D → X`, datum to solution, on the set `S` of
admissible data. Condition numbers take values in `[0, ∞]`; the value `∞` means ill-posed.
-/

@[expose] public section

open scoped ENNReal Topology

namespace NumericalAnalysis

section Normed

variable {D X : Type*} [NormedAddCommGroup D] [NormedAddCommGroup X]

/-- Lipschitz dependence on the data at `d`, with constant `K`. -/
def DependsLipschitzAt (G : D → X) (S : Set D) (K : ℝ) (d : D) : Prop :=
  ∀ e ∈ S, ‖G e - G d‖ ≤ K * ‖e - d‖

/-- Absolute condition number at `d`. -/
noncomputable def condAbs (G : D → X) (S : Set D) (d : D) : ℝ≥0∞ :=
  ⨆ e ∈ S \ {d}, ‖G e - G d‖ₑ / ‖e - d‖ₑ

/-- Relative condition number at `d`, meaningful for `d ≠ 0` and `G d ≠ 0`. -/
noncomputable def condRel (G : D → X) (S : Set D) (d : D) : ℝ≥0∞ :=
  ⨆ e ∈ S \ {d}, (‖G e - G d‖ₑ / ‖G d‖ₑ) / (‖e - d‖ₑ / ‖d‖ₑ)

/-- `condAbs` is the smallest Lipschitz constant at `d`. -/
theorem condAbs_le_iff (G : D → X) (S : Set D) (d : D) {K : ℝ} (hK : 0 ≤ K) :
    condAbs G S d ≤ ENNReal.ofReal K ↔ DependsLipschitzAt G S K d := by
  simp only [condAbs, iSup₂_le_iff, DependsLipschitzAt]
  refine forall_congr' fun e => ?_
  by_cases he : e = d
  · simp [he]
  · have h0 : e - d ≠ 0 := sub_ne_zero.mpr he
    rw [ENNReal.div_le_iff (eNorm_ne_zero.mpr h0) eNorm_ne_top, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_mul hK, ENNReal.ofReal_le_ofReal_iff (by positivity)]
    simp [he]

theorem condRel_eq (G : D → X) (S : Set D) {d : D} (hd : d ≠ 0) (hG : G d ≠ 0) :
    condRel G S d = condAbs G S d * (‖d‖ₑ / ‖G d‖ₑ) := by
  simp only [condRel, condAbs, ENNReal.iSup_mul]
  refine iSup_congr fun e => iSup_congr fun _ => ?_
  have hd' : ‖d‖ₑ ≠ 0 := eNorm_ne_zero.mpr hd
  have hG' : ‖G d‖ₑ ≠ 0 := eNorm_ne_zero.mpr hG
  rw [div_eq_mul_inv (_ / _) (_ / _), ENNReal.inv_div (.inl eNorm_ne_top) (.inl hd')]
  simp only [div_eq_mul_inv]
  ring

end Normed

/-- The derivative of the resolvent bounds the condition number from below. Equality fails in
general, for instance where the derivative vanishes and `G` is not locally constant. -/
theorem enorm_fderiv_le_condAbs {D X : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {G : D → X} {S : Set D} {d : D} {G' : D →L[ℝ] X}
    (hS : S ∈ 𝓝 d) (hG : HasFDerivAt G G' d) : ‖G'‖ₑ ≤ condAbs G S d := by
  by_cases htop : condAbs G S d = ⊤
  · simp [htop]
  have hle := (condAbs_le_iff G S d ENNReal.toReal_nonneg).mp (ENNReal.ofReal_toReal htop).ge
  have h := hG.le_of_lip' ENNReal.toReal_nonneg (Filter.eventually_of_mem hS hle)
  rw [← ofReal_norm, ← ENNReal.ofReal_toReal htop]
  exact ENNReal.ofReal_le_ofReal h

end NumericalAnalysis
