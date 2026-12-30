/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Analysis.Taylor

/-!
# Linear interpolation between two points

Vector valued, with explicit constants. The derivative is assumed Lipschitz with constant `M`.

## Main results

* `norm_sub_lineInterp_le`: error `M / 2 * ν (1 - ν) h ^ 2` at the point that divides an interval of
  length `h` in the ratio `ν`.
* `norm_sub_lineInterp_le_div_eight`: the uniform bound `M h ^ 2 / 8`.
-/

@[expose] public section

open Set

namespace NumericalAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- First order Taylor bound on both sides of the base point `c`. -/
theorem norm_sub_sub_smul_deriv_le_of_mem {g g' : ℝ → E} {a b c t M : ℝ}
    (hg : ∀ s ∈ Icc a b, HasDerivAt g (g' s) s)
    (hM : ∀ s ∈ Icc a b, ∀ r ∈ Icc a b, ‖g' r - g' s‖ ≤ M * |r - s|) (hc : c ∈ Icc a b)
    (ht : t ∈ Icc a b) : ‖g t - g c - (t - c) • g' c‖ ≤ M / 2 * (t - c) ^ 2 := by
  rcases le_total c t with h | h
  · exact norm_sub_sub_smul_deriv_le h (fun s hs => hg s ⟨hc.1.trans hs.1, hs.2.trans ht.2⟩)
      fun s hs => by
        have := hM c hc s ⟨hc.1.trans hs.1, hs.2.trans ht.2⟩
        rwa [abs_of_nonneg (sub_nonneg.mpr hs.1)] at this
  · -- reflect the interval
    have hmem : ∀ s ∈ Icc (-c) (-t), -s ∈ Icc a b := fun s hs =>
      ⟨by linarith [hs.2, ht.1], by linarith [hs.1, hc.2]⟩
    have h1 := norm_sub_sub_smul_deriv_le (g := fun s => g (-s)) (g' := fun s => -g' (-s))
      (a := -c) (b := -t) (L := M) (neg_le_neg h)
      (fun s hs => by
        have h2 := (hg (-s) (hmem s hs)).scomp s (hasDerivAt_neg s)
        rw [neg_one_smul] at h2
        exact h2)
      (fun s hs => by
        have h2 := hM c hc (-s) (hmem s hs)
        rw [abs_of_nonpos (by linarith [hs.1])] at h2
        rw [neg_neg, ← norm_neg]
        exact (le_of_eq (congrArg norm (by abel))).trans (h2.trans (le_of_eq (by ring))))
    simp only [neg_neg] at h1
    convert h1 using 2
    · module
    · ring

/-- **Linear interpolation**: the error at the point `(1 - ν) a + ν b` is at most
`M / 2 * ν (1 - ν) (b - a) ^ 2`. -/
theorem norm_sub_lineInterp_le {g g' : ℝ → E} {a b M ν : ℝ} (hab : a ≤ b)
    (hg : ∀ s ∈ Icc a b, HasDerivAt g (g' s) s)
    (hM : ∀ s ∈ Icc a b, ∀ r ∈ Icc a b, ‖g' r - g' s‖ ≤ M * |r - s|) (hν : ν ∈ Icc 0 1) :
    ‖g ((1 - ν) * a + ν * b) - ((1 - ν) • g a + ν • g b)‖ ≤
      M / 2 * (ν * (1 - ν)) * (b - a) ^ 2 := by
  obtain ⟨h0, h1⟩ := hν
  set c := (1 - ν) * a + ν * b with hcdef
  have hc : c ∈ Icc a b := by constructor <;> nlinarith
  have ha := norm_sub_sub_smul_deriv_le_of_mem hg hM hc (left_mem_Icc.mpr hab)
  have hb := norm_sub_sub_smul_deriv_le_of_mem hg hM hc (right_mem_Icc.mpr hab)
  have h2 : g c - ((1 - ν) • g a + ν • g b) =
      -((1 - ν) • (g a - g c - (a - c) • g' c) + ν • (g b - g c - (b - c) • g' c)) := by
    simp only [hcdef]
    module
  rw [h2, norm_neg]
  calc _ ≤ (1 - ν) * (M / 2 * (a - c) ^ 2) + ν * (M / 2 * (b - c) ^ 2) := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg h0, Real.norm_of_nonneg (sub_nonneg.mpr h1)]
        gcongr
    _ = _ := by simp only [hcdef]; ring

/-- The uniform bound for linear interpolation, constant `M / 8`. -/
theorem norm_sub_lineInterp_le_div_eight {g g' : ℝ → E} {a b M ν : ℝ} (hab : a ≤ b) (hM0 : 0 ≤ M)
    (hg : ∀ s ∈ Icc a b, HasDerivAt g (g' s) s)
    (hM : ∀ s ∈ Icc a b, ∀ r ∈ Icc a b, ‖g' r - g' s‖ ≤ M * |r - s|) (hν : ν ∈ Icc 0 1) :
    ‖g ((1 - ν) * a + ν * b) - ((1 - ν) • g a + ν • g b)‖ ≤ M / 8 * (b - a) ^ 2 := by
  refine (norm_sub_lineInterp_le hab hg hM hν).trans ?_
  have h1 : ν * (1 - ν) ≤ 1 / 4 := by nlinarith [sq_nonneg (ν - 1 / 2)]
  calc _ ≤ M / 2 * (1 / 4) * (b - a) ^ 2 := by gcongr
    _ = _ := by ring

end NumericalAnalysis
