/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import Mathlib

/-!
# Richardson extrapolation
-/

@[expose] public section

namespace NumericalAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Richardson extrapolation**: if `A h` and `A (δ h)` approximate `α` with the same leading term
`h ^ p • c` and remainder at most `C h ^ q`, the combination that cancels the leading term has error
at most `C (δ ^ q + δ ^ p) / (1 - δ ^ p) * h ^ q`. -/
theorem norm_richardson_sub_le {A : ℝ → E} {α c : E} {C δ h : ℝ} {p q : ℕ} (hδ : 0 ≤ δ)
    (hδp : δ ^ p < 1) (h1 : ‖A h - α - h ^ p • c‖ ≤ C * h ^ q)
    (h2 : ‖A (δ * h) - α - (δ * h) ^ p • c‖ ≤ C * (δ * h) ^ q) :
    ‖(1 - δ ^ p)⁻¹ • (A (δ * h) - δ ^ p • A h) - α‖ ≤
      C * (δ ^ q + δ ^ p) / (1 - δ ^ p) * h ^ q := by
  have hd : 0 < 1 - δ ^ p := sub_pos.mpr hδp
  have h3 : (1 - δ ^ p)⁻¹ • (A (δ * h) - δ ^ p • A h) - α = (1 - δ ^ p)⁻¹ •
      ((A (δ * h) - α - (δ * h) ^ p • c) - δ ^ p • (A h - α - h ^ p • c)) := by
    have h4 : α = (1 - δ ^ p)⁻¹ • ((1 - δ ^ p) • α) := by
      rw [smul_smul, inv_mul_cancel₀ hd.ne', one_smul]
    nth_rw 1 [h4]
    rw [← smul_sub, mul_pow]
    congr 1
    module
  rw [h3, norm_smul, norm_inv, Real.norm_of_nonneg hd.le, inv_mul_eq_div, div_mul_eq_mul_div]
  gcongr
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_pow, Real.norm_of_nonneg hδ]
  have h5 := mul_le_mul_of_nonneg_left h1 (pow_nonneg hδ p)
  rw [mul_pow δ h q] at h2
  linarith

end NumericalAnalysis
