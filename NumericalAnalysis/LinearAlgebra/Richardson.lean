/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import Mathlib

/-!
# Richardson iteration for symmetric positive definite operators

`A` is symmetric on a real inner product space with `m ‖x‖² ≤ ⟪A x, x⟫ ≤ M ‖x‖²`; the iteration
operator is `1 - ω A`.
-/

@[expose] public section

open scoped InnerProductSpace

namespace NumericalAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Contraction factor of Richardson's iteration, `max |1 - ω m| |1 - ω M|`. -/
theorem norm_one_sub_smul_le {A : H →L[ℝ] H} (hA : A.IsSymmetric) {m M : ℝ}
    (hm : ∀ x, m * ‖x‖ ^ 2 ≤ ⟪A x, x⟫_ℝ) (hM : ∀ x, ⟪A x, x⟫_ℝ ≤ M * ‖x‖ ^ 2) (ω : ℝ) :
    ‖1 - ω • A‖ ≤ max |1 - ω * m| |1 - ω * M| := by
  have hT : (1 - ω • A).IsSymmetric := fun x y => by
    have h := hA x y
    simp only [ContinuousLinearMap.coe_coe] at h
    simp [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, h]
  rw [ContinuousLinearMap.norm_eq_iSup_rayleighQuotient _ hT]
  refine ciSup_le fun x => ?_
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hx2 : 0 < ‖x‖ ^ 2 := by positivity
  set r := ⟪A x, x⟫_ℝ / ‖x‖ ^ 2
  have hr : (1 - ω • A).rayleighQuotient x = 1 - ω * r := by
    simp only [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply]
    simp [inner_sub_left, inner_smul_left, sub_div, hx2.ne', mul_div_assoc, r]
  have h1 : m ≤ r := (le_div_iff₀ hx2).mpr (hm x)
  have h2 : r ≤ M := (div_le_iff₀ hx2).mpr (hM x)
  rw [hr, abs_le]
  rcases le_total 0 ω with hω | hω
  · have h3 := mul_le_mul_of_nonneg_left h1 hω
    have h4 := mul_le_mul_of_nonneg_left h2 hω
    constructor
    · linarith [neg_abs_le (1 - ω * M), le_max_right |1 - ω * m| |1 - ω * M|]
    · linarith [le_abs_self (1 - ω * m), le_max_left |1 - ω * m| |1 - ω * M|]
  · have h3 := mul_le_mul_of_nonpos_left h1 hω
    have h4 := mul_le_mul_of_nonpos_left h2 hω
    constructor
    · linarith [neg_abs_le (1 - ω * m), le_max_left |1 - ω * m| |1 - ω * M|]
    · linarith [le_abs_self (1 - ω * M), le_max_right |1 - ω * m| |1 - ω * M|]

/-- With `ω = 2 / (m + M)` the factor is `(M - m) / (M + m)`. -/
theorem norm_one_sub_optimal_smul_le {A : H →L[ℝ] H} (hA : A.IsSymmetric) {m M : ℝ} (hm0 : 0 < m)
    (hmM : m ≤ M) (hm : ∀ x, m * ‖x‖ ^ 2 ≤ ⟪A x, x⟫_ℝ) (hM : ∀ x, ⟪A x, x⟫_ℝ ≤ M * ‖x‖ ^ 2) :
    ‖1 - (2 / (m + M)) • A‖ ≤ (M - m) / (M + m) := by
  have hs : 0 < M + m := by linarith
  have h0 : 0 ≤ (M - m) / (M + m) := div_nonneg (by linarith) hs.le
  have hs' : m + M ≠ 0 := by linarith
  have h1 : 1 - 2 / (m + M) * m = (M - m) / (M + m) := by
    rw [add_comm M m]
    field_simp
    ring
  have h2 : 1 - 2 / (m + M) * M = -((M - m) / (M + m)) := by
    rw [add_comm M m]
    field_simp
    ring
  have h := norm_one_sub_smul_le hA hm hM (2 / (m + M))
  rwa [h1, h2, abs_neg, max_self, abs_of_nonneg h0] at h

/-- No other parameter gives a smaller factor. -/
theorem optimal_factor_le {m M : ℝ} (hm0 : 0 < m) (hmM : m ≤ M) (ω : ℝ) :
    (M - m) / (M + m) ≤ max |1 - ω * m| |1 - ω * M| := by
  have hs : 0 < M + m := by linarith
  rw [div_le_iff₀ hs]
  have h1 := (le_abs_self (1 - ω * m)).trans (le_max_left _ |1 - ω * M|)
  have h2 := (neg_abs_le (1 - ω * M)).trans' (neg_le_neg (le_max_right |1 - ω * m| _))
  nlinarith [mul_le_mul_of_nonneg_left h1 (hm0.le.trans hmM), mul_le_mul_of_nonneg_left h2 hm0.le]

end NumericalAnalysis
