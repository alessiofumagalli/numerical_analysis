/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import Mathlib

/-!
# Elementary inequalities
-/

@[expose] public section

namespace NumericalAnalysis

/-- Young's inequality with a parameter. -/
theorem young_eps (a b : ℝ) {ε : ℝ} (hε : 0 < ε) :
    a * b ≤ ε / 2 * a ^ 2 + b ^ 2 / (2 * ε) := by
  -- the gap between the two sides is a square
  have hgap : ε / 2 * a ^ 2 + b ^ 2 / (2 * ε) - a * b
      = (ε * a - b) ^ 2 / (2 * ε) := by
    field_simp
    ring
  have hpos : 0 ≤ (ε * a - b) ^ 2 / (2 * ε) := by positivity
  linarith

/-- Division by the norm, without excluding zero. -/
theorem mul_le_of_mul_sq_le {α M x : ℝ} (hx : 0 ≤ x) (hM : 0 ≤ M) (h : α * x ^ 2 ≤ M * x) :
    α * x ≤ M := by
  rcases hx.eq_or_lt with h0 | h0
  · rwa [← h0, mul_zero]
  · exact le_of_mul_le_mul_right (by linarith) h0

/-- The Cauchy-Schwarz inequality in the plane. -/
theorem mul_add_mul_le_sqrt_mul_sqrt (p r x y : ℝ) :
    p * x + r * y ≤ √(p ^ 2 + r ^ 2) * √(x ^ 2 + y ^ 2) := by
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  nlinarith [sq_nonneg (p * y - r * x)]

end NumericalAnalysis
