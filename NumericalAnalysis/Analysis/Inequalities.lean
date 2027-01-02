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

/-- The Cauchy-Schwarz inequality for the square of a sum. -/
theorem add_sq_le_add_mul_add {α δ s t x y : ℝ} (hα : 0 ≤ α) (hδ : 0 ≤ δ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hx : x ^ 2 ≤ α * s) (hy : y ^ 2 ≤ δ * t) : (x + y) ^ 2 ≤ (α + δ) * (s + t) := by
  have h1 : (2 * (x * y)) ^ 2 ≤ (α * t + δ * s) ^ 2 := by
    have h2 := mul_le_mul hx hy (sq_nonneg y) (mul_nonneg hα hs)
    nlinarith [sq_nonneg (α * t - δ * s)]
  have h3 := (abs_le_of_sq_le_sq' h1 (by positivity)).2
  nlinarith

/-- A sequence with `a (k + 1) ≤ ρ a k + c` and `ρ < 1` decreases like `ρ ^ k`, up to
`c / (1 - ρ)`. -/
theorem le_pow_mul_add_div {a : ℕ → ℝ} {ρ c : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (hc : 0 ≤ c)
    (h : ∀ k, a (k + 1) ≤ ρ * a k + c) (k : ℕ) : a k ≤ ρ ^ k * a 0 + c / (1 - ρ) := by
  have h1 : 0 < 1 - ρ := sub_pos.mpr hρ1
  induction k with
  | zero => simpa using div_nonneg hc h1.le
  | succ k ih =>
    calc a (k + 1) ≤ ρ * (ρ ^ k * a 0 + c / (1 - ρ)) + c := (h k).trans (by gcongr)
      _ = _ := by field_simp; ring

end NumericalAnalysis
