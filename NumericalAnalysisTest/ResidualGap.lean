/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FloatingPoint.ResidualGap

/-!
# Residual gap: numbers

Recurrences with known errors, where the gap is computed exactly and compared with the bounds.
-/

@[expose] public section

open scoped Matrix.Norms.Operator

namespace NumericalAnalysis.Test

/-- **Without errors** the recurrence gives the true residual, for any corrections. -/
theorem residual_gap_exact {V W : Type*} [AddCommGroup V] [AddCommGroup W] (A : V →+ W) (b : W)
    {x s : ℕ → V} {r : ℕ → W} (h0 : r 0 = b - A (x 0)) (hx : ∀ j, x (j + 1) = x j + s j)
    (hr : ∀ j, r (j + 1) = r j - A (s j)) (k : ℕ) : r k = b - A (x k) := by
  have h := residual_gap_eq A.toIntLinearMap b x s r k
  simp only [hx, hr, h0, AddMonoidHom.coe_toIntLinearMap, sub_self, map_zero, add_zero,
    Finset.sum_const_zero] at h
  exact (sub_eq_zero.mp h).symm

/-- **Constant errors**: `ξ` in the approximation and `η` in the residual, at each step. -/
theorem residual_gap_constant {x s r : ℕ → ℝ} {b ξ η : ℝ} (hx : ∀ j, x (j + 1) = x j + s j + ξ)
    (hr : ∀ j, r (j + 1) = r j - 2 * s j + η) (k : ℕ) :
    b - 2 * x k - r k = b - 2 * x 0 - r 0 - k * (2 * ξ + η) := by
  have h := residual_gap_eq (LinearMap.mulLeft ℝ (2 : ℝ)) b x s r k
  simpa [hx, hr, mul_add] using h

/-- **The bound is attained**: corrections equal to one, with errors `v` and `w`. -/
theorem residual_gap_attained {x r : ℕ → ℝ} {v w : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w) (hx0 : x 0 = 0)
    (hr0 : r 0 = 0) (hx : ∀ j, x (j + 1) = x j + 1 + v) (hr : ∀ j, r (j + 1) = r j - 2 * 1 + w)
    (k : ℕ) : |0 - 2 * x k - r k| = k * (2 * v + w) ∧ |0 - 2 * x k - r k| ≤ k * (2 * v + w) := by
  constructor
  · rw [residual_gap_constant (s := fun _ => 1) hx hr, hx0, hr0, ← abs_neg]
    rw [show -(0 - 2 * 0 - 0 - k * (2 * v + w)) = k * (2 * v + w) by ring]
    exact abs_of_nonneg (by positivity)
  · have h2 : ‖(2 : ℝ) • ContinuousLinearMap.id ℝ ℝ‖ = 2 := by
      rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_ofNat]
    have h := norm_residual_gap_le (A := (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (b := 0) (x := x)
      (s := fun _ => 1) (r := r) (k := k) (u := 0) (v := v) (u' := 0) (w := fun _ => w) le_rfl
      (fun _ => hw) (fun j _ => by simp [hx, abs_of_nonneg hv]) (fun j _ => by
        simp [hr, abs_of_nonneg hw])
    rw [h2] at h
    simpa [hx0, hr0, mul_add] using h

/-- **A large iterate destroys the accuracy**: `x / 3 = 1 / 3` with three digits, and the iterates
`0`, `1000`, `1`. The product `1000 / 3` is rounded to `333`. At the end the computed residual is
`1 / 3`, as at the beginning, while the solution is exact. -/
theorem residual_gap_large_iterate {x s r : ℕ → ℝ} (hx0 : x 0 = 0) (hx1 : x 1 = 1000)
    (hx2 : x 2 = 1) (hs0 : s 0 = 1000) (hs1 : s 1 = -999) (hr0 : r 0 = 1 / 3)
    (hr1 : r 1 = 1 / 3 - 333) (hr2 : r 2 = r 1 + 333) :
    1 / 3 - 3⁻¹ * x 2 - r 2 = -(1 / 3) ∧ |1 / 3 - 3⁻¹ * x 2 - r 2| ≤ 4 / 3 := by
  refine ⟨by rw [hx2, hr2, hr1]; norm_num, ?_⟩
  have h3 : ‖(3⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℝ‖ = 3⁻¹ := by
    rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, norm_inv, Real.norm_ofNat]
  have h := norm_residual_gap_le_of_norm_le (A := (3⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℝ)
    (b := 1 / 3) (x := x) (s := s) (r := r) (k := 2) (u := 0) (v := 0) (u' := 0) (w := 1 / 3000)
    (X := 1000) (D := 1000 / 3) le_rfl le_rfl (by norm_num) le_rfl one_pos (fun j hj => ?_)
    (fun j hj => ?_) (fun j hj => ?_) fun j hj => ?_
  · rw [h3] at h
    refine h.trans (le_of_eq ?_)
    norm_num [hx0, hr0]
  all_goals
    interval_cases j <;>
      norm_num [hx0, hx1, hx2, hs0, hs1, hr0, hr1, hr2, abs_of_pos, abs_of_neg]

/-! ### Two precisions -/

section Matrix

open Matrix

variable {A : Matrix (Fin 2) (Fin 2) ℝ} {b : Fin 2 → ℝ} {x p r q : ℕ → Fin 2 → ℝ} {a : ℕ → ℝ}

/-- **Products in low precision**: after one hundred steps with a matrix of norm three the true
residual can be `0.61`, also if the sums have sixteen digits and the computed residual is zero. -/
theorem residual_gap_low_precision (hA : ‖A‖ = 3) (h0 : r 0 = b - A *ᵥ x 0)
    (hq : ∀ j < 100, ∀ i, |q j i - (A *ᵥ p j) i| ≤ 1 / 1000 * ∑ l, |A i l| * |p j l|)
    (hx : ∀ j < 100, ∀ i, ∃ ε δ, |ε| ≤ 1 / 10 ^ 16 ∧ |δ| ≤ 1 / 10 ^ 16 ∧
      x (j + 1) i = (x j i + a j * p j i * (1 + ε)) * (1 + δ))
    (hr : ∀ j < 100, ∀ i, ∃ ε δ, |ε| ≤ 1 / 10 ^ 16 ∧ |δ| ≤ 1 / 10 ^ 16 ∧
      r (j + 1) i = (r j i + -(a j * q j i) * (1 + ε)) * (1 + δ))
    (hX : ∀ j ≤ 100, ‖x j‖ ≤ 1) (hD : ∀ j < 100, ‖b - A *ᵥ x j‖ ≤ 4) (h1 : r 100 = 0) :
    ‖b - A *ᵥ x 100‖ ≤ 61 / 100 := by
  have h := norm_residual_gap_float_le (by norm_num) (by norm_num) (by norm_num) hq hx hr hX hD
  rw [h1, sub_zero, h0, sub_self, norm_zero, hA] at h
  exact h.trans (by norm_num)

/-- **Products in high precision**: the same steps give twelve digits. -/
theorem residual_gap_high_precision (hA : ‖A‖ = 3) (h0 : r 0 = b - A *ᵥ x 0)
    (hq : ∀ j < 100, ∀ i, |q j i - (A *ᵥ p j) i| ≤ 1 / 10 ^ 15 * ∑ l, |A i l| * |p j l|)
    (hx : ∀ j < 100, ∀ i, ∃ ε δ, |ε| ≤ 1 / 10 ^ 16 ∧ |δ| ≤ 1 / 10 ^ 16 ∧
      x (j + 1) i = (x j i + a j * p j i * (1 + ε)) * (1 + δ))
    (hr : ∀ j < 100, ∀ i, ∃ ε δ, |ε| ≤ 1 / 10 ^ 16 ∧ |δ| ≤ 1 / 10 ^ 16 ∧
      r (j + 1) i = (r j i + -(a j * q j i) * (1 + ε)) * (1 + δ))
    (hX : ∀ j ≤ 100, ‖x j‖ ≤ 1) (hD : ∀ j < 100, ‖b - A *ᵥ x j‖ ≤ 4) (h1 : r 100 = 0) :
    ‖b - A *ᵥ x 100‖ ≤ 1 / 10 ^ 12 := by
  have h := norm_residual_gap_float_le (by norm_num) (by norm_num) (by norm_num) hq hx hr hX hD
  rw [h1, sub_zero, h0, sub_self, norm_zero, hA] at h
  exact h.trans (by norm_num)

end Matrix

/-- **The bound of one sum is attained** by two errors equal to the roundoff. -/
theorem float_axpy_attained {x t u : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    |(x + t * (1 + u)) * (1 + u) - (x + t)| = u * |x| + ((1 + u) ^ 2 - 1) * |t| ∧
      |(x + t * (1 + u)) * (1 + u) - (x + t)| ≤ u * |x| + ((1 + u) ^ 2 - 1) * |t| := by
  refine ⟨?_, abs_float_axpy_sub_le (abs_of_nonneg hu).le (abs_of_nonneg hu).le⟩
  rw [show (x + t * (1 + u)) * (1 + u) - (x + t) = u * x + ((1 + u) ^ 2 - 1) * t by ring,
    abs_of_nonneg hx, abs_of_nonneg ht, abs_of_nonneg]
  exact add_nonneg (mul_nonneg hu hx) (mul_nonneg (by nlinarith) ht)

/-- **The sum `3 + 2 / 3` with two decimal digits**: `2 / 3` is rounded to `0.67` and `3.67` to
`3.7`. -/
theorem float_axpy_two_digits : |(37 / 10 : ℝ) - (3 + 2 / 3)| = 1 / 30 ∧
    |(37 / 10 : ℝ) - (3 + 2 / 3)| ≤ 1 / 100 * |3| + ((1 + 1 / 100) ^ 2 - 1) * |2 / 3| := by
  refine ⟨by norm_num [abs_of_pos], ?_⟩
  have h := abs_float_axpy_sub_le (x := 3) (t := 2 / 3) (ε := 1 / 200) (δ := 3 / 367)
    (u := 1 / 100) (by norm_num [abs_of_pos]) (by norm_num [abs_of_pos])
  rwa [show (3 + 2 / 3 * (1 + 1 / 200)) * (1 + 3 / 367) = (37 / 10 : ℝ) by norm_num] at h

end NumericalAnalysis.Test
