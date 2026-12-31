/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Approximation.LinearInterpolation
public import NumericalAnalysis.Quadrature.MidpointTrapezoid

/-!
# Truncation error of the theta method

The increment of `u` over one step is compared with the combination of the derivatives at the two
ends. The error is of order `k ^ 2` for any `θ` in `[0, 1]`, and of order `k ^ 3` for `θ = 1 / 2`.
-/

@[expose] public section

open MeasureTheory

namespace NumericalAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Truncation error of the theta method**, for any `θ` in `[0, 1]` and a derivative with
Lipschitz constant `L`. -/
theorem norm_sub_theta_rule_le {u u' : ℝ → E} {s k L θ : ℝ} (hk : 0 ≤ k)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hu : ∀ t ∈ Set.Icc s (s + k), HasDerivAt u (u' t) t)
    (hL : ∀ t ∈ Set.Icc s (s + k), ∀ r ∈ Set.Icc s (s + k), ‖u' r - u' t‖ ≤ L * |r - t|) :
    ‖u (s + k) - u s - k • (θ • u' (s + k) + (1 - θ) • u' s)‖ ≤ L / 2 * k ^ 2 := by
  have h0 : s ∈ Set.Icc s (s + k) := ⟨le_rfl, by linarith⟩
  have h1 : s + k ∈ Set.Icc s (s + k) := ⟨by linarith, le_rfl⟩
  have h2 := norm_sub_sub_smul_deriv_le_of_mem hu hL h0 h1
  have h3 := norm_sub_sub_smul_deriv_le_of_mem hu hL h1 h0
  rw [show s + k - s = k by ring] at h2
  rw [show s - (s + k) = -k by ring, neg_sq] at h3
  have h4 : u (s + k) - u s - k • (θ • u' (s + k) + (1 - θ) • u' s) =
      (1 - θ) • (u (s + k) - u s - k • u' s) - θ • (u s - u (s + k) - (-k) • u' (s + k)) := by
    module
  rw [h4]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hθ.1, Real.norm_of_nonneg (sub_nonneg.mpr hθ.2)]
  nlinarith [mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hθ.2), mul_le_mul_of_nonneg_left h3 hθ.1]

/-- **Truncation error of the Crank-Nicolson method**, for a second derivative with Lipschitz
constant `M`. -/
theorem norm_sub_trapezoidal_rule_le [CompleteSpace E] {u u' u'' : ℝ → E} {s k M : ℝ} (hk : 0 ≤ k)
    (hu : ∀ t ∈ Set.Icc s (s + k), HasDerivAt u (u' t) t)
    (hu' : ∀ t ∈ Set.Icc s (s + k), HasDerivAt u' (u'' t) t)
    (hc : ContinuousOn u'' (Set.Icc s (s + k)))
    (hM : ∀ t ∈ Set.Icc s (s + k), ∀ r ∈ Set.Icc s (s + k), ‖u'' r - u'' t‖ ≤ M * |r - t|) :
    ‖u (s + k) - u s - k • ((1 / 2 : ℝ) • u' (s + k) + (1 - 1 / 2 : ℝ) • u' s)‖ ≤
      M / 12 * k ^ 3 := by
  have hs : s ≤ s + k := by linarith
  have h1 := norm_integral_sub_trapezoid_le hs hu' hc hM
  have h2 : ∫ t in s..s + k, u' t = u (s + k) - u s := by
    rw [← Set.uIcc_of_le hs] at hu hu'
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt hu
      (ContinuousOn.intervalIntegrable fun t ht => ?_)
    exact (hu' t ht).continuousAt.continuousWithinAt
  rw [h2, show s + k - s = k by ring] at h1
  convert h1 using 2
  module

end NumericalAnalysis
