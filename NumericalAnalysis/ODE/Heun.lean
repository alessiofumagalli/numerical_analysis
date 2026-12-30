/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.ODE.OneStep
public import NumericalAnalysis.Quadrature.MidpointTrapezoid

/-!
# Heun's method

The explicit two-stage Runge-Kutta method of order two.

## Main results

* `norm_heunIncrement_sub_le`: Lipschitz constant `Λ (1 + h Λ / 2)` of the increment.
* `norm_heun_local_error_le`: local error `(M / 12 + Λ M₂ / 4) h ^ 3`.
* `heun_norm_sub_le`: global error of order two with explicit constants.
-/

@[expose] public section

open Set

namespace NumericalAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Increment function of Heun's method. -/
noncomputable def heunIncrement (f : ℝ → E → E) (h t : ℝ) (v : E) : E :=
  (1 / 2 : ℝ) • (f t v + f (t + h) (v + h • f t v))

/-- The increment of Heun's method is Lipschitz with constant `Λ (1 + h Λ / 2)`. -/
theorem norm_heunIncrement_sub_le {f : ℝ → E → E} {h Λ : ℝ} (hh : 0 ≤ h) (hΛ : 0 ≤ Λ)
    (hf : ∀ t v w, ‖f t v - f t w‖ ≤ Λ * ‖v - w‖) (t : ℝ) (v w : E) :
    ‖heunIncrement f h t v - heunIncrement f h t w‖ ≤ Λ * (1 + h * Λ / 2) * ‖v - w‖ := by
  have h1 : heunIncrement f h t v - heunIncrement f h t w = (1 / 2 : ℝ) • ((f t v - f t w) +
      (f (t + h) (v + h • f t v) - f (t + h) (w + h • f t w))) := by
    simp only [heunIncrement]; module
  have h2 : ‖v + h • f t v - (w + h • f t w)‖ ≤ (1 + h * Λ) * ‖v - w‖ := by
    have : v + h • f t v - (w + h • f t w) = (v - w) + h • (f t v - f t w) := by module
    rw [this]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hh]
    have := mul_le_mul_of_nonneg_left (hf t v w) hh
    linarith
  rw [h1, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have h3 := (hf (t + h) (v + h • f t v) (w + h • f t w)).trans
    (mul_le_mul_of_nonneg_left h2 hΛ)
  have h4 := norm_add_le (f t v - f t w)
    (f (t + h) (v + h • f t v) - f (t + h) (w + h • f t w))
  linarith [hf t v w]

/-- Local error of Heun's method: trapezoidal rule plus the error of the predictor. `y₂` is the
second derivative of the solution, bounded by `M₂` and Lipschitz with constant `M`. -/
theorem norm_heun_local_error_le [CompleteSpace E] {f : ℝ → E → E} {y y₂ : ℝ → E}
    {t h Λ M M₂ : ℝ} (hh : 0 ≤ h) (hΛ : 0 ≤ Λ) (hf : ∀ t v w, ‖f t v - f t w‖ ≤ Λ * ‖v - w‖)
    (hy : ∀ s ∈ Icc t (t + h), HasDerivAt y (f s (y s)) s)
    (hy₂ : ∀ s ∈ Icc t (t + h), HasDerivAt (fun s => f s (y s)) (y₂ s) s)
    (hM₂ : ∀ s ∈ Icc t (t + h), ‖y₂ s‖ ≤ M₂)
    (hM : ∀ s ∈ Icc t (t + h), ∀ r ∈ Icc t (t + h), ‖y₂ r - y₂ s‖ ≤ M * |r - s|) :
    ‖y (t + h) - y t - h • heunIncrement f h t (y t)‖ ≤ (M / 12 + Λ * M₂ / 4) * h ^ 3 := by
  have hth : t ≤ t + h := by linarith
  have hyc : ContinuousOn (fun s => f s (y s)) (Icc t (t + h)) := fun s hs =>
    (hy₂ s hs).continuousAt.continuousWithinAt
  have hy₂c : ContinuousOn y₂ (Icc t (t + h)) :=
    (LipschitzOnWith.of_dist_le_mul (K := M.toNNReal) fun r hr s hs => by
      rw [dist_eq_norm, Real.dist_eq]
      exact (hM s hs r hr).trans (by gcongr; exact Real.le_coe_toNNReal M)).continuousOn
  have hint : ∫ s in t..(t + h), f s (y s) = y (t + h) - y t :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => hy s (by rwa [uIcc_of_le hth] at hs))
      (by rw [← uIcc_of_le hth] at hyc; exact hyc.intervalIntegrable)
  have h1 := norm_integral_sub_trapezoid_le hth hy₂ hy₂c hM
  rw [hint, add_sub_cancel_left] at h1
  -- predictor: forward Euler
  have h2 : ‖y (t + h) - (y t + h • f t (y t))‖ ≤ M₂ / 2 * h ^ 2 := by
    have h3 := norm_sub_sub_smul_deriv_le hth hy fun s hs => by
      have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun r hr => (hy₂ r hr).hasDerivWithinAt) hM₂ (convex_Icc _ _) (left_mem_Icc.mpr hth) hs
      rwa [Real.norm_of_nonneg (sub_nonneg.mpr hs.1)] at this
    rw [add_sub_cancel_left] at h3
    exact (le_of_eq (congrArg norm (by abel))).trans h3
  have h4 : y (t + h) - y t - h • heunIncrement f h t (y t) =
      (y (t + h) - y t - (h / 2) • (f t (y t) + f (t + h) (y (t + h)))) +
      (h / 2) • (f (t + h) (y (t + h)) - f (t + h) (y t + h • f t (y t))) := by
    simp only [heunIncrement]; module
  rw [h4]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ h / 2)]
  have h5 := mul_le_mul_of_nonneg_left ((hf (t + h) _ _).trans (mul_le_mul_of_nonneg_left h2 hΛ))
    (by linarith : 0 ≤ h / 2)
  linarith

/-- **Heun's method** has order two. -/
theorem heun_norm_sub_le [CompleteSpace E] {f : ℝ → E → E} {y y₂ : ℝ → E} {u : ℕ → E}
    {t₀ h Λ M M₂ : ℝ} (hh : 0 < h) (hΛ : 0 ≤ Λ) (hM0 : 0 ≤ M) (hM₂0 : 0 ≤ M₂) {N : ℕ}
    (hf : ∀ t v w, ‖f t v - f t w‖ ≤ Λ * ‖v - w‖)
    (hy : ∀ s ∈ Icc t₀ (t₀ + N * h), HasDerivAt y (f s (y s)) s)
    (hy₂ : ∀ s ∈ Icc t₀ (t₀ + N * h), HasDerivAt (fun s => f s (y s)) (y₂ s) s)
    (hM₂ : ∀ s ∈ Icc t₀ (t₀ + N * h), ‖y₂ s‖ ≤ M₂)
    (hM : ∀ s ∈ Icc t₀ (t₀ + N * h), ∀ r ∈ Icc t₀ (t₀ + N * h), ‖y₂ r - y₂ s‖ ≤ M * |r - s|)
    (hu0 : u 0 = y t₀) (hu : ∀ n < N, u (n + 1) = u n + h • heunIncrement f h (t₀ + n * h) (u n)) :
    ∀ n ≤ N, ‖y (t₀ + n * h) - u n‖ ≤ n * h * ((M / 12 + Λ * M₂ / 4) * h ^ 2) *
      Real.exp (n * h * (Λ * (1 + h * Λ / 2))) := by
  let δ : ℕ → E := fun n => h⁻¹ • (y (t₀ + (n + 1 : ℕ) * h) - y (t₀ + n * h)
    - h • heunIncrement f h (t₀ + n * h) (y (t₀ + n * h)))
  intro n hn
  have h1 := oneStep_norm_sub_le (Φ := fun n => heunIncrement f h (t₀ + n * h)) (u := u)
    (y := fun n => y (t₀ + n * h)) (δ := δ) (ε := (M / 12 + Λ * M₂ / 4) * h ^ 2) hh.le
    (by positivity : 0 ≤ Λ * (1 + h * Λ / 2)) (by positivity)
    (fun n _ => norm_heunIncrement_sub_le hh.le hΛ hf _ _ _) hu
    (fun n _ => by
      simp only [δ]
      rw [smul_smul, mul_inv_cancel₀ hh.ne', one_smul]
      abel)
    (fun n hn => by
      have hstep : t₀ + (n + 1 : ℕ) * h = t₀ + n * h + h := by push_cast; ring
      have hn1 : ((n + 1 : ℕ) : ℝ) * h ≤ N * h := by gcongr; exact_mod_cast hn
      have hn0 : 0 ≤ (n : ℝ) * h := by positivity
      have hsub : Icc (t₀ + n * h) (t₀ + n * h + h) ⊆ Icc t₀ (t₀ + N * h) :=
        Icc_subset_Icc (by linarith) (by linarith)
      have h2 := norm_heun_local_error_le hh.le hΛ hf (fun s hs => hy s (hsub hs))
        (fun s hs => hy₂ s (hsub hs)) (fun s hs => hM₂ s (hsub hs))
        (fun s hs r hr => hM s (hsub hs) r (hsub hr))
      simp only [δ]
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hh.le, hstep, inv_mul_le_iff₀ hh]
      exact h2.trans (le_of_eq (by ring))) n hn
  simpa [hu0] using h1

end NumericalAnalysis
