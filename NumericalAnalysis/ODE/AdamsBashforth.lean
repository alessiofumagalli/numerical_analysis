/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Approximation.LinearInterpolation

/-!
# The two-step Adams-Bashforth method

`uₙ₊₂ = uₙ₊₁ + h (3 / 2 f(tₙ₊₁, uₙ₊₁) - 1 / 2 f(tₙ, uₙ))`.

## Main results

* `norm_adamsBashforth_local_error_le`: local error `5 / 12 M h ^ 3`.
* `adamsBashforth_norm_sub_le`: global error of order two with explicit constants.
-/

@[expose] public section

open Set

namespace NumericalAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Local error of the method on the step from `t + h` to `t + 2 h`. `g` is the derivative of the
solution and `M` is a Lipschitz constant of `g'`. -/
theorem norm_adamsBashforth_local_error_le {y g g' : ℝ → E} {t h M : ℝ} (hh : 0 ≤ h)
    (hy : ∀ s ∈ Icc t (t + 2 * h), HasDerivAt y (g s) s)
    (hg : ∀ s ∈ Icc t (t + 2 * h), HasDerivAt g (g' s) s)
    (hM : ∀ s ∈ Icc t (t + 2 * h), ∀ r ∈ Icc t (t + 2 * h), ‖g' r - g' s‖ ≤ M * |r - s|) :
    ‖y (t + 2 * h) - y (t + h) - h • ((3 / 2 : ℝ) • g (t + h) - (1 / 2 : ℝ) • g t)‖ ≤
      5 / 12 * M * h ^ 3 := by
  set τ := t + h with hτ
  have hτm : τ ∈ Icc t (t + 2 * h) := ⟨by linarith, by linarith⟩
  have hsub : Icc τ (t + 2 * h) ⊆ Icc t (t + 2 * h) := Icc_subset_Icc_left hτm.1
  -- third order Taylor formula at `τ`
  have hr : ∀ s ∈ Icc τ (t + 2 * h),
      HasDerivAt (fun s => y s - y τ - (s - τ) • g τ - ((s - τ) ^ 2 / 2) • g' τ)
        (g s - g τ - (s - τ) • g' τ) s := fun s hs => by
    have h1 := ((hasDerivAt_id s).sub_const τ).smul_const (g τ)
    have h2 := ((((hasDerivAt_id s).sub_const τ).pow 2).div_const 2).smul_const (g' τ)
    refine ((((hy s (hsub hs)).sub_const (y τ)).sub h1).sub h2).congr_deriv ?_
    simp only [id, one_smul]
    congr 2
    push_cast
    ring
  have h1 : ‖y (t + 2 * h) - y τ - (t + 2 * h - τ) • g τ - ((t + 2 * h - τ) ^ 2 / 2) • g' τ‖ ≤
      M / 6 * (t + 2 * h - τ) ^ 3 := by
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (f := fun s => y s - y τ - (s - τ) • g τ - ((s - τ) ^ 2 / 2) • g' τ)
      (B := fun s => M / 6 * (s - τ) ^ 3) (B' := fun s => M / 2 * (s - τ) ^ 2)
      (fun s hs => (hr s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hr s (Ico_subset_Icc_self hs)).hasDerivWithinAt) (by simp) (fun s => ?_)
      (fun s hs => norm_sub_sub_smul_deriv_le_of_mem hg hM hτm (hsub (Ico_subset_Icc_self hs)))
      (right_mem_Icc.mpr hτm.2)
    refine ((((hasDerivAt_id s).sub_const τ).pow 3).const_mul (M / 6)).congr_deriv ?_
    simp only [id]
    push_cast
    ring
  -- the backward difference that replaces the second derivative
  have h2 := norm_sub_sub_smul_deriv_le_of_mem hg hM hτm (left_mem_Icc.mpr (by linarith))
  have e1 : t + 2 * h - τ = h := by rw [hτ]; ring
  have e2 : t - τ = -h := by rw [hτ]; ring
  rw [e1] at h1
  rw [e2] at h2
  have h3 : y (t + 2 * h) - y τ - h • ((3 / 2 : ℝ) • g τ - (1 / 2 : ℝ) • g t) =
      (y (t + 2 * h) - y τ - h • g τ - (h ^ 2 / 2) • g' τ) +
        (h / 2) • (g t - g τ - (-h) • g' τ) := by module
  rw [h3]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ h / 2)]
  have h4 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ h / 2)
  linarith

/-- Stability of the method: `δ n` is the perturbation of the step `n`, bounded by `h ε`, and `e₀`
bounds the two initial errors. -/
theorem adamsBashforth_stability {f : ℝ → E → E} {u v δ : ℕ → E} {τ : ℕ → ℝ} {h Λ ε e₀ : ℝ}
    (hh : 0 ≤ h) (hΛ : 0 ≤ Λ) (hε : 0 ≤ ε) {N : ℕ}
    (hf : ∀ t v w, ‖f t v - f t w‖ ≤ Λ * ‖v - w‖)
    (hu : ∀ n < N, u (n + 2) = u (n + 1) +
      h • ((3 / 2 : ℝ) • f (τ (n + 1)) (u (n + 1)) - (1 / 2 : ℝ) • f (τ n) (u n)))
    (hv : ∀ n < N, v (n + 2) = v (n + 1) +
      h • ((3 / 2 : ℝ) • f (τ (n + 1)) (v (n + 1)) - (1 / 2 : ℝ) • f (τ n) (v n)) + δ n)
    (hδ : ∀ n < N, ‖δ n‖ ≤ h * ε) (h0 : ‖v 0 - u 0‖ ≤ e₀) (h1 : ‖v 1 - u 1‖ ≤ e₀) :
    ∀ n ≤ N, ‖v (n + 1) - u (n + 1)‖ ≤ (e₀ + n * h * ε) * Real.exp (n * h * (2 * Λ)) := by
  have he₀ : 0 ≤ e₀ := (norm_nonneg _).trans h0
  suffices H : ∀ n ≤ N, ‖v n - u n‖ ≤ (e₀ + n * h * ε) * Real.exp (n * h * (2 * Λ)) ∧
      ‖v (n + 1) - u (n + 1)‖ ≤ (e₀ + n * h * ε) * Real.exp (n * h * (2 * Λ)) from
    fun n hn => (H n hn).2
  intro n
  induction n with
  | zero => intro _; simpa using ⟨h0, h1⟩
  | succ n ih =>
    intro hn
    obtain ⟨ha, hb⟩ := ih (by omega)
    set B := (e₀ + n * h * ε) * Real.exp (n * h * (2 * Λ)) with hB
    have hB0 : 0 ≤ B := by positivity
    have hexp : 1 + h * (2 * Λ) ≤ Real.exp (h * (2 * Λ)) := by
      linarith [Real.add_one_le_exp (h * (2 * Λ))]
    have hone : 1 ≤ Real.exp ((n + 1 : ℕ) * h * (2 * Λ)) := Real.one_le_exp (by positivity)
    have hsplit : Real.exp ((n + 1 : ℕ) * h * (2 * Λ)) =
        Real.exp (n * h * (2 * Λ)) * Real.exp (h * (2 * Λ)) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    have hgrow : (1 + h * (2 * Λ)) * B + h * ε ≤
        (e₀ + (n + 1 : ℕ) * h * ε) * Real.exp ((n + 1 : ℕ) * h * (2 * Λ)) := by
      have h2 : (1 + h * (2 * Λ)) * B ≤
          (e₀ + n * h * ε) * Real.exp ((n + 1 : ℕ) * h * (2 * Λ)) := by
        rw [hsplit, hB]
        calc _ ≤ Real.exp (h * (2 * Λ)) *
              ((e₀ + n * h * ε) * Real.exp (n * h * (2 * Λ))) := by gcongr
          _ = _ := by ring
      have h3 : h * ε ≤ h * ε * Real.exp ((n + 1 : ℕ) * h * (2 * Λ)) :=
        le_mul_of_one_le_right (by positivity) hone
      push_cast at h2 h3 ⊢
      linarith
    have hstep : ‖v (n + 2) - u (n + 2)‖ ≤ (1 + h * (2 * Λ)) * B + h * ε := by
      have h2 : v (n + 2) - u (n + 2) = (v (n + 1) - u (n + 1)) +
          h • ((3 / 2 : ℝ) • (f (τ (n + 1)) (v (n + 1)) - f (τ (n + 1)) (u (n + 1))) -
            (1 / 2 : ℝ) • (f (τ n) (v n) - f (τ n) (u n))) + δ n := by
        rw [hu n hn, hv n hn]; module
      rw [h2]
      refine norm_add₃_le.trans ?_
      rw [norm_smul, Real.norm_of_nonneg hh]
      have h3 := (hf (τ (n + 1)) _ _).trans (mul_le_mul_of_nonneg_left hb hΛ)
      have h4 := (hf (τ n) _ _).trans (mul_le_mul_of_nonneg_left ha hΛ)
      have h5 := norm_sub_le
        ((3 / 2 : ℝ) • (f (τ (n + 1)) (v (n + 1)) - f (τ (n + 1)) (u (n + 1))))
        ((1 / 2 : ℝ) • (f (τ n) (v n) - f (τ n) (u n)))
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num),
        Real.norm_of_nonneg (by norm_num)] at h5
      have h6 := mul_le_mul_of_nonneg_left (h5.trans (by linarith : _ ≤ 2 * (Λ * B))) hh
      linarith [hδ n hn]
    refine ⟨hb.trans (le_trans ?_ hgrow), hstep.trans hgrow⟩
    have : 0 ≤ h * (2 * Λ) * B := by positivity
    have : 0 ≤ h * ε := by positivity
    linarith

/-- **The two-step Adams-Bashforth method has order two.** `e₀` bounds the errors of the two
starting values. -/
theorem adamsBashforth_norm_sub_le {f : ℝ → E → E} {y y₂ : ℝ → E} {u : ℕ → E}
    {t₀ h Λ M e₀ : ℝ} (hh : 0 ≤ h) (hΛ : 0 ≤ Λ) (hM0 : 0 ≤ M) {N : ℕ}
    (hf : ∀ t v w, ‖f t v - f t w‖ ≤ Λ * ‖v - w‖)
    (hy : ∀ s ∈ Icc t₀ (t₀ + (N + 1) * h), HasDerivAt y (f s (y s)) s)
    (hy₂ : ∀ s ∈ Icc t₀ (t₀ + (N + 1) * h), HasDerivAt (fun s => f s (y s)) (y₂ s) s)
    (hM : ∀ s ∈ Icc t₀ (t₀ + (N + 1) * h), ∀ r ∈ Icc t₀ (t₀ + (N + 1) * h),
      ‖y₂ r - y₂ s‖ ≤ M * |r - s|)
    (hu : ∀ n < N, u (n + 2) = u (n + 1) + h • ((3 / 2 : ℝ) • f (t₀ + (n + 1 : ℕ) * h) (u (n + 1)) -
      (1 / 2 : ℝ) • f (t₀ + n * h) (u n)))
    (h0 : ‖y t₀ - u 0‖ ≤ e₀) (h1 : ‖y (t₀ + h) - u 1‖ ≤ e₀) :
    ∀ n ≤ N, ‖y (t₀ + (n + 1 : ℕ) * h) - u (n + 1)‖ ≤
      (e₀ + n * h * (5 / 12 * M * h ^ 2)) * Real.exp (n * h * (2 * Λ)) := by
  refine adamsBashforth_stability (v := fun n => y (t₀ + n * h)) (τ := fun n => t₀ + n * h)
    (δ := fun n => y (t₀ + (n + 2 : ℕ) * h) - y (t₀ + (n + 1 : ℕ) * h) -
      h • ((3 / 2 : ℝ) • f (t₀ + (n + 1 : ℕ) * h) (y (t₀ + (n + 1 : ℕ) * h)) -
        (1 / 2 : ℝ) • f (t₀ + n * h) (y (t₀ + n * h))))
    hh hΛ (by positivity) hf hu (fun n _ => by abel) (fun n hn => ?_) (by simpa using h0)
    (by simpa using h1)
  have hn1 : ((n : ℝ) + 2) * h ≤ (N + 1) * h := by
    have : (n : ℝ) + 1 ≤ N := by exact_mod_cast hn
    exact mul_le_mul_of_nonneg_right (by linarith) hh
  have hn0 : 0 ≤ (n : ℝ) * h := by positivity
  have hsub : Icc (t₀ + n * h) (t₀ + n * h + 2 * h) ⊆ Icc t₀ (t₀ + (N + 1) * h) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have h2 := norm_adamsBashforth_local_error_le hh (fun s hs => hy s (hsub hs))
    (fun s hs => hy₂ s (hsub hs)) (fun s hs r hr => hM s (hsub hs) r (hsub hr))
  have e1 : t₀ + (n + 2 : ℕ) * h = t₀ + n * h + 2 * h := by push_cast; ring
  have e2 : t₀ + (n + 1 : ℕ) * h = t₀ + n * h + h := by push_cast; ring
  rw [e1, e2]
  exact h2.trans (le_of_eq (by ring))

end NumericalAnalysis
