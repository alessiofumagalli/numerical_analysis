/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import Mathlib
public import NumericalAnalysis.Analysis.Taylor

/-!
# One-step methods for ordinary differential equations

The method is `uₙ₊₁ = uₙ + h Φ n uₙ` with `Φ n` Lipschitz with constant `Λ`. Uniform step `h`.
-/

@[expose] public section

open Set

namespace NumericalAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Zero-stability: two runs, one perturbed by `h δₙ` with `‖δₙ‖ ≤ ε`, differ by at most
`(‖initial difference‖ + n h ε) exp (n h Λ)`. With `δ` the local truncation error this is the
convergence estimate. -/
theorem oneStep_norm_sub_le {Φ : ℕ → E → E} {u y δ : ℕ → E} {h Λ ε : ℝ} (hh : 0 ≤ h) (hΛ : 0 ≤ Λ)
    (hε : 0 ≤ ε) {N : ℕ} (hΦ : ∀ n < N, ‖Φ n (y n) - Φ n (u n)‖ ≤ Λ * ‖y n - u n‖)
    (hu : ∀ n < N, u (n + 1) = u n + h • Φ n (u n))
    (hy : ∀ n < N, y (n + 1) = y n + h • Φ n (y n) + h • δ n) (hδ : ∀ n < N, ‖δ n‖ ≤ ε) :
    ∀ n ≤ N, ‖y n - u n‖ ≤ (‖y 0 - u 0‖ + n * h * ε) * Real.exp (n * h * Λ) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro hn
    have hn' : n < N := hn
    have hstep : ‖y (n + 1) - u (n + 1)‖ ≤ (1 + h * Λ) * ‖y n - u n‖ + h * ε := by
      have h1 : y (n + 1) - u (n + 1)
          = (y n - u n) + h • (Φ n (y n) - Φ n (u n)) + h • δ n := by
        rw [hy n hn', hu n hn', smul_sub]
        abel
      rw [h1]
      refine (norm_add₃_le).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hh]
      have h2 := mul_le_mul_of_nonneg_left (hΦ n hn') hh
      have h3 := mul_le_mul_of_nonneg_left (hδ n hn') hh
      linarith
    have hexp : 1 + h * Λ ≤ Real.exp (h * Λ) := by
      linarith [Real.add_one_le_exp (h * Λ)]
    have hone : 1 ≤ Real.exp ((n + 1) * h * Λ) := Real.one_le_exp (by positivity)
    calc ‖y (n + 1) - u (n + 1)‖ ≤ (1 + h * Λ) * ‖y n - u n‖ + h * ε := hstep
      _ ≤ Real.exp (h * Λ) * ((‖y 0 - u 0‖ + n * h * ε) * Real.exp (n * h * Λ))
          + h * ε * Real.exp ((n + 1) * h * Λ) := by
          refine add_le_add (mul_le_mul hexp (ih hn'.le) (norm_nonneg _) (Real.exp_nonneg _)) ?_
          exact le_mul_of_one_le_right (by positivity) hone
      _ = (‖y 0 - u 0‖ + (n + 1 : ℕ) * h * ε) * Real.exp ((n + 1 : ℕ) * h * Λ) := by
          have h4 : Real.exp ((n + 1) * h * Λ) = Real.exp (h * Λ) * Real.exp (n * h * Λ) := by
            rw [← Real.exp_add]
            congr 1
            ring
          push_cast
          rw [h4]
          ring

/-- Forward Euler for `y' = f t y` on `[t₀, t₀ + N h]`: `Λ` is the Lipschitz constant of `f` in the
second argument, `M` the one of `y'` in time. First order, constant `n h M / 2 * exp (n h Λ)`. -/
theorem euler_norm_sub_le {f : ℝ → E → E} {y : ℝ → E} {u : ℕ → E} {t₀ h Λ M : ℝ} (hh : 0 < h)
    (hΛ : 0 ≤ Λ) (hM : 0 ≤ M) {N : ℕ} (hf : ∀ t v w, ‖f t v - f t w‖ ≤ Λ * ‖v - w‖)
    (hy : ∀ t ∈ Icc t₀ (t₀ + N * h), HasDerivAt y (f t (y t)) t)
    (hLip : ∀ s ∈ Icc t₀ (t₀ + N * h), ∀ t ∈ Icc t₀ (t₀ + N * h),
      ‖f t (y t) - f s (y s)‖ ≤ M * |t - s|)
    (hu0 : u 0 = y t₀) (hu : ∀ n < N, u (n + 1) = u n + h • f (t₀ + n * h) (u n)) :
    ∀ n ≤ N, ‖y (t₀ + n * h) - u n‖ ≤ n * h * (M / 2 * h) * Real.exp (n * h * Λ) := by
  -- local truncation error
  let δ : ℕ → E := fun n =>
    h⁻¹ • (y (t₀ + (n + 1 : ℕ) * h) - y (t₀ + n * h) - h • f (t₀ + n * h) (y (t₀ + n * h)))
  have hδ : ∀ n < N, ‖δ n‖ ≤ M / 2 * h := by
    intro n hn
    have hnN : ((n : ℝ) + 1) * h ≤ N * h := by
      gcongr
      exact_mod_cast hn
    have hn0 : 0 ≤ (n : ℝ) * h := by positivity
    have hsub : Icc (t₀ + n * h) (t₀ + (n + 1 : ℕ) * h) ⊆ Icc t₀ (t₀ + N * h) := by
      push_cast
      exact Icc_subset_Icc (by linarith) (by linarith)
    have hle : t₀ + n * h ≤ t₀ + (n + 1 : ℕ) * h := by push_cast; linarith
    have h1 := norm_sub_sub_smul_deriv_le (g := y) (g' := fun t => f t (y t)) (L := M) hle
      (fun t ht => hy t (hsub ht)) (fun t ht => by
        have h2 := hLip _ (hsub (left_mem_Icc.mpr hle)) t (hsub ht)
        rwa [abs_of_nonneg (sub_nonneg.mpr ht.1)] at h2)
    have h3 : t₀ + (n + 1 : ℕ) * h - (t₀ + n * h) = h := by push_cast; ring
    rw [h3] at h1
    calc ‖δ n‖ ≤ h⁻¹ * (M / 2 * h ^ 2) := by
          rw [norm_smul, norm_inv, Real.norm_of_nonneg hh.le]
          gcongr
      _ = M / 2 * h := by field_simp
  have key := oneStep_norm_sub_le (Φ := fun n => f (t₀ + n * h)) (u := u)
    (y := fun n => y (t₀ + n * h)) (δ := δ) hh.le hΛ (by positivity : 0 ≤ M / 2 * h)
    (fun n _ => hf _ _ _) hu (fun n _ => by
      simp only [δ, smul_smul, mul_inv_cancel₀ hh.ne', one_smul]
      abel) hδ
  intro n hn
  simpa [hu0] using key n hn

end NumericalAnalysis
