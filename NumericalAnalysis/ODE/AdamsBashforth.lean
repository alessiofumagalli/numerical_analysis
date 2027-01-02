/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Approximation.LinearInterpolation
public import NumericalAnalysis.ODE.Multistep

/-!
# The two-step Adams-Bashforth method

`uₙ₊₂ = uₙ₊₁ + h (3 / 2 f(tₙ₊₁, uₙ₊₁) - 1 / 2 f(tₙ, uₙ))`.

## Main results

* `isZeroStableWith_adams`: all the methods of Adams are zero-stable, with constant one.
* `norm_adamsBashforth_local_error_le`: local error `5 / 12 M h ^ 3`.
* `adamsBashforth_norm_sub_le`: global error of order two with explicit constants.
-/

@[expose] public section

open Finset Polynomial Set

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

/-- **The methods of Adams are zero-stable**, with any number of steps and with constant one. -/
theorem isZeroStableWith_adams (k : ℕ) : IsZeroStableWith (X ^ (k + 1) - X ^ k) 1 := by
  have hdeg : (X ^ (k + 1) - X ^ k : ℝ[X]).natDegree = k + 1 := by compute_degree!
  intro u hu M hM n
  rw [hdeg] at hu hM
  have c0 : (X ^ (k + 1) - X ^ k : ℝ[X]).coeff k = -1 := by simp [coeff_X_pow]
  have c1 : (X ^ (k + 1) - X ^ k : ℝ[X]).coeff (k + 1) = 1 := by simp [coeff_X_pow]
  have h1 : ∀ n, u (n + k + 1) = u (n + k) := fun n => by
    have h2 := hu n
    rw [sum_range_succ, sum_range_succ, sum_eq_zero fun i hi => by
      have h3 := Finset.mem_range.mp hi
      rw [coeff_sub, coeff_X_pow, coeff_X_pow, ite_eq_right (by omega), ite_eq_right (by omega),
        sub_zero, zero_mul]] at h2
    rw [c0, c1, ← add_assoc] at h2
    linarith
  have h2 : ∀ n, u (n + k) = u k := fun n => by
    induction n with
    | zero => rw [zero_add]
    | succ n ih => rw [show n + 1 + k = n + k + 1 by omega, h1, ih]
  rw [one_mul]
  rcases lt_or_ge n k with h | h
  · exact hM n (by omega)
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
    rw [h2]
    exact hM k (by omega)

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
  intro n hn
  -- the polynomials of the method
  have hdeg : (X ^ (1 + 1) - X ^ 1 : ℝ[X]).natDegree = 2 := by compute_degree!
  have hp : (X ^ (1 + 1) - X ^ 1 : ℝ[X]).Monic := by monicity!
  let q : ℝ[X] := C (3 / 2) * X - C (1 / 2)
  have hdef : ∀ (w : ℕ → E) (n : ℕ),
      multistepDefect (X ^ (1 + 1) - X ^ 1) q h (fun n => f (t₀ + n * h)) w n =
        w (n + 2) - w (n + 1) - h • ((3 / 2 : ℝ) • f (t₀ + (n + 1 : ℕ) * h) (w (n + 1)) -
          (1 / 2 : ℝ) • f (t₀ + n * h) (w n)) := fun w n => by
    rw [multistepDefect, hdeg]
    simp [sum_range_succ, coeff_X, coeff_C, q]
    module
  have hB : ∑ i ∈ range ((X ^ (1 + 1) - X ^ 1 : ℝ[X]).natDegree + 1), |q.coeff i| = 2 := by
    rw [hdeg]
    norm_num [sum_range_succ, coeff_X, coeff_C, q, abs_of_pos]
  have hq2 : q.coeff (X ^ (1 + 1) - X ^ 1 : ℝ[X]).natDegree = 0 := by
    rw [hdeg]
    simp [q]
  have h3 := (isZeroStableWith_adams 1).norm_sub_le (q := q) hp (by rw [hdeg]; norm_num)
    (f := fun n => f (t₀ + n * h)) (u := u) (v := fun n => y (t₀ + n * h)) (κ := 1) (N := N)
    (ε := 5 / 12 * M * h ^ 2) (e₀ := e₀) hh hΛ (by positivity) (fun n => hf _)
    (by rw [hq2]; simp) one_pos (fun n hn => by rw [hdef, hu n hn]; abel) (fun n hn => ?_)
    (fun j hj => ?_) hn (n + 1) (by rw [hdeg]; omega)
  · rw [hB] at h3
    refine h3.trans_eq ?_
    rw [one_mul, div_one, div_one, mul_one, mul_comm Λ 2]
  swap
  · rw [hdeg] at hj
    interval_cases j
    · simpa using h0
    · simpa using h1
  rw [hdef]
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
