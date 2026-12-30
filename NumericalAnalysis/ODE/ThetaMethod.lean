/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import Mathlib

/-!
# Theta method

`θ = 0` is forward Euler, `θ = 1` backward Euler, `θ = 1 / 2` Crank-Nicolson.

## Main results

* `forall_norm_thetaStability_le_one_iff`: the method is A-stable if and only if `1 / 2 ≤ θ`.
* `theta_step_norm_le`: for a monotone operator in a real inner product space and `1 / 2 ≤ θ ≤ 1`,
  a perturbation `δ` adds at most `2 θ k ‖δ‖` per step, for every step length `k`.
* `theta_step_energy_le`: for a coercive operator, the energy estimate with constant `k / (2 α)`.
-/

@[expose] public section

open Finset
open scoped InnerProductSpace

namespace NumericalAnalysis

/-- Stability function of the theta method: one step for `y' = λ y` with `z = k λ`. -/
noncomputable def thetaStability (θ : ℝ) (z : ℂ) : ℂ := (1 + (1 - θ) * z) / (1 - θ * z)

/-- The gap between denominator and numerator of the stability function. -/
theorem normSq_theta_sub (θ : ℝ) (z : ℂ) :
    Complex.normSq (1 - θ * z) - Complex.normSq (1 + (1 - θ) * z) =
      -2 * z.re + (2 * θ - 1) * Complex.normSq z := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

/-- **A-stability of the theta method**: the stability function is bounded by one on the left half
plane if and only if `1 / 2 ≤ θ`. -/
theorem forall_norm_thetaStability_le_one_iff {θ : ℝ} (h0 : 0 ≤ θ) :
    (∀ z : ℂ, z.re ≤ 0 → ‖thetaStability θ z‖ ≤ 1) ↔ 1 / 2 ≤ θ := by
  have hsq : ∀ w : ℂ, ‖w‖ ^ 2 = Complex.normSq w := fun w => (Complex.normSq_eq_norm_sq w).symm
  constructor
  · intro h
    by_contra! hθ
    -- the point `z = -2 / (1 - 2 θ) - 1` on the negative real axis
    have hd : 0 < 1 - 2 * θ := by linarith
    let t : ℝ := 2 / (1 - 2 * θ) + 1
    have ht : 0 < t := by positivity
    have h1 := h (-t : ℝ) (by simpa using ht.le)
    have hden : (0 : ℝ) < 1 + θ * t := by positivity
    have h2 : thetaStability θ (-t : ℝ) = ((1 - (1 - θ) * t) / (1 + θ * t) : ℝ) := by
      simp only [thetaStability]; push_cast; ring
    rw [h2, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hden, div_le_one hden] at h1
    have h3 := (abs_le.mp h1).1
    have h4 : (1 - 2 * θ) * t = 2 + (1 - 2 * θ) := by simp only [t]; field_simp
    linarith
  · intro hθ z hz
    have h1 : ‖1 + (1 - θ) * z‖ ≤ ‖1 - θ * z‖ := by
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [hsq, hsq]
      have h2 := normSq_theta_sub θ z
      have h3 := mul_nonneg (by linarith : 0 ≤ 2 * θ - 1) (Complex.normSq_nonneg z)
      linarith
    rw [thetaStability, norm_div]
    exact div_le_one_of_le₀ h1 (norm_nonneg _)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The identity behind the energy estimates of the theta method. -/
theorem inner_sub_theta (θ : ℝ) (u v : H) :
    ⟪v - u, θ • v + (1 - θ) • u⟫_ℝ =
      (‖v‖ ^ 2 - ‖u‖ ^ 2) / 2 + (θ - 1 / 2) * ‖v - u‖ ^ 2 := by
  rw [norm_sub_sq_real, inner_add_right, inner_smul_right, inner_smul_right, inner_sub_left,
    inner_sub_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm v u]
  ring

/-- One step of the theta method, `v - u + k g = k δ`, where `g` is the value of a monotone operator
at `θ v + (1 - θ) u`. For `1 / 2 ≤ θ ≤ 1` the norm grows at most by `2 θ k ‖δ‖`, without restriction
on `k`. -/
theorem theta_step_norm_le {θ k : ℝ} (hθ : 1 / 2 ≤ θ) (hθ1 : θ ≤ 1) (hk : 0 ≤ k) {u v g δ : H}
    (hg : 0 ≤ ⟪g, θ • v + (1 - θ) • u⟫_ℝ) (h : v - u + k • g = k • δ) :
    ‖v‖ ≤ ‖u‖ + 2 * θ * k * ‖δ‖ := by
  have hb : 0 ≤ 2 * θ * k * ‖δ‖ := by positivity
  rcases le_or_gt ‖v‖ ‖u‖ with h0 | h0
  · linarith
  have h1 : v - u = k • δ - k • g := by rw [← h]; abel
  have h2 := inner_sub_theta θ u v
  rw [h1, inner_sub_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real] at h2
  have h3 : ⟪δ, θ • v + (1 - θ) • u⟫_ℝ ≤ ‖δ‖ * (θ * (‖v‖ + ‖u‖)) := by
    refine (real_inner_le_norm _ _).trans ?_
    gcongr
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ θ),
      Real.norm_of_nonneg (by linarith : 0 ≤ 1 - θ)]
    nlinarith [norm_nonneg u]
  have h4 : (‖v‖ ^ 2 - ‖u‖ ^ 2) / 2 ≤ k * (‖δ‖ * (θ * (‖v‖ + ‖u‖))) := by
    have h5 := mul_nonneg (by linarith : 0 ≤ θ - 1 / 2) (sq_nonneg ‖k • δ - k • g‖)
    have h6 := mul_le_mul_of_nonneg_left h3 hk
    have h7 := mul_nonneg hk hg
    linarith
  have h5 : 0 < ‖v‖ + ‖u‖ := by linarith [norm_nonneg u]
  have h6 : (‖v‖ - ‖u‖) * (‖v‖ + ‖u‖) ≤ (2 * θ * k * ‖δ‖) * (‖v‖ + ‖u‖) := by linarith
  linarith [le_of_mul_le_mul_right h6 h5]

/-- Stability and error estimate over `N` steps: applied to the difference between the exact and the
discrete solution, `δ` is the truncation error. -/
theorem theta_norm_le {θ k : ℝ} (hθ : 1 / 2 ≤ θ) (hθ1 : θ ≤ 1) (hk : 0 ≤ k) {u g δ : ℕ → H} {N : ℕ}
    (hg : ∀ n < N, 0 ≤ ⟪g n, θ • u (n + 1) + (1 - θ) • u n⟫_ℝ)
    (h : ∀ n < N, u (n + 1) - u n + k • g n = k • δ n) :
    ‖u N‖ ≤ ‖u 0‖ + 2 * θ * ∑ n ∈ range N, k * ‖δ n‖ := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h1 := ih (fun n hn => hg n (hn.trans N.lt_succ_self)) fun n hn =>
      h n (hn.trans N.lt_succ_self)
    have h2 := theta_step_norm_le hθ hθ1 hk (hg N N.lt_succ_self) (h N N.lt_succ_self)
    rw [sum_range_succ]
    linarith

/-- Energy estimate for one step with a coercive operator: `g` is its value at `θ v + (1 - θ) u`. -/
theorem theta_step_energy_le {θ k α : ℝ} (hθ : 1 / 2 ≤ θ) (hk : 0 ≤ k) (hα : 0 < α) {u v g f : H}
    (hg : α * ‖θ • v + (1 - θ) • u‖ ^ 2 ≤ ⟪g, θ • v + (1 - θ) • u⟫_ℝ)
    (h : v - u + k • g = k • f) :
    ‖v‖ ^ 2 ≤ ‖u‖ ^ 2 + k / (2 * α) * ‖f‖ ^ 2 := by
  set w := θ • v + (1 - θ) • u
  have h1 : v - u = k • f - k • g := by rw [← h]; abel
  have h2 := inner_sub_theta θ u v
  rw [h1, inner_sub_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real] at h2
  have h3 : ⟪f, w⟫_ℝ ≤ α * ‖w‖ ^ 2 + 1 / (4 * α) * ‖f‖ ^ 2 := by
    refine (real_inner_le_norm _ _).trans ?_
    have : α * ‖w‖ ^ 2 + 1 / (4 * α) * ‖f‖ ^ 2 - ‖f‖ * ‖w‖ =
        (2 * α * ‖w‖ - ‖f‖) ^ 2 / (4 * α) := by field_simp; ring
    have h4 : 0 ≤ (2 * α * ‖w‖ - ‖f‖) ^ 2 / (4 * α) := by positivity
    linarith
  have h5 := mul_nonneg (by linarith : 0 ≤ θ - 1 / 2) (sq_nonneg ‖k • f - k • g‖)
  have h6 := mul_le_mul_of_nonneg_left (h3.trans (add_le_add_left hg _)) hk
  have h7 : k / (2 * α) * ‖f‖ ^ 2 = 2 * (k * (1 / (4 * α) * ‖f‖ ^ 2)) := by field_simp; ring
  rw [h7]
  linarith

/-- Unconditional energy stability over `N` steps, constant `k / (2 α)` on the data. -/
theorem theta_energy_le {θ k α : ℝ} (hθ : 1 / 2 ≤ θ) (hk : 0 ≤ k) (hα : 0 < α) {u g f : ℕ → H}
    {N : ℕ} (hg : ∀ n < N, α * ‖θ • u (n + 1) + (1 - θ) • u n‖ ^ 2 ≤
      ⟪g n, θ • u (n + 1) + (1 - θ) • u n⟫_ℝ)
    (h : ∀ n < N, u (n + 1) - u n + k • g n = k • f n) :
    ‖u N‖ ^ 2 ≤ ‖u 0‖ ^ 2 + k / (2 * α) * ∑ n ∈ range N, ‖f n‖ ^ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h1 := ih (fun n hn => hg n (hn.trans N.lt_succ_self)) fun n hn =>
      h n (hn.trans N.lt_succ_self)
    have h2 := theta_step_energy_le hθ hk hα (hg N N.lt_succ_self) (h N N.lt_succ_self)
    rw [sum_range_succ, mul_add]
    linarith

end NumericalAnalysis
