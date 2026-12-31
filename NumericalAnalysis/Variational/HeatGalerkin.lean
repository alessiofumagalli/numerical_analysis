/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.ODE.ThetaMethod
public import NumericalAnalysis.ODE.ThetaTruncation

/-!
# Fully discrete Galerkin approximation of parabolic problems

`V` is embedded in the Hilbert space `H` by `J`, for the heat equation `H¹₀` in `L²`, and `a` is a
nonnegative bilinear form on `V`, not necessarily symmetric. The solution satisfies
`⟪u', J v⟫ + a u v = ⟪f, J v⟫` for all `v`. It is discretized in a subspace `Vh` and, in time, by
the theta method with `1 / 2 ≤ θ ≤ 1`.

## Main results

* `galerkin_theta_norm_le`: stability in `H`, without conditions on the time step.
* `norm_galerkin_theta_sub_le`: error estimate through the elliptic projection `r` on `Vh`.
-/

@[expose] public section

open Finset
open scoped InnerProductSpace

namespace NumericalAnalysis

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {J : V →L[ℝ] H} {a : V →L[ℝ] V →L[ℝ] ℝ} {Vh : Submodule ℝ V}

/-- **Unconditional stability** of the theta method for `1 / 2 ≤ θ ≤ 1`. -/
theorem galerkin_theta_norm_le {θ k : ℝ} (hθ : 1 / 2 ≤ θ) (hθ1 : θ ≤ 1) (hk : 0 < k)
    (ha : ∀ v ∈ Vh, 0 ≤ a v v) {w : ℕ → V} (hw : ∀ n, w n ∈ Vh) {δ : ℕ → H} {N : ℕ}
    (h : ∀ n < N, ∀ v ∈ Vh, ⟪J (w (n + 1)) - J (w n), J v⟫_ℝ +
      k * a (θ • w (n + 1) + (1 - θ) • w n) v = k * ⟪δ n, J v⟫_ℝ) :
    ‖J (w N)‖ ≤ ‖J (w 0)‖ + 2 * θ * ∑ n ∈ range N, k * ‖δ n‖ := by
  refine theta_norm_le hθ hθ1 hk.le (u := fun n => J (w n))
    (g := fun n => δ n - k⁻¹ • (J (w (n + 1)) - J (w n))) (fun n hn => ?_) fun n _ => ?_
  · have hm : θ • w (n + 1) + (1 - θ) • w n ∈ Vh :=
      Vh.add_mem (Vh.smul_mem _ (hw _)) (Vh.smul_mem _ (hw _))
    have h1 := h n hn _ hm
    have h2 := ha _ hm
    simp only [← map_smul, ← map_add] at h1 ⊢
    set z := θ • w (n + 1) + (1 - θ) • w n
    rw [inner_sub_left, real_inner_smul_left]
    have h3 : ⟪δ n, J z⟫_ℝ - k⁻¹ * ⟪J (w (n + 1)) - J (w n), J z⟫_ℝ = a z z := by
      rw [eq_sub_of_add_eq h1]
      field_simp
      ring
    rwa [h3]
  · rw [smul_sub, smul_inv_smul₀ hk.ne']
    abel

/-- **Error estimate** for the fully discrete problem. `r n` is the elliptic projection of the
solution `u` at the time `n k`, `ρ` its error, `σ` the error of the projection on the increments
divided by `k`, and `T` the truncation error in time divided by `k`: by `norm_sub_theta_rule_le` it
is `L k / 2`, by `norm_sub_trapezoidal_rule_le` it is `M k ^ 2 / 12` for `θ = 1 / 2`. -/
theorem norm_galerkin_theta_sub_le {θ k ρ σ T : ℝ} (hθ : 1 / 2 ≤ θ) (hθ1 : θ ≤ 1) (hk : 0 < k)
    (ha : ∀ v ∈ Vh, 0 ≤ a v v) {u : ℝ → V} {u' f : ℝ → H} {N : ℕ}
    (hu : ∀ n ≤ N, ∀ v ∈ Vh, ⟪u' (n * k), J v⟫_ℝ + a (u (n * k)) v = ⟪f (n * k), J v⟫_ℝ)
    (hT : ∀ n < N, ‖J (u (n * k + k)) - J (u (n * k)) -
      k • (θ • u' (n * k + k) + (1 - θ) • u' (n * k))‖ ≤ k * T)
    {r : ℕ → V} (hr : ∀ n, r n ∈ Vh) (hra : ∀ n ≤ N, ∀ v ∈ Vh, a (r n - u (n * k)) v = 0)
    (hρ : ‖J (r N - u (N * k))‖ ≤ ρ)
    (hσ : ∀ n < N, ‖J (r (n + 1) - u (n * k + k)) - J (r n - u (n * k))‖ ≤ k * σ)
    {U : ℕ → V} (hUh : ∀ n, U n ∈ Vh)
    (hU : ∀ n < N, ∀ v ∈ Vh, ⟪J (U (n + 1)) - J (U n), J v⟫_ℝ +
      k * a (θ • U (n + 1) + (1 - θ) • U n) v =
        k * ⟪θ • f (n * k + k) + (1 - θ) • f (n * k), J v⟫_ℝ) :
    ‖J (U N) - J (u (N * k))‖ ≤ ‖J (U 0 - r 0)‖ + ρ + 2 * θ * (N * k) * (T + σ) := by
  have hsucc : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) * k = n * k + k := fun n => by push_cast; ring
  -- the equation of `U - r`
  set δ : ℕ → H := fun n => k⁻¹ • (k • (θ • u' (n * k + k) + (1 - θ) • u' (n * k)) -
    (J (r (n + 1)) - J (r n))) with hδ
  have h1 := galerkin_theta_norm_le hθ hθ1 hk ha (w := fun n => U n - r n) (δ := δ) (N := N)
    (fun n => Vh.sub_mem (hUh n) (hr n)) fun n hn v hv => by
      have e1 := hU n hn v hv
      have e2 := hu n hn.le v hv
      have e3 := hu (n + 1) hn v hv
      have e4 := hra n hn.le v hv
      have e5 := hra (n + 1) hn v hv
      rw [hsucc] at e3 e5
      rw [← real_inner_smul_left, hδ, smul_inv_smul₀ hk.ne']
      simp only [map_sub, map_add, map_smul, add_apply, sub_apply, smul_apply, smul_eq_mul,
        inner_sub_left, inner_add_left, real_inner_smul_left] at e1 e4 e5 ⊢
      linear_combination e1 - k * θ * e3 - k * (1 - θ) * e2 - k * θ * e5 - k * (1 - θ) * e4
  have h2 : ∀ n ∈ range N, k * ‖δ n‖ ≤ k * (T + σ) := fun n hn => by
    have hn' := mem_range.mp hn
    have e1 : k • δ n = -((J (u (n * k + k)) - J (u (n * k)) -
        k • (θ • u' (n * k + k) + (1 - θ) • u' (n * k))) +
        (J (r (n + 1) - u (n * k + k)) - J (r n - u (n * k)))) := by
      rw [hδ, smul_inv_smul₀ hk.ne']
      simp only [map_sub]
      abel
    rw [← Real.norm_of_nonneg hk.le, ← norm_smul, e1, norm_neg, Real.norm_of_nonneg hk.le, mul_add]
    exact (norm_add_le _ _).trans (add_le_add (hT n hn') (hσ n hn'))
  have h3 := sum_le_sum h2
  rw [sum_const, card_range, nsmul_eq_mul] at h3
  have h4 : J (U N) - J (u (N * k)) = J (U N - r N) + J (r N - u (N * k)) := by
    simp only [map_sub]; abel
  rw [h4]
  refine (norm_add_le _ _).trans ?_
  have h5 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ 2 * θ)
  linarith

end NumericalAnalysis
