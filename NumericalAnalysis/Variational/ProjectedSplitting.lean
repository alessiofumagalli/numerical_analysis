/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Variational.VariationalInequality

/-!
# Splittings for variational inequalities

For the inequality with the symmetric form `a` on the set `K` with the term `j`, one step from `x`
solves the same inequality with a simpler form `p` and the datum `p x - a x + f`. Examples are the
gradient method with projection and relaxation with projection, where `p` is triangular. There is no
assumption on `K` and `j`: if they are convex, `isVISolution_iff_isMinOn` gives the minimum.

## Main results

* `IsVISolution.splitting_energy_le`: the energy decreases, if `2 p - a ≥ δ`.
* `IsVISolution.splitting_mul_norm_sub_le`: bound of the error with the last correction.
* `IsVISolution.splitting_energy_sub_le`: the distance of the energy from the minimum is multiplied
  by `Γ ^ 2 / (Γ ^ 2 + δ m)`, where `Γ` is the norm of `a - p` and `m` the coercivity constant.
* `IsVISolution.splitting_iterate`: geometric convergence.
-/

@[expose] public section

namespace NumericalAnalysis

namespace IsVISolution

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {a p : V →L[ℝ] V →L[ℝ] ℝ}
  {f : V →L[ℝ] ℝ} {K : Set V} {j : V → ℝ} {m δ Γ : ℝ} {s x y : V}

/-- The energy of a solution is the smallest one, with the distance in the norm of the form. -/
theorem energy_add_le (hs : IsVISolution (fun v => a v) f K j s) (hsymm : ∀ v w, a v w = a w v)
    {v : V} (hv : v ∈ K) : energy a f s + j s + a (v - s) (v - s) / 2 ≤ energy a f v + j v := by
  have h1 := hs.le v hv
  simp only [energy, map_sub, sub_apply, hsymm v s] at h1 ⊢
  linarith

/-- **The energy decreases** at every step, if the starting point is in `K`. -/
theorem splitting_energy_le (h : IsVISolution (fun v => p v) (p x - a x + f) K j y) (hx : x ∈ K)
    (hsymm : ∀ v w, a v w = a w v) (hδ : ∀ z, δ * ‖z‖ ^ 2 ≤ 2 * p z z - a z z) :
    energy a f y + j y + δ / 2 * ‖y - x‖ ^ 2 ≤ energy a f x + j x := by
  have h1 := h.le x hx
  have h2 := hδ (y - x)
  simp only [energy, map_sub, sub_apply, add_apply, hsymm y x] at h1 h2 ⊢
  linarith

/-- **A posteriori bound**: the error is controlled by the last correction. -/
theorem splitting_mul_norm_sub_le (h : IsVISolution (fun v => p v) (p x - a x + f) K j y)
    (hs : IsVISolution (fun v => a v) f K j s) (hm : ∀ z, m * ‖z‖ ^ 2 ≤ a z z)
    (hΓ : ∀ z w, a z w - p z w ≤ Γ * ‖z‖ * ‖w‖) (hΓ0 : 0 ≤ Γ) : m * ‖y - s‖ ≤ Γ * ‖y - x‖ := by
  have h1 := h.le s hs.mem
  have h2 := hs.le y h.mem
  have h3 := hm (y - s)
  have h4 := hΓ (y - x) (y - s)
  simp only [map_sub, sub_apply, add_apply] at h1 h2 h3 h4
  rcases (norm_nonneg (y - s)).eq_or_lt with h5 | h5
  · rw [← h5, mul_zero]
    positivity
  · refine le_of_mul_le_mul_right ?_ h5
    linarith

/-- The energy after a step with the last correction. -/
theorem splitting_energy_sub_le_norm (h : IsVISolution (fun v => p v) (p x - a x + f) K j y)
    (hs : IsVISolution (fun v => a v) f K j s) (hsymm : ∀ v w, a v w = a w v) (hm0 : 0 < m)
    (hm : ∀ z, m * ‖z‖ ^ 2 ≤ a z z) (hΓ : ∀ z w, a z w - p z w ≤ Γ * ‖z‖ * ‖w‖) :
    energy a f y + j y - (energy a f s + j s) ≤ Γ ^ 2 / (2 * m) * ‖y - x‖ ^ 2 := by
  have h1 := h.le s hs.mem
  have h3 := hm (y - s)
  have h4 := hΓ (y - x) (y - s)
  have h5 : Γ * ‖y - x‖ * ‖y - s‖ ≤ Γ ^ 2 / (2 * m) * ‖y - x‖ ^ 2 + m / 2 * ‖y - s‖ ^ 2 := by
    have h6 : 0 ≤ (Γ * ‖y - x‖ - m * ‖y - s‖) ^ 2 / (2 * m) := by positivity
    have h7 : (Γ * ‖y - x‖ - m * ‖y - s‖) ^ 2 / (2 * m) = Γ ^ 2 / (2 * m) * ‖y - x‖ ^ 2 +
        m / 2 * ‖y - s‖ ^ 2 - Γ * ‖y - x‖ * ‖y - s‖ := by field_simp; ring
    linarith
  simp only [energy, map_sub, sub_apply, add_apply, hsymm y s] at h1 h3 h4 ⊢
  linarith

/-- **Contraction of the energy**, with an explicit factor smaller than one. -/
theorem splitting_energy_sub_le (h : IsVISolution (fun v => p v) (p x - a x + f) K j y)
    (hs : IsVISolution (fun v => a v) f K j s) (hx : x ∈ K) (hsymm : ∀ v w, a v w = a w v)
    (hm0 : 0 < m) (hm : ∀ z, m * ‖z‖ ^ 2 ≤ a z z) (hδ0 : 0 < δ)
    (hδ : ∀ z, δ * ‖z‖ ^ 2 ≤ 2 * p z z - a z z) (hΓ : ∀ z w, a z w - p z w ≤ Γ * ‖z‖ * ‖w‖) :
    energy a f y + j y - (energy a f s + j s) ≤
      Γ ^ 2 / (Γ ^ 2 + δ * m) * (energy a f x + j x - (energy a f s + j s)) := by
  have h1 := h.splitting_energy_le hx hsymm hδ
  have h2 := h.splitting_energy_sub_le_norm hs hsymm hm0 hm hΓ
  have h3 : δ * m * (energy a f y + j y - (energy a f s + j s)) ≤
      Γ ^ 2 * (energy a f x + j x - (energy a f y + j y)) := by
    calc _ ≤ δ * m * (Γ ^ 2 / (2 * m) * ‖y - x‖ ^ 2) := by gcongr
      _ = Γ ^ 2 * (δ / 2 * ‖y - x‖ ^ 2) := by field_simp
      _ ≤ _ := by gcongr; linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

/-- **Geometric convergence** of the iteration, in the energy and in the norm. -/
theorem splitting_iterate (hs : IsVISolution (fun v => a v) f K j s) {x : ℕ → V} (h0 : x 0 ∈ K)
    (hx : ∀ n, IsVISolution (fun v => p v) (p (x n) - a (x n) + f) K j (x (n + 1)))
    (hsymm : ∀ v w, a v w = a w v) (hm0 : 0 < m) (hm : ∀ z, m * ‖z‖ ^ 2 ≤ a z z) (hδ0 : 0 < δ)
    (hδ : ∀ z, δ * ‖z‖ ^ 2 ≤ 2 * p z z - a z z) (hΓ : ∀ z w, a z w - p z w ≤ Γ * ‖z‖ * ‖w‖)
    (n : ℕ) : m / 2 * ‖x n - s‖ ^ 2 ≤
      (Γ ^ 2 / (Γ ^ 2 + δ * m)) ^ n * (energy a f (x 0) + j (x 0) - (energy a f s + j s)) := by
  have hmem : ∀ n, x n ∈ K := fun n => by
    cases n with
    | zero => exact h0
    | succ n => exact (hx n).mem
  have h1 : ∀ n, energy a f (x n) + j (x n) - (energy a f s + j s) ≤
      (Γ ^ 2 / (Γ ^ 2 + δ * m)) ^ n * (energy a f (x 0) + j (x 0) - (energy a f s + j s)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      refine ((hx n).splitting_energy_sub_le hs (hmem n) hsymm hm0 hm hδ0 hδ hΓ).trans ?_
      rw [pow_succ' (Γ ^ 2 / (Γ ^ 2 + δ * m)), mul_assoc]
      gcongr
  have h2 := hs.energy_add_le hsymm (hmem n)
  linarith [h1 n, hm (x n - s)]

end IsVISolution

end NumericalAnalysis
