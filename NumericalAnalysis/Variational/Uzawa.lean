/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Variational.Brezzi

/-!
# Uzawa's iteration for saddle point problems

`p (k + 1) = p k + ρ (b (u k, ·) - g)`, where `u k` solves the first equation with multiplier `p k`.
The functional is identified with an element of `Q` by the scalar product. `a` is coercive on `V`
with constant `α`; symmetry is not needed.

## Main results

* `uzawa_norm_sub_le`: one step reduces the error of the multiplier for `0 < ρ < 2 α / ‖b‖ ^ 2`.
* `uzawa_norm_sub_le_pow`: geometric convergence of both unknowns.
-/

@[expose] public section

open scoped InnerProductSpace

namespace NumericalAnalysis

variable {V Q : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Q]
  [InnerProductSpace ℝ Q] {a : V →L[ℝ] V →L[ℝ] ℝ} {b : V →L[ℝ] Q →L[ℝ] ℝ} {f : V →L[ℝ] ℝ}
  {g : Q →L[ℝ] ℝ} {α β ρ : ℝ} {u : V} {p : Q}

/-- The square of the reduction factor of Uzawa's iteration. -/
noncomputable def uzawaFactor (a : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] Q →L[ℝ] ℝ) (α β ρ : ℝ) : ℝ :=
  1 - ρ * (2 * α - ρ * ‖b‖ ^ 2) * β ^ 2 / ‖a‖ ^ 2

/-- One step of Uzawa's iteration, from the multiplier `p₀` to `p₁`. -/
theorem uzawa_norm_sub_le (ha : ∀ v, α * ‖v‖ ^ 2 ≤ a v v) (hβ : 0 ≤ β)
    (hb : ∀ q, β * ‖q‖ ≤ ‖b.flip q‖) (hρ : 0 ≤ ρ) (hρ' : ρ * ‖b‖ ^ 2 ≤ 2 * α)
    (h : IsSaddlePoint a b f g u p) {u₀ : V} {p₀ p₁ : Q} (h₀ : ∀ v, a u₀ v + b v p₀ = f v)
    (h₁ : ∀ q, ⟪p₁ - p₀, q⟫_ℝ = ρ * (b u₀ q - g q)) :
    ‖p - p₁‖ ^ 2 ≤ uzawaFactor a b α β ρ * ‖p - p₀‖ ^ 2 := by
  set w := u - u₀
  set e := p - p₀
  -- the two equations for the errors
  have hw : ∀ v, a w v = -b v e := fun v => by
    have h2 := h.momentum v
    have h3 := h₀ v
    simp only [w, e, map_sub, sub_apply]
    linarith
  set d := p₁ - p₀
  have hd : ∀ q, ⟪d, q⟫_ℝ = -(ρ * b w q) := fun q => by
    rw [h₁, ← h.constraint q]
    simp only [w, map_sub, sub_apply]
    ring
  have hdn : ‖d‖ ≤ ρ * (‖b‖ * ‖w‖) := by
    rw [← one_mul ‖d‖]
    refine mul_le_of_mul_sq_le (norm_nonneg d) (by positivity) ?_
    rw [one_mul, ← real_inner_self_eq_norm_sq, hd]
    calc -(ρ * b w d) = ρ * -b w d := by ring
      _ ≤ ρ * (‖b‖ * ‖w‖ * ‖d‖) := by
          gcongr
          exact (neg_le_abs _).trans (b.le_opNorm₂ w d)
      _ = _ := by ring
  have hbe : β * ‖e‖ ≤ ‖a‖ * ‖w‖ := by
    refine (hb e).trans (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_)
    rw [ContinuousLinearMap.flip_apply, ← neg_neg (b v e), ← hw, norm_neg]
    exact a.le_opNorm₂ w v
  have hexp : ‖p - p₁‖ ^ 2 ≤ ‖e‖ ^ 2 - ρ * (2 * α - ρ * ‖b‖ ^ 2) * ‖w‖ ^ 2 := by
    have h2 : p - p₁ = e - d := by simp only [e, d]; abel
    have h3 : ⟪e, d⟫_ℝ = ρ * a w w := by rw [real_inner_comm, hd, hw]; ring
    rw [h2, norm_sub_sq_real, h3]
    have h4 : ‖d‖ ^ 2 ≤ (ρ * (‖b‖ * ‖w‖)) ^ 2 := by gcongr
    have h5 := mul_le_mul_of_nonneg_left (ha w) hρ
    nlinarith
  have hfac : (β * ‖e‖) ^ 2 / ‖a‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    refine div_le_of_le_mul₀ (by positivity) (by positivity) ?_
    calc (β * ‖e‖) ^ 2 ≤ (‖a‖ * ‖w‖) ^ 2 := by gcongr
      _ = _ := by ring
  have h6 := mul_le_mul_of_nonneg_left hfac
    (mul_nonneg hρ (sub_nonneg.mpr hρ'))
  calc ‖p - p₁‖ ^ 2 ≤ ‖e‖ ^ 2 - ρ * (2 * α - ρ * ‖b‖ ^ 2) * ((β * ‖e‖) ^ 2 / ‖a‖ ^ 2) := by linarith
    _ = _ := by rw [uzawaFactor]; ring

/-- **Convergence of Uzawa's iteration.** -/
theorem uzawa_norm_sub_le_pow (hα : 0 < α) (ha : ∀ v, α * ‖v‖ ^ 2 ≤ a v v) (hβ : 0 ≤ β)
    (hb : ∀ q, β * ‖q‖ ≤ ‖b.flip q‖) (hρ : 0 ≤ ρ) (hρ' : ρ * ‖b‖ ^ 2 ≤ 2 * α)
    (h : IsSaddlePoint a b f g u p) {U : ℕ → V} {P : ℕ → Q}
    (hU : ∀ k v, a (U k) v + b v (P k) = f v)
    (hP : ∀ k q, ⟪P (k + 1) - P k, q⟫_ℝ = ρ * (b (U k) q - g q)) (k : ℕ) :
    ‖p - P k‖ ≤ √(uzawaFactor a b α β ρ) ^ k * ‖p - P 0‖ ∧
    ‖u - U k‖ ≤ ‖b‖ / α * (√(uzawaFactor a b α β ρ) ^ k * ‖p - P 0‖) := by
  have hstep : ∀ k, ‖p - P (k + 1)‖ ≤ √(uzawaFactor a b α β ρ) * ‖p - P k‖ := fun k => by
    have h1 := uzawa_norm_sub_le ha hβ hb hρ hρ' h (hU k) (hP k)
    calc ‖p - P (k + 1)‖ ≤ √(uzawaFactor a b α β ρ * ‖p - P k‖ ^ 2) := Real.le_sqrt_of_sq_le h1
      _ = _ := by rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  have hp : ‖p - P k‖ ≤ √(uzawaFactor a b α β ρ) ^ k * ‖p - P 0‖ := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc _ ≤ _ := hstep k
        _ ≤ √(uzawaFactor a b α β ρ) * (√(uzawaFactor a b α β ρ) ^ k * ‖p - P 0‖) := by gcongr
        _ = _ := by ring
  refine ⟨hp, ?_⟩
  have hw : α * ‖u - U k‖ ≤ ‖b‖ * ‖p - P k‖ := by
    refine mul_le_of_mul_sq_le (norm_nonneg _) (by positivity) ?_
    have h1 : a (u - U k) (u - U k) = -b (u - U k) (p - P k) := by
      have h2 := h.momentum (u - U k)
      have h3 := hU k (u - U k)
      rw [map_sub a, sub_apply, map_sub (b (u - U k))]
      linarith
    calc α * ‖u - U k‖ ^ 2 ≤ a (u - U k) (u - U k) := ha _
      _ = -b (u - U k) (p - P k) := h1
      _ ≤ ‖b‖ * ‖u - U k‖ * ‖p - P k‖ := (neg_le_abs _).trans (b.le_opNorm₂ _ _)
      _ = _ := by ring
  calc ‖u - U k‖ ≤ ‖b‖ * ‖p - P k‖ / α := by rw [le_div_iff₀ hα, mul_comm]; exact hw
    _ ≤ ‖b‖ * (√(uzawaFactor a b α β ρ) ^ k * ‖p - P 0‖) / α := by gcongr
    _ = _ := by ring

/-- For `0 < ρ < 2 α / ‖b‖ ^ 2` and `β > 0` the factor is smaller than one. -/
theorem uzawaFactor_lt_one (ha : 0 < ‖a‖) (hβ : 0 < β) (hρ : 0 < ρ) (hρ' : ρ * ‖b‖ ^ 2 < 2 * α) :
    uzawaFactor a b α β ρ < 1 := by
  have h1 : 0 < 2 * α - ρ * ‖b‖ ^ 2 := sub_pos.mpr hρ'
  have h2 : 0 < ρ * (2 * α - ρ * ‖b‖ ^ 2) * β ^ 2 / ‖a‖ ^ 2 := by positivity
  rw [uzawaFactor]
  linarith

end NumericalAnalysis
