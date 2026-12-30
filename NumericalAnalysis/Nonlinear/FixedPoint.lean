/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import Mathlib

/-!
# Bisection and the order of fixed point iterations

## Main results

* `exists_root_forall_abs_bisection_sub_le`: the midpoints of bisection converge to a root, with
  error at most `(b - a) / 2 ^ (k + 1)`.
* `exists_forall_norm_iterate_sub_le`: local convergence if the derivative at the fixed point is
  less than one in norm.
* `abs_sub_le_of_iteratedDeriv_eq_zero`: a fixed point map whose first `n` derivatives vanish at the
  fixed point has order `n + 1`, with constant `M / (n + 1)!`.
* `tendsto_div_pow_of_iteratedDeriv_eq_zero`: the asymptotic constant.
-/

@[expose] public section

open Filter Set
open scoped Topology Nat

namespace NumericalAnalysis

/-- One step of bisection: the half of the interval where `f` changes sign. -/
noncomputable def bisectionStep (f : ℝ → ℝ) (I : ℝ × ℝ) : ℝ × ℝ :=
  if f I.1 * f ((I.1 + I.2) / 2) ≤ 0 then (I.1, (I.1 + I.2) / 2) else ((I.1 + I.2) / 2, I.2)

/-- The end points of the interval after `k` steps of bisection from `[a, b]`. -/
noncomputable def bisection (f : ℝ → ℝ) (a b : ℝ) (k : ℕ) : ℝ × ℝ := (bisectionStep f)^[k] (a, b)

/-- Bisection halves the interval, stays inside it and keeps the change of sign. -/
theorem bisection_invariant {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : f a * f b ≤ 0) (k : ℕ) :
    (bisection f a b k).2 - (bisection f a b k).1 = (b - a) / 2 ^ k ∧
    f (bisection f a b k).1 * f (bisection f a b k).2 ≤ 0 ∧
    (bisection f a b k).1 ≤ (bisection f a b (k + 1)).1 ∧
    (bisection f a b (k + 1)).2 ≤ (bisection f a b k).2 := by
  have hstep : ∀ k, bisection f a b (k + 1) = bisectionStep f (bisection f a b k) := fun k =>
    Function.iterate_succ_apply' _ _ _
  have hmain : ∀ k, (bisection f a b k).2 - (bisection f a b k).1 = (b - a) / 2 ^ k ∧
      f (bisection f a b k).1 * f (bisection f a b k).2 ≤ 0 := fun k => by
    induction k with
    | zero => simpa [bisection] using hf
    | succ k ih =>
      obtain ⟨h1, h2⟩ := ih
      rw [hstep, bisectionStep]
      set I := bisection f a b k
      split_ifs with h
      · exact ⟨by rw [pow_succ, ← div_div, ← h1]; ring, h⟩
      · refine ⟨by rw [pow_succ, ← div_div, ← h1]; ring, ?_⟩
        -- `f I.1` has the sign of `f` at the midpoint, opposite to `f I.2`
        push Not at h
        have h3 : 0 < f I.1 ^ 2 := by
          have : f I.1 ≠ 0 := fun h0 => by simp [h0] at h
          positivity
        have h4 : f I.1 ^ 2 * (f ((I.1 + I.2) / 2) * f I.2) ≤ 0 := by
          calc _ = (f I.1 * f ((I.1 + I.2) / 2)) * (f I.1 * f I.2) := by ring
            _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h.le h2
        exact nonpos_of_mul_nonpos_right h4 h3
  obtain ⟨h1, h2⟩ := hmain k
  have h3 : 0 ≤ (b - a) / 2 ^ k := div_nonneg (by linarith) (by positivity)
  refine ⟨h1, h2, ?_, ?_⟩ <;> rw [hstep, bisectionStep] <;> split_ifs <;> dsimp only <;> linarith

/-- **Bisection**: for a continuous `f` that changes sign on `[a, b]` there is a root whose distance
from the `k`-th midpoint is at most `(b - a) / 2 ^ (k + 1)`, for every `k`. -/
theorem exists_root_forall_abs_bisection_sub_le {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b)) (hf : f a * f b ≤ 0) :
    ∃ α ∈ Icc a b, f α = 0 ∧ ∀ k,
      |((bisection f a b k).1 + (bisection f a b k).2) / 2 - α| ≤ (b - a) / 2 ^ (k + 1) := by
  let l := fun k => (bisection f a b k).1
  let r := fun k => (bisection f a b k).2
  have hinv := bisection_invariant hab hf
  have hl : Monotone l := monotone_nat_of_le_succ fun k => (hinv k).2.2.1
  have hr : Antitone r := antitone_nat_of_succ_le fun k => (hinv k).2.2.2
  have hlen : ∀ k, r k - l k = (b - a) / 2 ^ k := fun k => (hinv k).1
  have hlr : ∀ k, l k ≤ r k := fun k => by
    have : 0 ≤ (b - a) / 2 ^ k := div_nonneg (by linarith) (by positivity)
    linarith [hlen k]
  have hlb : ∀ k j, l k ≤ r j := fun k j =>
    (hl (le_max_left k j)).trans ((hlr _).trans (hr (le_max_right k j)))
  have hbdd : BddAbove (range l) := ⟨r 0, by rintro _ ⟨k, rfl⟩; exact hlb k 0⟩
  let α := ⨆ k, l k
  have h1 : ∀ k, l k ≤ α := le_ciSup hbdd
  have h2 : ∀ k, α ≤ r k := fun k => ciSup_le fun j => hlb j k
  have hl0 : l 0 = a := rfl
  have hr0 : r 0 = b := rfl
  have hα : α ∈ Icc a b := ⟨hl0 ▸ h1 0, hr0 ▸ h2 0⟩
  have hlim0 : Tendsto (fun k : ℕ => (b - a) / 2 ^ k) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)).const_mul (b - a)
  have hlα : Tendsto l atTop (𝓝 α) := tendsto_atTop_ciSup hl hbdd
  have hrα : Tendsto r atTop (𝓝 α) := by
    have := hlα.add hlim0
    rw [add_zero] at this
    exact this.congr fun k => by rw [← hlen k]; ring
  have hflim : ∀ u : ℕ → ℝ, (∀ k, u k ∈ Icc a b) → Tendsto u atTop (𝓝 α) →
      Tendsto (fun k => f (u k)) atTop (𝓝 (f α)) := fun u hu hlim =>
    (hc α hα).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall hu⟩)
  have hsq : f α * f α ≤ 0 := le_of_tendsto
    ((hflim l (fun k => ⟨hl0 ▸ hl (Nat.zero_le k), (h1 k).trans hα.2⟩) hlα).mul
      (hflim r (fun k => ⟨hα.1.trans (h2 k), hr0 ▸ hr (Nat.zero_le k)⟩) hrα))
    (Eventually.of_forall fun k => (hinv k).2.1)
  refine ⟨α, hα, mul_self_eq_zero.mp (le_antisymm hsq (mul_self_nonneg _)), fun k => ?_⟩
  have h3 := h1 k
  have h4 := h2 k
  have h5 : (b - a) / 2 ^ (k + 1) = (r k - l k) / 2 := by rw [hlen, pow_succ, div_div]
  rw [h5, abs_le]
  change -((r k - l k) / 2) ≤ (l k + r k) / 2 - α ∧ (l k + r k) / 2 - α ≤ (r k - l k) / 2
  constructor <;> linarith

/-- **Local convergence of fixed point iterations**. If `g` is differentiable at the fixed point `α`
with derivative of norm less than `L < 1`, the error is multiplied by at most `L` at each step, from
any initial guess close enough to `α`. -/
theorem exists_forall_norm_iterate_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → E} {g' : E →L[ℝ] E} {α : E} {L : ℝ} (hα : g α = α) (hg : HasFDerivAt g g' α)
    (hL : ‖g'‖ < L) (hL1 : L < 1) :
    ∃ δ > 0, ∀ x₀, ‖x₀ - α‖ < δ → ∀ k, ‖g^[k] x₀ - α‖ ≤ L ^ k * ‖x₀ - α‖ := by
  have hL0 : 0 ≤ L := (norm_nonneg _).trans hL.le
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp
    (hasFDerivAt_iff_isLittleO.mp hg |>.def (sub_pos.mpr hL))
  have hstep : ∀ x, ‖x - α‖ < δ → ‖g x - α‖ ≤ L * ‖x - α‖ := fun x hx => by
    have h1 := h (by rwa [dist_eq_norm] : dist x α < δ)
    rw [hα] at h1
    calc ‖g x - α‖ = ‖(g x - α - g' (x - α)) + g' (x - α)‖ := by rw [sub_add_cancel]
      _ ≤ (L - ‖g'‖) * ‖x - α‖ + ‖g'‖ * ‖x - α‖ :=
          (norm_add_le _ _).trans (add_le_add h1 (g'.le_opNorm _))
      _ = L * ‖x - α‖ := by ring
  refine ⟨δ, hδ, fun x₀ hx₀ k => ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have h1 : ‖g^[k] x₀ - α‖ < δ :=
      (ih.trans (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hL0 hL1.le))).trans_lt hx₀
    calc _ ≤ L * ‖g^[k] x₀ - α‖ := hstep _ h1
      _ ≤ L * (L ^ k * ‖x₀ - α‖) := by gcongr
      _ = _ := by ring

/-- If the first `n` derivatives vanish at `α`, the Taylor polynomial at `α` is constant. -/
theorem taylorWithinEval_eq_of_iteratedDeriv_eq_zero {g : ℝ → ℝ} {α x : ℝ} {n : ℕ} (hx : α ≠ x)
    (hg : ContDiff ℝ (n + 1) g) (h0 : ∀ j ∈ Finset.Icc 1 n, iteratedDeriv j g α = 0) :
    taylorWithinEval g n (uIcc α x) α x = g α := by
  rw [taylor_within_apply, Finset.sum_range_succ', Finset.sum_eq_zero fun j hj => ?_]
  · simp
  · have hj' := Finset.mem_range.mp hj
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hx)
      (hg.contDiffAt.of_le (by exact_mod_cast (by omega : j + 1 ≤ n + 1))) left_mem_uIcc,
      h0 _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), smul_zero]

/-- **Order of a fixed point iteration**: if the first `n` derivatives of `g` vanish at the fixed
point `α`, one step has error at most `M / (n + 1)! * |x - α| ^ (n + 1)`. -/
theorem abs_sub_le_of_iteratedDeriv_eq_zero {g : ℝ → ℝ} {α x M : ℝ} {n : ℕ} (hα : g α = α)
    (hg : ContDiff ℝ (n + 1) g) (h0 : ∀ j ∈ Finset.Icc 1 n, iteratedDeriv j g α = 0)
    (hM : ∀ t ∈ uIcc α x, |iteratedDeriv (n + 1) g t| ≤ M) :
    |g x - α| ≤ M / (n + 1)! * |x - α| ^ (n + 1) := by
  rcases eq_or_ne α x with rfl | hx
  · simp [hα]
  obtain ⟨t, ht, h1⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hx hg.contDiffOn
  rw [taylorWithinEval_eq_of_iteratedDeriv_eq_zero hx hg h0, hα] at h1
  rw [h1, abs_div, abs_mul, abs_pow, Nat.abs_cast, div_mul_eq_mul_div]
  gcongr
  exact hM t (uIoo_subset_uIcc_self ht)

/-- The asymptotic constant of the previous estimate: the `(n + 1)`-th derivative at the fixed point
divided by `(n + 1)!`. -/
theorem tendsto_div_pow_of_iteratedDeriv_eq_zero {g : ℝ → ℝ} {α : ℝ} {n : ℕ} (hα : g α = α)
    (hg : ContDiff ℝ (n + 1) g) (h0 : ∀ j ∈ Finset.Icc 1 n, iteratedDeriv j g α = 0) :
    Tendsto (fun x => (g x - α) / (x - α) ^ (n + 1)) (𝓝[≠] α)
      (𝓝 (iteratedDeriv (n + 1) g α / (n + 1)!)) := by
  have hc : ContinuousAt (iteratedDeriv (n + 1) g) α :=
    (hg.continuous_iteratedDeriv (n + 1) (by exact_mod_cast le_rfl)).continuousAt
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hfac : (0 : ℝ) < (n + 1)! := by positivity
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp hc (ε * (n + 1)!) (by positivity)
  refine ⟨δ, hδ, fun {x} hx hxδ => ?_⟩
  have hx' : α ≠ x := Ne.symm hx
  obtain ⟨t, ht, h1⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hx' hg.contDiffOn
  rw [taylorWithinEval_eq_of_iteratedDeriv_eq_zero hx' hg h0, hα] at h1
  have hne : (x - α) ^ (n + 1) ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hx)
  have htδ : dist t α < δ := by
    refine lt_of_le_of_lt ?_ hxδ
    rw [Real.dist_eq, Real.dist_eq]
    exact abs_sub_left_of_mem_uIcc (uIoo_subset_uIcc_self ht)
  have h2 := h htδ
  rw [Real.dist_eq] at h2 ⊢
  have h3 : (g x - α) / (x - α) ^ (n + 1) = iteratedDeriv (n + 1) g t / (n + 1)! := by
    rw [h1]; field_simp
  rw [h3, ← sub_div, abs_div, Nat.abs_cast, div_lt_iff₀ hfac]
  exact h2

end NumericalAnalysis
