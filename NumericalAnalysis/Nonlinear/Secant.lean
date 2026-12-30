/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import Mathlib

/-!
# The secant method

`xₖ₊₂ = xₖ₊₁ - f(xₖ₊₁) (xₖ₊₁ - xₖ) / (f(xₖ₊₁) - f(xₖ))`.

## Main results

* `abs_secantStep_sub_le`: the new error is at most `M / (2 m)` times the product of the last two.
* `abs_secant_sub_le`: `K |xₖ - α| ≤ q ^ fib (k + 1)` with `K = M / (2 m)`, which is convergence of
  order `(1 + √5) / 2`.
-/

@[expose] public section

open Set

namespace NumericalAnalysis

/-- One step of the secant method from `a` and `b`. -/
noncomputable def secantStep (f : ℝ → ℝ) (a b : ℝ) : ℝ := b - f b * (b - a) / (f b - f a)

variable {f f' : ℝ → ℝ} {s : Set ℝ} {α m M : ℝ}

/-- A lower bound of the derivative is a lower bound of the difference quotients. -/
theorem mul_abs_sub_le_abs_sub (hs : Convex ℝ s) (hf : ∀ x ∈ s, HasDerivAt f (f' x) x)
    (hm : ∀ x ∈ s, m ≤ |f' x|) {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) :
    m * |b - a| ≤ |f b - f a| := by
  wlog h : a < b generalizing a b
  · rcases (not_lt.mp h).eq_or_lt with rfl | h'
    · simp
    · rw [abs_sub_comm, abs_sub_comm (f b)]
      exact this hb ha h'
  have hsub : Icc a b ⊆ s := hs.ordConnected.out ha hb
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope f f' h
    (fun x hx => (hf x (hsub hx)).continuousAt.continuousWithinAt)
    (fun x hx => hf x (hsub (Ioo_subset_Icc_self hx)))
  have h1 := hm c (hsub (Ioo_subset_Icc_self hc))
  rwa [he, abs_div, le_div_iff₀ (abs_pos.mpr (sub_pos.mpr h).ne')] at h1

/-- Remainder of the secant line through `α` and `a`, evaluated at `b`. -/
theorem abs_mul_sub_mul_le (hs : Convex ℝ s) (hf : ∀ x ∈ s, HasDerivAt f (f' x) x)
    (hM : ∀ x ∈ s, ∀ y ∈ s, |f' x - f' y| ≤ M * |x - y|) (hα : α ∈ s) {a b : ℝ} (ha : a ∈ s)
    (hb : b ∈ s) :
    |(f b - f a) * (b - α) - (f b - f α) * (b - a)| ≤
      M / 2 * (|b - α| * |a - α| * |b - a|) := by
  -- along the segments that leave `b`
  let φ : ℝ → ℝ := fun t => (f b - f (b + t * (a - b))) * (b - α) -
    (f b - f (b + t * (α - b))) * (b - a)
  have hseg : ∀ y ∈ s, ∀ t ∈ Icc (0 : ℝ) 1, b + t * (y - b) ∈ s := fun y hy t ht => by
    have := hs hb hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    simp only [smul_eq_mul] at this
    convert! this using 1
    ring
  have hd : ∀ y ∈ s, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t => f (b + t * (y - b)))
      (f' (b + t * (y - b)) * (y - b)) t := fun y hy t ht => by
    have h1 : HasDerivAt (fun t => b + t * (y - b)) (y - b) t := by
      simpa using ((hasDerivAt_id t).mul_const (y - b)).const_add b
    exact (hf _ (hseg y hy t ht)).comp t h1
  have hφ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ
      ((f' (b + t * (a - b)) - f' (b + t * (α - b))) * ((b - a) * (b - α))) t := fun t ht => by
    refine ((((hd a ha t ht).const_sub (f b)).mul_const (b - α)).sub
      (((hd α hα t ht).const_sub (f b)).mul_const (b - a))).congr_deriv ?_
    ring
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := φ) (a := 0) (b := 1)
    (B := fun t => M / 2 * (|b - α| * |a - α| * |b - a|) * t ^ 2)
    (B' := fun t => M * (|b - α| * |a - α| * |b - a|) * t)
    (fun t ht => (hφ t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hφ t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (by simp [φ])
    (fun t => ((hasDerivAt_pow 2 t).const_mul _).congr_deriv (by push_cast; ring))
    (fun t ht => ?_) (right_mem_Icc.mpr zero_le_one)
  · have h1 : φ 1 = (f b - f a) * (b - α) - (f b - f α) * (b - a) := by simp [φ]
    rw [h1, Real.norm_eq_abs] at h
    simpa using h
  · have ht' := Ico_subset_Icc_self ht
    have h1 := hM _ (hseg a ha t ht') _ (hseg α hα t ht')
    rw [show b + t * (a - b) - (b + t * (α - b)) = t * (a - α) by ring, abs_mul,
      abs_of_nonneg ht.1] at h1
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc _ ≤ M * (t * |a - α|) * (|b - a| * |b - α|) := by gcongr
      _ = _ := by ring

/-- **One step of the secant method**: with `|f'| ≥ m > 0` and `f'` Lipschitz of constant `M`, the
error is at most `M / (2 m)` times the product of the two previous errors. -/
theorem abs_secantStep_sub_le (hs : Convex ℝ s) (hf : ∀ x ∈ s, HasDerivAt f (f' x) x)
    (hM : ∀ x ∈ s, ∀ y ∈ s, |f' x - f' y| ≤ M * |x - y|) (hm0 : 0 < m) (hm : ∀ x ∈ s, m ≤ |f' x|)
    (hα : α ∈ s) (hfα : f α = 0) {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) :
    |secantStep f a b - α| ≤ M / (2 * m) * (|b - α| * |a - α|) := by
  have hba : 0 < |b - a| := abs_pos.mpr (sub_ne_zero.mpr hab.symm)
  have h1 := mul_abs_sub_le_abs_sub hs hf hm ha hb
  have h2 : 0 < |f b - f a| := (mul_pos hm0 hba).trans_le h1
  have h3 := abs_mul_sub_mul_le hs hf hM hα ha hb
  have h4 : secantStep f a b - α =
      ((f b - f a) * (b - α) - (f b - f α) * (b - a)) / (f b - f a) := by
    rw [secantStep, hfα]
    field_simp [abs_pos.mp h2]
    ring
  rw [h4, abs_div, div_le_iff₀ h2]
  have hM' : 0 ≤ M / 2 * (|b - α| * |a - α|) :=
    nonneg_of_mul_nonneg_left (by linarith [abs_nonneg ((f b - f a) * (b - α) -
      (f b - f α) * (b - a))] : 0 ≤ M / 2 * (|b - α| * |a - α|) * |b - a|) hba
  calc _ ≤ M / 2 * (|b - α| * |a - α|) * |b - a| := by linarith
    _ = M / 2 * (|b - α| * |a - α|) / m * (m * |b - a|) := by field_simp
    _ ≤ M / 2 * (|b - α| * |a - α|) / m * |f b - f a| := by gcongr
    _ = _ := by field_simp

/-- **Local convergence of the secant method**, of order `(1 + √5) / 2`: with `K = M / (2 m)` and
`q = K ρ < 1`, where `ρ` is the radius of the ball of the initial values, `K |xₖ - α|` is at most
`q ^ fib (k + 1)`. -/
theorem abs_secant_sub_le {ρ : ℝ} (hf : ∀ x ∈ Metric.closedBall α ρ, HasDerivAt f (f' x) x)
    (hM : ∀ x ∈ Metric.closedBall α ρ, ∀ y ∈ Metric.closedBall α ρ, |f' x - f' y| ≤ M * |x - y|)
    (hM0 : 0 ≤ M) (hm0 : 0 < m) (hm : ∀ x ∈ Metric.closedBall α ρ, m ≤ |f' x|) (hfα : f α = 0)
    (hq : M / (2 * m) * ρ < 1) {x : ℕ → ℝ} (h0 : x 0 ∈ Metric.closedBall α ρ)
    (h1 : x 1 ∈ Metric.closedBall α ρ) (h01 : x 0 ≠ x 1)
    (hx : ∀ k, x (k + 2) = secantStep f (x k) (x (k + 1))) (k : ℕ) :
    x k ∈ Metric.closedBall α ρ ∧
      M / (2 * m) * |x k - α| ≤ (M / (2 * m) * ρ) ^ Nat.fib (k + 1) := by
  set K := M / (2 * m) with hK
  have hK0 : 0 ≤ K := by positivity
  have hρ : 0 ≤ ρ := dist_nonneg.trans (Metric.mem_closedBall.mp h0)
  have hα : α ∈ Metric.closedBall α ρ := Metric.mem_closedBall_self hρ
  have hs := convex_closedBall α ρ
  have hstart : ∀ y ∈ Metric.closedBall α ρ, K * |y - α| ≤ K * ρ := fun y hy =>
    mul_le_mul_of_nonneg_left (by rwa [Metric.mem_closedBall, Real.dist_eq] at hy) hK0
  -- two equal iterates are possible only at the root
  suffices H : ∀ k, (x k ∈ Metric.closedBall α ρ ∧ K * |x k - α| ≤ (K * ρ) ^ Nat.fib (k + 1)) ∧
      (x (k + 1) ∈ Metric.closedBall α ρ ∧ K * |x (k + 1) - α| ≤ (K * ρ) ^ Nat.fib (k + 2)) ∧
      (x k ≠ x (k + 1) ∨ x (k + 1) = α) from (H k).1
  intro k
  induction k with
  | zero => exact ⟨⟨h0, by simpa using hstart _ h0⟩, ⟨h1, by simpa using hstart _ h1⟩, Or.inl h01⟩
  | succ k ih =>
    obtain ⟨⟨ha, ha'⟩, ⟨hb, hb'⟩, hne⟩ := ih
    refine ⟨⟨hb, hb'⟩, ?_⟩
    rcases eq_or_ne (x (k + 1)) α with hbα | hbα
    · have h2 : x (k + 2) = α := by rw [hx, secantStep, hbα, hfα]; simp
      exact ⟨⟨h2 ▸ hα, by rw [h2]; simp only [sub_self, abs_zero, mul_zero]; positivity⟩, Or.inr h2⟩
    have hab := hne.resolve_right hbα
    have h2 := abs_secantStep_sub_le hs hf hM hm0 hm hα hfα ha hb hab
    rw [← hx, ← hK] at h2
    have hb1 : K * |x (k + 1) - α| ≤ 1 := (hstart _ hb).trans hq.le
    refine ⟨⟨?_, ?_⟩, Or.inl fun h3 => hbα ?_⟩
    · rw [Metric.mem_closedBall, Real.dist_eq] at ha ⊢
      calc _ ≤ K * |x (k + 1) - α| * |x k - α| := by linarith
        _ ≤ 1 * ρ := by gcongr
        _ = ρ := one_mul ρ
    · calc _ ≤ K * (K * (|x (k + 1) - α| * |x k - α|)) := by gcongr
        _ = K * |x k - α| * (K * |x (k + 1) - α|) := by ring
        _ ≤ (K * ρ) ^ Nat.fib (k + 1) * (K * ρ) ^ Nat.fib (k + 2) := by gcongr
        _ = _ := by rw [← pow_add, ← Nat.fib_add_two]
    · -- a null correction means that the residual vanishes
      have h4 := mul_abs_sub_le_abs_sub hs hf hm ha hb
      have h5 : x (k + 1) - x k ≠ 0 := sub_ne_zero.mpr hab.symm
      have h6 : f (x (k + 1)) - f (x k) ≠ 0 :=
        abs_pos.mp ((mul_pos hm0 (abs_pos.mpr h5)).trans_le h4)
      have h7 : f (x (k + 1)) = 0 := by
        rw [show k + 1 + 1 = k + 2 from rfl, hx, secantStep, eq_comm, sub_eq_self,
          div_eq_zero_iff, mul_eq_zero] at h3
        exact (h3.resolve_right h6).resolve_right h5
      have h8 := mul_abs_sub_le_abs_sub hs hf hm hα hb
      rw [h7, hfα, sub_zero, abs_zero] at h8
      exact sub_eq_zero.mp (abs_nonpos_iff.mp (nonpos_of_mul_nonpos_right h8 hm0))

end NumericalAnalysis
