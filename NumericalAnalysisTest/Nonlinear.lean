/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Nonlinear.FixedPoint
public import NumericalAnalysis.Nonlinear.FixedStress
public import NumericalAnalysis.Nonlinear.LScheme
public import NumericalAnalysis.Nonlinear.Newton
public import NumericalAnalysis.Nonlinear.Secant

/-!
# Nonlinear equations with numbers

The square root of two by bisection, Newton and the secants, the L-scheme and the fixed-stress
splitting for one unknown, where the rates are known.
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace

namespace NumericalAnalysis.Test

/-! ### Bisection -/

/-- The first intervals for `x ^ 2 = 2` on `[1, 2]`. -/
theorem bisectionStep_numbers : bisectionStep (fun x => x ^ 2 - 2) (1, 2) = (1, 3 / 2) ∧
    bisectionStep (fun x => x ^ 2 - 2) (1, 3 / 2) = (5 / 4, 3 / 2) := by
  constructor <;> norm_num [bisectionStep]

theorem bisection_two : bisection (fun x => x ^ 2 - 2) 1 2 2 = (5 / 4, 3 / 2) := by
  rw [bisection, Function.iterate_succ_apply', Function.iterate_one, bisectionStep_numbers.1,
    bisectionStep_numbers.2]

/-- **Ten steps give `√2` with the error `2 ^ (-11)`.** -/
theorem bisection_sqrt_two : |((bisection (fun x => x ^ 2 - 2) 1 2 10).1 +
    (bisection (fun x => x ^ 2 - 2) 1 2 10).2) / 2 - √2| ≤ 1 / 2048 := by
  obtain ⟨α, hα, h0, h⟩ := exists_root_forall_abs_bisection_sub_le (f := fun x => x ^ 2 - 2)
    one_le_two (by fun_prop) (by norm_num)
  have h1 : α = √2 := by
    rw [← Real.sqrt_sq (zero_le_one.trans hα.1)]
    congr 1
    linarith
  rw [← h1]
  exact (h 10).trans_eq (by norm_num)

/-- Without a change of sign the method can converge to a point that is not a zero: for the constant
`1` the second end is the limit. -/
theorem bisection_no_sign (k : ℕ) :
    bisection (fun _ => 1) 0 1 k = (1 - 1 / 2 ^ k, 1) := by
  induction k with
  | zero => simp [bisection]
  | succ k ih =>
    rw [bisection, Function.iterate_succ_apply', ← bisection, ih]
    have h : ¬ ((1 : ℝ) * 1 ≤ 0) := by norm_num
    rw [bisectionStep, ite_eq_right h, pow_succ]
    congr 1
    field_simp
    ring

/-- A zero at the first end of the interval. -/
theorem bisection_identity : ∀ k, |((bisection (fun x => x) 0 1 k).1 +
    (bisection (fun x => x) 0 1 k).2) / 2| ≤ 1 / 2 ^ (k + 1) := by
  obtain ⟨α, -, h0, h⟩ := exists_root_forall_abs_bisection_sub_le (f := fun x => x)
    zero_le_one (by fun_prop) (by norm_num)
  intro k
  have h1 := h k
  rw [show α = 0 from h0, sub_zero, sub_zero] at h1
  exact h1

/-! ### Fixed points -/

/-- **The iteration `x ← cos x / 2 `** converges near its fixed point, for any factor larger than
the derivative. -/
theorem fixedPoint_cos {α : ℝ} (hα : Real.cos α / 2 = α) : ∃ δ > 0, ∀ x₀, ‖x₀ - α‖ < δ →
    ∀ k, ‖(fun x => Real.cos x / 2)^[k] x₀ - α‖ ≤ (3 / 4) ^ k * ‖x₀ - α‖ := by
  refine exists_forall_norm_iterate_sub_le (L := 3 / 4) hα
    ((Real.hasDerivAt_cos α).div_const 2).hasFDerivAt ?_ (by norm_num)
  rw [ContinuousLinearMap.norm_toSpanSingleton, norm_div, norm_neg, Real.norm_ofNat]
  have h := Real.abs_sin_le_one α
  rw [Real.norm_eq_abs]
  linarith

/-- For a linear function the rate is the derivative. -/
theorem fixedPoint_linear (k : ℕ) (x : ℝ) : (fun x : ℝ => x / 2)^[k] x = x / 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih, pow_succ]; ring

theorem fixedPoint_linear_le : ∃ δ > 0, ∀ x : ℝ, ‖x - 0‖ < δ → ∀ k : ℕ,
    ‖x / 2 ^ k - 0‖ ≤ (2 / 3) ^ k * ‖x - 0‖ := by
  obtain ⟨δ, hδ, h⟩ := exists_forall_norm_iterate_sub_le (g := fun x : ℝ => x / 2) (α := 0)
    (L := 2 / 3) (by simp) ((hasDerivAt_id' (0 : ℝ)).div_const 2).hasFDerivAt
    (by rw [ContinuousLinearMap.norm_toSpanSingleton]; norm_num [abs_of_pos]) (by norm_num)
  exact ⟨δ, hδ, fun x hx k => by simpa only [fixedPoint_linear] using h x hx k⟩

/-- The derivatives of `x ^ 2` at zero. -/
theorem iteratedDeriv_sq (t : ℝ) : iteratedDeriv 1 (fun x : ℝ => x ^ 2) t = 2 * t ∧
    iteratedDeriv 2 (fun x : ℝ => x ^ 2) t = 2 := by
  have h1 : iteratedDeriv 1 (fun x : ℝ => x ^ 2) = fun t => 2 * t := by
    rw [iteratedDeriv_one]
    ext t
    simp
  refine ⟨congrFun h1 t, ?_⟩
  rw [iteratedDeriv_succ, h1]
  simp

/-- **The order two with the constant attained**: the iteration `x ← x ^ 2`. -/
theorem fixedPoint_sq (x : ℝ) : |x ^ 2 - 0| ≤ 2 / (Nat.factorial (1 + 1) : ℝ) * |x - 0| ^ (1 + 1) ∧
    |x ^ 2 - 0| = 2 / (Nat.factorial (1 + 1) : ℝ) * |x - 0| ^ (1 + 1) := by
  constructor
  · refine abs_sub_le_of_iteratedDeriv_eq_zero (g := fun x : ℝ => x ^ 2) (by norm_num)
      (by fun_prop) (fun j hj => ?_) fun t _ => ?_
    · obtain rfl : j = 1 := by simpa using hj
      rw [(iteratedDeriv_sq 0).1, mul_zero]
    · rw [(iteratedDeriv_sq t).2, abs_of_pos two_pos]
  · rw [sub_zero, sub_zero, abs_pow]
    norm_num

theorem fixedPoint_sq_limit :
    Tendsto (fun x : ℝ => (x ^ 2 - 0) / (x - 0) ^ (1 + 1)) (𝓝[≠] 0) (𝓝 1) := by
  have h := tendsto_div_pow_of_iteratedDeriv_eq_zero (g := fun x : ℝ => x ^ 2) (α := 0) (n := 1)
    (by norm_num) (by fun_prop) fun j hj => by
      obtain rfl : j = 1 := by simpa using hj
      rw [(iteratedDeriv_sq 0).1, mul_zero]
  rw [(iteratedDeriv_sq 0).2] at h
  simpa using h

/-- With `n = 0` the limit is the derivative: for the sine at zero it is one. -/
theorem fixedPoint_sin_limit :
    Tendsto (fun x : ℝ => (Real.sin x - 0) / (x - 0) ^ (0 + 1)) (𝓝[≠] 0) (𝓝 1) := by
  have h := tendsto_div_pow_of_iteratedDeriv_eq_zero (g := Real.sin) (α := 0) (n := 0)
    Real.sin_zero (by exact Real.contDiff_sin) fun j hj => by simp at hj
  simpa [iteratedDeriv_one] using h

theorem fixedPoint_sin_le (x : ℝ) : |Real.sin x - 0| ≤
    1 / (Nat.factorial (0 + 1) : ℝ) * |x - 0| ^ (0 + 1) :=
  abs_sub_le_of_iteratedDeriv_eq_zero (g := Real.sin) Real.sin_zero (by exact Real.contDiff_sin)
    (fun j hj => by simp at hj) fun t _ => Real.abs_iteratedDeriv_sin_le_one 1 t

/-! ### Newton and the secants -/

/-- The multiplication by a number, as an equivalence. -/
noncomputable def mulEquiv (a : ℝ) (ha : a ≠ 0) : ℝ ≃L[ℝ] ℝ :=
  .ofContinuousLinearMap (a • .id ℝ ℝ) (a⁻¹ • .id ℝ ℝ)
    (ContinuousLinearMap.ext fun x => by simp [ha]) (ContinuousLinearMap.ext fun x => by simp [ha])

theorem norm_mulEquiv_symm (a : ℝ) (ha : a ≠ 0) :
    ‖((mulEquiv a ha).symm : ℝ →L[ℝ] ℝ)‖ = |a|⁻¹ := by
  change ‖a⁻¹ • ContinuousLinearMap.id ℝ ℝ‖ = _
  rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, norm_inv, Real.norm_eq_abs]

theorem hasFDerivAt_sq_sub_one (z : ℝ) :
    HasFDerivAt (fun x : ℝ => x ^ 2 - 1) ((2 * z) • ContinuousLinearMap.id ℝ ℝ) z :=
  ((hasDerivAt_pow 2 z).sub_const 1).hasFDerivAt.congr_fderiv (by ext; simp)

theorem norm_two_mul_smul_sub_le (z w : ℝ) :
    ‖(2 * z) • ContinuousLinearMap.id ℝ ℝ - (2 * w) • ContinuousLinearMap.id ℝ ℝ‖ ≤
      2 * ‖z - w‖ := by
  rw [← sub_smul, norm_smul, ContinuousLinearMap.norm_id, mul_one, ← mul_sub, norm_mul,
    Real.norm_ofNat]

/-- **One step of Newton for `x ^ 2 = 1`** from `y`: the new error is `(y - 1) ^ 2 / (2 y)`, the
bound of the theorem for `y < 1`. -/
theorem newton_sq {y : ℝ} (h0 : 1 / 2 < y) (h1 : y < 1) :
    |y - (2 * y)⁻¹ * (y ^ 2 - 1) - 1| ≤
      1 / 2 * 2 / (2 * (1 - 1 / 2 * 2 * |y - 1|)) * |y - 1| ^ 2 ∧
    |y - (2 * y)⁻¹ * (y ^ 2 - 1) - 1| =
      1 / 2 * 2 / (2 * (1 - 1 / 2 * 2 * |y - 1|)) * |y - 1| ^ 2 := by
  have hA : ‖((mulEquiv 2 two_ne_zero).symm : ℝ →L[ℝ] ℝ)‖ = 1 / 2 := by
    rw [norm_mulEquiv_symm, abs_two, one_div]
  have hy : |y - 1| = 1 - y := by rw [abs_of_neg (by linarith)]; ring
  constructor
  · obtain ⟨B, hB, h⟩ := newton_step (F := fun x : ℝ => x ^ 2 - 1)
      (F' := fun x => (2 * x) • .id ℝ ℝ) (x := 1) (y := y) (R := 1) (L := 2)
      (mulEquiv 2 two_ne_zero) (by rw [mul_one]; rfl) (by norm_num)
      (fun z _ => hasFDerivAt_sq_sub_one z)
      (fun z _ w _ => by exact norm_two_mul_smul_sub_le z w)
      (by rw [Metric.mem_ball, Real.dist_eq, hy]; linarith)
      (by rw [hA, Real.norm_eq_abs, hy]; linarith)
    have h2 : B.symm (y ^ 2 - 1) = (2 * y)⁻¹ * (y ^ 2 - 1) := by
      rw [ContinuousLinearEquiv.symm_apply_eq]
      change _ = (B : ℝ →L[ℝ] ℝ) _
      rw [hB]
      change _ = (2 * y) * ((2 * y)⁻¹ * (y ^ 2 - 1))
      rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    rw [h2, hA] at h
    exact h
  · have h0 : y ≠ 0 := by positivity
    have h2 : y - (2 * y)⁻¹ * (y ^ 2 - 1) - 1 = (1 - y) ^ 2 / (2 * y) := by
      field_simp
      ring
    rw [h2, abs_of_nonneg (by positivity), hy,
      show 2 * (1 - 1 / 2 * 2 * (1 - y)) = 2 * y by ring]
    ring

/-- For a linear equation one step is enough. -/
theorem newton_linear (b y : ℝ) : y - 3⁻¹ * (3 * y - b) = b / 3 := by
  obtain ⟨B, hB, h⟩ := newton_step (F := fun x : ℝ => 3 * x - b) (F' := fun _ => (3 : ℝ) • .id ℝ ℝ)
    (x := b / 3) (y := y) (R := |y - b / 3| + 1) (L := 0) (mulEquiv 3 three_ne_zero) rfl (by ring)
    (fun z _ => (((hasDerivAt_id' z).const_mul 3).sub_const b).hasFDerivAt.congr_fderiv
      (by ext; simp)) (fun z _ w _ => by simp) (by
        rw [Metric.mem_ball, Real.dist_eq]; linarith) (by simp)
  have h2 : B.symm (3 * y - b) = 3⁻¹ * (3 * y - b) := by
    rw [ContinuousLinearEquiv.symm_apply_eq]
    change _ = (B : ℝ →L[ℝ] ℝ) _
    rw [hB]
    change _ = 3 * (3⁻¹ * (3 * y - b))
    ring
  rw [h2] at h
  simpa [sub_eq_zero] using h

/-- **The quadratic decay is attained** by `2 ^ (-2 ^ k)`. -/
theorem quadratic_decay_eq (k : ℕ) : 1 * (1 / 2 : ℝ) ^ 2 ^ k ≤ (1 * (1 / 2) ^ 2 ^ 0) ^ 2 ^ k ∧
    1 * (1 / 2 : ℝ) ^ 2 ^ k = (1 * (1 / 2) ^ 2 ^ 0) ^ 2 ^ k :=
  ⟨quadratic_decay (e := fun k => (1 / 2 : ℝ) ^ 2 ^ k) zero_le_one (fun k => by positivity)
    (fun k => by rw [one_mul, ← pow_mul, pow_succ]) k, by norm_num⟩

/-- From an error less than one half, five steps are enough for sixteen digits, with `K = 1`. -/
theorem quadratic_decay_digits {e : ℕ → ℝ} (he : ∀ k, 0 ≤ e k) (h : ∀ k, e (k + 1) ≤ e k ^ 2)
    (h0 : e 0 ≤ 1 / 4) : e 5 ≤ 1 / 10 ^ 16 := by
  have h1 := quadratic_decay zero_le_one he (fun k => by rw [one_mul]; exact h k) 5
  rw [one_mul, one_mul] at h1
  exact h1.trans ((pow_le_pow_left₀ (he 0) h0 _).trans (by norm_num))

/-- One step of the secants for `x ^ 2 = 2` from `1` and `2`. -/
theorem secantStep_numbers : secantStep (fun x => x ^ 2 - 2) 1 2 = 4 / 3 := by
  norm_num [secantStep]

/-- **The new error is the product of the two errors over the sum**, for `x ^ 2 = 1`. -/
theorem secantStep_sq {a b : ℝ} (hab : a ≠ b) (h : a + b ≠ 0) :
    secantStep (fun x => x ^ 2 - 1) a b - 1 = (a - 1) * (b - 1) / (a + b) := by
  have h1 : b ^ 2 - 1 - (a ^ 2 - 1) ≠ 0 := by
    rw [show b ^ 2 - 1 - (a ^ 2 - 1) = (b - a) * (a + b) by ring]
    exact mul_ne_zero (sub_ne_zero.2 hab.symm) h
  simp only [secantStep]
  field_simp
  ring

/-- **The method of the secants for `x ^ 2 = 1`** near one: the errors decrease with the numbers of
Fibonacci. -/
theorem secant_sq {x : ℕ → ℝ} (h0 : |x 0 - 1| ≤ 1 / 2) (h1 : |x 1 - 1| ≤ 1 / 2) (h01 : x 0 ≠ x 1)
    (hx : ∀ k, x (k + 2) = secantStep (fun x => x ^ 2 - 1) (x k) (x (k + 1))) (k : ℕ) :
    |x k - 1| ≤ (1 / 2) ^ Nat.fib (k + 1) := by
  have h := abs_secant_sub_le (f := fun x => x ^ 2 - 1) (f' := fun x => 2 * x) (α := 1) (M := 2)
    (m := 1) (ρ := 1 / 2) (fun z _ => by simpa using (hasDerivAt_pow 2 z).sub_const 1)
    (fun z _ w _ => by rw [← mul_sub, abs_mul, abs_two]) zero_le_two one_pos (fun z hz => by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hz
      rw [abs_of_pos (by linarith [hz.1])]
      linarith [hz.1]) (by norm_num) (by norm_num) (by simpa [Real.dist_eq] using h0)
    (by simpa [Real.dist_eq] using h1) h01 hx k
  norm_num at h ⊢
  exact h.2

/-- For a line the third point is the zero. -/
theorem secant_line {x : ℕ → ℝ} (h01 : x 0 ≠ x 1)
    (hx : ∀ k, x (k + 2) = secantStep (fun x => 2 * x) (x k) (x (k + 1))) :
    x 2 = 0 ∧ ∀ k, |x k| ≤ max |x 0| |x 1| := by
  refine ⟨?_, fun k => ?_⟩
  · have h : x 1 - x 0 ≠ 0 := sub_ne_zero.2 h01.symm
    rw [hx 0, secantStep, show 2 * x (0 + 1) - 2 * x 0 = 2 * (x 1 - x 0) by ring]
    field_simp
    ring
  · have h := abs_secant_sub_le (f := fun x => 2 * x) (f' := fun _ => 2) (α := 0) (M := 0) (m := 2)
      (ρ := max |x 0| |x 1|) (fun z _ => by simpa using (hasDerivAt_id' z).const_mul 2)
      (fun z _ w _ => by simp) le_rfl two_pos (fun z _ => by simp) (mul_zero 2) (by simp)
      (by simp) (by simp) h01 hx k
    simpa using h.1

/-! ### The L-scheme -/

/-- The rate for `L = 1` and the coercivity `3`. -/
theorem lSchemeRate_numbers : lSchemeRate 1 3 = 1 / 2 ∧ lSchemeRate 1 0 = 1 := by
  constructor
  · rw [lSchemeRate, show (1 / (1 + 3) : ℝ) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  · norm_num [lSchemeRate]

/-- The form `a u v` for the number `a`. -/
noncomputable def form (a : ℝ) : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := a • ContinuousLinearMap.mul ℝ ℝ

@[simp] theorem form_apply (a u v : ℝ) : form a u v = a * (u * v) := rfl

/-- The positive part is monotone with Lipschitz constant one, as the saturation of Richards'
equation. -/
theorem posPart_step (s t : ℝ) :
    ‖max s 0 - max t 0‖ ^ 2 ≤ 1 * ⟪max s 0 - max t 0, s - t⟫_ℝ := by
  have h := sq_sub_le_of_monotone (β := fun s => max s 0) (Lb := 1)
    (fun a b h => max_le_max_right 0 h) (LipschitzWith.id.max_const 0) s t
  rw [Real.norm_eq_abs, sq_abs]
  refine h.trans_eq ?_
  simp [mul_comm]

/-- **The equation `max u 0 + u = 3`** has the solution `3 / 2`, as a fixed point of the scheme. -/
theorem nonlinear_numbers :
    IsNonlinearSolution (.id ℝ ℝ) (fun s => max s 0) (fun _ => form 1)
      (fun _ => (3 : ℝ) • .id ℝ ℝ) (3 / 2) ∧
    IsLSchemeStep (.id ℝ ℝ) (fun s => max s 0) (fun _ => form 1)
      (fun _ => (3 : ℝ) • .id ℝ ℝ) 1 (3 / 2) (3 / 2) := by
  have h : IsNonlinearSolution (.id ℝ ℝ) (fun s => max s 0) (fun _ => form 1)
      (fun _ => (3 : ℝ) • .id ℝ ℝ) (3 / 2) := fun v => by
    have h1 : max (3 / 2 : ℝ) 0 = 3 / 2 := max_eq_left (by norm_num)
    simp [h1]
    ring
  exact ⟨h, isLSchemeStep_self_iff.2 h⟩

/-- The first step from zero, with `L = 1`: the same number. -/
theorem lScheme_first : IsLSchemeStep (.id ℝ ℝ) (fun s => max s 0) (fun _ => form 1)
    (fun _ => (3 : ℝ) • .id ℝ ℝ) 1 0 (3 / 2) := fun v => by
  simp
  ring

/-- **The convergence of the scheme**, with the rate `1 / √3`. -/
theorem lScheme_posPart {u : ℕ → ℝ} (h : ∀ n, IsLSchemeStep (.id ℝ ℝ) (fun s => max s 0)
    (fun _ => form 1) (fun _ => (3 : ℝ) • .id ℝ ℝ) 1 (u n) (u (n + 1))) (n : ℕ) :
    ‖u n - 3 / 2‖ ≤ √(1 / 3) ^ n * ‖u 0 - 3 / 2‖ := by
  have h1 := lScheme_norm_sub_le (ε := 0) (θ := 0) (C := 1) (Lb := 1) (α := 1) (κ := 0) one_pos
    one_pos posPart_step zero_le_one (fun _ v => by simp [sq]) le_rfl zero_le_two le_rfl
    (by norm_num) (fun w v => by simp) (by norm_num) one_pos (fun v => by simp)
    nonlinear_numbers.1 h n
  refine h1.trans_eq ?_
  rw [lSchemeRate]
  norm_num

/-- **The linear case shows that the rate is not exceeded**: for `2 u + u = 3` with `L = 2` the
scheme gives the solution at the first step. -/
theorem lScheme_linear {u : ℕ → ℝ} (h : ∀ n, IsLSchemeStep (.id ℝ ℝ) (fun s => 2 * s)
    (fun _ => form 1) (fun _ => (3 : ℝ) • .id ℝ ℝ) 2 (u n) (u (n + 1))) (n : ℕ) :
    u (n + 1) = 1 ∧ ‖u n - 1‖ ≤ √(1 / 2) ^ n * ‖u 0 - 1‖ := by
  constructor
  · have h1 := h n 1
    simp at h1
    linarith
  · have h1 := lScheme_norm_sub_le (ε := 0) (θ := 0) (C := 1) (Lb := 2) (α := 1) (κ := 0) (u₀ := 1)
      two_pos two_pos (fun s t => by
        rw [← mul_sub, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
        exact le_of_eq (by ring)) zero_le_one
      (fun _ v => by simp [sq]) le_rfl zero_le_two le_rfl (by norm_num) (fun w v => by simp)
      (by norm_num) one_pos (fun v => by simp) (fun v => by simp; ring) h n
    refine h1.trans_eq ?_
    rw [lSchemeRate]
    norm_num

/-- The error of one step in the energy norm, from any point. -/
theorem lScheme_energy_posPart {w u : ℝ} (h : IsLSchemeStep (.id ℝ ℝ) (fun s => max s 0)
    (fun _ => form 1) (fun _ => (3 : ℝ) • .id ℝ ℝ) 1 w u) : ‖u - 3 / 2‖ ≤ √(1 / 2) * ‖w - 3 / 2‖ :=
  (lScheme_energy_norm_sub_le (ε := 0) (θ := 0) (Lb := 1) (α := 1) (κ := 0) one_pos one_pos
    posPart_step one_pos (fun _ v => by simp [sq]) le_rfl two_pos le_rfl (by norm_num)
    (fun v => by simp) (by norm_num) nonlinear_numbers.1 h).trans_eq (by norm_num)

/-- With a coefficient `α = 4` the factor is `√(1 / 8)`. -/
theorem lScheme_energy_four {w u : ℝ} (h : IsLSchemeStep (.id ℝ ℝ) (fun s => max s 0)
    (fun _ => form 4) (fun _ => (5 : ℝ) • .id ℝ ℝ) 1 w u) : ‖u - 1‖ ≤ √(1 / 8) * ‖w - 1‖ :=
  (lScheme_energy_norm_sub_le (ε := 0) (θ := 0) (Lb := 1) (α := 4) (κ := 0) (u₀ := 1) one_pos
    one_pos posPart_step four_pos (fun _ v => by simp [sq]) le_rfl two_pos le_rfl (by norm_num)
    (fun v => by simp) (by norm_num) (fun v => by simp; ring) h).trans_eq (by norm_num)

/-- **Existence and uniqueness** for `max u 0 + u = f`, for any number `f`. -/
theorem existsUnique_posPart (f : ℝ) : ∃! u : ℝ, max u 0 + u = f := by
  have h := existsUnique_nonlinear (ι := .id ℝ ℝ) (b := fun s : ℝ => max s 0) (a := form 1)
    (f := f • .id ℝ ℝ) (Lb := 1) (α := 1) one_pos posPart_step one_pos (fun v => by simp [sq])
  refine (existsUnique_congr fun u => ⟨fun h => ?_, fun h v => ?_⟩).1 h
  · simpa using h 1
  · rw [← h]
    simp
    ring

/-- The same for `2 u + 3 u = f`, where the solution is `f / 5`. -/
theorem existsUnique_linear (f : ℝ) : ∃! u : ℝ, ∀ v : ℝ, ⟪2 * u, v⟫_ℝ + form 3 u v = f * v := by
  simpa using existsUnique_nonlinear (ι := .id ℝ ℝ) (b := fun s : ℝ => 2 * s) (a := form 3)
    (f := f • .id ℝ ℝ) (Lb := 2) (α := 3) two_pos (fun s t => by
      rw [← mul_sub, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
      exact le_of_eq (by ring)) three_pos (fun v => by simp [sq])

/-- **The method of Newton for a linear equation** is exact: the weight is the derivative. -/
theorem weighted_newton {w u : ℝ} (h : ∀ v, ⟪u - w, v⟫_ℝ + ⟪w, v⟫_ℝ + form 1 u v = 2 * v) :
    u = 1 := by
  have h1 := weighted_step (ι := .id ℝ ℝ) (b := fun s => s) (a := form 1) (f := (2 : ℝ) • .id ℝ ℝ)
    (W := .id ℝ ℝ) (B := .id ℝ ℝ) (m := 0) (α := 1) (w := w) (u := u) (u₀ := 1) (fun x y => by simp)
    (fun x => real_inner_self_nonneg) (fun x => by simp) (fun x => by simp)
    (fun x => by simp [sq_nonneg]) (fun v => by simp [sq]) rfl (fun v => by simp; ring)
    (by simpa using h)
  norm_num at h1
  have h2 : (u - 1) ^ 2 ≤ 0 := by linarith
  linarith [pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h2 (sq_nonneg _))]

/-- The weight `2` in place of the derivative `1`: the error is reduced by the factor `1 / √3` at
least. -/
theorem weighted_scheme {w u : ℝ} (h : ∀ v, ⟪2 * (u - w), v⟫_ℝ + ⟪w, v⟫_ℝ + form 1 u v = 2 * v) :
    3 * (u - 1) ^ 2 ≤ (w - 1) ^ 2 := by
  have h1 := weighted_step (ι := .id ℝ ℝ) (b := fun s => s) (a := form 1) (f := (2 : ℝ) • .id ℝ ℝ)
    (W := (2 : ℝ) • .id ℝ ℝ) (B := .id ℝ ℝ) (m := 1) (α := 1) (w := w) (u := u) (u₀ := 1)
    (fun x y => by simp; ring) (fun x => real_inner_self_nonneg)
    (fun x => by simp; nlinarith [sq_nonneg x]) (fun x => by
      rw [_root_.sub_apply, _root_.smul_apply, RCLike.inner_apply, conj_trivial, one_mul,
        Real.norm_eq_abs, sq_abs]
      exact le_of_eq (by simp only [ContinuousLinearMap.id_apply, smul_eq_mul]; ring))
    (fun x => by simp; nlinarith [sq_nonneg x]) (fun v => by simp [sq]) rfl
    (fun v => by simp; ring) (by simpa using h)
  norm_num at h1
  linarith

/-- **The weight of the modified L-scheme**, for the derivative `1`, the slope `1 / 2` of the secant
and `m = 1`; and when the derivative is zero. -/
theorem modified_weight_numbers : (1 : ℝ) ≤ max (1 + 1 / 2) 1 ∧ max (1 + 1 / 2 : ℝ) 1 - 1 / 2 ≤ 1 :=
  ⟨(modified_weight (s := 1) (σ := 1 / 2) (m := 1) (by norm_num) (by norm_num [abs_of_pos])).1,
    (modified_weight (s := 1) (σ := 1 / 2) (m := 1) (by norm_num) (by norm_num [abs_of_pos])).2.2⟩

theorem modified_weight_zero {σ : ℝ} (hσ : 0 ≤ σ) (h : σ ≤ 1 / 2) :
    0 ≤ max (0 + 1 / 2) 1 - σ ∧ max (0 + 1 / 2) 1 - σ ≤ 1 :=
  (modified_weight (s := 0) hσ (by rw [zero_sub, abs_neg, abs_of_nonneg hσ]; exact h)).2

/-- **Newton for `u² + u = 2`**, near `1`: the error is at most the square of the previous one. -/
theorem newton_parabolic_sq {w u : ℝ} (hw : 0 ≤ w)
    (h : ∀ v, ⟪2 * w * (u - w), v⟫_ℝ + ⟪w ^ 2, v⟫_ℝ + form 1 u v = 2 * v) :
    |u - 1| ≤ |w - 1| ^ 2 := by
  have h1 := newton_parabolic_step (ι := .id ℝ ℝ) (b := fun s => s ^ 2) (a := form 1)
    (f := (2 : ℝ) • .id ℝ ℝ) (W := fun w => (2 * w) • .id ℝ ℝ) (C := 1) (γ := 1) (α := 1) (w := w)
    (u := u) (u₀ := 1) (fun x => by
      rw [_root_.smul_apply, real_inner_smul_left]
      exact mul_nonneg (by positivity) real_inner_self_nonneg) one_pos (fun v => by simp [sq])
    zero_le_one (fun v => by simp) (by
      simp only [ContinuousLinearMap.id_apply, _root_.smul_apply, smul_eq_mul, Real.norm_eq_abs,
        sq_abs, one_mul]
      rw [show w ^ 2 - 1 ^ 2 - 2 * w * (w - 1) = -(w - 1) ^ 2 by ring, abs_neg, abs_sq])
    (fun v => by simp; ring) (by simpa using h)
  simpa using h1

/-- For a linear equation the constant is zero. -/
theorem newton_parabolic_linear {w u : ℝ}
    (h : ∀ v, ⟪u - w, v⟫_ℝ + ⟪w, v⟫_ℝ + form 1 u v = 2 * v) : ‖u - 1‖ ≤ 0 := by
  have h1 := newton_parabolic_step (ι := .id ℝ ℝ) (b := fun s => s) (a := form 1)
    (f := (2 : ℝ) • .id ℝ ℝ) (W := fun _ => .id ℝ ℝ) (C := 1) (γ := 0) (α := 1) (w := w)
    (u := u) (u₀ := 1) (fun x => real_inner_self_nonneg) one_pos (fun v => by simp [sq])
    zero_le_one (fun v => by simp) (by simp) (fun v => by simp; ring) (by simpa using h)
  simpa using h1

/-! ### Superposition operators -/

open MeasureTheory in
/-- The positive part of functions with finite norm. -/
theorem compLp_posPart {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (u w : Lp ℝ 2 μ) :
    let hL : LipschitzWith 1 fun s : ℝ => max s 0 := LipschitzWith.id.max_const 0
    ‖hL.compLp (max_self 0) u - hL.compLp (max_self 0) w‖ ^ 2 ≤
      ⟪hL.compLp (max_self 0) u - hL.compLp (max_self 0) w, u - w⟫_ℝ := by
  intro hL
  simpa using norm_sq_compLp_sub_le (fun a b h => max_le_max_right 0 h) hL (max_self 0) u w

open MeasureTheory in
/-- **For the identity the estimate is an equality.** -/
theorem compLp_id {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (u w : Lp ℝ 2 μ) :
    let hL : LipschitzWith 1 fun s : ℝ => s := LipschitzWith.id
    ‖hL.compLp rfl u - hL.compLp rfl w‖ ^ 2 ≤
        1 * ⟪hL.compLp rfl u - hL.compLp rfl w, u - w⟫_ℝ ∧
      1 * ⟪hL.compLp rfl u - hL.compLp rfl w, u - w⟫_ℝ = ‖u - w‖ ^ 2 := by
  intro hL
  refine ⟨norm_sq_compLp_sub_le monotone_id hL rfl u w, ?_⟩
  have h (v : Lp ℝ 2 μ) : hL.compLp rfl v = v := Lp.ext (hL.coeFn_compLp rfl v)
  rw [h, h, one_mul, real_inner_self_eq_norm_sq]

open MeasureTheory in
/-- The flux of a saturation with a constant field of norm one. -/
theorem flux_posPart {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (s t v : Lp ℝ 2 μ) :
    |∫ x, ⟪(max (s x) 0 - max (t x) 0) • (1 : ℝ), v x⟫_ℝ ∂μ| ≤ ‖s - t‖ * ‖v‖ := by
  simpa using abs_integral_flux_le (K := fun s => max s 0) (LK := 1) (LipschitzWith.id.max_const 0)
    zero_le_one (G := fun _ : Ω => (1 : ℝ)) (.of_forall fun _ => by simp) s t v

open MeasureTheory in
/-- The gravity term with the modulus and a field of norm two. -/
theorem flux_abs {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (s t v : Lp ℝ 2 μ) :
    |∫ x, ⟪(|s x| - |t x|) • (2 : ℝ), v x⟫_ℝ ∂μ| ≤ 2 * ‖s - t‖ * ‖v‖ := by
  simpa using abs_integral_flux_le (K := fun s => |s|) (LK := 1) lipschitzWith_one_norm
    zero_le_two (G := fun _ : Ω => (2 : ℝ)) (.of_forall fun _ => by simp) s t v

/-! ### The mixed form -/

theorem norm_form (a : ℝ) : ‖form a‖ = |a| := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg a) fun u => ?_) ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [form_apply, norm_mul, norm_mul, Real.norm_eq_abs a, mul_assoc]
  · have h := (form a).le_opNorm₂ 1 1
    simpa using h

/-- **The mixed form with one flux and one pressure**: `q = p` and `p + b p = 2`, with the positive
part as saturation. The rate is the one of the form with the pressure only. -/
theorem mixed_posPart {w p q : ℝ} (hq : ∀ v, form 1 q v - form 1 v p = 0)
    (hp : ∀ r, 1 * ⟪p - w, r⟫_ℝ + ⟪max w 0, r⟫_ℝ + 1 * form 1 q r = 2 * r) :
    ‖p - 1‖ ≤ √(1 / 3) * ‖w - 1‖ ∧ 2 * (q - 1) ^ 2 ≤ (w - 1) ^ 2 := by
  have h := lScheme_mixed_step (a := form 1) (c := form 1) (g := 0) (f := (2 : ℝ) • .id ℝ ℝ)
    (b := fun s : ℝ => max s 0) (L := 1) (Lb := 1) (τ := 1) (β := 1) (w := w) (w₀ := 1) (p := p)
    (p₀ := 1) (q := q) (q₀ := 1) one_pos one_pos posPart_step (by norm_num) zero_le_one
    (fun v z => by simp [mul_comm]) (fun v => by simp [mul_self_nonneg])
    (by rw [norm_form]; norm_num) zero_le_one (fun r => by
      have h := (form 1).flip r |>.le_opNorm 1
      simpa using h) (fun v => by simp) (fun r => by simp; ring) hq (by simpa using hp)
  rw [norm_form, lSchemeRate] at h
  norm_num at h ⊢
  exact ⟨h.1, by nlinarith [h.2]⟩

/-- The same with `b p = 2 p` and `L = 2`: then the first step is exact. -/
theorem mixed_linear {w p q : ℝ} (hq : ∀ v, form 1 q v - form 1 v p = 0)
    (hp : ∀ r, 2 * ⟪p - w, r⟫_ℝ + ⟪2 * w, r⟫_ℝ + 1 * form 1 q r = 3 * r) :
    p = 1 ∧ ‖p - 1‖ ≤ √(1 / 2) * ‖w - 1‖ := by
  have h1 : q - p = 0 := by simpa using hq 1
  have h2 : 2 * (p - w) + 2 * w + q = 3 := by simpa using hp 1
  have h := lScheme_mixed_step (a := form 1) (c := form 1) (g := 0) (f := (3 : ℝ) • .id ℝ ℝ)
    (b := fun s : ℝ => 2 * s) (L := 2) (Lb := 2) (τ := 1) (β := 1) (w := w) (w₀ := 1) (p := p)
    (p₀ := 1) (q := q) (q₀ := 1) two_pos two_pos (fun s t => by
      rw [← mul_sub, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
      exact le_of_eq (by ring)) (by norm_num) zero_le_one
    (fun v z => by simp [mul_comm]) (fun v => by simp [mul_self_nonneg])
    (by rw [norm_form]; norm_num) zero_le_one (fun r => by
      have h := (form 1).flip r |>.le_opNorm 1
      simpa using h) (fun v => by simp) (fun r => by simp; ring) hq (by simpa using hp)
  rw [norm_form, lSchemeRate] at h
  norm_num at h ⊢
  exact ⟨by linarith, h.1⟩

/-! ### The fixed-stress splitting -/

/-- **Biot's system with one displacement and one pressure**: `u - p = 0`, `2 p + u = 3`, with
solution `(1, 1)`. -/
theorem biot_numbers :
    IsBiotMechanics (form 1) (.id ℝ ℝ) (.id ℝ ℝ) 1 0 1 1 ∧
      IsFixedStressFlow (form 1) (.id ℝ ℝ) (.id ℝ ℝ) 1 1 1 ((3 : ℝ) • .id ℝ ℝ) 1 1 1 :=
  ⟨fun v => by simp, fun q => by simp; ring⟩

/-- The first step of the splitting from `(0, 0)` with `L = 1`: the pressure is exact. -/
theorem fixedStress_first :
    IsFixedStressFlow (form 1) (.id ℝ ℝ) (.id ℝ ℝ) 1 1 1 ((3 : ℝ) • .id ℝ ℝ) 0 0 1 ∧
      IsBiotMechanics (form 1) (.id ℝ ℝ) (.id ℝ ℝ) 1 0 1 1 :=
  ⟨fun q => by simp; ring, biot_numbers.1⟩

/-- **The contraction** with `L = 1`: the factor is `√(1 / 6)`. -/
theorem fixedStress_one {u u' p p' : ℝ} (h : IsBiotMechanics (form 1) (.id ℝ ℝ) (.id ℝ ℝ) 1 0 u p)
    (h' : IsBiotMechanics (form 1) (.id ℝ ℝ) (.id ℝ ℝ) 1 0 u' p')
    (hp : IsFixedStressFlow (form 1) (.id ℝ ℝ) (.id ℝ ℝ) 1 1 1 ((3 : ℝ) • .id ℝ ℝ) u p p') :
    ‖p' - 1‖ ≤ √(1 / 6) * ‖p - 1‖ := by
  have h1 := fixedStress_contraction (δ := 1) (κ := 1) (C := 1) (β := 1) (K := 1)
    (fun v w => by simp [mul_comm]) one_pos (fun v => by simp [sq]) one_pos one_le_two one_pos
    (by norm_num) zero_le_one zero_le_one (fun q => by simp [sq]) one_pos (fun q => by simp)
    one_pos (fun q => ⟨q, by simp [sq], by simp [sq]⟩) biot_numbers.1 biot_numbers.2 h h' hp
  refine h1.trans_eq ?_
  rw [lSchemeRate]
  norm_num

/-- With half of the parameter, `L = 1 / 2`, the estimate is better: `√(1 / 9) = 1 / 3`. -/
theorem fixedStress_half {u u' p p' : ℝ} (h : IsBiotMechanics (form 1) (.id ℝ ℝ) (.id ℝ ℝ) 1 0 u p)
    (h' : IsBiotMechanics (form 1) (.id ℝ ℝ) (.id ℝ ℝ) 1 0 u' p')
    (hp : IsFixedStressFlow (form 1) (.id ℝ ℝ) (.id ℝ ℝ) 1 1 (1 / 2) ((3 : ℝ) • .id ℝ ℝ) u p p') :
    ‖p' - 1‖ ≤ 1 / 3 * ‖p - 1‖ := by
  have h1 := fixedStress_contraction (δ := 2) (κ := 1) (C := 1) (β := 1) (K := 1)
    (fun v w => by simp [mul_comm]) one_pos (fun v => by simp [sq]) two_pos le_rfl
    (by norm_num) (by norm_num) zero_le_one zero_le_one (fun q => by simp [sq]) one_pos
    (fun q => by simp) one_pos (fun q => ⟨q, by simp [sq], by simp [sq]⟩) biot_numbers.1
    (fun q => by simp; ring) h h' hp
  refine h1.trans_eq ?_
  rw [lSchemeRate, show (1 / 2 / (1 / 2 + (2 * 1 + 2 * 1 / 1 ^ 2 + (2 - 2) * 1 ^ 2 / 1)) : ℝ) =
    (1 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rfl

/-- **The optimal parameter**: without storage and permeability it is `δ = 1`, with the rate
`√(1 / 2)`. -/
theorem fixedStress_optimal_one {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 2) :
    √(1 / 2) ≤ lSchemeRate (1 / δ) ((2 - δ) * 1) := by
  have h := fixedStress_optimal (A := 0) one_pos le_rfl one_pos hδ hδ2
  rw [zero_div, add_zero, min_eq_left one_le_two, zero_add, zero_add] at h
  refine (le_of_eq ?_).trans h
  rw [lSchemeRate]
  norm_num

/-- With a large storage it is `δ = 2`: the rate `1 / 3`. -/
theorem fixedStress_optimal_two {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 2) :
    1 / 3 ≤ lSchemeRate (1 / δ) (4 + (2 - δ) * 1) := by
  have h := fixedStress_optimal (A := 4) one_pos zero_le_four one_pos hδ hδ2
  rw [show min (1 + 4 / (2 * 1)) 2 = (2 : ℝ) by norm_num] at h
  refine (le_of_eq ?_).trans h
  rw [lSchemeRate, show (1 / 2 / (1 / 2 + (4 + (2 - 2) * 1)) : ℝ) = (1 / 3) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

end NumericalAnalysis.Test
