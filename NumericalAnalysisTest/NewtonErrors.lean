/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Nonlinear.InexactNewton
public import NumericalAnalysisTest.Nonlinear

/-!
# Newton's method with errors: numbers

The equation `x ^ 2 = 1` with a rough derivative and an accurate residual, the derivative fixed at
the initial point, and linear equations where the bounds are attained.
-/

@[expose] public section

open Metric

namespace NumericalAnalysis.Test

/-! ### Errors of the derivative and of the residual -/

/-- **Mixed precision for `x ^ 2 = 1`**: the derivative has a relative error of one per mille, as in
half precision, the residual and the sum have errors of `10 ^ (-16)`. From an error of `1 / 10` the
error is reduced sixteen times at each step until it is `2 * 10 ^ (-16)`. -/
theorem newton_mixed_precision {y d f e : ℕ → ℝ} (h0 : |y 0 - 1| ≤ 1 / 10)
    (he : ∀ k, |e k| ≤ 1 / 1000) (hf : ∀ k, |f k - (y k ^ 2 - 1)| ≤ 1 / 10 ^ 16)
    (hd : ∀ k, 2 * y k * (1 + e k) * d k = -f k)
    (hy : ∀ k, |y (k + 1) - (y k + d k)| ≤ 1 / 10 ^ 16 * |y k + d k|) (k : ℕ) :
    |y k - 1| ≤ (1 / 16) ^ k * (1 / 10) + 2 / 10 ^ 16 := by
  have hA : ‖((mulEquiv 2 two_ne_zero).symm : ℝ →L[ℝ] ℝ)‖ = 1 / 2 := by
    rw [norm_mulEquiv_symm, abs_two, one_div]
  have hc : cond (mulEquiv 2 two_ne_zero) = 1 := by
    rw [cond, hA]
    change ‖(2 : ℝ) • ContinuousLinearMap.id ℝ ℝ‖ * _ = _
    rw [norm_smul, ContinuousLinearMap.norm_id]
    norm_num
  have h := (newton_errors_norm_sub_le (F := fun x : ℝ => x ^ 2 - 1)
    (F' := fun x => (2 * x) • .id ℝ ℝ) (z := 1) (y := y) (d := d) (f := f)
    (E := fun k => (2 * y k * e k) • .id ℝ ℝ) (R := 1) (L := 2) (r := 1 / 10) (θ := 11 / 10000)
    (μ := 0) (ψ := 1 / 10 ^ 16) (u := 1 / 10 ^ 16)
    (mulEquiv 2 two_ne_zero) (by rw [mul_one]; rfl) (by norm_num)
    (fun z _ => hasFDerivAt_sq_sub_one z) (fun z _ w _ => by exact norm_two_mul_smul_sub_le z w)
    zero_le_two (fun k hk => ?_) le_rfl (by positivity) (by positivity)
    (fun k _ => by simpa using hf k) (fun k => ?_) (fun k _ => hy k) h0 (by norm_num)
    (by rw [hA]; norm_num) rfl rfl (by rw [hA, hc]; norm_num) (by rw [hA, hc]; norm_num) k).2
  · rw [hA, hc] at h
    refine h.trans (add_le_add (mul_le_mul (pow_le_pow_left₀ (by norm_num) (by norm_num) k) h0
      (norm_nonneg _) (by positivity)) (by norm_num))
  · rw [hA, norm_smul, ContinuousLinearMap.norm_id, mul_one, norm_mul, norm_mul, Real.norm_ofNat]
    have h1 : |y k| ≤ 11 / 10 := by
      have h2 : |y k - 1| ≤ 1 / 10 := hk
      rw [abs_le] at h2 ⊢
      constructor <;> linarith
    have h3 : |y k| * |e k| ≤ 11 / 10 * (1 / 1000) :=
      mul_le_mul h1 (he k) (abs_nonneg _) (by norm_num)
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    linarith
  · change 2 * y k * d k + 2 * y k * e k * d k = -f k
    rw [← hd k]
    ring

/-- **The derivative fixed at the initial point**: the error of the derivative is `2 (y 0 - y k)`.
The error is at least halved at each step, the rate of the theorem is `5 / 14`. -/
theorem newton_chord {y : ℕ → ℝ} (h0 : |y 0 - 1| ≤ 1 / 10)
    (hy : ∀ k, 2 * y 0 * (y (k + 1) - y k) = -(y k ^ 2 - 1)) (k : ℕ) :
    |y k - 1| ≤ (1 / 2) ^ k * |y 0 - 1| := by
  have hA : ‖((mulEquiv 2 two_ne_zero).symm : ℝ →L[ℝ] ℝ)‖ = 1 / 2 := by
    rw [norm_mulEquiv_symm, abs_two, one_div]
  have h := (newton_errors_norm_sub_le (F := fun x : ℝ => x ^ 2 - 1)
    (F' := fun x => (2 * x) • .id ℝ ℝ) (z := 1) (y := y) (d := fun k => y (k + 1) - y k)
    (f := fun k => y k ^ 2 - 1) (E := fun k => (2 * y 0 - 2 * y k) • .id ℝ ℝ) (R := 1) (L := 2)
    (r := 1 / 10) (θ := 1 / 5) (μ := 0) (ψ := 0) (u := 0) (mulEquiv 2 two_ne_zero)
    (by rw [mul_one]; rfl) (by norm_num) (fun z _ => hasFDerivAt_sq_sub_one z)
    (fun z _ w _ => by exact norm_two_mul_smul_sub_le z w) zero_le_two (fun k hk => ?_) le_rfl
    le_rfl le_rfl (fun k _ => by simp) (fun k => ?_) (fun k _ => by simp) h0 (by norm_num)
    (by rw [hA]; norm_num) (ρ := 5 / 14) (β := 0) (by rw [hA]; norm_num) (by norm_num)
    (by norm_num) (by norm_num) k).2
  · rw [zero_div, add_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) k)
      (norm_nonneg _))
  · rw [hA, norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs]
    have h1 : |y k - 1| ≤ 1 / 10 := hk
    have h2 : |2 * y 0 - 2 * y k| ≤ 2 * |y 0 - 1| + 2 * |y k - 1| := by
      rw [← abs_two, ← abs_mul, ← abs_mul, abs_two,
        show 2 * y 0 - 2 * y k = 2 * (y 0 - 1) - 2 * (y k - 1) by ring]
      exact abs_sub _ _
    linarith
  · change 2 * y k * (y (k + 1) - y k) + (2 * y 0 - 2 * y k) * (y (k + 1) - y k) = _
    rw [← hy k]
    ring

/-- **The bound of one step is attained** for the equation `x = 0`: relative error `μ` and absolute
error `ψ` of the residual, `-θ` in the derivative and `u` in the sum. -/
theorem newton_step_attained {y θ μ ψ u : ℝ} (hy : 0 ≤ y) (hθ : 0 ≤ θ) (hθ1 : θ < 1) (hμ : 0 ≤ μ)
    (hψ : 0 ≤ ψ) (hu : 0 ≤ u) {y' : ℝ} (h : y' = (1 + u) * (y - ((1 + μ) * y + ψ) / (1 - θ))) :
    |y'| = (1 + u) * (((θ + μ) * y + ψ) / (1 - θ)) ∧
      |y'| ≤ (1 + u) * (((θ + μ) * y + ψ) / (1 - θ)) := by
  have h0 : 0 < 1 - θ := by linarith
  have h1 : y - ((1 + μ) * y + ψ) / (1 - θ) = -(((θ + μ) * y + ψ) / (1 - θ)) := by
    field_simp
    ring
  have h2 : |y'| = (1 + u) * (((θ + μ) * y + ψ) / (1 - θ)) := by
    rw [h, h1, mul_neg, abs_neg, abs_of_nonneg (by positivity)]
  refine ⟨h2, ?_⟩
  have hA : ‖((mulEquiv 1 one_ne_zero).symm : ℝ →L[ℝ] ℝ)‖ = 1 := by
    rw [norm_mulEquiv_symm, abs_one, inv_one]
  have hc : cond (mulEquiv 1 one_ne_zero) = 1 := by
    rw [cond, hA]
    change ‖(1 : ℝ) • ContinuousLinearMap.id ℝ ℝ‖ * _ = _
    rw [one_smul, ContinuousLinearMap.norm_id, one_mul]
  have h3 := newton_errors_step (F := fun x : ℝ => x) (F' := fun _ => .id ℝ ℝ) (x := 0) (y := y)
    (d := -(((1 + μ) * y + ψ) / (1 - θ))) (y' := y') (f := (1 + μ) * y + ψ) (E := (-θ) • .id ℝ ℝ)
    (R := y + 1) (L := 0) (θ := θ) (μ := μ) (ψ := ψ) (u := u) (mulEquiv 1 one_ne_zero)
    (by ext; simp [mulEquiv]) rfl (fun z _ => hasFDerivAt_id z) (fun z _ w _ => by simp)
    (by rw [mem_ball, dist_zero_right, Real.norm_of_nonneg hy]; linarith)
    (by rw [hA, norm_smul, ContinuousLinearMap.norm_id, norm_neg, Real.norm_of_nonneg hθ]; simp) hμ
    hu (by
      rw [show (1 + μ) * y + ψ - y = μ * y + ψ by ring, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg hy]) (by
      simp only [ContinuousLinearMap.id_apply, _root_.smul_apply, smul_eq_mul]
      field_simp
      ring) (by
      rw [← sub_eq_add_neg, h, show (1 + u) * (y - ((1 + μ) * y + ψ) / (1 - θ)) -
        (y - ((1 + μ) * y + ψ) / (1 - θ)) = u * (y - ((1 + μ) * y + ψ) / (1 - θ)) by ring, norm_mul,
        Real.norm_of_nonneg hu]) (by simpa using hθ1)
  rw [hA, hc] at h3
  simpa [abs_of_nonneg hy] using h3

/-! ### Inexact Newton methods -/

/-- **The rate `η` is attained** for a linear equation: the correction `-(1 - η) y` has the relative
residual `η`. -/
theorem inexact_newton_attained {y η : ℝ} (hη : 0 ≤ η) :
    |y + -((1 - η) * y)| = η * |y| ∧ |y + -((1 - η) * y)| ≤ η * |y| := by
  have h0 : y + -((1 - η) * y) = η * y := by ring
  refine ⟨by rw [h0, abs_mul, abs_of_nonneg hη], ?_⟩
  have h := inexact_newton_step (F := fun x : ℝ => x) (F' := fun _ => .id ℝ ℝ) (x := 0) (y := y)
    (d := -((1 - η) * y)) (R := |y| + 1) (L := 0) (η := η) (ε := 0) (mulEquiv 1 one_ne_zero)
    (by ext; simp [mulEquiv]) rfl (fun z _ => hasFDerivAt_id z) (fun z _ w _ => by simp)
    (by rw [mem_ball, dist_zero_right, Real.norm_eq_abs]; linarith) hη (by
      rw [ContinuousLinearMap.id_apply, h0, norm_mul, Real.norm_of_nonneg hη]) (by simp) one_pos
  simpa using h

/-- **The linear equation with a residual of ten percent** for `x ^ 2 = 1`: more than seven times at
each step, from an error of `1 / 20`. -/
theorem inexact_newton_sq {y d : ℕ → ℝ} (h0 : |y 0 - 1| ≤ 1 / 20)
    (hd : ∀ k, |y k ^ 2 - 1 + 2 * y k * d k| ≤ 1 / 10 * |y k ^ 2 - 1|)
    (hy : ∀ k, y (k + 1) = y k + d k) (k : ℕ) : |y k - 1| ≤ (1 / 7) ^ k * |y 0 - 1| := by
  have hA : ‖((mulEquiv 2 two_ne_zero).symm : ℝ →L[ℝ] ℝ)‖ = 1 / 2 := by
    rw [norm_mulEquiv_symm, abs_two, one_div]
  have h2 : ∀ v : ℝ, ‖((2 * 1 : ℝ) • ContinuousLinearMap.id ℝ ℝ) v‖ = 2 * |v| := fun v => by
    rw [_root_.smul_apply, norm_smul, ContinuousLinearMap.id_apply, mul_one, Real.norm_ofNat,
      Real.norm_eq_abs]
  have h := inexact_newton_norm_le (F := fun x : ℝ => x ^ 2 - 1) (F' := fun x => (2 * x) • .id ℝ ℝ)
    (z := 1) (y := y) (d := d) (R := 1) (L := 2) (η := 1 / 10) (ε := 1 / 20)
    (mulEquiv 2 two_ne_zero) (by rw [mul_one]; rfl) (by norm_num)
    (fun z _ => hasFDerivAt_sq_sub_one z) (fun z _ w _ => by exact norm_two_mul_smul_sub_le z w)
    zero_le_two (by norm_num) hd hy (by rw [hA, h2]; linarith) (by rw [hA, h2]; linarith)
    (by norm_num) rfl (by norm_num) k
  rw [h2, h2, mul_left_comm] at h
  exact (le_of_mul_le_mul_left h two_pos).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num) (by norm_num) k) (abs_nonneg _))

/-- **Linear systems**: the residual is reduced by the relative residual of the corrections, for any
matrix and any initial guess. -/
theorem inexact_newton_linear {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] [NormedAddCommGroup W] [NormedSpace ℝ W] (A : V ≃L[ℝ] W) (b : W) {η : ℝ}
    (hη : 0 ≤ η) (hη1 : η ≤ 1) {y d : ℕ → V}
    (hd : ∀ k, ‖A (y k) - b + A (d k)‖ ≤ η * ‖A (y k) - b‖) (hy : ∀ k, y (k + 1) = y k + d k)
    (k : ℕ) : ‖A (y k) - b‖ ≤ η ^ k * ‖A (y 0) - b‖ := by
  have h := inexact_newton_norm_le (F := fun x => A x - b) (F' := fun _ => (A : V →L[ℝ] W))
    (z := A.symm b) (y := y) (d := d)
    (R := ‖(A.symm : W →L[ℝ] V)‖ * ‖A (y 0 - A.symm b)‖ + 1) (L := 0) (η := η) (ε := 0) A rfl
    (by simp) (fun z _ => (A : V →L[ℝ] W).hasFDerivAt.sub_const b) (by simp) le_rfl hη hd hy
    (lt_add_one _) (by simp) one_pos rfl (by simpa using hη1) k
  simpa using h

/-! ### Residuals -/

/-- **The remainder of Taylor is attained**: for `x ^ 2 = 0` the exact step halves `y`. -/
theorem newton_residual_sq (y : ℝ) : (y / 2) ^ 2 = 2 / 2 * |y / 2 - y| ^ 2 ∧
    (y / 2) ^ 2 ≤ 2 / 2 * |y / 2 - y| ^ 2 := by
  refine ⟨by rw [sq_abs]; ring, ?_⟩
  have h := norm_newton_residual_le (F := fun x : ℝ => x ^ 2) (F' := fun x => (2 * x) • .id ℝ ℝ)
    (s := Set.univ) (y := y) (y' := y / 2) (d := -(y / 2)) (f := y ^ 2) (L := 2) convex_univ
    (fun z _ => ((hasDerivAt_pow 2 z).hasFDerivAt.congr_fderiv (by ext; simp)).hasFDerivWithinAt)
    (fun z _ w _ => by exact norm_two_mul_smul_sub_le w z) trivial trivial
  have h1 : y ^ 2 + ((2 * y) • ContinuousLinearMap.id ℝ ℝ) (-(y / 2)) = 0 := by
    rw [_root_.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    ring
  rw [h1, show y / 2 - (y + -(y / 2)) = 0 by ring] at h
  rwa [sub_self, norm_zero, mul_zero, add_zero, add_zero, zero_add,
    Real.norm_of_nonneg (sq_nonneg _)] at h

/-- **A linear system** is the case without the remainder: residual of the iterative refinement. -/
theorem linear_residual {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (A : V →L[ℝ] W) (b r : W) (y y' d : V) :
    ‖b - A y'‖ ≤ ‖r - (b - A y)‖ + ‖r - A d‖ + ‖A‖ * ‖y' - (y + d)‖ := by
  have h := norm_newton_residual_le (F := fun x => b - A x) (F' := fun _ => -A) (s := Set.univ)
    (y := y) (y' := y') (d := d) (f := r) (L := 0) convex_univ
    (fun z _ => (A.hasFDerivAt.const_sub b).hasFDerivWithinAt) (by simp) trivial trivial
  simpa [sub_eq_add_neg] using h

/-! ### Quadratic convergence with errors -/

/-- **The level `2 β` is attained** if `4 K β = 1`, where it is a fixed point. -/
theorem quadratic_level {K : ℝ} (hK : 0 < K) (k : ℕ) :
    K * (2 * (1 / (4 * K))) ^ 2 + 1 / (4 * K) = 2 * (1 / (4 * K)) ∧
      2 * (1 / (4 * K)) ≤ max ((2 * K * (2 * (1 / (4 * K)))) ^ 2 ^ k / (2 * K))
        (2 * (1 / (4 * K))) := by
  have h1 : K * (2 * (1 / (4 * K))) ^ 2 + 1 / (4 * K) = 2 * (1 / (4 * K)) := by
    field_simp
    norm_num
  exact ⟨h1, quadratic_decay_add (e := fun _ => 2 * (1 / (4 * K))) hK (fun _ => by positivity)
    (fun _ => h1.ge) (by field_simp; exact le_rfl) k⟩

/-- **Without the condition on the errors** there is no bound: here `K = β = 1`. -/
theorem quadratic_diverges {e : ℕ → ℝ} (h0 : e 0 = 0) (h : ∀ k, e (k + 1) = 1 * e k ^ 2 + 1)
    (k : ℕ) : k ≤ e k := by
  induction k with
  | zero => simp [h0]
  | succ k ih =>
    have hk : (k : ℝ) ≤ k ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero k
    rw [h, one_mul, Nat.cast_succ]
    gcongr
    exact hk.trans (pow_le_pow_left₀ k.cast_nonneg ih 2)

/-- **Five steps from one digit to sixteen**, with errors of `10 ^ (-17)` at each step. -/
theorem quadratic_five_steps {e : ℕ → ℝ} (he : ∀ k, 0 ≤ e k)
    (h : ∀ k, e (k + 1) ≤ 1 * e k ^ 2 + 1 / 10 ^ 17) (h0 : e 0 ≤ 1 / 10) :
    e 5 ≤ 2 / 10 ^ 17 := by
  refine (quadratic_decay_add one_pos he h (by norm_num) 5).trans (max_le ?_ (by norm_num))
  have h1 : (2 * 1 * e 0) ^ 2 ^ 5 ≤ (2 * 1 * (1 / 10)) ^ 2 ^ 5 :=
    pow_le_pow_left₀ (mul_nonneg (by norm_num) (he 0)) (by linarith) _
  rw [div_le_iff₀ (by norm_num)]
  exact h1.trans (by norm_num)

end NumericalAnalysis.Test
