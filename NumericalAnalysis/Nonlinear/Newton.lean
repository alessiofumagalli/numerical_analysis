/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import Mathlib
public import NumericalAnalysis.Analysis.Taylor
public import NumericalAnalysis.LinearAlgebra.Conditioning

/-!
# Newton's method in Banach spaces

`x` is a root of `F` with invertible derivative, `C = ‖F'(x)⁻¹‖`, and `F'` is Lipschitz with
constant `L` around `x`.
-/

@[expose] public section

open Set Metric

namespace NumericalAnalysis

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {F : V → W} {F' : V → V →L[ℝ] W} {x y d : V} {R L : ℝ}

/-- **The error after any correction** `d` of an approximation `y` of the root `x`: residual of the
linear equation, remainder of Taylor's formula, change of the derivative. -/
theorem norm_fderiv_add_sub_le (hx : F x = 0) (hF : ∀ z ∈ ball x R, HasFDerivAt F (F' z) z)
    (hLip : ∀ z ∈ ball x R, ∀ w ∈ ball x R, ‖F' z - F' w‖ ≤ L * ‖z - w‖) (hy : y ∈ ball x R) :
    ‖F' x (y + d - x)‖ ≤
      ‖F y + F' y d‖ + L / 2 * ‖y - x‖ ^ 2 + L * ‖y - x‖ * ‖y + d - x‖ := by
  have hxR : x ∈ ball x R := mem_ball_self (dist_nonneg.trans_lt (mem_ball.mp hy))
  have h1 := norm_sub_sub_fderiv_le (convex_ball x R) (fun z hz => (hF z hz).hasFDerivWithinAt)
    (fun z hz w hw => hLip w hw z hz) hy hxR
  have h2 := ((F' y - F' x).le_opNorm (y + d - x)).trans
    (mul_le_mul_of_nonneg_right (hLip y hy x hxR) (norm_nonneg _))
  have h3 : F' x (y + d - x) =
      F y + F' y d + (F x - F y - F' y (x - y)) - (F' y - F' x) (y + d - x) := by
    simp only [hx, _root_.sub_apply, map_add, map_sub]
    abel
  rw [h3, norm_sub_rev y x]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl h1)) ?_)
  rwa [norm_sub_rev y x] at h2

theorem norm_le_norm_fderiv_add (hx : F x = 0) (hF : ∀ z ∈ ball x R, HasFDerivAt F (F' z) z)
    (hLip : ∀ z ∈ ball x R, ∀ w ∈ ball x R, ‖F' z - F' w‖ ≤ L * ‖z - w‖) (hy : y ∈ ball x R) :
    ‖F y‖ ≤ ‖F' x (y - x)‖ + L / 2 * ‖y - x‖ ^ 2 := by
  have h := norm_sub_sub_fderiv_le (convex_ball x R) (fun z hz => (hF z hz).hasFDerivWithinAt)
    (fun z hz w hw => hLip w hw z hz) (mem_ball_self (dist_nonneg.trans_lt (mem_ball.mp hy))) hy
  rw [hx, sub_zero] at h
  linarith [norm_sub_norm_le (F y) (F' x (y - x))]

theorem norm_le_mul_norm_fderiv (A : V ≃L[ℝ] W) (hA : (A : V →L[ℝ] W) = F' x) (v : V) :
    ‖v‖ ≤ ‖(A.symm : W →L[ℝ] V)‖ * ‖F' x v‖ := by
  have h : ‖A.symm (A v)‖ ≤ ‖(A.symm : W →L[ℝ] V)‖ * ‖A v‖ :=
    (A.symm : W →L[ℝ] V).le_opNorm (A v)
  rw [A.symm_apply_apply] at h
  rw [← hA]
  exact h

/-- One Newton step from `y`: with `e = ‖y - x‖` and `C L e < 1` the new error is at most
`C L / (2 (1 - C L e)) * e ^ 2`. For `e ≤ 1 / (2 C L)` the constant is at most `C L`. -/
theorem newton_step [CompleteSpace V] (A : V ≃L[ℝ] W) (hA : (A : V →L[ℝ] W) = F' x) (hx : F x = 0)
    (hF : ∀ z ∈ ball x R, HasFDerivAt F (F' z) z)
    (hLip : ∀ z ∈ ball x R, ∀ w ∈ ball x R, ‖F' z - F' w‖ ≤ L * ‖z - w‖) (hy : y ∈ ball x R)
    (hsmall : ‖(A.symm : W →L[ℝ] V)‖ * L * ‖y - x‖ < 1) :
    ∃ B : V ≃L[ℝ] W, (B : V →L[ℝ] W) = F' y ∧
      ‖y - B.symm (F y) - x‖ ≤ ‖(A.symm : W →L[ℝ] V)‖ * L /
        (2 * (1 - ‖(A.symm : W →L[ℝ] V)‖ * L * ‖y - x‖)) * ‖y - x‖ ^ 2 := by
  have hC := norm_nonneg (A.symm : W →L[ℝ] V)
  have hE := hLip y hy x (mem_ball_self (dist_nonneg.trans_lt (mem_ball.mp hy)))
  -- the derivative at `y` is invertible
  obtain ⟨B, hB, -⟩ := exists_equiv_add_norm_symm_le A (F' y - F' x)
    (((mul_le_mul_of_nonneg_left hE hC).trans_eq (mul_assoc _ _ _).symm).trans_lt hsmall)
  rw [hA, add_sub_cancel] at hB
  refine ⟨B, hB, ?_⟩
  have h1 := norm_fderiv_add_sub_le (d := -B.symm (F y)) hx hF hLip hy
  have h2 := norm_le_mul_norm_fderiv A hA (y + -B.symm (F y) - x)
  have h3 : F y + F' y (-B.symm (F y)) = 0 := by
    rw [← hB, map_neg]
    exact (congrArg _ (congrArg _ (B.apply_symm_apply _))).trans (add_neg_cancel _)
  rw [h3, norm_zero, zero_add] at h1
  rw [← sub_eq_add_neg] at h1 h2
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  linarith [h2.trans (mul_le_mul_of_nonneg_left h1 hC)]

/-- If errors satisfy `eₖ₊₁ ≤ K eₖ²`, then `K eₖ ≤ (K e₀) ^ (2 ^ k)`. -/
theorem quadratic_decay {e : ℕ → ℝ} {K : ℝ} (hK : 0 ≤ K) (he : ∀ k, 0 ≤ e k)
    (h : ∀ k, e (k + 1) ≤ K * e k ^ 2) (k : ℕ) : K * e k ≤ (K * e 0) ^ 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc K * e (k + 1) ≤ K * (K * e k ^ 2) := by gcongr; exact h k
      _ = (K * e k) ^ 2 := by ring
      _ ≤ ((K * e 0) ^ 2 ^ k) ^ 2 := by gcongr; exact mul_nonneg hK (he k)
      _ = (K * e 0) ^ 2 ^ (k + 1) := by rw [← pow_mul, pow_succ]

/-- **Quadratic convergence with errors**: the digits double at each step until the error is
`2 β`. -/
theorem quadratic_decay_add {e : ℕ → ℝ} {K β : ℝ} (hK : 0 < K) (he : ∀ k, 0 ≤ e k)
    (h : ∀ k, e (k + 1) ≤ K * e k ^ 2 + β) (hβ : 4 * K * β ≤ 1) (k : ℕ) :
    e k ≤ max ((2 * K * e 0) ^ 2 ^ k / (2 * K)) (2 * β) := by
  induction k with
  | zero =>
    refine le_max_of_le_left (le_of_eq ?_)
    field_simp
    simp
  | succ k ih =>
    rcases le_total (K * e k ^ 2) β with h1 | h1
    · exact le_max_of_le_right (by linarith [h k])
    · rcases le_max_iff.mp ih with h2 | h2
      · refine le_max_of_le_left ((h k).trans ?_)
        have h3 : 2 * K * e k ≤ (2 * K * e 0) ^ 2 ^ k := by rwa [le_div_iff₀' (by positivity)] at h2
        have h4 := pow_le_pow_left₀ (mul_nonneg (by positivity) (he k)) h3 2
        rw [pow_succ 2 k, pow_mul, le_div_iff₀' (by positivity)]
        nlinarith
      · refine le_max_of_le_right ((h k).trans ?_)
        have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (he k) h2 2) hK.le
        have h4 := mul_le_mul_of_nonneg_right hβ (by linarith [he k] : 0 ≤ β)
        linarith

end NumericalAnalysis
