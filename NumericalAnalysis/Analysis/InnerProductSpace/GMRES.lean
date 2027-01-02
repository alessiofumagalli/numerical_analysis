/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Analysis.InnerProductSpace.ConjugateGradient

/-!
# Minimal residual iterates (GMRES)

The iterate minimizes the norm of the residual on `x₀` plus the Krylov space. `A` need not be
symmetric.

## Main results

* `IsGMRESIterate.norm_residual_le_aeval`: optimality among polynomials with value `1` at `0`.
* `IsGMRESIterate.norm_residual_le_pow`: if `‖v - A v‖ ≤ η ‖v‖`, each step reduces the residual by
  `η`.
* `IsGMRESIterate.norm_residual_sq_le`: if `⟪A v, v⟫ ≥ m ‖v‖²` and `‖A v‖ ≤ Γ ‖v‖`, the square of
  the residual is reduced by `1 - m² / Γ²` per step.
-/

@[expose] public section

open Polynomial
open scoped InnerProductSpace

namespace NumericalAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- `x` minimizes the residual norm of `A x = b` on `x₀` plus the Krylov space of dimension `n`. -/
structure IsGMRESIterate (A : H →ₗ[ℝ] H) (b x₀ : H) (n : ℕ) (x : H) : Prop where
  mem : x - x₀ ∈ krylov A (b - A x₀) n
  norm_le (y : H) (hy : y ∈ krylov A (b - A x₀) n) : ‖b - A x‖ ≤ ‖b - A (x₀ + y)‖

/-- Optimality in terms of polynomials. -/
theorem IsGMRESIterate.norm_residual_le_aeval {A : H →ₗ[ℝ] H} {b x₀ x : H} {n : ℕ}
    (h : IsGMRESIterate A b x₀ n x) {q : ℝ[X]} (hq : q.natDegree ≤ n) (hq0 : q.eval 0 = 1) :
    ‖b - A x‖ ≤ ‖aeval A q (b - A x₀)‖ := by
  have hdiv : q = X * q.divX + 1 := by
    conv_lhs => rw [← q.X_mul_divX_add, coeff_zero_eq_eval_zero, hq0, C_1]
  let y := -(aeval A q.divX (b - A x₀))
  have hy : y ∈ krylov A (b - A x₀) n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h0 : q.divX = 0 := by
        rw [divX_eq_zero_iff]; exact eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hq)
      simp [y, h0]
    · refine neg_mem (aeval_apply_mem_krylov A _ ?_)
      rw [natDegree_divX_eq_natDegree_tsub_one]
      omega
  refine (h.norm_le y hy).trans (le_of_eq (congrArg norm ?_))
  have hA : aeval A q = A * aeval A q.divX + 1 := by
    conv_lhs => rw [hdiv]
    rw [map_add, map_mul, aeval_X, map_one]
  rw [hA, LinearMap.add_apply, mul_apply_eq_comp, map_add]
  simp only [y, map_neg, one_apply_eq_self]
  abel

/-- **Operators near to the identity**: each iteration reduces the residual by `η`, if
`‖v - A v‖ ≤ η * ‖v‖`. -/
theorem IsGMRESIterate.norm_residual_le_pow {A : H →ₗ[ℝ] H} {b x₀ x : H} {n : ℕ}
    (h : IsGMRESIterate A b x₀ n x) {η : ℝ} (hη0 : 0 ≤ η) (hη : ∀ v, ‖v - A v‖ ≤ η * ‖v‖) :
    ‖b - A x‖ ≤ η ^ n * ‖b - A x₀‖ := by
  refine (h.norm_residual_le_aeval (q := (1 - X) ^ n) ?_ (by simp)).trans ?_
  · refine natDegree_pow_le.trans ?_
    have h1 : (1 - X : ℝ[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
    simpa using Nat.mul_le_mul_left n h1
  · have h1 : ∀ k v, ‖aeval A ((1 - X : ℝ[X]) ^ k) v‖ ≤ η ^ k * ‖v‖ := fun k v => by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', map_mul, mul_apply_eq_comp]
        have h2 : ∀ w, aeval A (1 - X : ℝ[X]) w = w - A w := fun w => by
          rw [map_sub, map_one, aeval_X]
          rfl
        rw [h2, pow_succ', mul_assoc]
        exact (hη _).trans (mul_le_mul_of_nonneg_left ih hη0)
    exact h1 n _

/-- One step of the Richardson iteration with parameter `m / Γ²` reduces the square of the residual
by `1 - m² / Γ²`. -/
theorem norm_sub_smul_apply_sq_le {A : H →ₗ[ℝ] H} {m Γ : ℝ} (hm0 : 0 ≤ m) (hΓ0 : 0 < Γ)
    (hm : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪A v, v⟫_ℝ) (hΓ : ∀ v, ‖A v‖ ≤ Γ * ‖v‖) (v : H) :
    ‖v - (m / Γ ^ 2) • A v‖ ^ 2 ≤ (1 - m ^ 2 / Γ ^ 2) * ‖v‖ ^ 2 := by
  have h1 : ‖A v‖ ^ 2 ≤ Γ ^ 2 * ‖v‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hΓ v) 2
  rw [norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    real_inner_comm]
  calc _ ≤ ‖v‖ ^ 2 - 2 * (m / Γ ^ 2 * (m * ‖v‖ ^ 2)) + (m / Γ ^ 2) ^ 2 * (Γ ^ 2 * ‖v‖ ^ 2) := by
        gcongr
        exact hm v
    _ = _ := by field_simp; ring

/-- **Convergence of GMRES** for an operator with positive definite symmetric part. -/
theorem IsGMRESIterate.norm_residual_sq_le {A : H →ₗ[ℝ] H} {b x₀ x : H} {n : ℕ}
    (h : IsGMRESIterate A b x₀ n x) {m Γ : ℝ} (hm0 : 0 ≤ m) (hΓ0 : 0 < Γ)
    (hm : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪A v, v⟫_ℝ) (hΓ : ∀ v, ‖A v‖ ≤ Γ * ‖v‖) :
    ‖b - A x‖ ^ 2 ≤ (1 - m ^ 2 / Γ ^ 2) ^ n * ‖b - A x₀‖ ^ 2 := by
  let q : ℝ[X] := (1 - C (m / Γ ^ 2) * X) ^ n
  have hq : q.natDegree ≤ n := by
    refine natDegree_pow_le.trans ?_
    have h1 : (1 - C (m / Γ ^ 2) * X : ℝ[X]).natDegree ≤ 1 := by compute_degree
    simpa using Nat.mul_le_mul_left n h1
  refine (pow_le_pow_left₀ (norm_nonneg _)
    (h.norm_residual_le_aeval hq (by simp [q])) 2).trans ?_
  rcases eq_or_ne (b - A x₀) 0 with h0 | h0
  · simp [h0]
  have hc : 0 ≤ 1 - m ^ 2 / Γ ^ 2 := by
    have h1 := (sq_nonneg _).trans (norm_sub_smul_apply_sq_le hm0 hΓ0 hm hΓ (b - A x₀))
    exact nonneg_of_mul_nonneg_left h1 (by positivity)
  have hstep : ∀ k, ‖((1 - (m / Γ ^ 2) • A) ^ k) (b - A x₀)‖ ^ 2 ≤
      (1 - m ^ 2 / Γ ^ 2) ^ k * ‖b - A x₀‖ ^ 2 := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ' (1 - (m / Γ ^ 2) • A), mul_apply_eq_comp, LinearMap.sub_apply,
        LinearMap.smul_apply, one_apply_eq_self]
      refine (norm_sub_smul_apply_sq_le hm0 hΓ0 hm hΓ _).trans ?_
      calc _ ≤ (1 - m ^ 2 / Γ ^ 2) * ((1 - m ^ 2 / Γ ^ 2) ^ k * ‖b - A x₀‖ ^ 2) := by gcongr
        _ = _ := by ring
  have hqA : aeval A q = (1 - (m / Γ ^ 2) • A) ^ n := by
    simp only [q, map_pow, map_sub, map_one, map_mul, aeval_C, aeval_X,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  rw [hqA]
  exact hstep n

end NumericalAnalysis
