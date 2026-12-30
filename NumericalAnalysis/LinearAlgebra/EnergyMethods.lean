/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import Mathlib

/-!
# Iterative methods in the energy norm

`A` is a bounded symmetric operator on a real inner product space with
`m ‖x‖² ≤ ⟪A x, x⟫ ≤ M ‖x‖²`; the energy of `e` is `⟪A e, e⟫`.
-/

@[expose] public section

open scoped InnerProductSpace

namespace NumericalAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Splitting `A = P - (P - A)`: with the correction `z` given by `P z = A e`, one step lowers the
energy by `⟪(P + Pᵀ - A) z, z⟫`. Gauss-Seidel on a symmetric positive definite matrix is the case
where `P` is the lower triangle and `P + Pᵀ - A` is the diagonal. -/
theorem energy_step_eq {A P : H →ₗ[ℝ] H} (hA : A.IsSymmetric) {e z : H} (hz : P z = A e) :
    ⟪A (e - z), e - z⟫_ℝ = ⟪A e, e⟫_ℝ - (2 * ⟪P z, z⟫_ℝ - ⟪A z, z⟫_ℝ) := by
  have h : ⟪A z, e⟫_ℝ = ⟪A e, z⟫_ℝ := by rw [hA z e, real_inner_comm]
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, h, hz]
  ring

/-- A symmetric operator bounded by `r` as a quadratic form is bounded by `r` in norm; here for the
possibly degenerate inner product `⟪A x, y⟫`. -/
theorem energy_apply_le {A T : H →ₗ[ℝ] H} (hA0 : ∀ x, 0 ≤ ⟪A x, x⟫_ℝ)
    (hT : ∀ x y, ⟪A (T x), y⟫_ℝ = ⟪A x, T y⟫_ℝ) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x, |⟪A (T x), x⟫_ℝ| ≤ r * ⟪A x, x⟫_ℝ) (x : H) :
    ⟪A (T x), T x⟫_ℝ ≤ r ^ 2 * ⟪A x, x⟫_ℝ := by
  -- polarization between `x` and `t • T x`
  have key : ∀ t : ℝ, 4 * t * ⟪A (T x), T x⟫_ℝ
      ≤ 2 * r * (⟪A x, x⟫_ℝ + t ^ 2 * ⟪A (T x), T x⟫_ℝ) := by
    intro t
    have h1 := (le_abs_self _).trans (h (x + t • T x))
    have h2 := (neg_le_abs _).trans (h (x - t • T x))
    have hs : ⟪A (T (T x)), x⟫_ℝ = ⟪A (T x), T x⟫_ℝ := hT _ _
    have hs' : ⟪A (T x), x⟫_ℝ = ⟪A x, T x⟫_ℝ := hT _ _
    simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real, hs, hs'] at h1 h2
    linarith
  have hx := hA0 x
  have hTx := hA0 (T x)
  rcases hr.eq_or_lt with h0 | h0
  · have h1 := key 1
    rw [← h0] at h1 ⊢
    linarith
  · have h1 := key r⁻¹
    have h2 : 4 * r⁻¹ * ⟪A (T x), T x⟫_ℝ * r ≤
        2 * r * (⟪A x, x⟫_ℝ + r⁻¹ ^ 2 * ⟪A (T x), T x⟫_ℝ) * r := by gcongr
    have h3 : 4 * r⁻¹ * ⟪A (T x), T x⟫_ℝ * r = 4 * ⟪A (T x), T x⟫_ℝ := by field_simp
    have h4 : 2 * r * (⟪A x, x⟫_ℝ + r⁻¹ ^ 2 * ⟪A (T x), T x⟫_ℝ) * r
        = 2 * r ^ 2 * ⟪A x, x⟫_ℝ + 2 * ⟪A (T x), T x⟫_ℝ := by field_simp
    linarith

/-- `m ⟪A e, e⟫ ≤ ‖A e‖² ≤ M ⟪A e, e⟫`. -/
theorem energy_le_norm_sq {A : H →ₗ[ℝ] H} (hA : A.IsSymmetric) {m M : ℝ} (hm0 : 0 < m)
    (hm : ∀ x, m * ‖x‖ ^ 2 ≤ ⟪A x, x⟫_ℝ) (hM : ∀ x, ⟪A x, x⟫_ℝ ≤ M * ‖x‖ ^ 2) (e : H) :
    m * ⟪A e, e⟫_ℝ ≤ ‖A e‖ ^ 2 ∧ ‖A e‖ ^ 2 ≤ M * ⟪A e, e⟫_ℝ := by
  constructor
  · -- `0 ≤ ‖A e - m e‖²`
    have h1 : 0 ≤ ‖A e - m • e‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hm0.le, mul_pow] at h1
    nlinarith [mul_le_mul_of_nonneg_left (hm e) hm0.le]
  · rcases eq_or_ne e 0 with rfl | he
    · simp
    have hM0 : 0 < M := by
      have h1 := (hm e).trans (hM e)
      have h2 : 0 < ‖e‖ ^ 2 := by positivity
      nlinarith
    -- positivity of the energy of `M e - A e`
    have h1 : 0 ≤ ⟪A (M • e - A e), M • e - A e⟫_ℝ :=
      (mul_nonneg hm0.le (sq_nonneg _)).trans (hm _)
    have h2 : ⟪A (A e), e⟫_ℝ = ‖A e‖ ^ 2 := by rw [hA, real_inner_self_eq_norm_sq]
    have h3 := hM (A e)
    simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, h2, real_inner_self_eq_norm_sq] at h1
    nlinarith

/-- Kantorovich's inequality in the form used by descent methods. -/
theorem kantorovich {A : H →ₗ[ℝ] H} (hA : A.IsSymmetric) {m M : ℝ} (hm0 : 0 < m) (hmM : m ≤ M)
    (hm : ∀ x, m * ‖x‖ ^ 2 ≤ ⟪A x, x⟫_ℝ) (hM : ∀ x, ⟪A x, x⟫_ℝ ≤ M * ‖x‖ ^ 2) (e : H) :
    4 * m * M * (⟪A e, e⟫_ℝ * ⟪A (A e), A e⟫_ℝ) ≤ (M + m) ^ 2 * (‖A e‖ ^ 2) ^ 2 := by
  have hA0 : ∀ x, 0 ≤ ⟪A x, x⟫_ℝ := fun x => (mul_nonneg hm0.le (sq_nonneg _)).trans (hm x)
  have hAA : ∀ x, ⟪A (A x), x⟫_ℝ = ‖A x‖ ^ 2 := fun x => by rw [hA, real_inner_self_eq_norm_sq]
  -- `A - (M + m) / 2` is bounded by `(M - m) / 2` in energy
  let T : H →ₗ[ℝ] H := A - ((M + m) / 2) • LinearMap.id
  have hTx : ∀ x, T x = A x - ((M + m) / 2) • x := fun x => rfl
  have hT : ∀ x y, ⟪A (T x), y⟫_ℝ = ⟪A x, T y⟫_ℝ := fun x y => by
    simp only [hTx, map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real]
    rw [hA (A x) y]
  have hbound : ∀ x, |⟪A (T x), x⟫_ℝ| ≤ (M - m) / 2 * ⟪A x, x⟫_ℝ := fun x => by
    obtain ⟨h1, h2⟩ := energy_le_norm_sq hA hm0 hm hM x
    simp only [hTx, map_sub, map_smul, inner_sub_left, inner_smul_left, RCLike.conj_to_real, hAA]
    rw [abs_le]
    constructor <;> linarith
  have h := energy_apply_le hA0 hT (by linarith) hbound e
  simp only [hTx, map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real, hAA, real_inner_self_eq_norm_sq] at h
  have h1 : ⟪A (A e), A e⟫_ℝ + m * M * ⟪A e, e⟫_ℝ ≤ (M + m) * ‖A e‖ ^ 2 := by linarith
  have h2 : 0 ≤ ⟪A (A e), A e⟫_ℝ + m * M * ⟪A e, e⟫_ℝ :=
    add_nonneg (hA0 _) (mul_nonneg (mul_nonneg hm0.le (hm0.le.trans hmM)) (hA0 _))
  have h3 := pow_le_pow_left₀ h2 h1 2
  nlinarith [sq_nonneg (⟪A (A e), A e⟫_ℝ - m * M * ⟪A e, e⟫_ℝ)]

/-- Steepest descent with exact line search: the energy of the error is reduced by the factor
`((M - m) / (M + m)) ^ 2` per step. The residual is `A e` up to sign. -/
theorem steepest_descent_energy_le {A : H →ₗ[ℝ] H} (hA : A.IsSymmetric) {m M : ℝ} (hm0 : 0 < m)
    (hmM : m ≤ M) (hm : ∀ x, m * ‖x‖ ^ 2 ≤ ⟪A x, x⟫_ℝ) (hM : ∀ x, ⟪A x, x⟫_ℝ ≤ M * ‖x‖ ^ 2)
    (e : H) :
    ⟪A (e - (‖A e‖ ^ 2 / ⟪A (A e), A e⟫_ℝ) • A e), e - (‖A e‖ ^ 2 / ⟪A (A e), A e⟫_ℝ) • A e⟫_ℝ
      ≤ ((M - m) / (M + m)) ^ 2 * ⟪A e, e⟫_ℝ := by
  have hk := kantorovich hA hm0 hmM hm hM e
  have hAA : ⟪A (A e), e⟫_ℝ = ‖A e‖ ^ 2 := by rw [hA, real_inner_self_eq_norm_sq]
  rcases eq_or_ne (A e) 0 with h0 | h0
  · simp [h0]
  have hc : 0 < ⟪A (A e), A e⟫_ℝ := lt_of_lt_of_le (by positivity) (hm (A e))
  have hs : 0 < M + m := by linarith
  set c := ⟪A (A e), A e⟫_ℝ
  set b := ‖A e‖ ^ 2
  set a := ⟪A e, e⟫_ℝ
  have hstep : ⟪A (e - (b / c) • A e), e - (b / c) • A e⟫_ℝ = a - b ^ 2 / c := by
    simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, hAA, real_inner_self_eq_norm_sq]
    change a - b / c * b - b / c * (b - b / c * c) = _
    field_simp
    ring
  have h1 : 4 * m * M / (M + m) ^ 2 * a ≤ b ^ 2 / c := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hc]
    linarith
  have h2 : ((M - m) / (M + m)) ^ 2 * a = a - 4 * m * M / (M + m) ^ 2 * a := by
    field_simp
    ring
  rw [hstep, h2]
  linarith

end NumericalAnalysis
