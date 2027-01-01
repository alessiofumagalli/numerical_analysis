/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import Mathlib

/-!
# Power method

`T` is a symmetric operator on a real inner product space, `v` an eigenvector with eigenvalue `μ`,
and `r` bounds `T` on the orthogonal complement of `v`. When `r < |μ|`, `μ` is the dominant
eigenvalue and `r` can be the modulus of the second one.

## Main results

* `norm_powerMethod_sub_le`: linear convergence to the eigenvector, with ratio `r / |μ|`.
* `abs_rayleigh_sub_le`: the Rayleigh quotient has an error quadratic in the one of the vector.
* `abs_rayleigh_powerMethod_sub_le`: the eigenvalue converges with ratio `(r / μ) ^ 2`.
-/

@[expose] public section

open scoped InnerProductSpace

namespace NumericalAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Powers of `T` preserve the orthogonal complement of an eigenvector, and are bounded there. -/
theorem inner_pow_apply_and_norm_le {T : H →ₗ[ℝ] H} (hT : T.IsSymmetric) {v : H} {μ r : ℝ}
    (hv : T v = μ • v) (hr0 : 0 ≤ r) (hr : ∀ u, ⟪v, u⟫_ℝ = 0 → ‖T u‖ ≤ r * ‖u‖) {w : H}
    (hw : ⟪v, w⟫_ℝ = 0) (k : ℕ) : ⟪v, (T ^ k) w⟫_ℝ = 0 ∧ ‖(T ^ k) w‖ ≤ r ^ k * ‖w‖ := by
  induction k with
  | zero => simpa using hw
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    refine ⟨by rw [← hT, hv, inner_smul_left, ih.1, mul_zero], (hr _ ih.1).trans ?_⟩
    calc r * ‖(T ^ k) w‖ ≤ r * (r ^ k * ‖w‖) := by gcongr; exact ih.2
      _ = r ^ (k + 1) * ‖w‖ := by ring

/-- Powers of `T` on an eigenvector. -/
theorem pow_apply_eigenvector {T : H →ₗ[ℝ] H} {v : H} {μ : ℝ} (hv : T v = μ • v) (k : ℕ) :
    (T ^ k) v = μ ^ k • v := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hv, smul_smul, pow_succ]

/-- **Power method**: from `v + w` with `w` orthogonal to `v`, the scaled iterates converge to the
eigenvector `v` with ratio `r / |μ|`. -/
theorem norm_powerMethod_sub_le {T : H →ₗ[ℝ] H} (hT : T.IsSymmetric) {v w : H} {μ r : ℝ}
    (hv : T v = μ • v) (hμ : μ ≠ 0) (hr0 : 0 ≤ r) (hr : ∀ u, ⟪v, u⟫_ℝ = 0 → ‖T u‖ ≤ r * ‖u‖)
    (hw : ⟪v, w⟫_ℝ = 0) (k : ℕ) :
    ‖(μ ^ k)⁻¹ • (T ^ k) (v + w) - v‖ ≤ (r / |μ|) ^ k * ‖w‖ := by
  have h1 : (μ ^ k)⁻¹ • (T ^ k) (v + w) - v = (μ ^ k)⁻¹ • (T ^ k) w := by
    rw [map_add, pow_apply_eigenvector hv, smul_add, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hμ),
      one_smul, add_sub_cancel_left]
  rw [h1, norm_smul, norm_inv, norm_pow, Real.norm_eq_abs, div_pow, div_mul_eq_mul_div,
    inv_mul_eq_div]
  gcongr
  exact (inner_pow_apply_and_norm_le hT hv hr0 hr hw k).2

/-- The Rayleigh quotient at `v + w` differs from the eigenvalue by at most
`(r + |μ|) ‖w‖² / ‖v + w‖²`: the error is quadratic in the distance from the eigenvector. -/
theorem abs_rayleigh_sub_le {T : H →ₗ[ℝ] H} (hT : T.IsSymmetric) {v w : H} {μ r : ℝ}
    (hv : T v = μ • v) (hr : ∀ u, ⟪v, u⟫_ℝ = 0 → ‖T u‖ ≤ r * ‖u‖) (hw : ⟪v, w⟫_ℝ = 0)
    (h0 : v + w ≠ 0) :
    |⟪T (v + w), v + w⟫_ℝ / ‖v + w‖ ^ 2 - μ| ≤ (r + |μ|) * ‖w‖ ^ 2 / ‖v + w‖ ^ 2 := by
  have hpos : 0 < ‖v + w‖ ^ 2 := by positivity
  have hTw : ⟪T w, v⟫_ℝ = 0 := by rw [hT, hv, inner_smul_right, real_inner_comm, hw, mul_zero]
  -- the terms in `v` cancel
  have h1 : ⟪T (v + w), v + w⟫_ℝ - μ * ‖v + w‖ ^ 2 = ⟪T w, w⟫_ℝ - μ * ‖w‖ ^ 2 := by
    rw [norm_add_sq_real, hw, map_add, inner_add_left, inner_add_right, inner_add_right, hTw, hv,
      inner_smul_left, inner_smul_left, hw, real_inner_self_eq_norm_sq, RCLike.conj_to_real]
    ring
  rw [div_sub' hpos.ne', mul_comm _ μ, h1, abs_div, abs_of_pos hpos]
  gcongr
  calc |⟪T w, w⟫_ℝ - μ * ‖w‖ ^ 2| ≤ |⟪T w, w⟫_ℝ| + |μ * ‖w‖ ^ 2| := abs_sub _ _
    _ ≤ r * ‖w‖ * ‖w‖ + |μ| * ‖w‖ ^ 2 := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg ‖w‖)]
        gcongr
        exact (abs_real_inner_le_norm _ _).trans (by gcongr; exact hr w hw)
    _ = _ := by ring

/-- The Rayleigh quotients of the power method converge to the eigenvalue with ratio
`(r / μ) ^ 2`. -/
theorem abs_rayleigh_powerMethod_sub_le {T : H →ₗ[ℝ] H} (hT : T.IsSymmetric) {v w : H} {μ r : ℝ}
    (hv : T v = μ • v) (hμ : μ ≠ 0) (hv0 : v ≠ 0) (hr0 : 0 ≤ r)
    (hr : ∀ u, ⟪v, u⟫_ℝ = 0 → ‖T u‖ ≤ r * ‖u‖) (hw : ⟪v, w⟫_ℝ = 0) (k : ℕ) :
    |⟪T ((T ^ k) (v + w)), (T ^ k) (v + w)⟫_ℝ / ‖(T ^ k) (v + w)‖ ^ 2 - μ| ≤
      (r + |μ|) * (‖w‖ / ‖v‖) ^ 2 * ((r / μ) ^ 2) ^ k := by
  obtain ⟨h1, h2⟩ := inner_pow_apply_and_norm_le hT hv hr0 hr hw k
  have hTv : T (μ ^ k • v) = μ • (μ ^ k • v) := by rw [map_smul, hv, smul_comm]
  have horth : ⟪μ ^ k • v, (T ^ k) w⟫_ℝ = 0 := by rw [inner_smul_left, h1, mul_zero]
  have hr' : ∀ u, ⟪μ ^ k • v, u⟫_ℝ = 0 → ‖T u‖ ≤ r * ‖u‖ := fun u hu => hr u (by
    rw [inner_smul_left] at hu
    exact (mul_eq_zero.mp hu).resolve_left (by simpa using pow_ne_zero k hμ))
  have hnorm : ‖μ ^ k • v‖ ^ 2 ≤ ‖μ ^ k • v + (T ^ k) w‖ ^ 2 := by
    rw [norm_add_sq_real, horth]
    linarith [sq_nonneg ‖(T ^ k) w‖]
  have hvpos : 0 < ‖μ ^ k • v‖ ^ 2 :=
    pow_pos (norm_pos_iff.mpr (smul_ne_zero (pow_ne_zero k hμ) hv0)) 2
  have h0 : μ ^ k • v + (T ^ k) w ≠ 0 := fun h => by
    rw [h, norm_zero] at hnorm
    linarith
  rw [map_add, pow_apply_eigenvector hv]
  refine (abs_rayleigh_sub_le hT hTv hr' horth h0).trans ?_
  calc _ ≤ (r + |μ|) * (r ^ k * ‖w‖) ^ 2 / ‖μ ^ k • v‖ ^ 2 := by gcongr
    _ = _ := by
        rw [norm_smul, norm_pow, Real.norm_eq_abs, mul_pow, mul_pow, ← pow_mul |μ|,
          mul_comm k 2, pow_mul |μ|, sq_abs]
        have : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv0
        rw [← pow_mul r, mul_comm k 2, pow_mul r, div_pow, div_pow, div_pow]
        field_simp

end NumericalAnalysis
