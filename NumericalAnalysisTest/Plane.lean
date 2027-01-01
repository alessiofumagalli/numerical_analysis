/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import Mathlib

/-!
# Diagonal operators of the plane

An operator whose eigenvalues, norm and energy are known: with it the estimates of the library can
be compared with the exact numbers.
-/

@[expose] public section

open scoped InnerProductSpace

namespace NumericalAnalysis.Test

/-- The Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The operator `(x, y) ↦ (a x, b y)`. -/
noncomputable def diag (a b : ℝ) : Plane →L[ℝ] Plane := LinearMap.toContinuousLinearMap
  { toFun := fun x => !₂[a * x 0, b * x 1]
    map_add' := fun x y => by ext i; fin_cases i <;> simp [mul_add]
    map_smul' := fun c x => by ext i; fin_cases i <;> simp [mul_left_comm] }

@[simp] theorem diag_zero (a b : ℝ) (x : Plane) : diag a b x 0 = a * x 0 := rfl

@[simp] theorem diag_one (a b : ℝ) (x : Plane) : diag a b x 1 = b * x 1 := rfl

theorem inner_plane (x y : Plane) : ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

theorem norm_sq_plane (x : Plane) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_plane]
  ring

theorem norm_plane (x : Plane) : ‖x‖ = √(x 0 ^ 2 + x 1 ^ 2) := by
  rw [← norm_sq_plane, Real.sqrt_sq (norm_nonneg x)]

theorem ext_plane {x y : Plane} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

theorem diag_isSymmetric (a b : ℝ) : (diag a b : Plane →ₗ[ℝ] Plane).IsSymmetric := fun x y => by
  change ⟪diag a b x, y⟫_ℝ = ⟪x, diag a b y⟫_ℝ
  rw [inner_plane, inner_plane, diag_zero, diag_one, diag_zero, diag_one]
  ring

theorem le_inner_diag {a b : ℝ} (h : a ≤ b) (x : Plane) : a * ‖x‖ ^ 2 ≤ ⟪diag a b x, x⟫_ℝ := by
  rw [norm_sq_plane, inner_plane, diag_zero, diag_one]
  nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg (x 1))]

theorem inner_diag_le {a b : ℝ} (h : a ≤ b) (x : Plane) : ⟪diag a b x, x⟫_ℝ ≤ b * ‖x‖ ^ 2 := by
  rw [norm_sq_plane, inner_plane, diag_zero, diag_one]
  nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg (x 0))]

theorem diag_mul (a b c d : ℝ) (x : Plane) : diag a b (diag c d x) = diag (a * c) (b * d) x :=
  ext_plane (by simp [mul_assoc]) (by simp [mul_assoc])

/-- **The norm is the largest eigenvalue.** -/
theorem norm_diag {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) : ‖diag a b‖ = b := by
  have hb := ha.trans h
  refine ContinuousLinearMap.opNorm_eq_of_bounds hb (fun x => ?_) fun N hN h1 => ?_
  · refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, norm_sq_plane, norm_sq_plane, diag_zero, diag_one]
    nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha h 2) (sq_nonneg (x 0))]
  · have h2 := h1 !₂[0, 1]
    rw [norm_plane, norm_plane] at h2
    simpa [Real.sqrt_sq hb] using h2

theorem diag_one_one (x : Plane) : diag 1 1 x = x := ext_plane (by simp) (by simp)

/-- A diagonal operator with its inverse. -/
noncomputable def diagEquiv (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) : Plane ≃L[ℝ] Plane :=
  .ofContinuousLinearMap (diag a b) (diag a⁻¹ b⁻¹)
    (ContinuousLinearMap.ext fun x => (diag_mul _ _ _ _ x).trans
      (by rw [mul_inv_cancel₀ ha, mul_inv_cancel₀ hb]; exact diag_one_one x))
    (ContinuousLinearMap.ext fun x => (diag_mul _ _ _ _ x).trans
      (by rw [inv_mul_cancel₀ ha, inv_mul_cancel₀ hb]; exact diag_one_one x))

end NumericalAnalysis.Test
