/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Analysis.InnerProductSpace.GMRES
public import NumericalAnalysis.LinearAlgebra.Conditioning

/-!
# Preconditioning with an approximate operator

The operator `M` is near to `A`, for instance the product of the factors of `A` computed in low
precision. The bounds depend on `A⁻¹ (M - A)` and on `M⁻¹ (M - A)`, and not on the condition number
of `A`.

## Main results

* `cond_trans_symm_le`: condition number of `M⁻¹ A`.
* `norm_sub_symm_apply_le`, `cond_trans_symm_le_div`: if `‖A⁻¹ (M - A)‖ ≤ θ < 1`, then `M⁻¹ A`
  differs from the identity by at most `θ / (1 - θ)`, and its condition number is at most
  `(1 + θ) / (1 - θ)`.
* `IsGMRESIterate.norm_sub_le_of_preconditioner`: error of GMRES with the preconditioner `M`.
-/

@[expose] public section

namespace NumericalAnalysis

section Cond

variable {𝕜 V W : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W]

/-- **Condition number with an approximate operator as preconditioner.** -/
theorem cond_trans_symm_le (A M : V ≃L[𝕜] W) {θ η : ℝ} (hθ0 : 0 ≤ θ) (hη0 : 0 ≤ η)
    (hθ : ∀ v, ‖A.symm (M v - A v)‖ ≤ θ * ‖v‖) (hη : ∀ v, ‖M.symm (M v - A v)‖ ≤ η * ‖v‖) :
    cond (A.trans M.symm) ≤ (1 + η) * (1 + θ) := by
  refine mul_le_mul (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_)
    (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_) (norm_nonneg _)
    (by positivity)
  · have h : A.trans M.symm v = v - M.symm (M v - A v) := by simp
    change ‖A.trans M.symm v‖ ≤ _
    rw [h, add_mul, one_mul]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl (hη v))
  · have h : (A.trans M.symm).symm v = v + A.symm (M v - A v) := by simp
    change ‖(A.trans M.symm).symm v‖ ≤ _
    rw [h, add_mul, one_mul]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (hθ v))

/-- **The preconditioned operator is near to the identity** if `‖A⁻¹ (M - A)‖ ≤ θ < 1`. Note that
`M⁻¹ (M - A) v = v - M⁻¹ A v`. -/
theorem norm_sub_symm_apply_le (A M : V ≃L[𝕜] W) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hθ : ∀ v, ‖A.symm (M v - A v)‖ ≤ θ * ‖v‖) (v : V) :
    ‖v - M.symm (A v)‖ ≤ θ / (1 - θ) * ‖v‖ := by
  -- `w = M⁻¹ A v` satisfies `v = w + A⁻¹ (M - A) w`
  set w := M.symm (A v) with hw
  have h1 : v - w = A.symm (M w - A w) := by simp [hw]
  have h2 := hθ w
  have h3 := norm_sub_norm_le w v
  rw [← h1] at h2
  rw [norm_sub_rev] at h3
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  nlinarith

theorem cond_trans_symm_le_div (A M : V ≃L[𝕜] W) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hθ : ∀ v, ‖A.symm (M v - A v)‖ ≤ θ * ‖v‖) :
    cond (A.trans M.symm) ≤ (1 + θ) / (1 - θ) := by
  have h0 : 0 < 1 - θ := by linarith
  refine (cond_trans_symm_le A M hθ0 (div_nonneg hθ0 h0.le) hθ fun v => ?_).trans_eq ?_
  · rw [map_sub, M.symm_apply_apply]
    exact norm_sub_symm_apply_le A M hθ0 hθ1 hθ v
  · field_simp
    ring

end Cond

/-- **GMRES with an approximate operator as preconditioner**: error after `k` iterations from zero,
for the system `A d = r`. It is the relative error of the inner solver of the iterative refinement
in `refinement_norm_sub_le`. -/
theorem IsGMRESIterate.norm_sub_le_of_preconditioner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (A M : H ≃L[ℝ] H) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hθ : ∀ v, ‖A.symm (M v - A v)‖ ≤ θ * ‖v‖) {r d : H} {k : ℕ}
    (h : IsGMRESIterate (A.trans M.symm : H ≃L[ℝ] H).toLinearMap (M.symm r) 0 k d) :
    ‖d - A.symm r‖ ≤ (1 + θ) / (1 - θ) * (θ / (1 - θ)) ^ k * ‖A.symm r‖ := by
  have h0 : 0 < 1 - θ := by linarith
  have h1 := h.norm_residual_le_pow (div_nonneg hθ0 h0.le)
    fun v => norm_sub_symm_apply_le A M hθ0 hθ1 hθ v
  set B := A.trans M.symm with hB
  have h2 : M.symm r = B (A.symm r) := by simp [hB]
  have h3 : ∀ v, (B : H ≃L[ℝ] H).toLinearMap v = B v := fun _ => rfl
  rw [map_zero, sub_zero, h3, h2, ← map_sub] at h1
  have h4 : ‖A.symm r - d‖ ≤ ‖(B.symm : H →L[ℝ] H)‖ * ‖B (A.symm r - d)‖ := by
    simpa using (B.symm : H →L[ℝ] H).le_opNorm (B (A.symm r - d))
  have h5 : ‖B (A.symm r)‖ ≤ ‖(B : H →L[ℝ] H)‖ * ‖A.symm r‖ := (B : H →L[ℝ] H).le_opNorm _
  have h6 : 0 ≤ (θ / (1 - θ)) ^ k := pow_nonneg (div_nonneg hθ0 h0.le) k
  rw [norm_sub_rev]
  calc _ ≤ ‖(B.symm : H →L[ℝ] H)‖ *
        ((θ / (1 - θ)) ^ k * (‖(B : H →L[ℝ] H)‖ * ‖A.symm r‖)) :=
        h4.trans (mul_le_mul_of_nonneg_left
          (h1.trans (mul_le_mul_of_nonneg_left h5 h6)) (norm_nonneg _))
    _ = cond B * (θ / (1 - θ)) ^ k * ‖A.symm r‖ := by rw [cond]; ring
    _ ≤ _ := by gcongr; exact cond_trans_symm_le_div A M hθ0 hθ1 hθ

end NumericalAnalysis
