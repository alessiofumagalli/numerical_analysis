/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FloatingPoint.IterativeRefinement
public import NumericalAnalysis.LinearAlgebra.Preconditioning
public import NumericalAnalysisTest.Krylov
public import NumericalAnalysisTest.Operators

/-!
# Approximate operators as preconditioners: numbers

The eigenvalues `a` and `b` are known with the relative error `θ`. The condition number after the
preconditioning is exactly the one of the estimate, for every `b / a`.
-/

@[expose] public section

open scoped InnerProductSpace

namespace NumericalAnalysis.Test

theorem norm_diag_apply_le {a b c : ℝ} (ha : |a| ≤ c) (hb : |b| ≤ c) (x : Plane) :
    ‖diag a b x‖ ≤ c * ‖x‖ := by
  have hc : 0 ≤ c := (abs_nonneg a).trans ha
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, norm_sq_plane, norm_sq_plane, diag_zero, diag_one, mul_pow, mul_pow, mul_add]
  have h1 := sq_le_sq' (abs_le.mp ha).1 (abs_le.mp ha).2
  have h2 := sq_le_sq' (abs_le.mp hb).1 (abs_le.mp hb).2
  gcongr

section

variable {a b θ : ℝ} (ha : 0 < a) (hb : 0 < b) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)

/-- The approximate operator: the eigenvalues with relative errors `θ` and `-θ`. -/
noncomputable def approxDiag : Plane ≃L[ℝ] Plane :=
  diagEquiv (a * (1 + θ)) (b * (1 - θ)) (mul_pos ha (by linarith)).ne'
    (mul_pos hb (by linarith)).ne'

/-- The hypothesis of the theorems: `A⁻¹ (M - A)` has norm `θ`. -/
theorem approxDiag_error (v : Plane) : ‖(diagEquiv a b ha.ne' hb.ne').symm
    (approxDiag ha hb hθ0 hθ1 v - diagEquiv a b ha.ne' hb.ne' v)‖ ≤ θ * ‖v‖ := by
  have h : (diagEquiv a b ha.ne' hb.ne').symm
      (approxDiag ha hb hθ0 hθ1 v - diagEquiv a b ha.ne' hb.ne' v) = diag θ (-θ) v := by
    refine ext_plane ?_ ?_
    · change a⁻¹ * (a * (1 + θ) * v 0 - a * v 0) = θ * v 0
      field_simp
      ring
    · change b⁻¹ * (b * (1 - θ) * v 1 - b * v 1) = -θ * v 1
      field_simp
      ring
  rw [h]
  exact norm_diag_apply_le (abs_of_nonneg hθ0).le (by rw [abs_neg, abs_of_nonneg hθ0]) v

/-- The preconditioned operator. -/
theorem trans_approxDiag : (diagEquiv a b ha.ne' hb.ne').trans (approxDiag ha hb hθ0 hθ1).symm =
    diagEquiv (1 + θ)⁻¹ (1 - θ)⁻¹ (inv_ne_zero (by linarith)) (inv_ne_zero (by linarith)) := by
  have h1 : 1 + θ ≠ 0 := by linarith
  have h2 : 1 - θ ≠ 0 := by linarith
  ext v i
  fin_cases i
  · change (a * (1 + θ))⁻¹ * (a * v 0) = (1 + θ)⁻¹ * v 0
    field_simp
  · change (b * (1 - θ))⁻¹ * (b * v 1) = (1 - θ)⁻¹ * v 1
    field_simp

/-- **The estimate of the condition number is attained**, whatever the one of `A`. -/
theorem cond_approxDiag :
    cond ((diagEquiv a b ha.ne' hb.ne').trans (approxDiag ha hb hθ0 hθ1).symm) =
      (1 + θ) / (1 - θ) ∧
    cond ((diagEquiv a b ha.ne' hb.ne').trans (approxDiag ha hb hθ0 hθ1).symm) ≤
      (1 + θ) / (1 - θ) := by
  refine ⟨?_, cond_trans_symm_le_div _ _ hθ0 hθ1 (approxDiag_error ha hb hθ0 hθ1)⟩
  have h1 : (0 : ℝ) < (1 + θ)⁻¹ := inv_pos.mpr (by linarith)
  have h2 : (1 + θ)⁻¹ ≤ (1 - θ)⁻¹ := inv_anti₀ (by linarith) (by linarith)
  rw [trans_approxDiag, cond_diag h1 h2, div_eq_mul_inv, inv_inv, mul_comm, div_eq_mul_inv]

/-- **The distance from the identity is attained** on the second axis. -/
theorem approxDiag_distance :
    ‖(!₂[0, 1] : Plane) - (approxDiag ha hb hθ0 hθ1).symm
      (diagEquiv a b ha.ne' hb.ne' !₂[0, 1])‖ = θ / (1 - θ) ∧
    ∀ v : Plane, ‖v - (approxDiag ha hb hθ0 hθ1).symm (diagEquiv a b ha.ne' hb.ne' v)‖ ≤
      θ / (1 - θ) * ‖v‖ := by
  refine ⟨?_, norm_sub_symm_apply_le _ _ hθ0 hθ1 (approxDiag_error ha hb hθ0 hθ1)⟩
  have h0 : 0 < 1 - θ := by linarith
  have h1 : (!₂[0, 1] : Plane) - (approxDiag ha hb hθ0 hθ1).symm
      (diagEquiv a b ha.ne' hb.ne' !₂[0, 1]) = !₂[0, -(θ / (1 - θ))] := by
    refine ext_plane ?_ ?_
    · change (0 : ℝ) - (a * (1 + θ))⁻¹ * (a * 0) = 0
      simp
    · change (1 : ℝ) - (b * (1 - θ))⁻¹ * (b * 1) = -(θ / (1 - θ))
      field_simp
      ring
  rw [h1, norm_plane]
  change √(0 ^ 2 + (-(θ / (1 - θ))) ^ 2) = _
  rw [neg_sq, zero_pow two_ne_zero, zero_add, Real.sqrt_sq (by positivity)]

end

/-- A preconditioner which is not near to `A`: the number ten instead of one. The general estimate
is the product `(1 + 9 / 10) * (1 + 9)`, and the condition number is one. -/
theorem cond_far : cond ((scal 1 one_ne_zero).trans (scal 10 (by norm_num)).symm) ≤
    (1 + 9 / 10) * (1 + 9) := by
  refine cond_trans_symm_le _ _ (by norm_num) (by norm_num) (fun v => le_of_eq ?_)
    fun v => le_of_eq ?_
  · change ‖(1 : ℝ)⁻¹ * (10 * v - 1 * v)‖ = 9 * ‖v‖
    rw [show (1 : ℝ)⁻¹ * (10 * v - 1 * v) = 9 * v by ring, norm_mul]
    norm_num
  · change ‖(10 : ℝ)⁻¹ * (10 * v - 1 * v)‖ = 9 / 10 * ‖v‖
    rw [show (10 : ℝ)⁻¹ * (10 * v - 1 * v) = 9 / 10 * v by ring, norm_mul]
    norm_num

/-! ### GMRES -/

/-- **Eigenvalues within ten percent of one**: one more digit for each iteration. -/
theorem gmres_near_identity {b x : Plane} {n : ℕ}
    (h : IsGMRESIterate (T (9 / 10) (11 / 10)) b 0 n x) :
    ‖b - T (9 / 10) (11 / 10) x‖ ≤ (1 / 10) ^ n * ‖b‖ := by
  have h1 := h.norm_residual_le_pow (η := 1 / 10) (by norm_num) fun v => by
    rw [show v - T (9 / 10) (11 / 10) v = diag (1 / 10) (-(1 / 10)) v from
      ext_plane (by simp [T_apply]; ring) (by simp [T_apply]; ring)]
    exact norm_diag_apply_le (by norm_num [abs_of_pos]) (by norm_num [abs_of_pos]) v
  simpa using h1

/-- For the identity the first iterate is the solution, from any initial vector. -/
theorem gmres_identity {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b x₀ x : H}
    (h : IsGMRESIterate LinearMap.id b x₀ 1 x) : x = b := by
  have h1 := h.norm_residual_le_pow (η := 0) le_rfl fun v => by simp
  rw [pow_one, zero_mul, norm_le_zero_iff, LinearMap.id_apply, sub_eq_zero] at h1
  exact h1.symm

/-- **GMRES with a preconditioner with errors of ten percent**: the error after `k` iterations,
also for an operator with condition number `10 ^ 16`. -/
theorem gmres_approxDiag {r d : Plane} {k : ℕ}
    (h : IsGMRESIterate ((diagEquiv 1 (10 ^ 16) one_ne_zero (by norm_num)).trans
      (approxDiag (θ := 1 / 10) one_pos (by norm_num : (0 : ℝ) < 10 ^ 16) (by norm_num)
        (by norm_num)).symm : Plane ≃L[ℝ] Plane).toLinearMap
      ((approxDiag (θ := 1 / 10) one_pos (by norm_num : (0 : ℝ) < 10 ^ 16) (by norm_num)
        (by norm_num)).symm r) 0 k d) :
    ‖d - (diagEquiv 1 (10 ^ 16) one_ne_zero (by norm_num)).symm r‖ ≤ 11 / 9 * (1 / 9) ^ k *
      ‖(diagEquiv 1 (10 ^ 16) one_ne_zero (by norm_num)).symm r‖ := by
  refine (IsGMRESIterate.norm_sub_le_of_preconditioner _ _ (by norm_num) (by norm_num)
    (approxDiag_error one_pos (by norm_num) (by norm_num) (by norm_num)) h).trans_eq ?_
  norm_num

/-- **Iterative refinement with GMRES**: the preconditioner has an error of ten percent and there
are two iterations for each step. The error is reduced more than sixty times, instead of the nine
times of the preconditioner alone. -/
theorem gmres_refinement {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A M : H ≃L[ℝ] H) (hM : ∀ v, ‖A.symm (M v - A v)‖ ≤ 1 / 10 * ‖v‖) {z : H} {x d : ℕ → H}
    (hd : ∀ i, IsGMRESIterate (A.trans M.symm : H ≃L[ℝ] H).toLinearMap (M.symm (A z - A (x i))) 0 2
      (d i)) (hx : ∀ i, x (i + 1) = x i + d i) (i : ℕ) :
    ‖x i - z‖ ≤ (11 / 729) ^ i * ‖x 0 - z‖ := by
  have h1 := refinement_norm_sub_le (𝕜 := ℝ) (A := A.toLinearMap) (B := A.symm.toLinearMap)
    (fun v => A.symm_apply_apply v) (b := A z) (z := z) (A.symm_apply_apply z) (x := x) (d := d)
    (r := fun i => A z - A (x i)) (α := 0) (β := 0) (φ := 11 / 729) (u := 0) (ρ := 11 / 729)
    le_rfl le_rfl (by norm_num) le_rfl (fun i => ?_) (fun i => ?_) (fun i => by simp [hx])
    (by norm_num) (by norm_num) i
  · simpa using h1
  · change ‖A.symm (A z - A (x i) - (A z - A (x i)))‖ ≤ _
    simp
  · refine ((hd i).norm_sub_le_of_preconditioner A M (by norm_num) (by norm_num) hM).trans_eq ?_
    norm_num

end NumericalAnalysis.Test
