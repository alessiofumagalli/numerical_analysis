/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import Mathlib

/-!
# Conditioning of linear problems

The problem is `A x = b` with `A : V ≃L[𝕜] W` between normed spaces; a nonsingular matrix with
any pair of vector norms is a special case. Every bound carries its explicit constant.
-/

@[expose] public section

namespace NumericalAnalysis

variable {𝕜 V W : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]

/-- Condition number `‖A‖ ‖A⁻¹‖`. -/
noncomputable def cond (A : V ≃L[𝕜] W) : ℝ :=
  ‖(A : V →L[𝕜] W)‖ * ‖(A.symm : W →L[𝕜] V)‖

theorem one_le_cond [Nontrivial V] (A : V ≃L[𝕜] W) : 1 ≤ cond A := by
  exact A.one_le_norm_mul_norm_symm

/-- A perturbation with `‖A⁻¹‖ ‖E‖ < 1` keeps `A + E` invertible, with an explicit bound on the
inverse. The strict inequality is needed, see `not_isUnit_of_norm_sub_eq`. -/
theorem exists_equiv_add_norm_symm_le [CompleteSpace V] (A : V ≃L[𝕜] W) (E : V →L[𝕜] W)
    (hE : ‖(A.symm : W →L[𝕜] V)‖ * ‖E‖ < 1) :
    ∃ B : V ≃L[𝕜] W, (B : V →L[𝕜] W) = A + E ∧
      ‖(B.symm : W →L[𝕜] V)‖ ≤
        ‖(A.symm : W →L[𝕜] V)‖ / (1 - ‖(A.symm : W →L[𝕜] V)‖ * ‖E‖) := by
  set s := ‖(A.symm : W →L[𝕜] V)‖
  -- `A + E = A (1 - T)` with `T = - A⁻¹ E`
  set T : V →L[𝕜] V := -((A.symm : W →L[𝕜] V) ∘L E)
  have hT : ‖T‖ < 1 := by
    rw [norm_neg]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans_lt hE
  let B : V ≃L[𝕜] W := (ContinuousLinearEquiv.unitsEquiv 𝕜 V (Units.oneSub T hT)).trans A
  have hB : ∀ x, B x = A x + E x := by
    intro x
    change A ((1 - T) x) = A x + E x
    simp [T]
  refine ⟨B, by ext x; simp [hB], ?_⟩
  have h1 : 0 < 1 - s * ‖E‖ := by linarith
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
  -- `x = B⁻¹ y` solves `x = A⁻¹ (y - E x)`
  obtain ⟨x, rfl⟩ := B.surjective y
  have hx : x = A.symm (B x - E x) := by rw [hB]; simp
  have h2 : ‖x‖ ≤ s * (‖B x‖ + ‖E‖ * ‖x‖) := calc
    ‖x‖ = ‖A.symm (B x - E x)‖ := congrArg _ hx
    _ ≤ s * ‖B x - E x‖ := (A.symm : W →L[𝕜] V).le_opNorm _
    _ ≤ s * (‖B x‖ + ‖E‖ * ‖x‖) := by
        gcongr
        exact (norm_sub_le _ _).trans (by gcongr; exact E.le_opNorm x)
  have h3 : (B.symm : W →L[𝕜] V) (B x) = x := B.symm_apply_apply x
  rw [h3, div_mul_eq_mul_div, le_div_iff₀ h1]
  linarith

/-- With `‖A - B‖ = 1 / ‖A⁻¹‖` the matrix `B` can be singular: `A = 1`, `B = 0`. -/
theorem not_isUnit_of_norm_sub_eq :
    ∃ A B : ℝ →L[ℝ] ℝ, IsUnit A ∧ ‖A - B‖ = 1 / ‖Ring.inverse A‖ ∧ ¬ IsUnit B := by
  exact ⟨1, 0, isUnit_one, by simp, not_isUnit_zero⟩

/-- **Forward error**, general form: only a left inverse `B` of `A` is used, and the perturbation is
measured after the application of `B`. -/
theorem norm_sub_le_of_leftInverse {R V W : Type*} [Ring R] [NormedAddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] {A E : V →ₗ[R] W} {B : W →ₗ[R] V} (hB : ∀ v, B (A v) = v)
    {x y : V} {b e : W} {θ : ℝ} (hθ : θ < 1) (hE : ‖B (E (y - x))‖ ≤ θ * ‖y - x‖) (hx : A x = b)
    (hy : (A + E) y = b + e) : ‖y - x‖ ≤ ‖B (e - E x)‖ / (1 - θ) := by
  have h1 : y - x = B (e - E x) - B (E (y - x)) := by
    have h2 : A (y - x) = e - E x - E (y - x) := by
      rw [LinearMap.add_apply] at hy
      rw [map_sub, map_sub, hx, eq_sub_of_add_eq hy]
      abel
    rw [← map_sub, ← h2, hB]
  have h2 : ‖y - x‖ ≤ ‖B (e - E x)‖ + ‖B (E (y - x))‖ := by
    conv_lhs => rw [h1]
    exact norm_sub_le _ _
  rw [le_div_iff₀ (sub_pos.mpr hθ)]
  linarith

/-- Absolute forward error. Neither completeness nor invertibility of `A + E` is used. -/
theorem norm_error_le (A : V ≃L[𝕜] W) (E : V →L[𝕜] W) {x dx : V} {b db : W}
    (hE : ‖(A.symm : W →L[𝕜] V)‖ * ‖E‖ < 1) (hx : A x = b)
    (hdx : (A + E : V →L[𝕜] W) (x + dx) = b + db) :
    ‖dx‖ ≤ ‖(A.symm : W →L[𝕜] V)‖ / (1 - ‖(A.symm : W →L[𝕜] V)‖ * ‖E‖) *
      (‖db‖ + ‖E‖ * ‖x‖) := by
  have hs : ∀ w, ‖A.symm w‖ ≤ ‖(A.symm : W →L[𝕜] V)‖ * ‖w‖ :=
    (A.symm : W →L[𝕜] V).le_opNorm
  have h1 := norm_sub_le_of_leftInverse (A := (A : V →ₗ[𝕜] W)) (E := (E : V →ₗ[𝕜] W))
    (B := (A.symm : W →ₗ[𝕜] V)) A.symm_apply_apply (y := x + dx) hE
    ((hs _).trans (by rw [mul_assoc]; gcongr; exact E.le_opNorm _)) hx hdx
  rw [add_sub_cancel_left] at h1
  refine h1.trans ?_
  rw [div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ((hs _).trans ?_) (sub_nonneg.mpr hE.le)
  gcongr
  exact (norm_sub_le _ _).trans (by gcongr; exact E.le_opNorm x)

/-- Relative forward error, constant `cond A / (1 - cond A * ‖E‖ / ‖A‖)`. -/
theorem relative_error_le (A : V ≃L[𝕜] W) (E : V →L[𝕜] W) {x dx : V} {b db : W}
    (hE : ‖(A.symm : W →L[𝕜] V)‖ * ‖E‖ < 1) (hb : b ≠ 0) (hx : A x = b)
    (hdx : (A + E : V →L[𝕜] W) (x + dx) = b + db) :
    ‖dx‖ / ‖x‖ ≤ cond A / (1 - cond A * (‖E‖ / ‖(A : V →L[𝕜] W)‖)) *
      (‖db‖ / ‖b‖ + ‖E‖ / ‖(A : V →L[𝕜] W)‖) := by
  have hE' := norm_error_le A E hE hx hdx
  unfold cond
  set s := ‖(A.symm : W →L[𝕜] V)‖
  set α := ‖(A : V →L[𝕜] W)‖
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr fun h => hb (by rw [← hx, h, map_zero])
  have hb0 : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hbx : ‖b‖ ≤ α * ‖x‖ := hx ▸ (A : V →L[𝕜] W).le_opNorm x
  have hα : 0 < α := pos_of_mul_pos_left (hb0.trans_le hbx) hx0.le
  have h1 : 0 < 1 - s * ‖E‖ := by linarith
  have hs : 0 ≤ s := norm_nonneg _
  have hden : 1 - α * s * (‖E‖ / α) = 1 - s * ‖E‖ := by field_simp
  have hdb : ‖db‖ ≤ α * (‖db‖ / ‖b‖) * ‖x‖ := by
    rw [mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ hb0]
    nlinarith [mul_le_mul_of_nonneg_left hbx (norm_nonneg db)]
  rw [hden, div_le_iff₀ hx0]
  calc ‖dx‖ ≤ s / (1 - s * ‖E‖) * (‖db‖ + ‖E‖ * ‖x‖) := hE'
    _ ≤ s / (1 - s * ‖E‖) * (α * (‖db‖ / ‖b‖) * ‖x‖ + ‖E‖ * ‖x‖) := by gcongr
    _ = α * s / (1 - s * ‖E‖) * (‖db‖ / ‖b‖ + ‖E‖ / α) * ‖x‖ := by field_simp

/-- Relative forward error when both relative perturbations are at most `γ`. -/
theorem relative_error_le_of_le (A : V ≃L[𝕜] W) (E : V →L[𝕜] W) {x dx : V} {b db : W} {γ : ℝ}
    (hEγ : ‖E‖ ≤ γ * ‖(A : V →L[𝕜] W)‖) (hbγ : ‖db‖ ≤ γ * ‖b‖) (hγ : γ * cond A < 1)
    (hb : b ≠ 0) (hx : A x = b) (hdx : (A + E : V →L[𝕜] W) (x + dx) = b + db) :
    ‖dx‖ / ‖x‖ ≤ 2 * γ / (1 - γ * cond A) * cond A := by
  have hb0 : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr fun h => hb (by rw [← hx, h, map_zero])
  have hbx : ‖b‖ ≤ ‖(A : V →L[𝕜] W)‖ * ‖x‖ := hx ▸ (A : V →L[𝕜] W).le_opNorm x
  have hα : 0 < ‖(A : V →L[𝕜] W)‖ := pos_of_mul_pos_left (hb0.trans_le hbx) hx0.le
  have hc : 0 ≤ cond A := by unfold cond; positivity
  have h1 : ‖E‖ / ‖(A : V →L[𝕜] W)‖ ≤ γ := (div_le_iff₀ hα).mpr hEγ
  have h2 : ‖db‖ / ‖b‖ ≤ γ := (div_le_iff₀ hb0).mpr hbγ
  have hE : ‖(A.symm : W →L[𝕜] V)‖ * ‖E‖ < 1 := by
    refine lt_of_le_of_lt ?_ hγ
    calc ‖(A.symm : W →L[𝕜] V)‖ * ‖E‖
        ≤ ‖(A.symm : W →L[𝕜] V)‖ * (γ * ‖(A : V →L[𝕜] W)‖) := by gcongr
      _ = γ * cond A := by unfold cond; ring
  have h3 : cond A * (‖E‖ / ‖(A : V →L[𝕜] W)‖) ≤ γ * cond A := by
    rw [mul_comm γ]
    gcongr
  have h4 : 0 < 1 - γ * cond A := by linarith
  calc ‖dx‖ / ‖x‖ ≤ _ := relative_error_le A E hE hb hx hdx
    _ ≤ cond A / (1 - γ * cond A) * (γ + γ) := by gcongr
    _ = 2 * γ / (1 - γ * cond A) * cond A := by ring

/-- The relative residual bounds the relative error from below, constant `1 / cond A`. -/
theorem residual_le_relative_error (A : V ≃L[𝕜] W) {x y : V} {b : W} (hb : b ≠ 0)
    (hx : A x = b) : 1 / cond A * (‖b - A y‖ / ‖b‖) ≤ ‖y - x‖ / ‖x‖ := by
  have hb0 : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr fun h => hb (by rw [← hx, h, map_zero])
  have hr : ‖b - A y‖ ≤ ‖(A : V →L[𝕜] W)‖ * ‖y - x‖ := by
    rw [← hx, ← map_sub, norm_sub_rev y x]
    exact (A : V →L[𝕜] W).le_opNorm _
  have hxb : ‖x‖ ≤ ‖(A.symm : W →L[𝕜] V)‖ * ‖b‖ := by
    have h := (A.symm : W →L[𝕜] V).le_opNorm (A x)
    rw [hx] at h
    simpa [← hx] using h
  have hbx : ‖b‖ ≤ ‖(A : V →L[𝕜] W)‖ * ‖x‖ := hx ▸ (A : V →L[𝕜] W).le_opNorm x
  have hα : 0 < ‖(A : V →L[𝕜] W)‖ := pos_of_mul_pos_left (hb0.trans_le hbx) hx0.le
  have hs : 0 < ‖(A.symm : W →L[𝕜] V)‖ := pos_of_mul_pos_left (hx0.trans_le hxb) hb0.le
  have hc : 0 < cond A := mul_pos hα hs
  rw [one_div_mul_eq_div, div_div, div_le_div_iff₀ (by positivity) hx0]
  calc ‖b - A y‖ * ‖x‖
      ≤ (‖(A : V →L[𝕜] W)‖ * ‖y - x‖) * (‖(A.symm : W →L[𝕜] V)‖ * ‖b‖) := by gcongr
    _ = ‖y - x‖ * (‖b‖ * cond A) := by unfold cond; ring

/-- The relative residual bounds the relative error from above, constant `cond A`. -/
theorem relative_error_le_residual (A : V ≃L[𝕜] W) {x y : V} {b : W} (hb : b ≠ 0)
    (hx : A x = b) : ‖y - x‖ / ‖x‖ ≤ cond A * (‖b - A y‖ / ‖b‖) := by
  have hb0 : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr fun h => hb (by rw [← hx, h, map_zero])
  have hbx : ‖b‖ ≤ ‖(A : V →L[𝕜] W)‖ * ‖x‖ := hx ▸ (A : V →L[𝕜] W).le_opNorm x
  have he : ‖y - x‖ ≤ ‖(A.symm : W →L[𝕜] V)‖ * ‖b - A y‖ := by
    have h := (A.symm : W →L[𝕜] V).le_opNorm (A (x - y))
    rw [map_sub A, hx] at h
    simpa [← hx, norm_sub_rev] using h
  rw [mul_div_assoc', div_le_div_iff₀ hx0 hb0]
  calc ‖y - x‖ * ‖b‖
      ≤ (‖(A.symm : W →L[𝕜] V)‖ * ‖b - A y‖) * (‖(A : V →L[𝕜] W)‖ * ‖x‖) := by gcongr
    _ = cond A * ‖b - A y‖ * ‖x‖ := by unfold cond; ring

/-- A posteriori bound with a computable approximate inverse `C`, constant `‖C‖ / (1 - ‖A C - 1‖)`.
Here `A` is only assumed injective. -/
theorem norm_error_le_of_approx_inverse [CompleteSpace W] (A : V →L[𝕜] W) (C : W →L[𝕜] V)
    (hA : Function.Injective A) (hC : ‖A ∘L C - ContinuousLinearMap.id 𝕜 W‖ < 1)
    {x y : V} {b : W} (hx : A x = b) :
    ‖y - x‖ ≤ ‖C‖ / (1 - ‖A ∘L C - ContinuousLinearMap.id 𝕜 W‖) * ‖b - A y‖ := by
  set R := A ∘L C - ContinuousLinearMap.id 𝕜 W
  have hid : ‖((ContinuousLinearEquiv.refl 𝕜 W).symm : W →L[𝕜] W)‖ ≤ 1 :=
    ContinuousLinearMap.norm_id_le
  -- `A C = 1 + R` is invertible
  obtain ⟨B, hB, -⟩ := exists_equiv_add_norm_symm_le (ContinuousLinearEquiv.refl 𝕜 W) R
    ((mul_le_of_le_one_left (norm_nonneg _) hid).trans_lt hC)
  have hBw : ∀ w, B w = w + R w := fun w => congrArg (fun L : W →L[𝕜] W => L w) hB
  obtain ⟨w, hw⟩ := B.surjective (b - A y)
  have hz : x - y = C w := hA (by
    rw [map_sub, hx, ← hw, hBw]
    simp [R])
  have h1 : ‖w‖ ≤ ‖b - A y‖ + ‖R‖ * ‖w‖ := calc
    ‖w‖ = ‖(b - A y) - R w‖ := by rw [← hw, hBw, add_sub_cancel_right]
    _ ≤ ‖b - A y‖ + ‖R‖ * ‖w‖ := (norm_sub_le _ _).trans (by gcongr; exact R.le_opNorm w)
  have h2 : ‖w‖ ≤ ‖b - A y‖ / (1 - ‖R‖) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  rw [norm_sub_rev, hz]
  calc ‖C w‖ ≤ ‖C‖ * ‖w‖ := C.le_opNorm w
    _ ≤ ‖C‖ * (‖b - A y‖ / (1 - ‖R‖)) := by gcongr
    _ = ‖C‖ / (1 - ‖R‖) * ‖b - A y‖ := by ring

end NumericalAnalysis
