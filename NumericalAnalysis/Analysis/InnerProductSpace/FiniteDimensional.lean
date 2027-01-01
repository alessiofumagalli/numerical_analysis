/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Normed.Group.SeparationQuotient
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Seminorms and semidefinite products on spaces of finite dimension

## Main results

* `exists_norm_le_of_finiteDimensional`: comparison of two seminorms.
* `exists_forall_inner_eq_norm_sq`: the inf-sup condition of a form without kernel.
-/

@[expose] public section

open scoped InnerProductSpace

namespace NumericalAnalysis

/-- **Comparison of two seminorms** on a space of finite dimension: `B` is bounded by `P` if it is
zero where `P` is. -/
theorem exists_norm_le_of_finiteDimensional {A E F : Type*} [AddCommGroup A] [Module ℝ A]
    [FiniteDimensional ℝ A] [SeminormedAddCommGroup E] [NormedSpace ℝ E] [SeminormedAddCommGroup F]
    [NormedSpace ℝ F] (P : A →ₗ[ℝ] E) (B : A →ₗ[ℝ] F) (h : ∀ a, ‖P a‖ = 0 → ‖B a‖ = 0) :
    ∃ C > 0, ∀ a, ‖B a‖ ≤ C * ‖P a‖ := by
  let P' : A →ₗ[ℝ] SeparationQuotient E := (SeparationQuotient.mkCLM ℝ E).toLinearMap ∘ₗ P
  have hP : ∀ a, ‖P' a‖ = ‖P a‖ := fun a => SeparationQuotient.norm_mk _
  obtain ⟨s, hs⟩ := P'.rangeRestrict.exists_rightInverse_of_surjective P'.range_rangeRestrict
  let D : LinearMap.range P' →L[ℝ] F := LinearMap.toContinuousLinearMap (B ∘ₗ s)
  refine ⟨‖D‖ + 1, by positivity, fun a => ?_⟩
  have h1 : ‖B (a - s (P'.rangeRestrict a))‖ = 0 := h _ (by
    rw [← hP, map_sub, norm_sub_rev, ← map_sub]
    have h2 : P' (s (P'.rangeRestrict a)) = P' a :=
      congrArg Subtype.val (LinearMap.congr_fun hs (P'.rangeRestrict a))
    rw [map_sub, h2, sub_self, norm_zero])
  have h3 : ‖B a‖ ≤ ‖D (P'.rangeRestrict a)‖ := by
    have h4 := norm_add_le (B (a - s (P'.rangeRestrict a))) (B (s (P'.rangeRestrict a)))
    rw [← map_add, sub_add_cancel, h1, zero_add] at h4
    exact h4
  refine h3.trans ((D.le_opNorm _).trans ?_)
  rw [← hP]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)

/-- **The inf-sup condition in finite dimension**: if only the elements of norm zero are orthogonal
to all the `D a`, every element is tested by one `D a`, with a bound of `B a`. -/
theorem exists_forall_inner_eq_norm_sq {M A Y Z : Type*} [AddCommGroup M] [Module ℝ M]
    [FiniteDimensional ℝ M] [AddCommGroup A] [Module ℝ A] [SeminormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [SeminormedAddCommGroup Z] [NormedSpace ℝ Z] (P : M →ₗ[ℝ] Y)
    (D : A →ₗ[ℝ] Y) (B : A →ₗ[ℝ] Z) (h : ∀ q, (∀ a, ⟪P q, D a⟫_ℝ = 0) → ‖P q‖ = 0) :
    ∃ C > 0, ∀ q, ∃ a, ⟪D a, P q⟫_ℝ = ‖P q‖ ^ 2 ∧ ‖B a‖ ≤ C * ‖P q‖ := by
  let T : A →ₗ[ℝ] Module.Dual ℝ M := (innerₗ Y).compl₁₂ D P
  let R : M →ₗ[ℝ] Module.Dual ℝ M := (innerₗ Y).compl₁₂ P P
  have hinner : ∀ x y : Y, ‖y‖ = 0 → ⟪x, y⟫_ℝ = 0 := fun x y h0 =>
    abs_eq_zero.1 (le_antisymm ((abs_real_inner_le_norm x y).trans_eq (by rw [h0, mul_zero]))
      (abs_nonneg _))
  have hR : ∀ q, R q ∈ LinearMap.range T := fun q => by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := LinearMap.range T),
      Submodule.mem_dualAnnihilator]
    intro r hr
    rw [Submodule.mem_dualCoannihilator] at hr
    exact hinner _ _ (h r fun a => (real_inner_comm _ _).trans (hr _ ⟨a, rfl⟩))
  obtain ⟨G, hG⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  let S : M →ₗ[ℝ] A := G ∘ₗ R.codRestrict (LinearMap.range T) hR
  have hS : ∀ q, T (S q) = R q := fun q =>
    congrArg Subtype.val (LinearMap.congr_fun hG (R.codRestrict (LinearMap.range T) hR q))
  obtain ⟨C, hC, hCb⟩ := exists_norm_le_of_finiteDimensional P (B ∘ₗ S) fun q hq => by
    have h1 : R.codRestrict (LinearMap.range T) hR q = 0 := Subtype.ext (LinearMap.ext fun r =>
      (real_inner_comm _ _).trans (hinner _ _ hq))
    rw [LinearMap.comp_apply, show S q = 0 from (congrArg G h1).trans (map_zero G), map_zero,
      norm_zero]
  exact ⟨C, hC, fun q => ⟨S q, (LinearMap.congr_fun (hS q) q).trans (real_inner_self_eq_norm_sq _),
    hCb q⟩⟩

end NumericalAnalysis
