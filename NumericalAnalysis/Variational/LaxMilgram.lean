/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import Mathlib

/-!
# Lax-Milgram with its stability constant, on a Hilbert space and on a complete subspace
-/

@[expose] public section

namespace NumericalAnalysis

/-- A coercive problem has exactly one solution, bounded by `‖f‖ / α`. -/
theorem lax_milgram {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (a : V →L[ℝ] V →L[ℝ] ℝ) (f : V →L[ℝ] ℝ) {α : ℝ} (hα : 0 < α)
    (hcoer : ∀ v, α * ‖v‖ ^ 2 ≤ a v v) :
    ∃ u, (∀ v, a u v = f v) ∧ ‖u‖ ≤ ‖f‖ / α ∧ ∀ w, (∀ v, a w v = f v) → w = u := by
  have hc : IsCoercive a := ⟨α, hα, fun v => by simpa [sq, mul_assoc] using hcoer v⟩
  let u := hc.continuousLinearEquivOfBilin.symm ((InnerProductSpace.toDual ℝ V).symm f)
  have hu : ∀ v, a u v = f v := fun v => by
    rw [← hc.continuousLinearEquivOfBilin_apply, ContinuousLinearEquiv.apply_symm_apply,
      InnerProductSpace.toDual_symm_apply]
  refine ⟨u, hu, ?_, fun w hw => ?_⟩
  · rw [le_div_iff₀ hα]
    rcases (norm_nonneg u).eq_or_lt with h | h
    · rw [← h, zero_mul]
      positivity
    · refine le_of_mul_le_mul_right ?_ h
      calc ‖u‖ * α * ‖u‖ = α * ‖u‖ ^ 2 := by ring
        _ ≤ a u u := hcoer u
        _ = f u := hu u
        _ ≤ ‖f‖ * ‖u‖ := (Real.le_norm_self _).trans (f.le_opNorm u)
  · have h0 : a (w - u) (w - u) = 0 := by rw [map_sub a, sub_apply, hw, hu, sub_self]
    have h1 := hcoer (w - u)
    rw [h0] at h1
    have h2 : ‖w - u‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖w - u‖]
    exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp
      (le_antisymm h2 (sq_nonneg _))))

/-- The Galerkin problem on a complete subspace; coercivity is needed only there. -/
theorem galerkin_exists_unique {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (a : V →L[ℝ] V →L[ℝ] ℝ) (f : V →L[ℝ] ℝ) (Vh : Submodule ℝ V) [CompleteSpace Vh] {α : ℝ}
    (hα : 0 < α) (hcoer : ∀ v ∈ Vh, α * ‖v‖ ^ 2 ≤ a v v) :
    ∃ uh ∈ Vh, (∀ v ∈ Vh, a uh v = f v) ∧ ‖uh‖ ≤ ‖f‖ / α ∧
      ∀ w ∈ Vh, (∀ v ∈ Vh, a w v = f v) → w = uh := by
  obtain ⟨u, hu, hn, huniq⟩ := lax_milgram (a.bilinearComp Vh.subtypeL Vh.subtypeL)
    (f.comp Vh.subtypeL) hα (fun v => hcoer v v.property)
  refine ⟨u, u.property, fun v hv => hu ⟨v, hv⟩, ?_, fun w hw h => ?_⟩
  · refine hn.trans ?_
    gcongr
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact mul_le_of_le_one_right (norm_nonneg _) (Submodule.norm_subtypeL_le Vh)
  · exact congrArg Subtype.val (huniq ⟨w, hw⟩ fun v => h v v.property)

end NumericalAnalysis
