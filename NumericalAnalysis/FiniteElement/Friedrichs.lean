/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FiniteElement.MeshIntegration

/-!
# Friedrichs' inequality on a mesh

Integration by parts with the field `x - x₀`, whose divergence is the dimension.

## Main results

* `friedrichs_mesh`: `d ‖w‖ ≤ 2 R ‖∇w‖` for a continuous, piecewise `C¹` function that is zero on
  the boundary of a mesh contained in the ball of radius `R`.
-/

@[expose] public section

open Finset MeasureTheory
open scoped InnerProductSpace

namespace NumericalAnalysis

variable {n : ℕ} {𝒯 V E : Type*} [Fintype 𝒯] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace V] [BorelSpace V]
  {b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V} {𝓑 : Set (Set V)} {w : 𝒯 → V → E}
  {w' : 𝒯 → V → V →L[ℝ] E}

/-- **Friedrichs' inequality on a mesh** of dimension `d = n + 1` in the ball of centre `x₀` and
radius `R`, for a continuous and piecewise `C¹` function that is zero on the boundary. -/
theorem friedrichs_mesh (μ : Measure V) [μ.IsAddHaarMeasure] (hb : IsConformingMesh b 𝓑)
    (hw : ∀ K, ∀ x ∈ convexHull ℝ (Set.range (b K)),
      HasFDerivWithinAt (w K) (w' K x) (convexHull ℝ (Set.range (b K))) x)
    (hw' : ∀ K, ContinuousOn (w' K) (convexHull ℝ (Set.range (b K))))
    (heq : ∀ K L i j, meshFace b K i = meshFace b L j → ∀ x ∈ convexHull ℝ (meshFace b K i),
      w K x = w L x)
    (h0 : ∀ K i, meshFace b K i ∈ 𝓑 → ∀ x ∈ convexHull ℝ (meshFace b K i), w K x = 0)
    {x₀ : V} {R : ℝ} (hR : ∀ K i, ‖b K i - x₀‖ ≤ R) :
    (n + 1) ^ 2 * ∑ K, μ.real (convexHull ℝ (Set.range (b K))) *
        simplexAverage (b K) (fun x => ‖w K x‖ ^ 2) ≤
      (2 * R) ^ 2 * ∑ K, μ.real (convexHull ℝ (Set.range (b K))) *
        simplexAverage (b K) fun x => ‖w' K x‖ ^ 2 := by
  have hwc : ∀ K, ContinuousOn (w K) (convexHull ℝ (Set.range (b K))) := fun K x hx =>
    (hw K x hx).continuousWithinAt
  have hq' : ∀ K, ContinuousOn (fun x => 2 • (innerSL ℝ (w K x)).comp (w' K x))
      (convexHull ℝ (Set.range (b K))) := fun K =>
    (((innerSL ℝ).continuous.comp_continuousOn (hwc K)).clm_comp (hw' K)).const_smul 2
  have h1 := sum_integral_divergence_smul μ hb (v := fun _ x => x - x₀)
    (v' := fun _ _ => ContinuousLinearMap.id ℝ V)
    (fun _ x _ => (hasFDerivWithinAt_id x _).sub_const x₀) (fun _ => continuousOn_const)
    (q := fun K x => ‖w K x‖ ^ 2) (fun K x hx => (hw K x hx).norm_sq) hq'
    (fun K L i j e x hx => ⟨by rw [heq K L i j e x hx], rfl⟩)
    fun K i e x hx => by rw [h0 K i e x hx, norm_zero, zero_pow two_ne_zero, zero_mul]
  rw [← sub_nonpos, mul_sum, mul_sum, ← sum_sub_distrib, ← mul_zero (2 * (n + 1 : ℝ)), ← h1,
    mul_sum]
  refine sum_le_sum fun K _ => ?_
  have := (b K).finiteDimensional
  have hd : LinearMap.trace ℝ V (ContinuousLinearMap.id ℝ V : V →L[ℝ] V) = n + 1 := by
    have h : n + 1 = Module.finrank ℝ V := Nat.succ_injective
      ((Fintype.card_fin _).symm.trans (b K).card_eq_finrank_add_one)
    rw [ContinuousLinearMap.coe_id, LinearMap.trace_id, ← h, Nat.cast_succ]
  have h2 := ((hwc K).norm.fun_pow 2).fun_const_smul ((n + 1 : ℝ) ^ 2)
  have h3 := ((hw' K).norm.fun_pow 2).fun_const_smul ((2 * R) ^ 2)
  rw [mul_left_comm, mul_left_comm ((2 * R) ^ 2), mul_left_comm (2 * (n + 1 : ℝ)), ← mul_sub,
    ← smul_eq_mul (_ ^ 2), ← smul_eq_mul (_ ^ 2), ← smul_eq_mul (2 * _), ← simplexAverage_smul,
    ← simplexAverage_smul, ← simplexAverage_smul, ← simplexAverage_sub h2 h3]
  refine mul_le_mul_of_nonneg_left (simplexAverage_mono (h2.sub h3) ?_ fun x hx => ?_)
    measureReal_nonneg
  · exact ((((hwc K).norm.pow 2).fun_mul continuousOn_const).add
      ((hq' K).clm_apply (continuousOn_id.sub continuousOn_const))).const_smul (2 * (n + 1 : ℝ))
  -- `x` is in the ball
  have h4 : ‖x - x₀‖ ≤ R := mem_closedBall_iff_norm.1 (convexHull_min
    (Set.range_subset_iff.2 fun i => mem_closedBall_iff_norm.2 (hR K i))
    (convex_closedBall x₀ R) hx)
  have h5 := (abs_real_inner_le_norm (w K x) (w' K x (x - x₀))).trans
    (mul_le_mul_of_nonneg_left (((w' K x).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left h4 (norm_nonneg _))) (norm_nonneg _))
  have h6 := mul_le_mul_of_nonneg_left (neg_le_of_abs_le h5) (by positivity : 0 ≤ (n + 1 : ℝ))
  have h7 := sq_nonneg ((n + 1) * ‖w K x‖ - 2 * R * ‖w' K x‖)
  simp only [hd, smul_eq_mul, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat]
  linarith

end NumericalAnalysis
