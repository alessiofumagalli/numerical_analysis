/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FiniteElement.StokesStability
public import NumericalAnalysis.LinearAlgebra.Compliance

/-!
# The trace of a stress without divergence

The trace of a stress in equilibrium without forces is bounded by its deviatoric part. This is what
makes the formulation in the stresses robust for a nearly incompressible material.

## Main results

* `IsEquilibrated.trace_le`: `β ‖tr S‖ ≤ d √d ‖dev S‖` in dimension `d`, with the constant `β` of
  the inf-sup condition of the Stokes problem.
-/

@[expose] public section

open Finset MeasureTheory
open scoped InnerProductSpace

namespace NumericalAnalysis

variable {n : ℕ} {𝒯 κ V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Fintype κ] {o : OrthonormalBasis κ ℝ V}
  {b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V} {𝓑 𝓝 : Set (Set V)} {f : 𝒯 → V → V}
  {S : 𝒯 → V → V →L[ℝ] V} {s : κ → 𝒯 → V → V} {s' : κ → 𝒯 → V → V →L[ℝ] V}

omit [FiniteDimensional ℝ V] in
/-- The norm of Frobenius against the operator norm. -/
theorem frob_self_le_card_mul_sq (A : V →L[ℝ] V) : frob o A A ≤ Fintype.card κ * ‖A‖ ^ 2 := by
  rw [frob_self, ← nsmul_eq_mul, ← card_univ, ← sum_const]
  refine sum_le_sum fun k _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  simpa using A.le_opNorm (o k)

omit [FiniteDimensional ℝ V] in
/-- The stress is continuous on each simplex. -/
theorem IsEquilibrated.continuousOn_stress (h : IsEquilibrated b 𝓝 o f S s s') (K : 𝒯) :
    ContinuousOn (S K) (convexHull ℝ (Set.range (b K))) := by
  have h1 : ContinuousOn (fun x => ∑ i, (innerSL ℝ (s i K x)).smulRight (o i))
      (convexHull ℝ (Set.range (b K))) := continuousOn_finsetSum _ fun i _ =>
    (((StrongDual.smulRightL ℝ V V).flip (o i)).continuous.comp
      (innerSL ℝ).continuous).comp_continuousOn fun x hx =>
        (h.hasFDerivWithinAt i K x hx).continuousWithinAt
  refine h1.congr fun x hx => ContinuousLinearMap.ext fun w => ?_
  rw [← o.sum_repr (S K x w)]
  refine Eq.trans (sum_congr rfl fun i _ => ?_)
    (map_sum (ContinuousLinearMap.apply ℝ V w) _ univ).symm
  rw [o.repr_apply_apply, ← h.row i K x hx]
  rfl

variable [Fintype 𝒯] [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]
  {𝓠 : Submodule ℝ (𝒯 → V →ᵃ[ℝ] ℝ)} {β : ℝ}

/-- **The trace of a stress without divergence is bounded by the deviatoric part**, if the trace is
one of the pressures `𝓠` of the inf-sup condition. -/
theorem IsEquilibrated.trace_le (h : IsEquilibrated b ∅ o 0 S s s') (hb : IsConformingMesh b 𝓑)
    (hβ : 0 < β) (hl : HasVelocityLifting μ b 𝓑 𝓠 β) {q : 𝒯 → V →ᵃ[ℝ] ℝ} (hq : q ∈ 𝓠)
    (hS : ∀ K, ∀ x ∈ convexHull ℝ (Set.range (b K)), LinearMap.trace ℝ V (S K x) = q K x) :
    β * meshNorm μ b (fun K => q K) ≤
      Fintype.card κ * √(Fintype.card κ) * gradNorm μ b o fun K x => devPart (S K x) := by
  have hG0 : ∀ A, 0 ≤ gradNorm μ b o A := fun _ => Real.sqrt_nonneg _
  have hq0 : 0 ≤ meshNorm μ b fun K => q K := Real.sqrt_nonneg _
  rcases isEmpty_or_nonempty 𝒯 with h𝒯 | ⟨⟨K₀⟩⟩
  · have h1 : meshNorm μ b (fun K => q K) = 0 := by simp [meshNorm, brokenNorm]
    rw [h1, mul_zero]
    exact mul_nonneg (by positivity) (hG0 _)
  obtain ⟨u, u', hu, hu0, hdiv, hU⟩ := hl q hq
  have hSc := h.continuousOn_stress
  -- the deviatoric part and the gradient of the velocity, in the space with the product `A : B`
  let A : brokenContinuous b (V →L[ℝ] V) := ⟨fun K x => devPart (S K x), fun K =>
    (hSc K).sub ((((traceL V).continuous.comp_continuousOn (hSc K)).div_const _).smul
      continuousOn_const)⟩
  let B : brokenContinuous b (V →L[ℝ] V) := ⟨u', hu.continuousOn⟩
  have hd : (Module.finrank ℝ V : ℝ) = Fintype.card κ := by
    rw [Module.finrank_eq_card_basis o.toBasis]
  have hd0 : (0 : ℝ) < Fintype.card κ := by
    rw [← hd, finrank_eq_of_affineBasis (b K₀)]
    positivity
  have hqc : ∀ K, Continuous (q K) := fun K => (q K).continuous_of_finiteDimensional
  have hwork := h.weak (𝓓 := 𝓑) μ (by rwa [Set.union_empty]) (hu.isDisplacement hu0)
  have h1 : ⟪gradOp μ b o 1 A, gradOp μ b o 1 B⟫_ℝ =
      -(1 / Fintype.card κ * meshNorm μ b (fun K => q K) ^ 2) := by
    rw [meshNorm_sq, ← hdiv, eq_neg_iff_add_eq_zero, ← hwork, BrokenL2.inner_def, mul_sum,
      ← sum_add_distrib]
    refine sum_congr rfl fun K _ => ?_
    have hc : ContinuousOn (fun x => q K x * LinearMap.trace ℝ V (u' K x))
        (convexHull ℝ (Set.range (b K))) :=
      (hqc K).continuousOn.mul ((traceL V).continuous.comp_continuousOn (hu.continuousOn K))
    rw [mul_left_comm, ← mul_add, ← smul_eq_mul (1 / (Fintype.card κ : ℝ)), ← simplexAverage_smul,
      ← simplexAverage_add (((gradOp μ b o 1 A).property K).inner (𝕜 := ℝ)
        ((gradOp μ b o 1 B).property K)) (hc.fun_const_smul _)]
    refine congrArg _ (simplexAverage_congr fun x hx => ?_)
    have h2 := (inner_gradL (o := o) zero_le_one (devPart (S K x)) (u' K x)).trans (one_mul _)
    change ⟪gradL o 1 (devPart (S K x)), gradL o 1 (u' K x)⟫_ℝ + 1 / Fintype.card κ *
      (q K x * LinearMap.trace ℝ V (u' K x)) = frob o (S K x) (u' K x) - ⟪(0 : V), u x⟫_ℝ
    rw [h2, inner_zero_left, sub_zero, frob_eq_devPart, ← frob_devPart_left, hS K x hx, hd]
    change frob o _ _ + _ = _
    ring
  have h2 := abs_real_inner_le_norm (gradOp μ b o 1 A) (gradOp μ b o 1 B)
  rw [h1, abs_neg, abs_of_nonneg (by positivity), norm_gradOp zero_le_one, norm_gradOp zero_le_one,
    Real.sqrt_one, one_mul, one_mul] at h2
  have h3 : β * gradNorm μ b o B.val ≤ √(Fintype.card κ) * meshNorm μ b fun K => q K := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt hd0.le, gradNorm_sq, meshNorm_sq]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hU hd0.le)
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg β)
    rw [mul_sum]
    refine sum_le_sum fun K _ => ?_
    rw [mul_left_comm, ← smul_eq_mul (Fintype.card κ : ℝ), ← simplexAverage_smul]
    refine mul_le_mul_of_nonneg_left (simplexAverage_mono ?_ ?_ fun x _ => ?_) measureReal_nonneg
    · exact continuousOn_finsetSum _ fun k _ =>
        ((hu.continuousOn K).clm_apply continuousOn_const).norm.pow 2
    · exact ((hu.continuousOn K).norm.fun_pow 2).fun_const_smul (Fintype.card κ : ℝ)
    · rw [← frob_self]
      exact frob_self_le_card_mul_sq _
  rcases hq0.eq_or_lt with h4 | h4
  · rw [← h4, mul_zero]
    exact mul_nonneg (by positivity) (hG0 _)
  · refine le_of_mul_le_mul_right ?_ h4
    have h5 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ β * Fintype.card κ)
    have h6 := mul_le_mul_of_nonneg_left h3
      (mul_nonneg hd0.le (hG0 A.val) : 0 ≤ Fintype.card κ * gradNorm μ b o A.val)
    have h7 : β * (Fintype.card κ : ℝ) * (1 / Fintype.card κ * meshNorm μ b (fun K => q K) ^ 2) =
        β * meshNorm μ b (fun K => q K) * meshNorm μ b fun K => q K := by
      field_simp
    rw [h7] at h5
    change _ ≤ _ * gradNorm μ b o A.val * _
    linarith

end NumericalAnalysis
