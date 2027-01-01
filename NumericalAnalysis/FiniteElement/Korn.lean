/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FiniteElement.StokesStability
public import NumericalAnalysis.LinearAlgebra.Strain

/-!
# Korn's inequality on a mesh

For displacements that are continuous on a mesh, of class `C²` on each simplex and zero on the
whole boundary, `‖∇ v‖² + ‖div v‖² = 2 ‖ε(v)‖²`, thus `‖∇ v‖ ≤ √2 ‖ε(v)‖`. The constant does not
depend on the mesh, on the domain and on the dimension.

## Main definitions

* `strainNorm`: the norm in `L²` of the strain.

## Main results

* `fderiv_eq_of_eq_zero_on_face`: a map that vanishes on a face has only the normal derivative.
* `korn_null_lagrangian`: the integrals of `tr((∇ v)²)` and of `(div v)²` are equal.
* `korn_identity`, `korn`: the identity and the inequality.
-/

@[expose] public section

open Finset MeasureTheory
open scoped InnerProductSpace

namespace NumericalAnalysis

section Face

variable {n : ℕ} {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **A map that vanishes on a face** has no tangential derivatives there: the derivative along `w`
is the one along `b i - x`, times the component of `w` across the face. -/
theorem fderiv_eq_of_eq_zero_on_face (b : AffineBasis (Fin (n + 2)) ℝ V) (i : Fin (n + 2))
    {g : V → E} {g' : V →L[ℝ] E} {x : V} (hg : HasFDerivAt g g' x)
    (hx : x ∈ convexHull ℝ (Set.range (b ∘ i.succAbove)))
    (h0 : ∀ y ∈ convexHull ℝ (Set.range (b ∘ i.succAbove)), g y = 0) (w : V) :
    g' w = (b.coord i).linear w • g' (b i - x) := by
  have h1 : ∀ j, j ≠ i → g' (b j - x) = 0 := fun j hj => by
    obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hj
    have h2 : HasDerivAt (fun t : ℝ => x + t • (b (i.succAbove l) - x))
        (b (i.succAbove l) - x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b (i.succAbove l) - x)).const_add x
    have h3 : HasDerivWithinAt (fun t : ℝ => g (x + t • (b (i.succAbove l) - x)))
        (g' (b (i.succAbove l) - x)) (Set.Icc 0 1) 0 :=
      (HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa using hg) h2).hasDerivWithinAt
    have h4 : HasDerivWithinAt (fun t : ℝ => g (x + t • (b (i.succAbove l) - x))) 0
        (Set.Icc 0 1) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) _ (0 : E)).congr (fun t ht => h0 _
        ((convex_convexHull ℝ _).add_smul_sub_mem hx (subset_convexHull ℝ _ ⟨l, rfl⟩) ht))
        (by simpa using h0 x hx)
    exact (uniqueDiffOn_Icc_zero_one 0 (Set.left_mem_Icc.2 zero_le_one)).eq_deriv _ h3 h4
  conv_lhs => rw [← sum_coord_linear_smul_sub b w x]
  rw [map_sum, sum_eq_single i (fun j _ hj => by rw [map_smul, h1 j hj, smul_zero])
    fun h => absurd (mem_univ _) h, map_smul]

/-- The normal component of `(y · ∇) v - (div v) y` has only tangential derivatives of `v`: it is
zero on a face where `v` vanishes. -/
theorem coord_linear_flux_eq_zero [FiniteDimensional ℝ V] (φ : V →ₗ[ℝ] ℝ) (a : V) {A : V →L[ℝ] V}
    (hA : ∀ w, A w = φ w • a) (y : V) :
    φ (A y - LinearMap.trace ℝ V A • y) = 0 := by
  have h1 : LinearMap.trace ℝ V A = φ a := by
    have h2 : (A : V →ₗ[ℝ] V) = φ.smulRight a := LinearMap.ext hA
    rw [h2, LinearMap.trace_smulRight]
  rw [map_sub, hA, map_smul, map_smul, h1, smul_eq_mul, smul_eq_mul]
  ring

end Face

section Mesh

/-- The norm in `L²` of the strain. -/
noncomputable def strainNorm {n : ℕ} {𝒯 κ V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Fintype κ] [Fintype 𝒯] [MeasurableSpace V] (μ : Measure V)
    (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) (o : OrthonormalBasis κ ℝ V)
    (A : 𝒯 → V → V →L[ℝ] V) : ℝ :=
  gradNorm μ b o fun K x => symPart (A K x)

variable {n : ℕ} {𝒯 κ V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Fintype κ] {o : OrthonormalBasis κ ℝ V} [Fintype 𝒯] [MeasurableSpace V]
  {μ : Measure V} {b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V} {𝓑 : Set (Set V)} {v : 𝒯 → V → V}

omit [Fintype κ] [Fintype 𝒯] [MeasurableSpace V] in
/-- **The divergence of** `(v · ∇) v - (div v) v` has no second derivatives of `v`. -/
theorem hasFDerivAt_korn_flux {v : V → V} (hv : ContDiff ℝ 2 v) :
    ∃ W : V → V →L[ℝ] V, Continuous W ∧ ∀ x,
      HasFDerivAt (fun x => fderiv ℝ v x (v x) - traceL V (fderiv ℝ v x) • v x) (W x) x ∧
      LinearMap.trace ℝ V (W x) =
        LinearMap.trace ℝ V (fderiv ℝ v x ∘L fderiv ℝ v x : V →L[ℝ] V) -
          LinearMap.trace ℝ V (fderiv ℝ v x) ^ 2 := by
  have hv0 := hv.continuous
  have hd : ContDiff ℝ 1 (fderiv ℝ v) := hv.fderiv_right (by norm_num)
  have hd0 := hd.continuous
  have hd1 := hd.continuous_fderiv one_ne_zero
  have h3 : ∀ x, (fderiv ℝ (fderiv ℝ v) x).flip (v x) = fderiv ℝ (fderiv ℝ v) x (v x) := fun x =>
    ContinuousLinearMap.ext fun w => (hv.contDiffAt.isSymmSndFDerivAt (by simp)).eq w (v x)
  refine ⟨fun x => (fderiv ℝ v x ∘L fderiv ℝ v x + fderiv ℝ (fderiv ℝ v) x (v x)) -
    (traceL V (fderiv ℝ v x) • fderiv ℝ v x +
      ((traceL V) ∘L fderiv ℝ (fderiv ℝ v) x).smulRight (v x)), by fun_prop, fun x => ⟨?_, ?_⟩⟩
  · have h1 := (hv.differentiable two_ne_zero x).hasFDerivAt
    have h2 := (hd.differentiable one_ne_zero x).hasFDerivAt
    beta_reduce
    rw [← h3]
    exact (h2.clm_apply h1).sub (((traceL V).hasFDerivAt.comp x h2).smul h1)
  · have h4 : LinearMap.trace ℝ V (((traceL V) ∘L fderiv ℝ (fderiv ℝ v) x).smulRight (v x) :
        V →L[ℝ] V) = traceL V (fderiv ℝ (fderiv ℝ v) x (v x)) :=
      LinearMap.trace_smulRight (((traceL V) ∘L fderiv ℝ (fderiv ℝ v) x : V →L[ℝ] ℝ) :
        V →ₗ[ℝ] ℝ) (v x)
    change traceL V (_ - _) = _
    rw [map_sub, map_add, map_add, map_smul]
    change _ + _ - (_ + LinearMap.trace ℝ V (((traceL V) ∘L fderiv ℝ (fderiv ℝ v) x).smulRight
      (v x) : V →L[ℝ] V)) = _
    rw [h4, smul_eq_mul, sq]
    have h5 : ∀ r s t : ℝ, r + s - (t * t + s) = r - t * t := fun r s t => by ring
    exact h5 _ _ _

variable [BorelSpace V] [μ.IsAddHaarMeasure]

omit [Fintype κ] in
/-- **The integrals of `tr((∇ v)²)` and of `(div v)²` are equal** for a continuous displacement that
vanishes on the boundary. -/
theorem korn_null_lagrangian (hb : IsConformingMesh b 𝓑) (hv : IsVelocity b 𝓑 v)
    (hv2 : ∀ K, ContDiff ℝ 2 (v K)) :
    ∑ K, μ.real (convexHull ℝ (Set.range (b K))) * simplexAverage (b K)
      (fun x => LinearMap.trace ℝ V (fderiv ℝ (v K) x ∘L fderiv ℝ (v K) x : V →L[ℝ] V)) =
    ∑ K, μ.real (convexHull ℝ (Set.range (b K))) * simplexAverage (b K)
      fun x => LinearMap.trace ℝ V (fderiv ℝ (v K) x) ^ 2 := by
  choose W hWc hW using fun K => hasFDerivAt_korn_flux (hv2 K)
  have h1 := sum_divergence_eq_zero μ hb (fun K x _ => (hW K x).1.hasFDerivWithinAt)
    (fun K => (hWc K).continuousOn) (fun K L i j h => simplexAverage_congr fun x hx => ?_)
    (fun K i h => (simplexAverage_congr fun x hx => ?_).trans (simplexAverage_const _ (0 : ℝ)))
  · rw [← sub_eq_zero, ← sum_sub_distrib, ← h1]
    refine sum_congr rfl fun K _ => ?_
    have h2 : Continuous (fderiv ℝ (v K)) := (hv.contDiff K).continuous_fderiv one_ne_zero
    have h3 : Continuous fun x => LinearMap.trace ℝ V
        (fderiv ℝ (v K) x ∘L fderiv ℝ (v K) x : V →L[ℝ] V) :=
      (traceL V).continuous.comp (h2.clm_comp h2)
    have h4 : Continuous fun x => LinearMap.trace ℝ V (fderiv ℝ (v K) x) ^ 2 :=
      ((traceL V).continuous.comp h2).fun_pow 2
    rw [← mul_sub, ← simplexAverage_sub h3.continuousOn h4.continuousOn]
    refine congrArg _ (simplexAverage_congr fun x _ => ?_)
    exact (hW K x).2.symm
  · -- two simplices with a common face
    have h2 := fderiv_eq_of_eq_zero_on_face (b K) i
      (((hv.contDiff L).differentiable one_ne_zero x).hasFDerivAt.sub
        ((hv.contDiff K).differentiable one_ne_zero x).hasFDerivAt) hx
      fun y hy => sub_eq_zero.2 (hv.trace_eq K L i j h y hy).symm
    have h3 := coord_linear_flux_eq_zero ((b K).coord i).linear _ h2 (v K x)
    have h4 : LinearMap.trace ℝ V (fderiv ℝ (v L) x - fderiv ℝ (v K) x : V →L[ℝ] V) =
        traceL V (fderiv ℝ (v L) x) - traceL V (fderiv ℝ (v K) x) := map_sub (traceL V) _ _
    rw [← hv.trace_eq K L i j h x hx, ← sub_eq_zero, ← map_sub, ← h3, h4]
    congr 1
    change _ = fderiv ℝ (v L) x (v K x) - fderiv ℝ (v K) x (v K x) - _
    module
  · rw [hv.trace_eq_zero K i h x hx, map_zero, smul_zero, sub_zero, map_zero]

/-- **Korn's identity**: `‖∇ v‖² + ‖div v‖² = 2 ‖ε(v)‖²`. -/
theorem korn_identity (hb : IsConformingMesh b 𝓑) (hv : IsVelocity b 𝓑 v)
    (hv2 : ∀ K, ContDiff ℝ 2 (v K)) :
    gradNorm μ b o (fun K => fderiv ℝ (v K)) ^ 2 +
        meshNorm μ b (fun K x => LinearMap.trace ℝ V (fderiv ℝ (v K) x)) ^ 2 =
      2 * strainNorm μ b o (fun K => fderiv ℝ (v K)) ^ 2 := by
  rw [strainNorm, gradNorm_sq, gradNorm_sq, meshNorm_sq, ← korn_null_lagrangian hb hv hv2,
    ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun K _ => ?_
  have h2 : Continuous (fderiv ℝ (v K)) := (hv.contDiff K).continuous_fderiv one_ne_zero
  have h3 : Continuous fun x => LinearMap.trace ℝ V
      (fderiv ℝ (v K) x ∘L fderiv ℝ (v K) x : V →L[ℝ] V) :=
    (traceL V).continuous.comp (h2.clm_comp h2)
  have h4 : Continuous fun x => ∑ k, ‖fderiv ℝ (v K) x (o k)‖ ^ 2 :=
    continuous_finsetSum _ fun k _ => (h2.clm_apply continuous_const).norm.fun_pow 2
  rw [← mul_add, mul_left_comm, ← simplexAverage_add h4.continuousOn h3.continuousOn,
    ← smul_eq_mul (2 : ℝ), ← simplexAverage_smul]
  refine congrArg _ (simplexAverage_congr fun x _ => ?_)
  have h5 := two_mul_frob_symPart o (fderiv ℝ (v K) x)
  rw [frob_self, frob_self] at h5
  exact h5.symm

/-- **Korn's inequality** with constant `√2`, for displacements that are zero on the boundary. -/
theorem korn (hb : IsConformingMesh b 𝓑) (hv : IsVelocity b 𝓑 v) (hv2 : ∀ K, ContDiff ℝ 2 (v K)) :
    gradNorm μ b o (fun K => fderiv ℝ (v K)) ≤
      √2 * strainNorm μ b o fun K => fderiv ℝ (v K) := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [mul_pow, Real.sq_sqrt zero_le_two, ← korn_identity hb hv hv2]
  exact le_add_of_nonneg_right (sq_nonneg _)

end Mesh

end NumericalAnalysis
