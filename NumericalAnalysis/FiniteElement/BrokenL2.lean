/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FiniteElement.QuasiInterpolation

/-!
# Piecewise continuous functions on a mesh, with the product of `L²`

The families of functions that are continuous on each simplex, with one function for each simplex,
are a space with a semidefinite inner product: the integral on the mesh. It is not a norm, because
the functions are also defined outside of their simplex. With this space the abstract theorems of
the folder `Variational` apply to finite elements without Sobolev spaces.

## Main results

* `BrokenL2`: the space, with its inner product.
* `BrokenL2.inner_def`, `BrokenL2.norm_sq_eq`: product and norm as sums on the mesh.
* `BrokenL2.integral`: the integral, as a linear form.
* `BrokenL2.mul`: multiplication by a family of linear maps, as gradients and coefficients need.
-/

@[expose] public section

open Finset MeasureTheory
open scoped InnerProductSpace

namespace NumericalAnalysis

variable {n : ℕ} {𝒯 V E F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The families of functions, each one continuous on its simplex. -/
def brokenContinuous (b : 𝒯 → AffineBasis (Fin (n + 1)) ℝ V) (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] : Submodule ℝ (𝒯 → V → E) where
  carrier := {f | ∀ K, ContinuousOn (f K) (convexHull ℝ (Set.range (b K)))}
  add_mem' hf hg K := (hf K).add (hg K)
  zero_mem' _ := continuousOn_const
  smul_mem' c _ hf K := (hf K).const_smul c

/-- **The piecewise continuous functions** with the product of `L²(μ)` on the mesh. -/
def BrokenL2 (_μ : Measure V) (b : 𝒯 → AffineBasis (Fin (n + 1)) ℝ V) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] : Type _ :=
  brokenContinuous b E

namespace BrokenL2

variable {μ : Measure V} {b : 𝒯 → AffineBasis (Fin (n + 1)) ℝ V}

instance : AddCommGroup (BrokenL2 μ b E) := inferInstanceAs (AddCommGroup (brokenContinuous b E))

instance : Module ℝ (BrokenL2 μ b E) := inferInstanceAs (Module ℝ (brokenContinuous b E))

/-- The product of `L²` satisfies the axioms of a semidefinite inner product. -/
@[instance_reducible]
noncomputable def core [Fintype 𝒯] : PreInnerProductSpace.Core ℝ (BrokenL2 μ b E) where
  inner f g := ∑ K, μ.real (convexHull ℝ (Set.range (b K))) *
    simplexAverage (b K) fun x => ⟪f.val K x, g.val K x⟫_ℝ
  conj_inner_symm f g := by simp only [real_inner_comm, conj_trivial]
  re_inner_nonneg f := sum_nonneg fun K _ => mul_nonneg measureReal_nonneg
    (smul_nonneg (by positivity) (integral_nonneg fun _ => real_inner_self_nonneg))
  add_left f g k := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun K _ => ?_
    rw [← mul_add, ← simplexAverage_add ((f.property K).inner (𝕜 := ℝ) (k.property K))
      ((g.property K).inner (𝕜 := ℝ) (k.property K))]
    refine congrArg _ (simplexAverage_congr fun x _ => ?_)
    exact inner_add_left (f.val K x) (g.val K x) (k.val K x)
  smul_left f g r := by
    rw [mul_sum]
    refine sum_congr rfl fun K _ => ?_
    rw [mul_left_comm, conj_trivial, ← smul_eq_mul r, ← simplexAverage_smul]
    refine congrArg _ (simplexAverage_congr fun x _ => ?_)
    exact real_inner_smul_left (f.val K x) (g.val K x) r

variable [Fintype 𝒯]

noncomputable instance : SeminormedAddCommGroup (BrokenL2 μ b E) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ) (c := core)

noncomputable instance : InnerProductSpace ℝ (BrokenL2 μ b E) := InnerProductSpace.ofCore core

theorem inner_def (f g : BrokenL2 μ b E) :
    ⟪f, g⟫_ℝ = ∑ K, μ.real (convexHull ℝ (Set.range (b K))) *
      simplexAverage (b K) fun x => ⟪f.val K x, g.val K x⟫_ℝ := rfl

theorem norm_sq_eq (f : BrokenL2 μ b E) :
    ‖f‖ ^ 2 = ∑ K, μ.real (convexHull ℝ (Set.range (b K))) *
      simplexAverage (b K) fun x => ‖f.val K x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_def]
  simp only [real_inner_self_eq_norm_sq]

/-- The integral on the mesh. -/
noncomputable def integral (μ : Measure V) : brokenContinuous b ℝ →ₗ[ℝ] ℝ where
  toFun f := ∑ K, μ.real (convexHull ℝ (Set.range (b K))) * simplexAverage (b K) (f.val K)
  map_add' f g := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun K _ => ?_
    rw [← mul_add, ← simplexAverage_add (f.property K) (g.property K)]
    rfl
  map_smul' r f := by
    rw [smul_eq_mul, mul_sum]
    refine sum_congr rfl fun K _ => ?_
    rw [RingHom.id_apply, mul_left_comm, ← smul_eq_mul r, ← simplexAverage_smul]
    rfl

/-- The pointwise product of two functions. -/
noncomputable def pointwiseInner (f g : BrokenL2 μ b E) : brokenContinuous b ℝ :=
  ⟨fun K x => ⟪f.val K x, g.val K x⟫_ℝ, fun K =>
    (f.property K).inner (𝕜 := ℝ) (g.property K)⟩

theorem inner_eq_integral (f g : BrokenL2 μ b E) :
    ⟪f, g⟫_ℝ = integral μ (pointwiseInner f g) := rfl

theorem integral_congr {f g : brokenContinuous b ℝ}
    (h : ∀ K, ∀ x ∈ convexHull ℝ (Set.range (b K)), f.val K x = g.val K x) :
    integral μ f = integral μ g :=
  sum_congr rfl fun K _ => congrArg _ (simplexAverage_congr (h K))

/-- **Multiplication** by a family of linear maps, continuous on each simplex. -/
def mul (μ : Measure V) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (A : 𝒯 → V → G →L[ℝ] F) (hA : ∀ K, ContinuousOn (A K) (convexHull ℝ (Set.range (b K)))) :
    brokenContinuous b G →ₗ[ℝ] BrokenL2 μ b F where
  toFun f := ⟨fun K x => A K x (f.val K x), fun K => (hA K).clm_apply (f.property K)⟩
  map_add' f g := Subtype.ext (funext fun K => funext fun x =>
    map_add (A K x) (f.val K x) (g.val K x))
  map_smul' r f := Subtype.ext (funext fun K => funext fun x => map_smul (A K x) r (f.val K x))

/-- Comparison of the norms, from the comparison at every point. -/
theorem norm_sq_le {f : BrokenL2 μ b E} {g : BrokenL2 μ b F} {C : ℝ}
    (h : ∀ K, ∀ x ∈ convexHull ℝ (Set.range (b K)), C * ‖f.val K x‖ ^ 2 ≤ ‖g.val K x‖ ^ 2) :
    C * ‖f‖ ^ 2 ≤ ‖g‖ ^ 2 := by
  rw [norm_sq_eq, norm_sq_eq, mul_sum]
  refine sum_le_sum fun K _ => ?_
  rw [mul_left_comm, ← smul_eq_mul C, ← simplexAverage_smul]
  exact mul_le_mul_of_nonneg_left (simplexAverage_mono (((f.property K).norm.pow 2).const_smul C)
    ((g.property K).norm.pow 2) (h K)) measureReal_nonneg

/-- **The norm is definite on the simplices**: a function of norm zero is zero on each one. -/
theorem eq_zero_of_norm_eq_zero (hμ : ∀ K, 0 < μ.real (convexHull ℝ (Set.range (b K))))
    {f : BrokenL2 μ b E} (h : ‖f‖ = 0) (K : 𝒯) {x : V} (hx : x ∈ convexHull ℝ (Set.range (b K))) :
    f.val K x = 0 := by
  have h1 := norm_sq_eq f
  rw [h, zero_pow two_ne_zero] at h1
  have h2 := (sum_eq_zero_iff_of_nonneg fun K _ => mul_nonneg measureReal_nonneg
    (smul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _))).1 h1.symm K (mem_univ K)
  have h3 := eq_zero_of_simplexAverage_eq_zero ((f.property K).norm.pow 2)
    (fun _ _ => sq_nonneg _) ((mul_eq_zero.1 h2).resolve_left (hμ K).ne') hx
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3)

end BrokenL2

end NumericalAnalysis
