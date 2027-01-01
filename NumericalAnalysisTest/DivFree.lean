/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FiniteElement.Bubble
public import NumericalAnalysisTest.Elasticity
public import NumericalAnalysisTest.MeshFixtures

/-!
# Displacements without divergence

If `Ω` is skew-symmetric, the field `Ω ∇(g²)` has zero divergence, and it is zero where `g` is zero.
On one and on two simplices `g` is a product of coordinates that is zero on the boundary.
-/

@[expose] public section

open Finset
open scoped InnerProductSpace

namespace NumericalAnalysis.Test

attribute [-simp] AffineBasis.linear_eq_sumCoords

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- **The field `Ω ∇(g²)`**. -/
noncomputable def curlSq (Ω : V →L[ℝ] V) (g : V → ℝ) (x : V) : V :=
  Ω (gradient (fun x => g x ^ 2) x)

variable {Ω : V →L[ℝ] V} {g : V → ℝ}

theorem contDiff_curlSq {m : ℕ} (hg : ContDiff ℝ (m + 1) g) : ContDiff ℝ m (curlSq Ω g) :=
  Ω.contDiff.comp ((InnerProductSpace.toDual ℝ V).symm.contDiff.comp
    ((hg.pow 2).fderiv_right le_rfl))

theorem curlSq_eq_zero (hg : ContDiff ℝ 1 g) {x : V} (hx : g x = 0) : curlSq Ω g x = 0 := by
  have h : fderiv ℝ (fun x => g x ^ 2) x = 0 := by
    have h1 := ((hg.differentiable one_ne_zero x).hasFDerivAt.pow 2).fderiv
    rw [h1, hx]
    simp
  rw [curlSq, gradient, h, map_zero, map_zero]

/-- The trace of a skew-symmetric map times a symmetric one is zero. -/
theorem trace_skew_comp_symm {H : V →L[ℝ] V} (hΩ : ContinuousLinearMap.adjoint Ω = -Ω)
    (hH : ∀ v w, ⟪H v, w⟫_ℝ = ⟪v, H w⟫_ℝ) :
    LinearMap.trace ℝ V (Ω ∘L H : V →L[ℝ] V) = 0 := by
  let e := stdOrthonormalBasis ℝ V
  have h1 : LinearMap.trace ℝ V (Ω ∘L H : V →L[ℝ] V) =
      -LinearMap.trace ℝ V (H ∘L Ω : V →L[ℝ] V) := by
    rw [LinearMap.trace_eq_sum_inner _ e, LinearMap.trace_eq_sum_inner _ e, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    change ⟪e i, Ω (H (e i))⟫_ℝ = -⟪e i, H (Ω (e i))⟫_ℝ
    rw [← ContinuousLinearMap.adjoint_inner_left, hΩ, neg_apply, inner_neg_left, ← hH,
      real_inner_comm]
  have h2 : LinearMap.trace ℝ V (H ∘L Ω : V →L[ℝ] V) =
      LinearMap.trace ℝ V (Ω ∘L H : V →L[ℝ] V) :=
    LinearMap.trace_mul_comm ℝ (H : V →ₗ[ℝ] V) (Ω : V →ₗ[ℝ] V)
  rw [h2] at h1
  linarith

/-- **The divergence is zero**. -/
theorem trace_fderiv_curlSq (hΩ : ContinuousLinearMap.adjoint Ω = -Ω) (hg : ContDiff ℝ 2 g)
    (x : V) : LinearMap.trace ℝ V (fderiv ℝ (curlSq Ω g) x) = 0 := by
  set f : V → ℝ := fun x => g x ^ 2
  have hf : ContDiff ℝ 2 f := hg.pow 2
  have h1 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
    ((hf.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero x).hasFDerivAt
  let J : (V →L[ℝ] ℝ) →L[ℝ] V :=
    LinearMap.toContinuousLinearMap
      { toFun := (InnerProductSpace.toDual ℝ V).symm
        map_add' := map_add _
        map_smul' := fun r ℓ => by rw [map_smulₛₗ]; rfl }
  let H : V →L[ℝ] V := J ∘L fderiv ℝ (fderiv ℝ f) x
  have h2 : HasFDerivAt (curlSq Ω g) (Ω ∘L H) x :=
    Ω.hasFDerivAt.comp x (J.hasFDerivAt.comp x h1)
  have hJ (ℓ : V →L[ℝ] ℝ) (w : V) : ⟪J ℓ, w⟫_ℝ = ℓ w :=
    InnerProductSpace.toDual_symm_apply
  rw [h2.fderiv]
  refine trace_skew_comp_symm hΩ fun v w => ?_
  have h3 : ⟪H v, w⟫_ℝ = fderiv ℝ (fderiv ℝ f) x v w := hJ _ _
  have h4 : ⟪v, H w⟫_ℝ = fderiv ℝ (fderiv ℝ f) x w v := (real_inner_comm _ _).trans (hJ _ _)
  rw [h3, h4]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq v w

/-- **A displacement without divergence**, zero on the boundary. -/
structure IsDivFree (𝓑 : Set (Set V)) (u : V → V) : Prop where
  contDiff : ContDiff ℝ 2 u
  eq_zero : ∀ F ∈ 𝓑, ∀ x ∈ convexHull ℝ F, u x = 0
  trace_eq : ∀ x, LinearMap.trace ℝ V (fderiv ℝ u x) = 0

/-- The bubble is smooth. -/
theorem contDiff_bubble' (c : AffineBasis (Fin (n + 2)) ℝ V) {k : WithTop ℕ∞} :
    ContDiff ℝ k (NumericalAnalysis.bubble c) :=
  contDiff_prod fun i _ => contDiff_affineMap (c.coord i)

/-- **The field on one simplex**. -/
theorem isDivFree_oneMesh (c : AffineBasis (Fin (n + 2)) ℝ V)
    (hΩ : ContinuousLinearMap.adjoint Ω = -Ω) :
    IsDivFree (oneBoundary c) (curlSq Ω (NumericalAnalysis.bubble c)) where
  contDiff := contDiff_curlSq (m := 2) (contDiff_bubble' c)
  eq_zero := by
    rintro _ ⟨i, rfl⟩ x hx
    have h : c.coord i x = 0 := coord_eq_zero_of_mem_meshFace (b := oneMesh c) (K := ()) hx
    exact curlSq_eq_zero (contDiff_bubble' c) (NumericalAnalysis.bubble_eq_zero h)
  trace_eq x := trace_fderiv_curlSq hΩ (contDiff_bubble' c) x

/-- The product of the coordinates that vanish on the boundary of two simplices. -/
noncomputable def twoBubble (c : AffineBasis (Fin (n + 2)) ℝ V) (x : V) : ℝ :=
  ∏ i ∈ univ.erase 0, c.coord i x * (mirror c).coord i x

theorem contDiff_twoBubble (c : AffineBasis (Fin (n + 2)) ℝ V) {k : WithTop ℕ∞} :
    ContDiff ℝ k (twoBubble c) :=
  contDiff_prod fun i _ =>
    (contDiff_affineMap (c.coord i)).mul (contDiff_affineMap ((mirror c).coord i))

theorem isDivFree_twoMesh (c : AffineBasis (Fin (n + 2)) ℝ V)
    (hΩ : ContinuousLinearMap.adjoint Ω = -Ω) :
    IsDivFree (twoBoundary c) (curlSq Ω (twoBubble c)) where
  contDiff := contDiff_curlSq (m := 2) (contDiff_twoBubble c)
  eq_zero := by
    rintro _ ⟨K, i, hi, rfl⟩ x hx
    refine curlSq_eq_zero (contDiff_twoBubble c) (prod_eq_zero (mem_erase.2 ⟨hi, mem_univ i⟩) ?_)
    have h := coord_eq_zero_of_mem_meshFace hx
    cases K
    · rw [show c.coord i x = 0 from h, zero_mul]
    · rw [show (mirror c).coord i x = 0 from h, mul_zero]
  trace_eq := trace_fderiv_curlSq hΩ (contDiff_twoBubble c)

/-- **One force for every `l`**: the stress of a displacement without divergence does not depend
on `l`. -/
theorem IsDivFree.exists_isElasticSolution {𝒯 κ : Type*} [Fintype κ]
    {𝓑 : Set (Set V)} {u : V → V} (hu : IsDivFree 𝓑 u) (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V)
    (o : OrthonormalBasis κ ℝ V) (G : ℝ) :
    ∃ f s s', ∀ l, IsElasticSolution b 𝓑 ∅ o G l f u (fun _ => fderiv ℝ u) s s' := by
  obtain ⟨f, s, s', h⟩ := Test.exists_isElasticSolution b o G 0 hu.contDiff hu.eq_zero
  refine ⟨f, s, s', fun l => ⟨h.displacement, h.eq_zero, ?_⟩⟩
  have h1 : (fun (_ : 𝒯) x => hooke G l (fderiv ℝ u x)) =
      fun (_ : 𝒯) x => hooke G 0 (fderiv ℝ u x) := by
    funext _ x
    rw [hooke, hooke, hu.trace_eq, mul_zero, mul_zero]
  rw [h1]
  exact h.equilibrium

end NumericalAnalysis.Test
