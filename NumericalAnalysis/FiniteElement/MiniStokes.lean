/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FiniteElement.Bubble
public import NumericalAnalysis.FiniteElement.MeshIntegration

/-!
# The MINI element for the Stokes problem

The velocity is continuous, affine plus a multiple of the bubble on each simplex; the pressure is
continuous and affine on each simplex. On a regular conforming mesh the quasi-interpolation,
corrected in the averages, is a Fortin operator.

## Main results

* `isMiniFamily_miniInterp`: conformity of the interpolant.
* `mini_fortin`: **the Fortin operator**, with constant `miniStability`.
* `mini_inf_sup`: **the discrete inf-sup condition**.
-/

@[expose] public section

open Finset MeasureTheory

namespace NumericalAnalysis

variable {n : ℕ} {𝒯 V κ : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The field of the MINI element on the simplex `K`. -/
noncomputable def miniMeshField (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) (g : 𝒯 → V →ᵃ[ℝ] V)
    (e : 𝒯 → V) (K : 𝒯) (x : V) : V :=
  g K x + bubble (b K) x • e K

/-- **The velocities of the MINI element**, zero on the faces in `𝓑`: the fields are equal on the
common faces. -/
structure IsMiniFamily (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) (𝓑 : Set (Set V))
    (g : 𝒯 → V →ᵃ[ℝ] V) (e : 𝒯 → V) : Prop where
  trace_eq : ∀ K L i j, meshFace b K i = meshFace b L j →
    ∀ x ∈ convexHull ℝ (meshFace b K i), miniMeshField b g e K x = miniMeshField b g e L x
  trace_eq_zero : ∀ K i, meshFace b K i ∈ 𝓑 →
    ∀ x ∈ convexHull ℝ (meshFace b K i), miniMeshField b g e K x = 0

/-- **The pressures of the MINI element**: affine functions that are equal on the common faces. -/
def IsContinuousFamily (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) (q : 𝒯 → V →ᵃ[ℝ] ℝ) : Prop :=
  ∀ K L i j, meshFace b K i = meshFace b L j →
    ∀ x ∈ convexHull ℝ (meshFace b K i), q K x = q L x

/-- The coefficient of the bubble that corrects the average of the quasi-interpolant. -/
noncomputable def miniInterpCoeff (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) (Γ : Set V) (σ : V → 𝒯)
    (u : V → V) (K : 𝒯) : V :=
  (simplexAverage (b K) (bubble (b K)))⁻¹ •
    simplexAverage (b K) fun x => u x - quasiInterp b Γ σ u K x

variable {b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V} {u : V → V} {u' : 𝒯 → V → V →L[ℝ] V}
  {Γ : Set V} {σ : V → 𝒯}

theorem miniMeshField_eq_of_mem_face {g : 𝒯 → V →ᵃ[ℝ] V} {e : 𝒯 → V} {K : 𝒯} {i : Fin (n + 2)}
    {x : V} (hx : x ∈ convexHull ℝ (meshFace b K i)) : miniMeshField b g e K x = g K x := by
  rw [miniMeshField, bubble_eq_zero (coord_eq_zero_of_mem_meshFace hx), zero_smul, add_zero]

/-- **Conformity of the interpolant.** -/
theorem isMiniFamily_miniInterp {𝓑 : Set (Set V)} (σ : V → 𝒯) (u : V → V) :
    IsMiniFamily b 𝓑 (quasiInterp b (⋃₀ 𝓑) σ u) (miniInterpCoeff b (⋃₀ 𝓑) σ u) where
  trace_eq K L i j h x hx := by
    rw [miniMeshField_eq_of_mem_face hx, miniMeshField_eq_of_mem_face (h ▸ hx),
      quasiInterp_eq_of_face_eq h hx]
  trace_eq_zero K i h x hx := by
    rw [miniMeshField_eq_of_mem_face hx, quasiInterp_eq_zero_of_mem h hx]

theorem miniMeshField_miniInterp (K : 𝒯) :
    miniMeshField b (quasiInterp b Γ σ u) (miniInterpCoeff b Γ σ u) K = fun x =>
      quasiInterp b Γ σ u K x +
        miniCorrection (b K) (fun x => u x - quasiInterp b Γ σ u K x) x := by
  ext x
  rw [miniMeshField, miniInterpCoeff, miniCorrection, smul_smul, div_eq_mul_inv]

theorem contDiff_miniMeshField {m : WithTop ℕ∞} (g : 𝒯 → V →ᵃ[ℝ] V) (e : 𝒯 → V) (K : 𝒯) :
    ContDiff ℝ m (miniMeshField b g e K) := by
  have := (b K).finiteDimensional
  exact (contDiff_affineMap (g K)).add
    ((contDiff_prod fun i _ => contDiff_affineMap ((b K).coord i)).smul contDiff_const)

variable [Fintype 𝒯] [Fintype κ] [MeasurableSpace V] [BorelSpace V] {μ : Measure V}
  [μ.IsAddHaarMeasure] {o : OrthonormalBasis κ ℝ V} {h : 𝒯 → ℝ} {N : ℕ} {ρ γ : ℝ}
  {𝓑 : Set (Set V)}

/-- The constant of the Fortin operator of the MINI element, in dimension `d = n + 1`. -/
noncomputable def miniStability (n N : ℕ) (ρ γ : ℝ) : ℝ :=
  2 * quasiInterpStability n N ρ γ + 2 * miniConstant n * quasiInterpError n N ρ γ

/-- **The interpolant preserves the divergence** against the continuous affine pressures. -/
theorem mini_divergence (hb : IsConformingMesh b 𝓑) (hu : IsPiecewiseC1 b u u')
    (hu0 : ∀ F ∈ 𝓑, ∀ x ∈ convexHull ℝ F, u x = 0) {q : 𝒯 → V →ᵃ[ℝ] ℝ}
    (hq : IsContinuousFamily b q) :
    ∑ K, μ.real (convexHull ℝ (Set.range (b K))) * simplexAverage (b K) (fun x => q K x *
        LinearMap.trace ℝ V (fderiv ℝ (miniMeshField b (quasiInterp b (⋃₀ 𝓑) σ u)
          (miniInterpCoeff b (⋃₀ 𝓑) σ u) K) x)) =
      ∑ K, μ.real (convexHull ℝ (Set.range (b K))) *
        simplexAverage (b K) fun x => q K x * LinearMap.trace ℝ V (u' K x) := by
  set v := miniMeshField b (quasiInterp b (⋃₀ 𝓑) σ u) (miniInterpCoeff b (⋃₀ 𝓑) σ u)
  have hM : IsMiniFamily b 𝓑 (quasiInterp b (⋃₀ 𝓑) σ u) (miniInterpCoeff b (⋃₀ 𝓑) σ u) :=
    isMiniFamily_miniInterp σ u
  have hv : ∀ K, ContDiff ℝ 1 (v K) := contDiff_miniMeshField _ _
  have hvc : ∀ K, ContinuousOn (fderiv ℝ (v K)) (convexHull ℝ (Set.range (b K))) := fun K =>
    ((hv K).continuous_fderiv one_ne_zero).continuousOn
  have hfin : ∀ K : 𝒯, FiniteDimensional ℝ V := fun K => (b K).finiteDimensional
  -- the difference is orthogonal to the gradients
  have h1 := sum_integral_mul_divergence μ hb (v := fun K x => u x - v K x)
    (v' := fun K x => u' K x - fderiv ℝ (v K) x)
    (fun K x hx => (hu.hasFDerivWithinAt K x hx).sub
      ((hv K).differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt)
    (fun K => (hu.continuousOn K).sub (hvc K)) (q := fun K => q K)
    (q' := fun K _ => have := hfin K; (q K).linear.toContinuousLinearMap)
    (fun K x _ => by
      have := hfin K
      have h2 : (q K : V → ℝ) = fun x => (q K).linear.toContinuousLinearMap x + q K 0 :=
        (q K).decomp
      rw [h2]
      exact ((ContinuousLinearMap.hasFDerivAt _).add_const _).hasFDerivWithinAt)
    (fun K => continuousOn_const)
    (fun K L i j hF x hx => ⟨congrArg (u x - ·) (hM.trace_eq K L i j hF x hx),
      hq K L i j hF x hx⟩)
    fun K i hF x hx => sub_eq_zero.2 ((hu0 _ hF x hx).trans (hM.trace_eq_zero K i hF x hx).symm)
  have h3 : ∀ K, simplexAverage (b K) (fun x => (have := hfin K;
      (q K).linear.toContinuousLinearMap) (u x - v K x)) = 0 := fun K => by
    have := hfin K
    have := FiniteDimensional.completeSpace ℝ V
    have h4 : ContinuousOn (fun x => u x - quasiInterp b (⋃₀ 𝓑) σ u K x)
        (convexHull ℝ (Set.range (b K))) :=
      ContinuousOn.sub (fun x hx => (hu.hasFDerivWithinAt K x hx).continuousWithinAt)
        (quasiInterp b (⋃₀ 𝓑) σ u K).continuous_of_finiteDimensional.continuousOn
    have h5 := simplexAverage_clm_miniCorrection (b := b K)
      (q K).linear.toContinuousLinearMap h4
    simp only [v, miniMeshField_miniInterp, ← sub_sub]
    exact h5
  simp only [h3, mul_zero, sum_const_zero, neg_zero] at h1
  rw [eq_comm, ← sub_eq_zero, ← sum_sub_distrib, ← h1]
  refine sum_congr rfl fun K _ => ?_
  have := hfin K
  have h6 : ∀ {A : V → V →L[ℝ] V}, ContinuousOn A (convexHull ℝ (Set.range (b K))) →
      ContinuousOn (fun x => q K x * LinearMap.trace ℝ V (A x)) (convexHull ℝ (Set.range (b K))) :=
    fun hA => by
      refine (q K).continuous_of_finiteDimensional.continuousOn.fun_mul ?_
      simp only [trace_eq_sum_coord (b K) 0]
      exact continuousOn_finsetSum _ fun i _ =>
        ((b K).coord i).linear.continuous_of_finiteDimensional.comp_continuousOn
          (hA.clm_apply continuousOn_const)
  rw [← mul_sub, ← simplexAverage_sub (h6 (hu.continuousOn K)) (h6 (hvc K))]
  congr 2
  ext x
  rw [ContinuousLinearMap.toLinearMap_sub, map_sub, mul_sub]

omit [BorelSpace V] [μ.IsAddHaarMeasure] in
/-- **The interpolant is stable** in the energy norm. -/
theorem mini_fortin (hr : IsRegularMesh b o (fun K => μ.real (convexHull ℝ (Set.range (b K)))) h N
      ρ γ) (hu : IsPiecewiseC1 b u u') (hm : IsNodal b Γ σ u) :
    ∑ K, μ.real (convexHull ℝ (Set.range (b K))) * ∑ k, simplexAverage (b K) (fun x => ‖lineDeriv ℝ
        (miniMeshField b (quasiInterp b Γ σ u) (miniInterpCoeff b Γ σ u) K) x (o k)‖ ^ 2) ≤
      miniStability n N ρ γ * ∑ K, μ.real (convexHull ℝ (Set.range (b K))) *
        simplexAverage (b K) fun x => ‖u' K x‖ ^ 2 := by
  rcases isEmpty_or_nonempty 𝒯 with h𝒯 | ⟨⟨K₀⟩⟩
  · simp
  have := (b K₀).finiteDimensional
  have := FiniteDimensional.completeSpace ℝ V
  set P := quasiInterp b Γ σ u
  set ω : 𝒯 → ℝ := fun K => μ.real (convexHull ℝ (Set.range (b K)))
  set D := ∑ K, ω K * simplexAverage (b K) fun x => ‖u' K x‖ ^ 2
  have hrc : ∀ K, ContinuousOn (fun x => u x - P K x) (convexHull ℝ (Set.range (b K))) := fun K =>
    ContinuousOn.sub (fun x hx => (hu.hasFDerivWithinAt K x hx).continuousWithinAt)
      (P K).continuous_of_finiteDimensional.continuousOn
  have hT := sum_quasiInterp_linear_sq_le hr hu hm
  have hE := sum_quasiInterp_error_sq_le hr hu hm
  have hR := sum_miniCorrection_energy_le (b := b) o hr.volume_nonneg
    (r := fun K x => u x - P K x) hrc (c := 1) (A := quasiInterpError n N ρ γ * D) (by
      rw [one_pow, one_mul]
      refine le_of_eq_of_le (sum_congr rfl fun K _ => ?_) hE
      rw [sum_comm])
  have key : ∀ K, ∑ k, simplexAverage (b K) (fun x => ‖lineDeriv ℝ
      (miniMeshField b P (miniInterpCoeff b Γ σ u) K) x (o k)‖ ^ 2) ≤
      2 * ∑ k, ‖(P K).linear (o k)‖ ^ 2 + 2 * ∑ k, simplexAverage (b K) fun x =>
        ‖lineDeriv ℝ (miniCorrection (b K) fun x => u x - P K x) x (o k)‖ ^ 2 := fun K => by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun k _ => ?_
    set R := miniCorrection (b K) fun x => u x - P K x
    have h1 : ∀ x, lineDeriv ℝ (miniMeshField b P (miniInterpCoeff b Γ σ u) K) x (o k) =
        (P K).linear (o k) + lineDeriv ℝ R x (o k) := fun x => by
      have h2 := hasLineDerivAt_miniCorrection (b := b K) (fun x => u x - P K x) x (o k)
      have h3 : HasLineDerivAt ℝ (P K) ((P K).linear (o k)) x (o k) := by
        have h4 : (P K : V → V) = fun x => (P K).linear.toContinuousLinearMap x + P K 0 :=
          (P K).decomp
        rw [h4]
        exact ((ContinuousLinearMap.hasFDerivAt _).add_const _).hasLineDerivAt (o k)
      have h5 : HasLineDerivAt ℝ (fun x => P K x + R x)
          ((P K).linear (o k) + lineDeriv ℝ R x (o k)) x (o k) :=
        HasDerivAt.add h3 h2.lineDifferentiableAt.hasLineDerivAt
      rw [miniMeshField_miniInterp, h5.lineDeriv]
    have h2 : Continuous fun x => lineDeriv ℝ R x (o k) := by
      have h3 : (fun x => lineDeriv ℝ R x (o k)) = _ := funext fun x =>
        (hasLineDerivAt_miniCorrection (b := b K) (fun x => u x - P K x) x (o k)).lineDeriv
      rw [h3]
      exact ((continuous_finsetSum _ fun i _ => continuous_const.mul
        (continuous_finsetProd _ fun j _ =>
          ((b K).coord j).continuous_of_finiteDimensional)).div_const _).smul continuous_const
    simp only [h1]
    refine (simplexAverage_norm_add_sq_le (f := fun _ => (P K).linear (o k)) continuousOn_const
      h2.continuousOn).trans_eq ?_
    rw [simplexAverage_const]
  refine (sum_le_sum fun K _ => mul_le_mul_of_nonneg_left (key K) (hr.volume_nonneg K)).trans ?_
  simp only [mul_add, mul_left_comm (ω _) (2 : ℝ)]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, miniStability]
  rw [one_pow, one_mul] at hR
  linarith

/-- **The discrete inf-sup condition** for the MINI element. Let `q` be a pressure, and let `u`
vanish on the boundary faces `𝓑`, with `(q, div u) = ‖q‖²` and `β² |u|₁² ≤ ‖q‖²`. Then there is a
discrete velocity `v` with `(q, div v) = ‖q‖²` and `β² |v|₁² ≤ C ‖q‖²`, where `C` depends only on
the dimension and on the regularity of the mesh. -/
theorem mini_inf_sup (hb : IsConformingMesh b 𝓑)
    (hr : IsRegularMesh b o (fun K => μ.real (convexHull ℝ (Set.range (b K)))) h N ρ γ)
    (hu : IsPiecewiseC1 b u u')
    (hc : ∀ K i, ((faceGraph b).induce {L | b K i ∈ Set.range (b L)}).Preconnected)
    (h𝓑 : ∀ F ∈ 𝓑, ∃ K i, F = meshFace b K i) (hu0 : ∀ F ∈ 𝓑, ∀ x ∈ convexHull ℝ F, u x = 0)
    {q : 𝒯 → V →ᵃ[ℝ] ℝ} (hq : IsContinuousFamily b q) {Q β : ℝ}
    (hdiv : ∑ K, μ.real (convexHull ℝ (Set.range (b K))) *
      simplexAverage (b K) (fun x => q K x * LinearMap.trace ℝ V (u' K x)) = Q)
    (hβ : β ^ 2 * ∑ K, μ.real (convexHull ℝ (Set.range (b K))) *
      simplexAverage (b K) (fun x => ‖u' K x‖ ^ 2) ≤ Q) :
    ∃ g e, IsMiniFamily b 𝓑 g e ∧
      ∑ K, μ.real (convexHull ℝ (Set.range (b K))) * simplexAverage (b K) (fun x => q K x *
        LinearMap.trace ℝ V (fderiv ℝ (miniMeshField b g e K) x)) = Q ∧
      β ^ 2 * ∑ K, μ.real (convexHull ℝ (Set.range (b K))) * ∑ k, simplexAverage (b K)
        (fun x => ‖lineDeriv ℝ (miniMeshField b g e K) x (o k)‖ ^ 2) ≤
          miniStability n N ρ γ * Q := by
  rcases isEmpty_or_nonempty 𝒯 with h𝒯 | h𝒯
  · refine ⟨fun _ => 0, fun _ => 0, ⟨fun K => h𝒯.elim K, fun K => h𝒯.elim K⟩, ?_, ?_⟩
    · simpa using hdiv
    · rw [← hdiv]
      simp
  have : CompleteSpace V := by
    have := (b (Classical.arbitrary 𝒯)).finiteDimensional
    exact FiniteDimensional.completeSpace ℝ V
  obtain ⟨σ, hσ⟩ := exists_isNodal hc h𝓑 hu0
  refine ⟨_, _, isMiniFamily_miniInterp σ u, (mini_divergence hb hu hu0 hq).trans hdiv, ?_⟩
  have h3 : 0 ≤ miniStability n N ρ γ := by
    have h4 := hr.ratio_nonneg
    have h5 := hr.shape_nonneg
    have h6 := poincareConstant_nonneg (n + 1)
    unfold miniStability quasiInterpStability quasiInterpError miniConstant
    positivity
  refine (mul_le_mul_of_nonneg_left (mini_fortin hr hu hσ) (sq_nonneg β)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hβ h3

end NumericalAnalysis
