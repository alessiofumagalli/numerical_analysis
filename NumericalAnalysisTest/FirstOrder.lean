/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysisTest.NormalStressPairs

/-!
# Estimates of first order for solutions that are not zero

Exact solutions of the Stokes problem with a velocity without divergence and any pressure, and of
linear elasticity. The constants do not depend on the viscosity, and for the formulation with the
pressure they do not depend on `l`.
-/

@[expose] public section

open Finset MeasureTheory
open scoped InnerProductSpace

namespace NumericalAnalysis.Test

attribute [-simp] AffineBasis.linear_eq_sumCoords

variable {n : ℕ} {𝒯 κ V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Fintype κ]

/-- **Exact solutions of the Stokes problem**: any velocity without divergence, zero on the
boundary, with any pressure. -/
theorem IsDivFree.exists_isStokesSolution {𝓑 : Set (Set V)} {u : V → V} (hu : IsDivFree 𝓑 u)
    (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) (o : OrthonormalBasis κ ℝ V) (ν : ℝ) {p : V → ℝ}
    (hp : ContDiff ℝ 1 p) : ∃ f s s', IsStokesSolution b 𝓑 o ν (fun _ => f) u
      (fun _ => fderiv ℝ u) (fun _ => p) s s' := by
  classical
  have h1 : ContDiff ℝ 1 (fderiv ℝ u) := hu.contDiff.fderiv_right (by norm_num)
  let s : κ → V → V := fun i x =>
    ν • ContinuousLinearMap.adjoint (fderiv ℝ u x) (o i) - p x • o i
  have h2 (i : κ) : ContDiff ℝ 1 (s i) := by
    let H : (V →L[ℝ] V) →L[ℝ] V →L[ℝ] V := LinearMap.toContinuousLinearMap
      { toFun := fun A => ContinuousLinearMap.adjoint A
        map_add' := map_add _
        map_smul' := fun r A => by rw [map_smulₛₗ]; rfl }
    exact (((H.contDiff.comp h1).clm_apply contDiff_const).const_smul ν).sub
      (hp.smul contDiff_const)
  refine ⟨fun x => ∑ i, (-LinearMap.trace ℝ V (fderiv ℝ (s i) x)) • o i, fun i _ => s i,
    fun i _ => fderiv ℝ (s i), ?_⟩
  exact {
    velocity := ⟨fun _ x _ =>
      (hu.contDiff.differentiable two_ne_zero x).hasFDerivAt.hasFDerivWithinAt,
      fun _ => h1.continuous.continuousOn⟩
    eq_zero := hu.eq_zero
    divergence := fun _ x _ => hu.trace_eq x
    pressure := fun _ => hp.continuous.continuousOn
    stress := fun i _ x _ w => by
      change ⟪ν • ContinuousLinearMap.adjoint (fderiv ℝ u x) (o i) - p x • o i, w⟫_ℝ = _
      rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left,
        ContinuousLinearMap.adjoint_inner_left]
    hasFDerivWithinAt := fun i _ x _ =>
      ((h2 i).differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt
    continuousOn := fun i _ => ((h2 i).continuous_fderiv one_ne_zero).continuousOn
    normal := fun _ _ _ _ _ _ _ _ => rfl
    eq := fun i _ x _ => by
      simp only [inner_sum, real_inner_smul_right, o.inner_eq_ite]
      simp }

section General

variable [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]
  (o : OrthonormalBasis κ ℝ V) [Fintype 𝒯] {b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V}
  {𝓑 : Set (Set V)}

/-- **The method of Brezzi and Pitkäranta**: the errors for every viscosity, with the same
constants. -/
theorem IsFixture.brezziPitkaranta_error (hb : IsFixture b 𝓑) {α : ℝ} (hα : 0 < α) {u : V → V}
    (hu : IsDivFree 𝓑 u) {p : V →ᵃ[ℝ] ℝ} (hp : (fun _ => p) ∈ p1Pressure μ b) :
    ∃ (h : 𝒯 → ℝ) (A B : ℝ), ∀ ν > 0, ∃ f, ∀ v q,
      IsStokesFEM μ b o ν (fun K => α * h K ^ 2 / ν) f (lagrangeVelocity b 𝓑 1) (p1Pressure μ b)
        v q →
      ν * gradNorm μ b o (fun K x => fderiv ℝ u x - fderiv ℝ (v K) x) ≤ A * ν + B ∧
        meshNorm μ b (fun K x => p x - q K x) ≤ A * ν + B := by
  obtain ⟨β, hβ, hl⟩ := hb.exists_lifting μ
  obtain ⟨h, N, ρ, γ, hr⟩ := exists_isRegularMesh b o fun K => measureReal_convexHull_pos μ (b K)
  obtain ⟨M, hM, hML⟩ := exists_lipschitz_fderiv b hu.contDiff
  have hRL (K : 𝒯) (x : V) (_ : x ∈ convexHull ℝ (Set.range (b K))) (y : V)
      (_ : y ∈ convexHull ℝ (Set.range (b K))) : |p y - p x| ≤ ‖affineGrad p‖ * ‖y - x‖ := by
    have h1 : p y - p x = ⟪affineGrad p, y - x⟫_ℝ := by
      rw [inner_affineGrad]
      exact (p.linear_apply_vsub y x).symm
    rw [h1]
    exact abs_real_inner_le_norm _ _
  set d := (Fintype.card κ : ℝ)
  set t := √((n + 2) * γ)
  set A₁ := √(quasiInterpError n N ρ γ / (α * (n + 2))) / β
  set A₂ := √(quasiInterpStability n N ρ γ) / β
  set Eu := √(∑ K, μ.real (convexHull ℝ (Set.range (b K))) * (M K * h K) ^ 2)
  set Ep := √(∑ K, μ.real (convexHull ℝ (Set.range (b K))) * (‖affineGrad p‖ * h K) ^ 2)
  set a := (1 + √d * (A₁ + A₂)) * (√d * t / 2)
  set e := √d + √α * t
  set c := A₂ + 5 / 4 * (A₁ + A₂)
  refine ⟨h, (9 / 4 + c) * (a * Eu), Ep + (9 / 4 + c) * (e * Ep), fun ν hν => ?_⟩
  obtain ⟨f, s, s', hsol⟩ := hu.exists_isStokesSolution b o ν (contDiff_affineMap p)
  refine ⟨fun _ => f, fun v q hh => ?_⟩
  have h1 : ν * gradNorm μ b o (fun K x => fderiv ℝ u x - fderiv ℝ (v K) x) ≤
        9 / 4 * (a * (ν * Eu) + e * Ep) ∧
      meshNorm μ b (fun K x => p x - q K x) ≤ Ep + c * (a * (ν * Eu) + e * Ep) :=
    NumericalAnalysis.brezziPitkaranta_error hν hα hb.conforming hr hb.star hb.face hβ
      (fun q hq => hl q (p1Pressure_le μ hq)) hsol hp.2 hh hM hML (fun _ => norm_nonneg _) hRL
  have h2 : 0 ≤ a * (ν * Eu) := by positivity
  have h3 : 0 ≤ e * Ep := by positivity
  have h4 : 0 ≤ Ep := by positivity
  have h5 : 0 ≤ c := by positivity
  constructor
  · nlinarith [h1.1, mul_nonneg h5 h2, mul_nonneg h5 h3]
  · nlinarith [h1.2, mul_nonneg h5 h2, mul_nonneg h5 h3]

/-- **The linear elements for elasticity**: the constant grows as the square root of `l`. -/
theorem IsFixture.elasticFEM_error (hb : IsFixture b 𝓑) {G : ℝ} (hG : 0 < G) {u : V → V}
    (hu : IsDivFree 𝓑 u) : ∃ f, ∃ C : ℝ, ∀ l ≥ 0, ∀ v,
      IsElasticFEM μ b o G l f (lagrangeVelocity b 𝓑 1) v →
      strainNorm μ b o (fun K x => fderiv ℝ u x - fderiv ℝ (v K) x) ≤
        √(1 + Fintype.card κ * l / (2 * G)) * C := by
  obtain ⟨f, s, s', h⟩ := hu.exists_isElasticSolution b o G
  obtain ⟨h', N, ρ, γ, hr⟩ := exists_isRegularMesh b o fun K => measureReal_convexHull_pos μ (b K)
  obtain ⟨M, hM, hML⟩ := exists_lipschitz_fderiv b hu.contDiff
  exact ⟨f, _, fun l hl v hh => elastic_fem_interp hG hl (h l)
    (by rw [Set.union_empty]; exact hb.conforming) (fun _ hv => isVelocity_of_mem_lagrange hv) hh
    (vertexAffine_mem_lagrange hu.eq_zero) hM hML
    (fun K i j => hr.edge_le K 0 K (mem_meshStar.2 ⟨0, rfl⟩) i j) hr.shape_le⟩

omit [Fintype κ] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Fintype 𝒯] in
/-- The linear velocities are velocities of the MINI element. -/
theorem lagrange_le_mini : lagrangeVelocity b 𝓑 1 ≤ miniVelocity b 𝓑 := by
  intro v hv
  have h : v = miniMeshField b (fun K => vertexAffine (b K) fun i => v K (b K i)) 0 := by
    funext K x
    rw [miniMeshField, Pi.zero_apply, smul_zero, add_zero]
    exact congrFun (eq_vertexAffine_of_mem_lagrange hv K) x
  refine ⟨_, 0, ⟨?_, ?_⟩, h⟩
  · rw [← h]
    exact hv.trace_eq
  · rw [← h]
    exact hv.trace_eq_zero

/-- **The MINI element for elasticity**: an estimate of first order of the whole gradient, with one
constant for every `l`. -/
theorem IsFixture.miniElastic_gradient (hb : IsFixture b 𝓑) {G : ℝ} (hG : 0 < G) {u : V → V}
    (hu : IsDivFree 𝓑 u) : ∃ f, ∃ C : ℝ, ∀ l > 0, ∀ v q,
      IsElasticMixedFEM μ b o G l 0 f (miniVelocity b 𝓑) (p1Pressure μ b) v q →
      gradNorm μ b o (fun K x => fderiv ℝ u x - fderiv ℝ (v K) x) ≤ C := by
  obtain ⟨f, s, s', h⟩ := hu.exists_isElasticSolution b o G
  have h2G : 0 < 2 * G := by positivity
  obtain ⟨C, hs⟩ := hb.mini μ o h2G
  obtain ⟨h', N, ρ, γ, hr⟩ := exists_isRegularMesh b o fun K => measureReal_convexHull_pos μ (b K)
  obtain ⟨M, hM, hML⟩ := exists_lipschitz_fderiv b hu.contDiff
  have hg : √(2 * G) ≠ 0 := (Real.sqrt_pos.2 h2G).ne'
  set d := (Fintype.card κ : ℝ)
  set Eu := √d * √((n + 2) * γ) / 2 *
    √(∑ K, μ.real (convexHull ℝ (Set.range (b K))) * (M K * h' K) ^ 2)
  refine ⟨f, ((1 + √2) * (2 * G * Eu) + √2 * (9 / 4 * ((1 + √d * (0 + C / √(2 * G))) *
    (2 * G * Eu)))) / (2 * G), fun l hl v q hh => ?_⟩
  have h1 := (elastic_mixed_fem_interp (α := 0) (A₁ := 0) (A₂ := C / √(2 * G)) (R := 0) (p := 0)
    hG hl (fun _ => le_rfl) le_rfl (fun K => by simp) hb.conforming (h l)
    (fun _ hv => isVelocity_of_mem_lagrange (miniVelocity_le hv))
    (fun _ hv K => contDiff_of_mem_lagrange (miniVelocity_le hv) K)
    (by rwa [mul_zero, mul_div_cancel₀ _ hg]) hh
    (lagrange_le_mini (vertexAffine_mem_lagrange hu.eq_zero)) hM hML (fun _ => le_rfl)
    (fun K x _ => by rw [hu.trace_eq, mul_zero]; rfl) (fun K x _ y _ => by simp)
    (fun K i j => hr.edge_le K 0 K (mem_meshStar.2 ⟨0, rfl⟩) i j) (Real.sqrt_nonneg _)
    hr.shape_le).2.1
  rw [le_div_iff₀ h2G, mul_comm]
  refine h1.trans_eq ?_
  simp [Eu, d]

end General

/-! ### One and two simplices -/

section Meshes

/-- The displacement without divergence on one simplex. -/
noncomputable abbrev oneField (Ω : V →L[ℝ] V) (c : AffineBasis (Fin (n + 2)) ℝ V) : V → V :=
  curlSq Ω (NumericalAnalysis.bubble c)

/-- The displacement without divergence on two simplices. -/
noncomputable abbrev twoField (Ω : V →L[ℝ] V) (c : AffineBasis (Fin (n + 2)) ℝ V) : V → V :=
  curlSq Ω (twoBubble c)

variable [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]
  (o : OrthonormalBasis κ ℝ V) (c : AffineBasis (Fin (n + 2)) ℝ V) {Ω : V →L[ℝ] V}
  (hΩ : ContinuousLinearMap.adjoint Ω = -Ω) {G : ℝ}

include hΩ

/-- **Brezzi and Pitkäranta on one simplex**, with a solution that is not zero. -/
theorem brezziPitkaranta_error_one {α : ℝ} (hα : 0 < α) :
    ∃ (h : Unit → ℝ) (A B : ℝ), ∀ ν > 0, ∃ f, ∀ v q,
      IsStokesFEM μ (oneMesh c) o ν (fun K => α * h K ^ 2 / ν) f
        (lagrangeVelocity (oneMesh c) (oneBoundary c) 1) (p1Pressure μ (oneMesh c)) v q →
      ν * gradNorm μ (oneMesh c) o (fun K x => fderiv ℝ (oneField Ω c) x - fderiv ℝ (v K) x) ≤
          A * ν + B ∧
        meshNorm μ (oneMesh c) (fun K x => (c.coord 0 - c.coord 1) x - q K x) ≤ A * ν + B :=
  (isFixture_oneMesh c).brezziPitkaranta_error μ o hα (isDivFree_oneMesh c hΩ)
    (mem_p1Pressure_one μ c)

theorem elasticFEM_error_one (hG : 0 < G) : ∃ f, ∃ C : ℝ, ∀ l ≥ 0, ∀ v,
      IsElasticFEM μ (oneMesh c) o G l f (lagrangeVelocity (oneMesh c) (oneBoundary c) 1) v →
      strainNorm μ (oneMesh c) o (fun K x => fderiv ℝ (oneField Ω c) x - fderiv ℝ (v K) x) ≤
        √(1 + Fintype.card κ * l / (2 * G)) * C :=
  (isFixture_oneMesh c).elasticFEM_error μ o hG (isDivFree_oneMesh c hΩ)

theorem miniElastic_gradient_one (hG : 0 < G) : ∃ f, ∃ C : ℝ, ∀ l > 0, ∀ v q,
      IsElasticMixedFEM μ (oneMesh c) o G l 0 f (miniVelocity (oneMesh c) (oneBoundary c))
        (p1Pressure μ (oneMesh c)) v q →
      gradNorm μ (oneMesh c) o (fun K x => fderiv ℝ (oneField Ω c) x - fderiv ℝ (v K) x) ≤ C :=
  (isFixture_oneMesh c).miniElastic_gradient μ o hG (isDivFree_oneMesh c hΩ)

/-- **Brezzi and Pitkäranta on two simplices**, with a solution that is not zero. -/
theorem brezziPitkaranta_error_two {α : ℝ} (hα : 0 < α) :
    ∃ (h : Bool → ℝ) (A B : ℝ), ∀ ν > 0, ∃ f, ∀ v q,
      IsStokesFEM μ (twoMesh c) o ν (fun K => α * h K ^ 2 / ν) f
        (lagrangeVelocity (twoMesh c) (twoBoundary c) 1) (p1Pressure μ (twoMesh c)) v q →
      ν * gradNorm μ (twoMesh c) o (fun K x => fderiv ℝ (twoField Ω c) x - fderiv ℝ (v K) x) ≤
          A * ν + B ∧
        meshNorm μ (twoMesh c) (fun K x => (c.coord 0) x - q K x) ≤ A * ν + B :=
  (isFixture_twoMesh c).brezziPitkaranta_error μ o hα (isDivFree_twoMesh c hΩ)
    (mem_p1Pressure_two μ c)

theorem elasticFEM_error_two (hG : 0 < G) : ∃ f, ∃ C : ℝ, ∀ l ≥ 0, ∀ v,
      IsElasticFEM μ (twoMesh c) o G l f (lagrangeVelocity (twoMesh c) (twoBoundary c) 1) v →
      strainNorm μ (twoMesh c) o (fun K x => fderiv ℝ (twoField Ω c) x - fderiv ℝ (v K) x) ≤
        √(1 + Fintype.card κ * l / (2 * G)) * C :=
  (isFixture_twoMesh c).elasticFEM_error μ o hG (isDivFree_twoMesh c hΩ)

theorem miniElastic_gradient_two (hG : 0 < G) : ∃ f, ∃ C : ℝ, ∀ l > 0, ∀ v q,
      IsElasticMixedFEM μ (twoMesh c) o G l 0 f (miniVelocity (twoMesh c) (twoBoundary c))
        (p1Pressure μ (twoMesh c)) v q →
      gradNorm μ (twoMesh c) o (fun K x => fderiv ℝ (twoField Ω c) x - fderiv ℝ (v K) x) ≤ C :=
  (isFixture_twoMesh c).miniElastic_gradient μ o hG (isDivFree_twoMesh c hΩ)

end Meshes

end NumericalAnalysis.Test
