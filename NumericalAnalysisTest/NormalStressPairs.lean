/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FiniteElement.PechsteinSchoberl
public import NumericalAnalysisTest.ElasticPairs

/-!
# The element of Pechstein and Schöberl on one and two simplices

In dimension at least two: stability, one discrete solution for every force, also with zero traction
on a part of the boundary, and the bound of the error, that grows at most linearly with `l`.
-/

@[expose] public section

open Finset MeasureTheory
open scoped InnerProductSpace

namespace NumericalAnalysis.Test

attribute [-simp] AffineBasis.linear_eq_sumCoords

variable {n : ℕ} {𝒯 κ V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Fintype κ] [MeasurableSpace V] [BorelSpace V]
  (μ : Measure V) [μ.IsAddHaarMeasure] (o : OrthonormalBasis κ ℝ V)

section General

variable [Fintype 𝒯] {b : 𝒯 → AffineBasis (Fin (n + 3)) ℝ V} {𝓑 : Set (Set V)} {G : ℝ}

/-- **The element is stable**, for every choice of the faces with zero traction. -/
theorem IsFixture.normalStress (hb : IsFixture b 𝓑) :
    ∃ C, 0 ≤ C ∧ ∀ 𝓝, IsNormalStressStable μ b o 𝓝 C := by
  obtain ⟨h, N, ρ, γ, hr⟩ := exists_isRegularMesh b o fun K => measureReal_convexHull_pos μ (b K)
  have hγ := hr.shape_nonneg
  exact ⟨normalStressStability n γ, mul_nonneg (by positivity) (Real.sqrt_nonneg _), fun 𝓝 =>
    isNormalStressStable hb.conforming hb.boundary
      (fun K i j => hr.edge_le K 0 K (mem_meshStar.2 ⟨0, rfl⟩) i j) hr.height_le hγ⟩

variable [Nonempty κ]

/-- One discrete solution, if the displacement is given on a face that is connected to every
simplex. -/
theorem IsFixture.normalStress_existsUnique {𝓓 𝓝 : Set (Set V)} (hb : IsFixture b (𝓓 ∪ 𝓝))
    (h𝓓 : ∀ K, ∃ L i, meshFace b L i ∈ 𝓓 \ 𝓝 ∧ (faceGraph b).Reachable K L)
    (hG : 0 < G) {l : ℝ} (hl : 0 ≤ l) {f : V → V} (hf : Continuous f) :
    ∃! z : (𝒯 → V →ᵃ[ℝ] V →L[ℝ] V) × (𝒯 → V →ᵃ[ℝ] V),
      IsNormalStressSolution μ b 𝓓 𝓝 o G l (fun _ => f) z.1 z.2 := by
  obtain ⟨C, -, hst⟩ := hb.normalStress μ o
  exact existsUnique_normalStressSolution (hst 𝓝) hG hl hb.conforming hb.boundary h𝓓
    fun _ => hf.continuousOn

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Fintype 𝒯] in
/-- A function of class `C²` has a Lipschitz derivative on each simplex. -/
theorem exists_lipschitz_fderiv {m : ℕ} (b : 𝒯 → AffineBasis (Fin (m + 2)) ℝ V) {u : V → V}
    (hu : ContDiff ℝ 2 u) : ∃ N : 𝒯 → ℝ, (∀ K, 0 ≤ N K) ∧
      ∀ K, ∀ x ∈ convexHull ℝ (Set.range (b K)), ∀ y ∈ convexHull ℝ (Set.range (b K)),
        ‖fderiv ℝ u y - fderiv ℝ u x‖ ≤ N K * ‖y - x‖ := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right le_rfl
  have h2 (K : 𝒯) := ((Set.finite_range (b K)).isCompact_convexHull (𝕜 := ℝ))
    |>.exists_bound_of_continuousOn (h1.continuous_fderiv one_ne_zero).continuousOn
  choose N hN using h2
  refine ⟨N, fun K => (norm_nonneg _).trans (hN K _ (subset_convexHull ℝ _ ⟨0, rfl⟩)),
    fun K x hx y hy => ?_⟩
  exact (convex_convexHull ℝ _).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => h1.differentiable one_ne_zero z) (hN K) hx hy

/-- **The error for a displacement without divergence** grows at most linearly with `l`. -/
theorem IsFixture.normalStress_error (hb : IsFixture b 𝓑) (hG : 0 < G) {u : V → V}
    (hu : IsDivFree 𝓑 u) : ∃ f, ∃ E : ℝ, ∀ l ≥ 0, ∀ S v,
      IsNormalStressSolution μ b 𝓑 ∅ o G l f S v →
      gradNorm μ b o (fun K x => hooke G l (fderiv ℝ u x) - S K x) ≤ E * (1 + l) := by
  obtain ⟨f, s, s', h⟩ := hu.exists_isElasticSolution b o G
  obtain ⟨C, hC, hst⟩ := hb.normalStress μ o
  obtain ⟨h', N', ρ, γ, hr⟩ := exists_isRegularMesh b o fun K => measureReal_convexHull_pos μ (b K)
  obtain ⟨M, hM⟩ := exists_bound_row o (h 0).equilibrium
  obtain ⟨N, hN, hL⟩ := exists_lipschitz_fderiv b hu.contDiff
  set E₁ := √(∑ K, μ.real (convexHull ℝ (Set.range (b K))) * ∑ i, (M i K * h' K) ^ 2) with hE₁
  set E₂ := √(Fintype.card κ) * √(((n + 1 : ℕ) + 2) * γ) / 2 *
    √(∑ K, μ.real (convexHull ℝ (Set.range (b K))) * (N K * h' K) ^ 2) with hE₂
  set a := (1 + C * √(1 + ((n + 1 : ℕ) + 1) * ((n + 1 : ℕ) + 2))) / √(2 * G) * E₁ with ha
  have hE₁0 : 0 ≤ E₁ := Real.sqrt_nonneg _
  have hE₂0 : 0 ≤ E₂ := by positivity
  have ha0 : 0 ≤ a := by positivity
  set d := (Fintype.card κ : ℝ)
  have hd : 0 ≤ d := by positivity
  refine ⟨f, 9 / 4 * ((1 + 2 * G + d) * (a + E₂)), fun l hl S v hh => ?_⟩
  have h1 := (normalStress_fem_error (hst ∅) hC hG hl (by rw [Set.union_empty]; exact hb.conforming)
    (h l) hh hM hN hL (fun K i j => hr.edge_le K 0 K (mem_meshStar.2 ⟨0, rfl⟩) i j) hr.height_le
    hE₁ hE₂ rfl).1
  refine h1.trans ?_
  have hX : 0 ≤ 2 * G + d * l := by positivity
  have h2 := Real.sq_sqrt hX
  have h3 := Real.sqrt_nonneg (2 * G + d * l)
  set t := √(2 * G + d * l)
  have h4 : t ≤ (1 + 2 * G + d) * (1 + l) := by nlinarith [sq_nonneg (t - 1), mul_nonneg hG.le hl]
  have h5 : t ^ 2 ≤ (1 + 2 * G + d) * (1 + l) := by nlinarith [mul_nonneg hG.le hl]
  nlinarith [mul_le_mul_of_nonneg_right h4 ha0, mul_le_mul_of_nonneg_right h5 hE₂0]

/-- **Traction zero on all the boundary except one face**. -/
theorem IsFixture.normalStress_traction (hb : IsFixture b 𝓑) {K₀ : 𝒯} {i₀ : Fin (n + 3)}
    (h0 : meshFace b K₀ i₀ ∈ 𝓑) (hG : 0 < G) {l : ℝ} (hl : 0 ≤ l) {f : V → V} (hf : Continuous f) :
    ∃! z : (𝒯 → V →ᵃ[ℝ] V →L[ℝ] V) × (𝒯 → V →ᵃ[ℝ] V),
      IsNormalStressSolution μ b {meshFace b K₀ i₀} (𝓑 \ {meshFace b K₀ i₀}) o G l (fun _ => f)
        z.1 z.2 := by
  have h1 : {meshFace b K₀ i₀} ∪ 𝓑 \ {meshFace b K₀ i₀} = 𝓑 :=
    Set.union_sdiff_cancel (Set.singleton_subset_iff.2 h0)
  exact IsFixture.normalStress_existsUnique (𝓓 := {meshFace b K₀ i₀})
    (𝓝 := 𝓑 \ {meshFace b K₀ i₀}) μ o (by rwa [h1]) (fun K => ⟨K₀, i₀,
      ⟨Set.mem_singleton _, fun h => h.2 (Set.mem_singleton _)⟩, hb.connected K K₀⟩) hG hl hf

end General

/-! ### One and two simplices -/

section Meshes

variable [Nonempty κ] (c : AffineBasis (Fin (n + 3)) ℝ V) {Ω : V →L[ℝ] V} {G : ℝ} (hG : 0 < G)

include hG

/-- On one simplex, with the displacement given on the first face only. -/
theorem normalStress_traction_one {l : ℝ} (hl : 0 ≤ l) {f : V → V} (hf : Continuous f) :
    ∃! z : (Unit → V →ᵃ[ℝ] V →L[ℝ] V) × (Unit → V →ᵃ[ℝ] V),
      IsNormalStressSolution μ (oneMesh c) {meshFace (oneMesh c) () 0}
        (oneBoundary c \ {meshFace (oneMesh c) () 0}) o G l (fun _ => f) z.1 z.2 :=
  (isFixture_oneMesh c).normalStress_traction μ o (mem_oneBoundary c () 0) hG hl hf

/-- On two simplices, with the displacement given on one face of the first simplex. -/
theorem normalStress_traction_two {l : ℝ} (hl : 0 ≤ l) {f : V → V} (hf : Continuous f) :
    ∃! z : (Bool → V →ᵃ[ℝ] V →L[ℝ] V) × (Bool → V →ᵃ[ℝ] V),
      IsNormalStressSolution μ (twoMesh c) {meshFace (twoMesh c) false 1}
        (twoBoundary c \ {meshFace (twoMesh c) false 1}) o G l (fun _ => f) z.1 z.2 :=
  (isFixture_twoMesh c).normalStress_traction μ o ⟨false, 1, by simp, rfl⟩ hG hl hf

theorem normalStress_error_one (hΩ : ContinuousLinearMap.adjoint Ω = -Ω) :
    ∃ f, ∃ E : ℝ, ∀ l ≥ 0, ∀ S v,
      IsNormalStressSolution μ (oneMesh c) (oneBoundary c) ∅ o G l f S v →
      gradNorm μ (oneMesh c) o (fun K x =>
        hooke G l (fderiv ℝ (curlSq Ω (NumericalAnalysis.bubble c)) x) - S K x) ≤ E * (1 + l) :=
  (isFixture_oneMesh c).normalStress_error μ o hG (isDivFree_oneMesh c hΩ)

theorem normalStress_error_two (hΩ : ContinuousLinearMap.adjoint Ω = -Ω) :
    ∃ f, ∃ E : ℝ, ∀ l ≥ 0, ∀ S v,
      IsNormalStressSolution μ (twoMesh c) (twoBoundary c) ∅ o G l f S v →
      gradNorm μ (twoMesh c) o (fun K x =>
        hooke G l (fderiv ℝ (curlSq Ω (twoBubble c)) x) - S K x) ≤ E * (1 + l) :=
  (isFixture_twoMesh c).normalStress_error μ o hG (isDivFree_twoMesh c hΩ)

end Meshes

end NumericalAnalysis.Test
