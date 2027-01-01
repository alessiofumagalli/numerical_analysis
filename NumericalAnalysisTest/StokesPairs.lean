/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FiniteElement.ScottVogelius
public import NumericalAnalysisTest.MeshInfSup
public import NumericalAnalysisTest.StokesLine

/-!
# Stable pairs for the problem of Stokes, on meshes with one and two simplices

Every element is used in any dimension (at least two for Bernardi and Raugel), and no hypothesis on
the continuous problem is left: existence and uniqueness of the discrete solution, and a fluid at
rest in a field of forces with a pressure of the discrete space.
-/

@[expose] public section

open Finset MeasureTheory
open scoped InnerProductSpace

namespace NumericalAnalysis.Test

attribute [-simp] AffineBasis.linear_eq_sumCoords

variable {n : ℕ} {𝒯 κ V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Fintype κ] [MeasurableSpace V] [BorelSpace V] (μ : Measure V)
  [μ.IsAddHaarMeasure]

section General

variable [Fintype 𝒯] {b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V} {𝓑 : Set (Set V)}
  {o : OrthonormalBasis κ ℝ V} {ν C β : ℝ} {k : ℕ} {𝓥 : Submodule ℝ (𝒯 → V → V)}
  {𝓠 : Submodule ℝ (𝒯 → V →ᵃ[ℝ] ℝ)}

variable {μ} in
omit [BorelSpace V] in
/-- A stable pair of continuous velocities has one discrete solution. -/
theorem existsUnique_of_stable (hν : 0 < ν) (h𝓥 : 𝓥 ≤ lagrangeVelocity b 𝓑 k)
    (hc : ∀ K, ∃ L i, (faceGraph b).Reachable K L ∧ meshFace b L i ∈ 𝓑)
    (hs : IsWeaklyStable μ b o ν 0 𝓥 𝓠 0 C) {f : V → V} (hf : Continuous f) :
    ∃! z : (𝒯 → V → V) × (𝒯 → V →ᵃ[ℝ] ℝ),
      IsStokesFEM μ b o ν 0 (fun _ => f) 𝓥 𝓠 z.1 z.2 := by
  have : FiniteDimensional ℝ 𝓥 := Submodule.finiteDimensional_of_le h𝓥
  have : FiniteDimensional ℝ V := inferInstance
  exact existsUnique_stokesFEM hν (fun _ => le_rfl) (fun v hv => isVelocity_of_mem_lagrange (h𝓥 hv))
    hs (fun _ => hf.continuousOn) (fun v hv => eq_zero_of_gradNorm_eq_zero (h𝓥 hv) hc)
    fun q _ => eq_zero_of_meshNorm_eq_zero

variable {μ} in
/-- **A fluid at rest stays at rest** in the discrete problem, if its pressure is in the space. -/
theorem rest_of_stable (hν : 0 < ν) (hb : IsConformingMesh b 𝓑) (h𝓥 : 𝓥 ≤ lagrangeVelocity b 𝓑 k)
    (hc : ∀ K, ∃ L i, (faceGraph b).Reachable K L ∧ meshFace b L i ∈ 𝓑)
    (hs : IsWeaklyStable μ b o ν 0 𝓥 𝓠 0 C) {g : V →ᵃ[ℝ] ℝ} (hg : (fun _ => g) ∈ 𝓠)
    {v : 𝒯 → V → V} {q : 𝒯 → V →ᵃ[ℝ] ℝ}
    (hh : IsStokesFEM μ b o ν 0 (fun _ => gradient g) 𝓥 𝓠 v q) : v = 0 ∧ q = fun _ => g := by
  have h := stokes_error (w := 0) hν (fun _ => le_rfl) hb
    (isStokesSolution_rest o ν (contDiff_affineMap g)) (fun v hv => isVelocity_of_mem_lagrange
      (h𝓥 hv)) hs hh 𝓥.zero_mem hg
  have h1 : gradNorm μ b o (fun K x => (0 : V →L[ℝ] V) - fderiv ℝ ((0 : 𝒯 → V → V) K) x) = 0 := by
    have h2 (K : 𝒯) (x : V) : (0 : V →L[ℝ] V) - fderiv ℝ ((0 : 𝒯 → V → V) K) x = 0 := by
      rw [Pi.zero_apply, fderiv_zero, Pi.zero_apply, sub_self]
    simp only [h2]
    simp [gradNorm, simplexAverage_const]
  have h3 : meshNorm μ b (fun _ x => g x - g x) = 0 := by
    simp [meshNorm, brokenNorm, simplexAverage_const]
  have h4 : brokenNorm μ b (fun _ => 0) (fun _ _ => ‖affineGrad g‖) = 0 := by
    simp [brokenNorm]
  have h8 : gradNorm μ b o (fun K x => (0 : V →L[ℝ] V) - fderiv ℝ (v K) x)
      = gradNorm μ b o (fun K => fderiv ℝ (v K)) := by
    simp only [gradNorm, zero_sub, neg_apply, norm_neg]
  simp only [h1, h3, h4, h8, mul_zero, add_zero] at h
  have h5 : gradNorm μ b o (fun K => fderiv ℝ (v K)) = 0 := by
    exact le_antisymm (nonpos_of_mul_nonpos_right h.1 (Real.sqrt_pos.2 hν)) (Real.sqrt_nonneg _)
  refine ⟨eq_zero_of_gradNorm_eq_zero (h𝓥 hh.velocity_mem) hc h5, ?_⟩
  have h7 : meshNorm μ b (fun K x => ((fun _ => g : 𝒯 → V →ᵃ[ℝ] ℝ) - q) K x) = 0 :=
    le_antisymm h.2 (Real.sqrt_nonneg _)
  exact (sub_eq_zero.1 (eq_zero_of_meshNorm_eq_zero h7)).symm

end General

section Meshes

/-- The properties of the meshes of these tests. -/
structure IsFixture (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) (𝓑 : Set (Set V)) : Prop where
  conforming : IsConformingMesh b 𝓑
  face_to_face : IsFaceToFace b
  face : ∀ F ∈ 𝓑, ∃ K i, F = meshFace b K i
  boundary : ∀ K L i j, (K, i) ≠ (L, j) → meshFace b K i = meshFace b L j → meshFace b K i ∉ 𝓑
  connected : (faceGraph b).Preconnected
  star : ∀ K i, ((faceGraph b).induce {L | b K i ∈ Set.range (b L)}).Preconnected
  reachable : ∀ K, ∃ L i, (faceGraph b).Reachable K L ∧ meshFace b L i ∈ 𝓑

variable (c : AffineBasis (Fin (n + 2)) ℝ V)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem isFixture_oneMesh : IsFixture (oneMesh c) (oneBoundary c) where
  conforming := isConformingMesh_oneMesh c
  face_to_face := isFaceToFace_oneMesh c
  face := face_oneBoundary c
  boundary := boundary_oneMesh c
  connected _ _ := .rfl
  star := preconnected_oneMesh c
  reachable := reachable_oneMesh c

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem isFixture_twoMesh : IsFixture (twoMesh c) (twoBoundary c) where
  conforming := isConformingMesh_twoMesh c
  face_to_face := isFaceToFace_twoMesh c
  face := face_twoBoundary c
  boundary := boundary_twoMesh c
  connected K L := by
    by_cases h : K = L
    · rw [h]
    · exact (adj_twoMesh c h).reachable
  star := preconnected_twoMesh c
  reachable := reachable_twoMesh c

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The centroid of a simplex is not in the other one. -/
theorem centroid_notMem_twoMesh (K L : Bool) (h : K ≠ L) :
    univ.centroid ℝ (twoMesh c K) ∉ convexHull ℝ (Set.range (twoMesh c L)) := by
  have h1 (x : V) : (twoMesh c L).coord 0 x = -(twoMesh c K).coord 0 x := by
    cases K <;> cases L
    · exact absurd rfl h
    · exact coord_mirror_zero c x
    · exact (neg_eq_iff_eq_neg.2 (coord_mirror_zero c x)).symm
    · exact absurd rfl h
  rw [AffineBasis.convexHull_eq_nonneg_coord]
  intro h2
  have h3 := h2 0
  rw [h1, coord_centroid] at h3
  have : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
  linarith

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The split of one simplex: every simplex has the vertex in the centre. -/
theorem isFixture_split_oneMesh : IsFixture (splitMesh (oneMesh c)) (oneBoundary c) where
  conforming := (isConformingMesh_oneMesh c).split fun K L h => (h (Subsingleton.elim K L)).elim
  face_to_face := (isFaceToFace_oneMesh c).split fun K L h => (h (Subsingleton.elim K L)).elim
  face F hF := by
    obtain ⟨i, h⟩ := hF
    exact ⟨((), i), i, by rw [meshFace_splitMesh_self, h]⟩
  boundary := by
    rintro ⟨K, i⟩ ⟨L, l⟩ j m hne h ⟨r, h1⟩
    obtain rfl := eq_of_meshFace_splitMesh_mem (𝓑 := oneBoundary c)
      (fun K L h => (h (Subsingleton.elim K L)).elim) (face_oneBoundary c) ⟨r, h1⟩
    obtain rfl := eq_of_meshFace_splitMesh_mem (𝓑 := oneBoundary c)
      (fun K L h => (h (Subsingleton.elim K L)).elim) (face_oneBoundary c) ⟨r, h ▸ h1⟩
    rw [meshFace_splitMesh_self, meshFace_splitMesh_self] at h
    obtain rfl := face_injective c h
    exact hne rfl
  connected := preconnected_faceGraph_splitMesh fun _ _ => .rfl
  star := by
    rintro _ _ ⟨⟨⟨⟩, i⟩, hi⟩ ⟨⟨⟨⟩, j⟩, hj⟩
    by_cases h : i = j
    · subst h
      exact .rfl
    · exact SimpleGraph.Adj.reachable (faceGraph_splitMesh_adj (b := oneMesh c) () h)
  reachable := by
    rintro ⟨K, i⟩
    exact ⟨(K, i), i, .rfl, by rw [meshFace_splitMesh_self]; exact mem_oneBoundary c K i⟩

variable [Fintype 𝒯] {b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V} {𝓑 : Set (Set V)}

/-- **On a mesh of the tests the discrete pressures have a lifting**, without hypotheses. -/
theorem IsFixture.exists_lifting (hb : IsFixture b 𝓑) :
    ∃ β > 0, HasVelocityLifting μ b 𝓑 (brokenP1Pressure μ b) β := by
  obtain ⟨β, hβ, hl⟩ := exists_hasInfSup μ hb.conforming hb.face_to_face hb.face hb.boundary
    hb.connected 1
  exact ⟨β, hβ, fun q hq => hl (affineFamily b ℝ q) (affineFamily_mem_brokenPoly q) hq⟩

omit [BorelSpace V] [μ.IsAddHaarMeasure] in
theorem p1Pressure_le : p1Pressure μ b ≤ brokenP1Pressure μ b := fun _ hq => hq.2

omit [BorelSpace V] [μ.IsAddHaarMeasure] in
theorem p0Pressure_le : p0Pressure μ b ≤ brokenP1Pressure μ b := fun _ hq => hq.1

variable (o : OrthonormalBasis κ ℝ V) {ν : ℝ} (hν : 0 < ν)

include hν in
/-- The MINI element is stable. -/
theorem IsFixture.mini (hb : IsFixture b 𝓑) :
    ∃ C, IsWeaklyStable μ b o ν 0 (miniVelocity b 𝓑) (p1Pressure μ b) 0 C := by
  obtain ⟨β, hβ, hl⟩ := hb.exists_lifting μ
  obtain ⟨h, N, ρ, γ, hr⟩ := exists_isRegularMesh b o fun K => measureReal_convexHull_pos μ (b K)
  exact ⟨_, mini_stable hν hb.conforming hr hb.star hb.face (fun _ hq => hq.1) hβ
    fun q hq => hl q (p1Pressure_le μ hq)⟩

include hν in
/-- **The MINI element on one simplex**: one discrete solution, for every continuous force. -/
theorem mini_existsUnique_one {f : V → V} (hf : Continuous f) :
    ∃! z : (Unit → V → V) × (Unit → V →ᵃ[ℝ] ℝ), IsStokesFEM μ (oneMesh c) o ν 0 (fun _ => f)
      (miniVelocity (oneMesh c) (oneBoundary c)) (p1Pressure μ (oneMesh c)) z.1 z.2 :=
  ((isFixture_oneMesh c).mini μ o hν).elim fun _ hs =>
    existsUnique_of_stable hν miniVelocity_le (reachable_oneMesh c) hs hf

include hν in
/-- **The MINI element on two simplices**. -/
theorem mini_existsUnique_two {f : V → V} (hf : Continuous f) :
    ∃! z : (Bool → V → V) × (Bool → V →ᵃ[ℝ] ℝ), IsStokesFEM μ (twoMesh c) o ν 0 (fun _ => f)
      (miniVelocity (twoMesh c) (twoBoundary c)) (p1Pressure μ (twoMesh c)) z.1 z.2 :=
  ((isFixture_twoMesh c).mini μ o hν).elim fun _ hs =>
    existsUnique_of_stable hν miniVelocity_le (reachable_twoMesh c) hs hf

omit [FiniteDimensional ℝ V] [BorelSpace V] [μ.IsAddHaarMeasure] in
/-- On one simplex the pressure `λ₀ - λ₁` has average zero. -/
theorem mem_p1Pressure_one :
    (fun _ => c.coord 0 - c.coord 1) ∈ p1Pressure μ (oneMesh c) := by
  refine ⟨fun _ _ _ _ _ _ _ => rfl, ?_⟩
  rw [Fintype.sum_unique, simplexAverage_affine]
  simp [oneMesh, AffineBasis.coord_apply, sum_sub_distrib]

omit [FiniteDimensional ℝ V] in
/-- On two simplices the pressure `λ₀` of the first one has average zero. -/
theorem mem_p1Pressure_two : (fun _ => c.coord 0) ∈ p1Pressure μ (twoMesh c) := by
  refine ⟨fun _ _ _ _ _ _ _ => rfl, ?_⟩
  have h : simplexAverage (mirror c) (c.coord 0) = -simplexAverage c (c.coord 0) := by
    rw [simplexAverage_affine, simplexAverage_affine, ← smul_neg, ← sum_neg_distrib]
    refine congrArg _ (sum_congr rfl fun i _ => ?_)
    rw [← neg_eq_iff_eq_neg, ← coord_mirror_zero, AffineBasis.coord_apply, AffineBasis.coord_apply]
  rw [Fintype.sum_bool, volume_twoMesh, volume_twoMesh]
  change _ * simplexAverage (mirror c) _ + _ * simplexAverage c _ = 0
  rw [h]
  ring

include hν in
/-- **Fluid at rest with the MINI element**: the discrete solution is the exact one. -/
theorem mini_rest_one {v : Unit → V → V} {q : Unit → V →ᵃ[ℝ] ℝ}
    (h : IsStokesFEM μ (oneMesh c) o ν 0 (fun _ => gradient (c.coord 0 - c.coord 1))
      (miniVelocity (oneMesh c) (oneBoundary c)) (p1Pressure μ (oneMesh c)) v q) :
    v = 0 ∧ q = fun _ => c.coord 0 - c.coord 1 :=
  ((isFixture_oneMesh c).mini μ o hν).elim fun _ hs => rest_of_stable hν
    (isConformingMesh_oneMesh c) miniVelocity_le (reachable_oneMesh c) hs (mem_p1Pressure_one μ c) h

include hν in
theorem mini_rest_two {v : Bool → V → V} {q : Bool → V →ᵃ[ℝ] ℝ}
    (h : IsStokesFEM μ (twoMesh c) o ν 0 (fun _ => gradient (c.coord 0))
      (miniVelocity (twoMesh c) (twoBoundary c)) (p1Pressure μ (twoMesh c)) v q) :
    v = 0 ∧ q = fun _ => c.coord 0 :=
  ((isFixture_twoMesh c).mini μ o hν).elim fun _ hs => rest_of_stable hν
    (isConformingMesh_twoMesh c) miniVelocity_le (reachable_twoMesh c) hs (mem_p1Pressure_two μ c) h

/-! ### Taylor and Hood -/

include hν in
/-- The element of Taylor and Hood is stable, if each simplex has a vertex inside. -/
theorem IsFixture.taylorHood (hb : IsFixture b 𝓑)
    (hin : ∀ K, ∃ a, ∀ i ≠ a, ∀ F ∈ 𝓑, b K i ∈ F → b K a ∉ F) :
    ∃ C, IsWeaklyStable μ b o ν 0 (lagrangeVelocity b 𝓑 2) (p1Pressure μ b) 0 C := by
  obtain ⟨β, hβ, hl⟩ := hb.exists_lifting μ
  obtain ⟨h, N, ρ, γ, hr⟩ := exists_isRegularMesh b o fun K => measureReal_convexHull_pos μ (b K)
  exact ⟨_, taylorHood_stable hν hb.conforming hr hb.star hb.face hin (fun _ hq => hq.1) hβ
    fun q hq => hl q (p1Pressure_le μ hq)⟩

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- In the split of one simplex the centre is inside. -/
theorem inside_split (K : Unit × Fin (n + 2)) : ∃ a, ∀ i ≠ a, ∀ F ∈ oneBoundary c,
    splitMesh (oneMesh c) K i ∈ F → splitMesh (oneMesh c) K a ∉ F := by
  refine ⟨K.2, fun i _ F ⟨j, hF⟩ _ h => centroid_notMem_range (b := c) ?_⟩
  rw [hF] at h
  have h1 : splitMesh (oneMesh c) K K.2 = univ.centroid ℝ c := splitBasis_self c K.2
  rw [h1] at h
  exact Set.range_comp_subset_range _ _ h

include hν in
/-- **Taylor and Hood on the split of one simplex**, in any dimension. -/
theorem taylorHood_existsUnique_split {f : V → V} (hf : Continuous f) :
    ∃! z : (Unit × Fin (n + 2) → V → V) × (Unit × Fin (n + 2) → V →ᵃ[ℝ] ℝ),
      IsStokesFEM μ (splitMesh (oneMesh c)) o ν 0 (fun _ => f)
      (lagrangeVelocity (splitMesh (oneMesh c)) (oneBoundary c) 2)
      (p1Pressure μ (splitMesh (oneMesh c))) z.1 z.2 :=
  ((isFixture_split_oneMesh c).taylorHood μ o hν (inside_split c)).elim fun _ hs =>
    existsUnique_of_stable hν le_rfl (isFixture_split_oneMesh c).reachable hs hf

theorem mem_p1Pressure_split :
    (fun _ => c.coord 0 - c.coord 1) ∈ p1Pressure μ (splitMesh (oneMesh c)) := by
  refine ⟨fun _ _ _ _ _ _ _ => rfl, ?_⟩
  exact (sum_splitMesh (μ := μ) (b := oneMesh c) (f := fun _ => c.coord 0 - c.coord 1) fun _ =>
    (c.coord 0 - c.coord 1).continuous_of_finiteDimensional.continuousOn).trans
    (mem_p1Pressure_one μ c).2

include hν in
theorem taylorHood_rest_split {v : Unit × Fin (n + 2) → V → V}
    {q : Unit × Fin (n + 2) → V →ᵃ[ℝ] ℝ}
    (h : IsStokesFEM μ (splitMesh (oneMesh c)) o ν 0
      (fun _ => gradient (c.coord 0 - c.coord 1))
      (lagrangeVelocity (splitMesh (oneMesh c)) (oneBoundary c) 2)
      (p1Pressure μ (splitMesh (oneMesh c))) v q) :
    v = 0 ∧ q = fun _ => c.coord 0 - c.coord 1 :=
  ((isFixture_split_oneMesh c).taylorHood μ o hν (inside_split c)).elim fun _ hs =>
    rest_of_stable hν (isFixture_split_oneMesh c).conforming le_rfl
      (isFixture_split_oneMesh c).reachable hs (mem_p1Pressure_split μ c) h

/-! ### Brezzi and Pitkäranta -/

include hν in
/-- **The stabilization of Brezzi and Pitkäranta on one simplex**, with `h` at least the longest
edge. -/
theorem brezziPitkaranta_existsUnique_one {α h : ℝ} (hα : 0 < α) (hh : ∀ i j, ‖c i - c j‖ ≤ h)
    {f : V → V} (hf : Continuous f) : ∃! z : (Unit → V → V) × (Unit → V →ᵃ[ℝ] ℝ),
      IsStokesFEM μ (oneMesh c) o ν (fun _ => α * h ^ 2 / ν) (fun _ => f)
      (lagrangeVelocity (oneMesh c) (oneBoundary c) 1) (p1Pressure μ (oneMesh c)) z.1 z.2 := by
  obtain ⟨β, hβ, hl⟩ := (isFixture_oneMesh c).exists_lifting μ
  exact brezziPitkaranta_existsUnique hν hα (isConformingMesh_oneMesh c)
    (isRegularMesh_oneMesh c o (measureReal_convexHull_pos μ c).le hh) (preconnected_oneMesh c)
    (reachable_oneMesh c) (face_oneBoundary c) hβ (fun q hq => hl q (p1Pressure_le μ hq))
    fun _ => hf.continuousOn

include hν in
/-- On two simplices, with any regular mesh size. -/
theorem brezziPitkaranta_existsUnique_two {α h : ℝ} (hα : 0 < α)
    (hh : ∀ K i j, ‖twoMesh c K i - twoMesh c K j‖ ≤ h)
    {f : V → V} (hf : Continuous f) : ∃! z : (Bool → V → V) × (Bool → V →ᵃ[ℝ] ℝ),
      IsStokesFEM μ (twoMesh c) o ν (fun _ => α * h ^ 2 / ν) (fun _ => f)
      (lagrangeVelocity (twoMesh c) (twoBoundary c) 1) (p1Pressure μ (twoMesh c)) z.1 z.2 := by
  obtain ⟨β, hβ, hl⟩ := (isFixture_twoMesh c).exists_lifting μ
  have hr := isRegularMesh_twoMesh c o (measureReal_convexHull_pos μ c).le hh
    (γ := ∑ K, (∑ k, ∑ i, ((twoMesh c K).coord i).linear (o k) ^ 2) * h ^ 2) fun K =>
      single_le_sum (f := fun K => (∑ k, ∑ i, ((twoMesh c K).coord i).linear (o k) ^ 2) * h ^ 2)
        (fun K _ => by positivity) (mem_univ K)
  rw [← funext (volume_twoMesh c μ)] at hr
  exact brezziPitkaranta_existsUnique hν hα (isConformingMesh_twoMesh c) hr
    (preconnected_twoMesh c) (reachable_twoMesh c) (face_twoBoundary c) hβ
    (fun q hq => hl q (p1Pressure_le μ hq)) fun _ => hf.continuousOn

end Meshes

/-! ### Bernardi and Raugel -/

section BernardiRaugel

variable (c : AffineBasis (Fin (n + 3)) ℝ V) [Fintype 𝒯] {b : 𝒯 → AffineBasis (Fin (n + 3)) ℝ V}
  {𝓑 : Set (Set V)} (o : OrthonormalBasis κ ℝ V) {ν : ℝ} (hν : 0 < ν)

include hν in
/-- The element of Bernardi and Raugel is stable. -/
theorem IsFixture.bernardiRaugel (hb : IsFixture b 𝓑) {η : Set V → V} (hη : IsFaceNormal b η) :
    ∃ C, IsWeaklyStable μ b o ν 0 (brVelocity b η 𝓑) (p0Pressure μ b) 0 C := by
  obtain ⟨β, hβ, hl⟩ := hb.exists_lifting μ
  obtain ⟨h, N, ρ, γ, hr⟩ := exists_isRegularMesh b o fun K => measureReal_convexHull_pos μ (b K)
  exact ⟨_, br_stable hν hη hr hb.star hb.face (fun _ hq => hq.2) hβ
    fun q hq => hl q (p0Pressure_le μ hq)⟩

include hν in
/-- **Bernardi and Raugel on two simplices**, for some choice of the normals. -/
theorem br_existsUnique_two {f : V → V} (hf : Continuous f) : ∃ η, IsFaceNormal (twoMesh c) η ∧
    ∃! z : (Bool → V → V) × (Bool → V →ᵃ[ℝ] ℝ), IsStokesFEM μ (twoMesh c) o ν 0 (fun _ => f)
      (brVelocity (twoMesh c) η (twoBoundary c)) (p0Pressure μ (twoMesh c)) z.1 z.2 := by
  obtain ⟨η, hη⟩ := exists_faceNormal (twoMesh c)
  obtain ⟨C, hs⟩ := (isFixture_twoMesh c).bernardiRaugel μ o hν hη
  exact ⟨η, hη, existsUnique_of_stable hν brVelocity_le (reachable_twoMesh c) hs hf⟩

include hν in
/-- On the split of one simplex. -/
theorem br_existsUnique_split {f : V → V} (hf : Continuous f) :
    ∃ η, IsFaceNormal (splitMesh (oneMesh c)) η ∧
    ∃! z : (Unit × Fin (n + 3) → V → V) × (Unit × Fin (n + 3) → V →ᵃ[ℝ] ℝ),
      IsStokesFEM μ (splitMesh (oneMesh c)) o ν 0 (fun _ => f)
      (brVelocity (splitMesh (oneMesh c)) η (oneBoundary c))
      (p0Pressure μ (splitMesh (oneMesh c))) z.1 z.2 := by
  obtain ⟨η, hη⟩ := exists_faceNormal (splitMesh (oneMesh c))
  obtain ⟨C, hs⟩ := (isFixture_split_oneMesh c).bernardiRaugel μ o hν hη
  exact ⟨η, hη, existsUnique_of_stable hν brVelocity_le (isFixture_split_oneMesh c).reachable hs hf⟩

end BernardiRaugel

/-! ### Scott and Vogelius -/

section ScottVogelius

variable (c : AffineBasis (Fin 3) ℝ V) [Fintype 𝒯] {b : 𝒯 → AffineBasis (Fin 3) ℝ V}
  {𝓑 : Set (Set V)} (o : OrthonormalBasis κ ℝ V) {ν : ℝ} (hν : 0 < ν)

include hν in
/-- The element of Scott and Vogelius on the split of a mesh of triangles is stable. -/
theorem IsFixture.scottVogelius (hb : IsFixture b 𝓑)
    (hz : ∀ K L, K ≠ L → univ.centroid ℝ (b K) ∉ convexHull ℝ (Set.range (b L))) :
    ∃ C, IsWeaklyStable μ (splitMesh (n := 1) b) o ν 0
      (lagrangeVelocity (splitMesh (n := 1) b) 𝓑 2) (brokenP1Pressure μ (splitMesh (n := 1) b))
      0 C := by
  obtain ⟨β, hβ, hl⟩ := exists_hasInfSup μ hb.conforming hb.face_to_face hb.face hb.boundary
    hb.connected 0
  obtain ⟨h, N, ρ, γ, hr⟩ := exists_isRegularMesh b o fun K => measureReal_convexHull_pos μ (b K)
  obtain ⟨η, hη⟩ := exists_faceNormal b
  exact ⟨_, scottVogelius_stable hν hη hb.conforming hr hb.star hz hb.face hβ hl⟩

omit [FiniteDimensional ℝ V] [Fintype 𝒯] [MeasurableSpace V] [BorelSpace V] in
theorem reachable_split (hb : IsFixture b 𝓑) (p : 𝒯 × Fin 3) :
    ∃ L i, (faceGraph (splitMesh b)).Reachable p L ∧ meshFace (splitMesh b) L i ∈ 𝓑 := by
  obtain ⟨L, i, -, h⟩ := hb.reachable p.1
  exact ⟨(L, i), i, preconnected_faceGraph_splitMesh hb.connected _ _, by
    rwa [meshFace_splitMesh_self]⟩

include hν in
/-- **Scott and Vogelius on a mesh of the tests**: there is one discrete solution, and the
divergence of its velocity is zero at every point. -/
theorem IsFixture.scottVogelius_existsUnique (hb : IsFixture b 𝓑)
    (hz : ∀ K L, K ≠ L → univ.centroid ℝ (b K) ∉ convexHull ℝ (Set.range (b L)))
    {f : V → V} (hf : Continuous f) :
    ∃! z : (𝒯 × Fin 3 → V → V) × (𝒯 × Fin 3 → V →ᵃ[ℝ] ℝ),
      IsStokesFEM μ (splitMesh (n := 1) b) o ν 0 (fun _ => f)
        (lagrangeVelocity (splitMesh (n := 1) b) 𝓑 2)
        (brokenP1Pressure μ (splitMesh (n := 1) b)) z.1 z.2 ∧
      ∀ K x, LinearMap.trace ℝ V (fderiv ℝ (z.1 K) x) = 0 := by
  obtain ⟨C, hs⟩ := hb.scottVogelius μ o hν hz
  obtain ⟨z, h1, h2⟩ := existsUnique_of_stable hν le_rfl (reachable_split hb) hs hf
  refine ⟨z, ⟨h1, fun K x => trace_eq_zero_of_brokenP1Pressure (μ := μ) h1.velocity_mem
    (hb.conforming.split hz) (fun r hr => ?_) K x⟩, fun y hy => h2 y hy.1⟩
  have h3 := h1.mass r hr
  simpa only [Pi.zero_apply, zero_mul, add_zero] using h3

include hν in
/-- On one triangle. -/
theorem scottVogelius_one {f : V → V} (hf : Continuous f) :
    ∃! z : (Unit × Fin 3 → V → V) × (Unit × Fin 3 → V →ᵃ[ℝ] ℝ),
      IsStokesFEM μ (splitMesh (n := 1) (oneMesh c)) o ν 0 (fun _ => f)
        (lagrangeVelocity (splitMesh (n := 1) (oneMesh c)) (oneBoundary c) 2)
        (brokenP1Pressure μ (splitMesh (n := 1) (oneMesh c))) z.1 z.2 ∧
      ∀ K x, LinearMap.trace ℝ V (fderiv ℝ (z.1 K) x) = 0 :=
  (isFixture_oneMesh c).scottVogelius_existsUnique μ o hν
    (fun K L h => (h (Subsingleton.elim K L)).elim) hf

include hν in
/-- On two triangles. -/
theorem scottVogelius_two {f : V → V} (hf : Continuous f) :
    ∃! z : (Bool × Fin 3 → V → V) × (Bool × Fin 3 → V →ᵃ[ℝ] ℝ),
      IsStokesFEM μ (splitMesh (n := 1) (twoMesh c)) o ν 0 (fun _ => f)
        (lagrangeVelocity (splitMesh (n := 1) (twoMesh c)) (twoBoundary c) 2)
        (brokenP1Pressure μ (splitMesh (n := 1) (twoMesh c))) z.1 z.2 ∧
      ∀ K x, LinearMap.trace ℝ V (fderiv ℝ (z.1 K) x) = 0 :=
  (isFixture_twoMesh c).scottVogelius_existsUnique μ o hν (centroid_notMem_twoMesh c) hf

end ScottVogelius

end NumericalAnalysis.Test
