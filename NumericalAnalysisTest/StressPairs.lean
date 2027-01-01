/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FiniteElement.JohnsonMercier
public import NumericalAnalysis.FiniteElement.StressError
public import NumericalAnalysisTest.Elasticity
public import NumericalAnalysisTest.StokesPairs

/-!
# Mixed elements for linear elasticity, on meshes with one and two simplices

In any dimension, without hypotheses on the continuous problem: the elements with weak symmetry
(Taylor and Hood, MINI, Arnold, Falk and Winther) and the symmetric one of Johnson, Křížek and
Mercier have one discrete solution for all the data. For a displacement without divergence the
error is bounded for every `l`: there is no locking.
-/

@[expose] public section

open Finset MeasureTheory
open scoped InnerProductSpace

namespace NumericalAnalysis.Test

attribute [-simp] AffineBasis.linear_eq_sumCoords

variable {n : ℕ} {𝒯 κ V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Fintype κ] [Nonempty κ] [MeasurableSpace V] [BorelSpace V]
  (μ : Measure V) [μ.IsAddHaarMeasure] (o : OrthonormalBasis κ ℝ V)

section Stable

variable [Fintype 𝒯] {b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V} {𝓑 : Set (Set V)}

/-- Stability with some constants, for the stresses `Wh` and the rotations `Rh`. -/
def HasStableStress (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V)
    (Wh : Submodule ℝ (brokenContinuous b (V →L[ℝ] V) × brokenContinuous b V))
    (Rh : Submodule ℝ (BrokenL2 μ b (PiLp 2 fun _ : κ => V))) : Prop :=
  ∃ C₀ C₁ C₂, IsStableStress (devOp μ b o) (traceOp μ b) (stressDivOp μ b) (Fintype.card κ) Wh
    (LinearMap.range (constantOp μ b)) Rh C₀ C₁ C₂

omit [Fintype 𝒯] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem exists_radius [Finite 𝒯] (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) :
    ∃ R : ℝ, ∀ K i, ‖b K i - 0‖ ≤ R := by
  obtain ⟨R, hR⟩ := (Set.finite_range fun p : 𝒯 × Fin (n + 2) => ‖b p.1 p.2 - 0‖).bddAbove
  exact ⟨R, fun K i => hR ⟨(K, i), rfl⟩⟩

/-- **Arnold, Falk and Winther**. -/
theorem IsFixture.afw (hb : IsFixture b 𝓑) :
    HasStableStress μ o b (polyStress μ b o 1) (LinearMap.range (rotationOp μ b o (p0Pressure μ b)))
    := by
  obtain ⟨β, hβ, hl⟩ := exists_hasInfSup μ hb.conforming hb.face_to_face hb.face hb.boundary
    hb.connected 1
  obtain ⟨h, N, ρ, γ, hr⟩ := exists_isRegularMesh b o fun K => measureReal_convexHull_pos μ (b K)
  obtain ⟨R, hR⟩ := exists_radius b
  exact ⟨_, _, _, isStableStress_afw le_rfl hb.conforming hr hb.star hb.face hR hβ hl⟩

/-- **The element with the rotations of MINI**, that contains PEERS. -/
theorem IsFixture.miniStress (hb : IsFixture b 𝓑) :
    HasStableStress μ o b (polyStress μ b o (n + 1))
      (LinearMap.range (rotationOp μ b o (p1Pressure μ b))) := by
  obtain ⟨β, hβ, hl⟩ := exists_hasInfSup μ hb.conforming hb.face_to_face hb.face hb.boundary
    hb.connected (n + 1)
  obtain ⟨h, N, ρ, γ, hr⟩ := exists_isRegularMesh b o fun K => measureReal_convexHull_pos μ (b K)
  obtain ⟨R, hR⟩ := exists_radius b
  exact ⟨_, _, _, isStableStress_mini le_rfl hb.conforming hr hb.star hb.face hR hβ hl⟩

/-- **The element with the rotations of Taylor and Hood**. -/
theorem IsFixture.taylorHoodStress (hb : IsFixture b 𝓑)
    (hin : ∀ K, ∃ a, ∀ i ≠ a, ∀ F ∈ 𝓑, b K i ∈ F → b K a ∉ F) :
    HasStableStress μ o b (polyStress μ b o 1)
      (LinearMap.range (rotationOp μ b o (p1Pressure μ b))) := by
  obtain ⟨β, hβ, hl⟩ := exists_hasInfSup μ hb.conforming hb.face_to_face hb.face hb.boundary
    hb.connected 1
  obtain ⟨h, N, ρ, γ, hr⟩ := exists_isRegularMesh b o fun K => measureReal_convexHull_pos μ (b K)
  obtain ⟨R, hR⟩ := exists_radius b
  exact ⟨_, _, _, isStableStress_taylorHood hb.conforming hr hb.star hb.face hin hR hβ hl⟩

/-- **Johnson, Křížek and Mercier**: symmetric stresses on the split. -/
theorem IsFixture.johnsonMercier (hb : IsFixture b 𝓑)
    (hz : ∀ K L, K ≠ L → univ.centroid ℝ (b K) ∉ convexHull ℝ (Set.range (b L))) :
    HasStableStress μ o (splitMesh b) (symmStress μ (splitMesh b) o 1) ⊥ := by
  obtain ⟨β, hβ, hl⟩ := exists_hasInfSup_splitMesh μ hb.conforming hb.face_to_face hb.face
    hb.boundary hz hb.connected 1
  obtain ⟨β', hβ', hl'⟩ := exists_hasInfSup μ hb.conforming hb.face_to_face hb.face hb.boundary
    hb.connected 0
  obtain ⟨h, N, ρ, γ, hr⟩ := exists_isRegularMesh b o fun K => measureReal_convexHull_pos μ (b K)
  obtain ⟨R, hR⟩ := exists_radius b
  exact ⟨_, _, _, johnsonMercier_stable hb.conforming hr hb.star hz hb.face hR hβ hl hβ' hl'⟩

end Stable

/-! ### One discrete solution for all the data -/

section Meshes

variable (c : AffineBasis (Fin (n + 2)) ℝ V) {G l : ℝ} (hG : 0 < G) (hl : 0 ≤ l)

/-- The discrete problem has one solution for all the data. -/
def IsUniquelySolvable [Fintype 𝒯] (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) (G l : ℝ)
    (Wh : Submodule ℝ (brokenContinuous b (V →L[ℝ] V) × brokenContinuous b V))
    (Rh : Submodule ℝ (BrokenL2 μ b (PiLp 2 fun _ : κ => V))) : Prop :=
  ∀ (F : Module.Dual ℝ (brokenContinuous b (V →L[ℝ] V) × brokenContinuous b V))
    (g : BrokenL2 μ b V), ∃! z : Wh × LinearMap.range (constantOp μ b) × Rh,
      IsStressSolution (devOp μ b o) (traceOp μ b) (stressDivOp μ b) G l (Fintype.card κ) Wh
        (LinearMap.range (constantOp μ b)) Rh F g z.1 (z.2.1 : BrokenL2 μ b V)
        (z.2.2 : BrokenL2 μ b (PiLp 2 fun _ : κ => V))

include hG hl

theorem afw_existsUnique_one : IsUniquelySolvable μ o (oneMesh c) G l
    (polyStress μ (oneMesh c) o 1)
    (LinearMap.range (rotationOp μ (oneMesh c) o (p0Pressure μ (oneMesh c)))) := by
  obtain ⟨_, _, _, h⟩ := (isFixture_oneMesh c).afw μ o
  exact existsUnique_weakSymmetry h hG hl

theorem afw_existsUnique_two : IsUniquelySolvable μ o (twoMesh c) G l
    (polyStress μ (twoMesh c) o 1)
    (LinearMap.range (rotationOp μ (twoMesh c) o (p0Pressure μ (twoMesh c)))) := by
  obtain ⟨_, _, _, h⟩ := (isFixture_twoMesh c).afw μ o
  exact existsUnique_weakSymmetry h hG hl

theorem miniStress_existsUnique_one : IsUniquelySolvable μ o (oneMesh c) G l
    (polyStress μ (oneMesh c) o (n + 1))
    (LinearMap.range (rotationOp μ (oneMesh c) o (p1Pressure μ (oneMesh c)))) := by
  obtain ⟨_, _, _, h⟩ := (isFixture_oneMesh c).miniStress μ o
  exact existsUnique_weakSymmetry h hG hl

theorem miniStress_existsUnique_two : IsUniquelySolvable μ o (twoMesh c) G l
    (polyStress μ (twoMesh c) o (n + 1))
    (LinearMap.range (rotationOp μ (twoMesh c) o (p1Pressure μ (twoMesh c)))) := by
  obtain ⟨_, _, _, h⟩ := (isFixture_twoMesh c).miniStress μ o
  exact existsUnique_weakSymmetry h hG hl

theorem taylorHoodStress_existsUnique_split : IsUniquelySolvable μ o (splitMesh (oneMesh c)) G l
    (polyStress μ (splitMesh (oneMesh c)) o 1) (LinearMap.range
      (rotationOp μ (splitMesh (oneMesh c)) o (p1Pressure μ (splitMesh (oneMesh c))))) := by
  obtain ⟨_, _, _, h⟩ := (isFixture_split_oneMesh c).taylorHoodStress μ o (inside_split c)
  exact existsUnique_weakSymmetry h hG hl

/-- **Symmetric stresses on one simplex**. -/
theorem johnsonMercier_existsUnique_one
    (F : Module.Dual ℝ (brokenContinuous (splitMesh (oneMesh c)) (V →L[ℝ] V) ×
      brokenContinuous (splitMesh (oneMesh c)) V)) (g : BrokenL2 μ (splitMesh (oneMesh c)) V) :
    ∃! z : symmStress μ (splitMesh (oneMesh c)) o 1 ×
        LinearMap.range (constantOp μ (splitMesh (oneMesh c))),
      IsStressSolution (devOp μ _ o) (traceOp μ _) (stressDivOp μ _) G l (Fintype.card κ)
        (symmStress μ (splitMesh (oneMesh c)) o 1) (LinearMap.range (constantOp μ _)) ⊥ F g z.1
        (z.2 : BrokenL2 μ (splitMesh (oneMesh c)) V) 0 := by
  obtain ⟨_, _, _, h⟩ := (isFixture_oneMesh c).johnsonMercier μ o
    fun K L h => (h (Subsingleton.elim K L)).elim
  exact existsUnique_symmStress h hG hl F g

/-- **Symmetric stresses on two simplices**. -/
theorem johnsonMercier_existsUnique_two
    (F : Module.Dual ℝ (brokenContinuous (splitMesh (twoMesh c)) (V →L[ℝ] V) ×
      brokenContinuous (splitMesh (twoMesh c)) V)) (g : BrokenL2 μ (splitMesh (twoMesh c)) V) :
    ∃! z : symmStress μ (splitMesh (twoMesh c)) o 1 ×
        LinearMap.range (constantOp μ (splitMesh (twoMesh c))),
      IsStressSolution (devOp μ _ o) (traceOp μ _) (stressDivOp μ _) G l (Fintype.card κ)
        (symmStress μ (splitMesh (twoMesh c)) o 1) (LinearMap.range (constantOp μ _)) ⊥ F g z.1
        (z.2 : BrokenL2 μ (splitMesh (twoMesh c)) V) 0 := by
  obtain ⟨_, _, _, h⟩ := (isFixture_twoMesh c).johnsonMercier μ o (centroid_notMem_twoMesh c)
  exact existsUnique_symmStress h hG hl F g

end Meshes

end NumericalAnalysis.Test
