/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FiniteElement.DiscreteInfSup
public import NumericalAnalysisTest.MeshFixtures

/-!
# The inf-sup condition on meshes with one and two simplices, in any dimension

The hypotheses of `exists_hasInfSup` hold for the two meshes, thus the theorems on the stable pairs
can be used there without hypotheses on the continuous problem.
-/

@[expose] public section

open Finset MeasureTheory
open scoped InnerProductSpace

namespace NumericalAnalysis.Test

attribute [-simp] AffineBasis.linear_eq_sumCoords

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (b : AffineBasis (Fin (n + 2)) ℝ V)

theorem isFaceToFace_oneMesh : IsFaceToFace (oneMesh b) :=
  fun _ _ _ _ _ i _ => ⟨i, rfl⟩

/-- On the two simplices the coordinate `0` has opposite signs: at the common points it is zero. -/
theorem isFaceToFace_twoMesh : IsFaceToFace (twoMesh b) := by
  intro K L x hx hx' i hi
  by_cases hKL : K = L
  · exact ⟨i, by rw [hKL]⟩
  by_cases h0 : i = 0
  · subst h0
    rw [AffineBasis.convexHull_eq_nonneg_coord] at hx hx'
    have h1 := hx 0
    have h2 := hx' 0
    revert hKL h1 h2 hi
    cases K <;> cases L
    · simp
    · intro _ h3 h1 h2
      change (mirror b).coord 0 x ≥ 0 at h2
      rw [coord_mirror_zero] at h2
      exact absurd (le_antisymm (neg_nonneg.1 h2) h1) h3
    · intro _ h3 h1 h2
      change (mirror b).coord 0 x ≠ 0 at h3
      change 0 ≤ (mirror b).coord 0 x at h1
      rw [coord_mirror_zero] at h1 h3
      exact absurd (neg_eq_zero.2 (le_antisymm (neg_nonneg.1 h1) h2)) h3
    · simp
  · exact ⟨i, by rw [twoMesh_of_ne b L h0, twoMesh_of_ne b K h0]⟩

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (μ : Measure V)
  [μ.IsAddHaarMeasure]

/-- **The inf-sup condition on one simplex**. -/
theorem exists_hasInfSup_oneMesh (k : ℕ) :
    ∃ β > 0, HasInfSup μ (oneMesh b) (oneBoundary b) (brokenPoly (oneMesh b) k) β :=
  exists_hasInfSup μ (isConformingMesh_oneMesh b) (isFaceToFace_oneMesh b) (face_oneBoundary b)
    (boundary_oneMesh b) (fun _ _ => .rfl) k

/-- **The inf-sup condition on two simplices**. -/
theorem exists_hasInfSup_twoMesh (k : ℕ) :
    ∃ β > 0, HasInfSup μ (twoMesh b) (twoBoundary b) (brokenPoly (twoMesh b) k) β :=
  exists_hasInfSup μ (isConformingMesh_twoMesh b) (isFaceToFace_twoMesh b) (face_twoBoundary b)
    (boundary_twoMesh b) (fun K L => by
      by_cases h : K = L
      · rw [h]
      · exact (adj_twoMesh b h).reachable) k

/-- One constant for all the degrees up to `k`. -/
theorem exists_hasInfSup_le_oneMesh (k : ℕ) :
    ∃ β > 0, ∀ j ≤ k, HasInfSup μ (oneMesh b) (oneBoundary b) (brokenPoly (oneMesh b) j) β := by
  obtain ⟨β, hβ, h⟩ := exists_hasInfSup_oneMesh b μ k
  exact ⟨β, hβ, fun j hj => h.mono (brokenPoly_mono hj)⟩

theorem exists_hasInfSup_le_twoMesh (k : ℕ) :
    ∃ β > 0, ∀ j ≤ k, HasInfSup μ (twoMesh b) (twoBoundary b) (brokenPoly (twoMesh b) j) β := by
  obtain ⟨β, hβ, h⟩ := exists_hasInfSup_twoMesh b μ k
  exact ⟨β, hβ, fun j hj => h.mono (brokenPoly_mono hj)⟩

/-! ### The pressures that are orthogonal to the divergences -/

omit [FiniteDimensional ℝ V] in
/-- The constants are orthogonal to the divergences. -/
theorem isOrthogonalToDivergence_const {𝒯 : Type*} [Fintype 𝒯]
    {b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V} {𝓑 : Set (Set V)} (hb : IsConformingMesh b 𝓑)
    {q : 𝒯 → V → ℝ} {c : ℝ} (hq : ∀ K, ∀ x ∈ convexHull ℝ (Set.range (b K)), q K x = c) :
    IsOrthogonalToDivergence μ b 𝓑 q := by
  intro u u' hu h0
  have h := IsDisplacement.sum_divergence_eq_zero (μ := μ) (b := b) (𝓑 := 𝓑) (w := fun _ => u)
    (w' := u') ⟨hu.hasFDerivWithinAt, hu.continuousOn, fun _ _ _ _ _ _ _ => rfl,
      fun K i hF x hx => h0 _ hF x hx⟩ hb
  rw [← mul_zero c, ← h, mul_sum]
  refine sum_congr rfl fun K _ => ?_
  rw [mul_left_comm, ← smul_eq_mul c, ← simplexAverage_smul]
  exact congrArg _ (simplexAverage_congr fun x hx => by rw [hq K x hx, smul_eq_mul])

/-- **On one simplex** only the constants are orthogonal to the divergences. -/
theorem isOrthogonalToDivergence_oneMesh_iff {g : V → ℝ} (hg : ContDiff ℝ 2 g) :
    IsOrthogonalToDivergence μ (oneMesh b) (oneBoundary b) (fun _ => g) ↔
      ∃ c, ∀ x ∈ convexHull ℝ (Set.range b), g x = c :=
  ⟨fun h => (h.exists_eq (isConformingMesh_oneMesh b) (isFaceToFace_oneMesh b) (face_oneBoundary b)
    (boundary_oneMesh b) (fun _ _ => .rfl) fun _ => hg).imp fun _ h => h (),
  fun ⟨_, hc⟩ => isOrthogonalToDivergence_const μ (isConformingMesh_oneMesh b) fun _ => hc⟩

/-- **On two simplices**: also the two values have to be equal. -/
theorem isOrthogonalToDivergence_twoMesh_iff (a : Bool → ℝ) :
    IsOrthogonalToDivergence μ (twoMesh b) (twoBoundary b) (fun K _ => a K) ↔
      a true = a false := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := h.exists_eq (isConformingMesh_twoMesh b) (isFaceToFace_twoMesh b)
      (face_twoBoundary b) (boundary_twoMesh b) (fun K L => by
        by_cases h : K = L
        · rw [h]
        · exact (adj_twoMesh b h).reachable) fun _ => contDiff_const
    rw [hc true _ (subset_convexHull ℝ _ ⟨0, rfl⟩), hc false _ (subset_convexHull ℝ _ ⟨0, rfl⟩)]
  · intro h
    exact isOrthogonalToDivergence_const μ (isConformingMesh_twoMesh b) (c := a false)
      fun K _ _ => by cases K <;> simp [h]

end NumericalAnalysis.Test
