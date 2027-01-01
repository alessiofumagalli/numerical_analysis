/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysisTest.Mesh
public import NumericalAnalysisTest.Reference

/-!
# Two meshes: one simplex, and two simplices with a common face

The hypotheses on a mesh (conformity, connected stars, regularity, faces on the boundary that can be
reached) hold for both, in any dimension.
-/

@[expose] public section

open Finset MeasureTheory

namespace NumericalAnalysis.Test

attribute [-simp] AffineBasis.linear_eq_sumCoords

variable {n : ℕ} {κ V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (b : AffineBasis (Fin (n + 2)) ℝ V)

/-- **The mesh of one simplex.** -/
abbrev oneMesh (_ : Unit) : AffineBasis (Fin (n + 2)) ℝ V := b

/-- Its boundary: all the faces. -/
def oneBoundary : Set (Set V) := {F | ∃ i, F = meshFace (oneMesh b) () i}

theorem mem_oneBoundary (K : Unit) (i : Fin (n + 2)) :
    meshFace (oneMesh b) K i ∈ oneBoundary b := ⟨i, rfl⟩

theorem face_injective {i j : Fin (n + 2)}
    (h : meshFace (oneMesh b) () i = meshFace (oneMesh b) () j) : i = j := by
  by_contra hij
  have h1 : b i ∈ meshFace (oneMesh b) () j := by
    obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq hij
    exact ⟨l, congrArg b hl⟩
  rw [← h] at h1
  obtain ⟨l, hl⟩ := h1
  exact Fin.succAbove_ne _ l (b.ind.injective hl)

theorem isConformingMesh_oneMesh : IsConformingMesh (oneMesh b) (oneBoundary b) where
  existsUnique K i hi := absurd (mem_oneBoundary b K i) hi
  opposite _ _ _ _ hne h := (hne (Prod.ext rfl (face_injective b h))).elim

/-- No face on the boundary is a face of two simplices. -/
theorem boundary_oneMesh (K L : Unit) (i j : Fin (n + 2)) (h : (K, i) ≠ (L, j))
    (h1 : meshFace (oneMesh b) K i = meshFace (oneMesh b) L j) :
    meshFace (oneMesh b) K i ∉ oneBoundary b :=
  (h (Prod.ext rfl (face_injective b h1))).elim

theorem boundary_twoMesh (K L : Bool) (i j : Fin (n + 2)) (h : (K, i) ≠ (L, j))
    (h1 : meshFace (twoMesh b) K i = meshFace (twoMesh b) L j) :
    meshFace (twoMesh b) K i ∉ twoBoundary b := by
  have hKL : K ≠ L := by
    rintro rfl
    exact h (Prod.ext rfl (eq_of_meshFace_eq b h1))
  rintro ⟨M, k, hk, h2⟩
  obtain rfl := eq_zero_of_meshFace_eq b hKL h1
  by_cases hM : K = M
  · subst hM
    exact hk (eq_of_meshFace_eq b h2).symm
  · exact hk (eq_zero_of_meshFace_eq b (Ne.symm hM) h2.symm)

/-- From every simplex a face on the boundary can be reached. -/
theorem reachable_oneMesh (K : Unit) : ∃ L i, (faceGraph (oneMesh b)).Reachable K L ∧
    meshFace (oneMesh b) L i ∈ oneBoundary b := ⟨K, 0, .rfl, mem_oneBoundary b K 0⟩

theorem reachable_twoMesh (K : Bool) : ∃ L i, (faceGraph (twoMesh b)).Reachable K L ∧
    meshFace (twoMesh b) L i ∈ twoBoundary b := ⟨K, 1, .rfl, K, 1, one_ne_zero, rfl⟩

theorem adj_twoMesh {K L : Bool} (h : K ≠ L) : (faceGraph (twoMesh b)).Adj K L :=
  ⟨h, 0, 0, meshFace_zero b K L⟩

/-- **The stars are connected.** -/
theorem preconnected_oneMesh (K : Unit) (i : Fin (n + 2)) :
    ((faceGraph (oneMesh b)).induce {L | oneMesh b K i ∈ Set.range (oneMesh b L)}).Preconnected :=
  fun K L => by rw [Subsingleton.elim K L]

theorem preconnected_twoMesh (K : Bool) (i : Fin (n + 2)) :
    ((faceGraph (twoMesh b)).induce {L | twoMesh b K i ∈ Set.range (twoMesh b L)}).Preconnected :=
  fun M L => by
    by_cases h : M = L
    · rw [h]
    · exact SimpleGraph.Adj.reachable (adj_twoMesh b fun h1 => h (Subtype.ext h1))

/-- The faces of the boundary are faces of the mesh. -/
theorem face_oneBoundary (F : Set V) (hF : F ∈ oneBoundary b) :
    ∃ K, ∃ i : Fin (n + 2), F = Set.range (oneMesh b K ∘ i.succAbove) :=
  ⟨(), hF⟩

theorem face_twoBoundary (F : Set V) (hF : F ∈ twoBoundary b) :
    ∃ K, ∃ i : Fin (n + 2), F = Set.range (twoMesh b K ∘ i.succAbove) := by
  obtain ⟨K, i, -, h⟩ := hF
  exact ⟨K, i, h⟩

theorem coord_mirror_apply (i : Fin (n + 2)) (x : V) :
    (mirror b).coord i x = b.coord i (fold b x) := by
  rw [← coord_mirror b, fold_fold]

theorem coord_mirror_zero (x : V) : (mirror b).coord 0 x = -b.coord 0 x := by
  rw [coord_mirror_apply, coord_fold]

theorem linear_coord_mirror_zero (b : AffineBasis (Fin (n + 2)) ℝ V) (v : V) :
    ((mirror b).coord 0).linear v = -(b.coord 0).linear v := by
  have h := coord_linear_sub (mirror b) 0 v 0
  have h1 := coord_linear_sub b 0 v 0
  rw [sub_zero] at h h1
  rw [h, h1, coord_mirror_zero, coord_mirror_zero]
  ring

/-- The two simplices have the same volume. -/
theorem volume_twoMesh [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]
    (K : Bool) : μ.real (convexHull ℝ (Set.range (twoMesh b K))) =
      μ.real (convexHull ℝ (Set.range b)) := by
  have h := measureReal_convexHull_eq_of_face_eq μ (b := twoMesh b) (meshFace_zero b false K)
  have h1 : (twoMesh b false).coord 0 (twoMesh b K 0) = if K then -1 else 1 :=
    coord_twoMesh_zero b K
  rw [h, h1]
  cases K <;> simp [twoMesh]

/-- **One simplex is a regular mesh**: one element around each node. -/
theorem isRegularMesh_oneMesh [Fintype κ] (o : κ → V) {ω h : ℝ} (hω : 0 ≤ ω)
    (hh : ∀ i j, ‖b i - b j‖ ≤ h) :
    IsRegularMesh (oneMesh b) o (fun _ => ω) (fun _ => h) 1 1
      ((∑ k, ∑ i, (b.coord i).linear (o k) ^ 2) * h ^ 2) where
  volume_nonneg _ := hω
  card_le _ _ := (card_le_univ _).trans_eq (by simp)
  edge_le _ _ _ _ := hh
  volume_le _ _ _ _ := (one_mul ω).ge
  height_le _ := le_rfl
  ratio_nonneg := zero_le_one
  shape_nonneg := by positivity

/-- **Two simplices are a regular mesh.** -/
theorem isRegularMesh_twoMesh [Fintype κ] (o : κ → V) {ω h γ : ℝ} (hω : 0 ≤ ω)
    (hh : ∀ K i j, ‖twoMesh b K i - twoMesh b K j‖ ≤ h)
    (hγ : ∀ K, (∑ k, ∑ i, ((twoMesh b K).coord i).linear (o k) ^ 2) * h ^ 2 ≤ γ) :
    IsRegularMesh (twoMesh b) o (fun _ => ω) (fun _ => h) 2 1 γ where
  volume_nonneg _ := hω
  card_le _ _ := (card_le_univ _).trans_eq (by simp)
  edge_le _ _ _ _ := hh _
  volume_le _ _ _ _ := (one_mul ω).ge
  height_le := hγ
  ratio_nonneg := zero_le_one
  shape_nonneg := (by positivity : (0 : ℝ) ≤ _).trans (hγ false)

end NumericalAnalysis.Test
