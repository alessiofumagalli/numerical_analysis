/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FiniteElement.MeshIntegration
public import NumericalAnalysis.FiniteElement.QuasiInterpolation

/-!
# The hypotheses on the meshes can be satisfied

Two simplices with a common face, in any dimension: `b` and its image under the affine map that
is the identity on the face opposite to the vertex `0` and sends `b 0` to `2 b 1 - b 0`.
-/

@[expose] public section

open Set

namespace NumericalAnalysis.Test

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (b : AffineBasis (Fin (n + 2)) ℝ V)

/-- The affine map that fixes the face opposite to the vertex `0` and exchanges its two sides. -/
noncomputable def fold : V →ᵃ[ℝ] V :=
  AffineMap.id ℝ V +
    (LinearMap.id.smulRight ((2 : ℝ) • (b 1 - b 0)) : ℝ →ₗ[ℝ] V).toAffineMap.comp (b.coord 0)

theorem fold_apply (x : V) : fold b x = x + b.coord 0 x • (2 : ℝ) • (b 1 - b 0) := rfl

theorem coord_fold (x : V) : b.coord 0 (fold b x) = -b.coord 0 x := by
  have h1 := coord_linear_sub b 0 (b 1) (b 0)
  have h2 := coord_linear_sub b 0 (fold b x) x
  rw [b.coord_apply_eq, b.coord_apply_ne (by simp), zero_sub] at h1
  rw [fold_apply, add_sub_cancel_left, map_smul, map_smul, h1, smul_eq_mul, smul_eq_mul] at h2
  rw [fold_apply]
  linarith

theorem fold_fold (x : V) : fold b (fold b x) = x := by
  rw [fold_apply, coord_fold, fold_apply]
  module

theorem fold_involutive : Function.Involutive (fold b) := fold_fold b

/-- The simplex on the other side of the face opposite to the vertex `0`. -/
noncomputable def mirror : AffineBasis (Fin (n + 2)) ℝ V where
  toFun := fold b ∘ b
  ind' := b.ind.map' (fold b) (fold_involutive b).injective
  tot' := by
    rw [range_comp]
    exact (fold b).span_eq_top_of_surjective (fold_involutive b).surjective b.tot

theorem mirror_apply (i : Fin (n + 2)) : mirror b i = fold b (b i) := rfl

theorem mirror_of_ne {i : Fin (n + 2)} (hi : i ≠ 0) : mirror b i = b i := by
  rw [mirror_apply, fold_apply, b.coord_apply_ne hi.symm, zero_smul, add_zero]

/-- **The coordinates of the second simplex** are the ones of the image in the first one. -/
theorem coord_mirror (i : Fin (n + 2)) (x : V) :
    (mirror b).coord i (fold b x) = b.coord i x := by
  have h := affine_apply_eq_sum b (((mirror b).coord i).comp (fold b)) x
  rw [AffineMap.comp_apply] at h
  rw [h, Finset.sum_eq_single i]
  · rw [AffineMap.comp_apply, ← mirror_apply, AffineBasis.coord_apply_eq, smul_eq_mul, mul_one]
  · intro j _ hj
    rw [AffineMap.comp_apply, ← mirror_apply, AffineBasis.coord_apply_ne _ hj.symm, smul_zero]
  · exact fun h => absurd (Finset.mem_univ i) h

/-- **The mesh of two simplices.** -/
noncomputable def twoMesh (K : Bool) : AffineBasis (Fin (n + 2)) ℝ V := if K then mirror b else b

/-- Its boundary: all the faces but the common one. -/
def twoBoundary : Set (Set V) := {F | ∃ K, ∃ i ≠ 0, F = meshFace (twoMesh b) K i}

theorem coord_twoMesh_zero (K : Bool) : b.coord 0 (twoMesh b K 0) = if K then -1 else 1 := by
  cases K
  · simp [twoMesh]
  · simp [twoMesh, mirror_apply, coord_fold]

theorem twoMesh_of_ne (K : Bool) {i : Fin (n + 2)} (hi : i ≠ 0) : twoMesh b K i = b i := by
  cases K
  · simp [twoMesh]
  · simp [twoMesh, mirror_of_ne b hi]

/-- The vertex `0` of one simplex is not a vertex of the other one. -/
theorem twoMesh_zero_ne {K L : Bool} (h : K ≠ L) (i : Fin (n + 2)) :
    twoMesh b L i ≠ twoMesh b K 0 := by
  intro h1
  have h2 := congrArg (b.coord 0) h1
  rw [coord_twoMesh_zero] at h2
  by_cases hi : i = 0
  · rw [hi, coord_twoMesh_zero] at h2
    revert h h2
    cases K <;> cases L <;> norm_num
  · rw [twoMesh_of_ne b L hi, b.coord_apply_ne (Ne.symm hi)] at h2
    revert h2
    cases K <;> norm_num

theorem mem_meshFace_iff (K : Bool) (i j : Fin (n + 2)) :
    twoMesh b K j ∈ meshFace (twoMesh b) K i ↔ j ≠ i := by
  constructor
  · rintro ⟨l, hl⟩ rfl
    exact Fin.succAbove_ne _ l ((twoMesh b K).ind.injective hl)
  · intro h
    obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq h
    exact ⟨l, congrArg (twoMesh b K) hl⟩

theorem eq_of_meshFace_eq {K : Bool} {i j : Fin (n + 2)}
    (h : meshFace (twoMesh b) K i = meshFace (twoMesh b) K j) : i = j := by
  by_contra hij
  have h1 := (mem_meshFace_iff b K j i).2 hij
  rw [← h] at h1
  exact (mem_meshFace_iff b K i i).1 h1 rfl

theorem eq_zero_of_meshFace_eq {K L : Bool} (hKL : K ≠ L) {i j : Fin (n + 2)}
    (h : meshFace (twoMesh b) K i = meshFace (twoMesh b) L j) : i = 0 := by
  by_contra hi
  have h1 := (mem_meshFace_iff b K i 0).2 (Ne.symm hi)
  rw [h] at h1
  obtain ⟨l, hl⟩ := h1
  exact twoMesh_zero_ne b hKL _ hl

theorem meshFace_zero (K L : Bool) :
    meshFace (twoMesh b) K 0 = meshFace (twoMesh b) L 0 := by
  refine congrArg range (funext fun l => ?_)
  change twoMesh b K _ = twoMesh b L _
  rw [twoMesh_of_ne b K (Fin.succAbove_ne _ l), twoMesh_of_ne b L (Fin.succAbove_ne _ l)]

/-- **A conforming mesh exists**, in any dimension. -/
theorem isConformingMesh_twoMesh : IsConformingMesh (twoMesh b) (twoBoundary b) where
  existsUnique K i hi := by
    have hi0 : i = 0 := by_contra fun h => hi ⟨K, i, h, rfl⟩
    subst hi0
    refine ⟨(!K, 0), ⟨by simp, meshFace_zero b _ _⟩, fun ⟨L, j⟩ ⟨h1, h2⟩ => ?_⟩
    change meshFace (twoMesh b) L j = meshFace (twoMesh b) K 0 at h2
    by_cases hL : L = K
    · subst hL
      exact absurd (congrArg (Prod.mk L) (eq_of_meshFace_eq b h2)) h1
    · rw [eq_zero_of_meshFace_eq b hL h2, (Bool.eq_not).2 hL]
  opposite K L i j hne h := by
    have hKL : K ≠ L := by
      rintro rfl
      exact hne (Prod.ext rfl (eq_of_meshFace_eq b h))
    obtain rfl := eq_zero_of_meshFace_eq b hKL h
    obtain rfl := eq_zero_of_meshFace_eq b hKL.symm h.symm
    have h1 := coord_twoMesh_zero b true
    have h2 := coord_mul_coord_of_face_eq h
    revert hKL h2
    cases K <;> cases L
    · simp
    · intro _ _
      exact h1.trans_lt (by norm_num)
    · intro _ h3
      have h4 : (twoMesh b false).coord 0 (twoMesh b true 0) = -1 := h1
      rw [h4, neg_one_mul] at h3
      linarith
    · simp

end NumericalAnalysis.Test
