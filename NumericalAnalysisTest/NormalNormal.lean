/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FiniteElement.Equilibrium
public import NumericalAnalysisTest.Mesh

/-!
# Displacements and stresses with jumps

On the mesh of two simplices there are displacements with continuous tangential components that are
not continuous, and stresses with continuous normal-normal component and discontinuous traction. So
the principle of virtual work of `IsEquilibrated.normalWork_eq` is more general than the usual one.
-/

@[expose] public section

open scoped InnerProductSpace

namespace NumericalAnalysis.Test

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (b : AffineBasis (Fin (n + 2)) ℝ V)

/-- The normal vector on the first simplex, zero on the second one. -/
noncomputable def normalJump (K : Bool) (_ : V) : V := if K then 0 else affineGrad (b.coord 0)

omit [FiniteDimensional ℝ V] in
/-- A face that is in both simplices is the one opposite to the vertex `0`. -/
theorem eq_or_eq_zero {K L : Bool} {i j : Fin (n + 2)}
    (h : meshFace (twoMesh b) K i = meshFace (twoMesh b) L j) : K = L ∨ i = 0 :=
  or_iff_not_imp_left.2 fun hKL => eq_zero_of_meshFace_eq b hKL h

theorem affineGrad_twoMesh (K : Bool) :
    ∃ c : ℝ, affineGrad ((twoMesh b K).coord 0) = c • affineGrad (b.coord 0) := by
  have h := affineGrad_coord_eq_of_face_eq (meshFace_zero b false K)
  rw [show twoMesh b false = b by simp [twoMesh]] at h
  exact ⟨_, h⟩

/-- **A tangential displacement** with a jump of the normal component. -/
theorem isTangential_normalJump : IsTangential (twoMesh b) ∅ (normalJump b) fun _ _ => 0 where
  hasFDerivWithinAt _ x _ := hasFDerivWithinAt_const _ x _
  continuousOn _ := continuousOn_const
  trace_eq K L i j h x _ w hw := by
    rcases eq_or_eq_zero b h with rfl | rfl
    · rfl
    · have h1 : ⟪affineGrad (b.coord 0), w⟫_ℝ = 0 := by
        obtain ⟨c, hc⟩ := affineGrad_twoMesh b K
        rw [← inner_affineGrad, hc, real_inner_smul_left] at hw
        refine (mul_eq_zero.1 hw).resolve_left ?_
        rintro rfl
        exact affineGrad_coord_ne_zero (twoMesh b K) 0 (hc.trans (zero_smul ℝ _))
      have h2 : ∀ K, ⟪normalJump b K x, w⟫_ℝ = 0 := fun K => by
        cases K
        · exact h1
        · exact inner_zero_left _
      rw [h2, h2]
  trace_eq_zero _ _ h := absurd h (Set.notMem_empty _)

/-- It is not continuous. -/
theorem not_isDisplacement_normalJump (v' : Bool → V → V →L[ℝ] V) :
    ¬ IsDisplacement (twoMesh b) ∅ (normalJump b) v' := fun h => by
  have h1 := h.trace_eq false true 0 0 (meshFace_zero b _ _) (twoMesh b false 1)
    (subset_convexHull ℝ _ ((mem_meshFace_iff b false 0 1).2 (by simp)))
  exact affineGrad_coord_ne_zero b 0 h1

/-- The matrix `g ⊗ t + t ⊗ g` on the first simplex, zero on the second one. -/
noncomputable def tractionJump (t : V) (K : Bool) (_ : V) : V →L[ℝ] V :=
  if K then 0 else InnerProductSpace.rankOne ℝ (affineGrad (b.coord 0)) t +
    InnerProductSpace.rankOne ℝ t (affineGrad (b.coord 0))

/-- **A normal-normal continuous stress**, if `t` is tangential. -/
theorem isNormalNormal_tractionJump {t : V} (ht : ⟪affineGrad (b.coord 0), t⟫_ℝ = 0) :
    IsNormalNormal (twoMesh b) ∅ (tractionJump b t) where
  normal K L i j h x _ := by
    rcases eq_or_eq_zero b h with rfl | rfl
    · rfl
    · obtain ⟨c, hc⟩ := affineGrad_twoMesh b K
      have h2 : ∀ K, ⟪affineGrad (b.coord 0),
          tractionJump b t K x (affineGrad (b.coord 0))⟫_ℝ = 0 := fun K => by
        cases K
        · simp [tractionJump, InnerProductSpace.rankOne_apply, real_inner_smul_right, ht,
            real_inner_comm (affineGrad (b.coord 0)) t]
        · simp [tractionJump]
      rw [hc, map_smul, map_smul, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right, h2, h2]
  normal_eq_zero _ _ h := absurd h (Set.notMem_empty _)

/-- Its traction is not continuous, if `t ≠ 0`. -/
theorem not_isEquilibrated_tractionJump {κ : Type*} [Fintype κ] (o : OrthonormalBasis κ ℝ V) {t : V}
    (h0 : t ≠ 0) (ht : ⟪affineGrad (b.coord 0), t⟫_ℝ = 0) (f : Bool → V → V)
    (s : κ → Bool → V → V) (s' : κ → Bool → V → V →L[ℝ] V) :
    ¬ IsEquilibrated (twoMesh b) ∅ o f (tractionJump b t) s s' := fun h => by
  have h1 := h.traction_eq (meshFace_zero b false true) (x := twoMesh b false 1)
    (subset_convexHull ℝ _ ((mem_meshFace_iff b false 0 1).2 (by simp)))
  have h2 : ‖affineGrad (b.coord 0)‖ ^ 2 • t = 0 := by
    simpa [twoMesh, tractionJump, InnerProductSpace.rankOne_apply, ht,
      real_inner_comm (affineGrad (b.coord 0)) t] using h1
  rcases smul_eq_zero.1 h2 with h3 | h3
  · exact affineGrad_coord_ne_zero b 0 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3))
  · exact h0 h3

end NumericalAnalysis.Test
