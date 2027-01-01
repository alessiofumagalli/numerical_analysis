/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Completion

/-!
# Spaces with a semidefinite inner product

The functions on a mesh have a semidefinite inner product, while mathlib has the product of two
spaces and the orthogonal projection only for a definite one. Here they are obtained from the
quotient.

## Main results

* `prodL2`, `inner_prodL2`: a pair of elements as an element of one space.
* `exists_projection`: the projection on a subspace of finite dimension, with its bound.
-/

@[expose] public section

open scoped InnerProductSpace

namespace NumericalAnalysis

variable {Y Z : Type*} [SeminormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [SeminormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-- A pair of elements of two spaces with a semidefinite inner product, as an element of one space
with an inner product. -/
noncomputable def prodL2 (Y Z : Type*) [SeminormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [SeminormedAddCommGroup Z] [InnerProductSpace ℝ Z] :
    Y × Z →ₗ[ℝ] WithLp 2 (SeparationQuotient Y × SeparationQuotient Z) :=
  (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap ∘ₗ
    (SeparationQuotient.mkCLM ℝ Y).toLinearMap.prodMap (SeparationQuotient.mkCLM ℝ Z).toLinearMap

theorem inner_prodL2 (x y : Y × Z) :
    ⟪prodL2 Y Z x, prodL2 Y Z y⟫_ℝ = ⟪x.1, y.1⟫_ℝ + ⟪x.2, y.2⟫_ℝ := by
  change ⟪SeparationQuotient.mk x.1, SeparationQuotient.mk y.1⟫_ℝ +
    ⟪SeparationQuotient.mk x.2, SeparationQuotient.mk y.2⟫_ℝ = _
  rw [SeparationQuotient.inner_mk_mk, SeparationQuotient.inner_mk_mk]

/-- **The orthogonal projection** on a subspace of finite dimension. It can be not unique. -/
theorem exists_projection (S : Submodule ℝ Y) [FiniteDimensional ℝ S] (y : Y) :
    ∃ v ∈ S, ‖v‖ ≤ ‖y‖ ∧ ∀ w ∈ S, ⟪y - v, w⟫_ℝ = 0 := by
  let Q := (SeparationQuotient.mkCLM ℝ Y).toLinearMap
  obtain ⟨v, hv, h⟩ := (Submodule.HasOrthogonalProjection.exists_orthogonal (K := S.map Q)) (Q y)
  obtain ⟨v, hv, rfl⟩ := hv
  have h2 : ∀ w ∈ S, ⟪y - v, w⟫_ℝ = 0 := fun w hw => by
    have h1 := h (Q w) ⟨w, hw, rfl⟩
    rw [← map_sub, real_inner_comm] at h1
    exact (SeparationQuotient.inner_mk_mk _ _).symm.trans h1
  refine ⟨v, hv, le_of_sq_le_sq ?_ (norm_nonneg _), h2⟩
  rw [← sub_add_cancel y v, norm_add_sq_real, h2 v hv]
  nlinarith [sq_nonneg ‖y - v‖]

end NumericalAnalysis
