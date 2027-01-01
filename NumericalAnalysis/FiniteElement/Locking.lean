/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Locking on a structured mesh of triangles

A square is divided in `N × N` cells, and each cell in two triangles with the diagonal from the
lower left to the upper right corner. The only continuous and piecewise affine displacement with
zero divergence, zero on the left and lower sides, is zero.

## Main results

* `exists_norm_le_mul_norm`: on a space of finite dimension, a linear map that vanishes only
  where another one does controls it.
* `eq_zero_of_divergence_eq_zero`: the displacement is zero at all the nodes.
-/

@[expose] public section

open scoped InnerProductSpace

namespace NumericalAnalysis

/-- **Control of a linear map with another one** on a space of finite dimension: if `E` vanishes
where `D` does, then `‖E u‖ ≤ C ‖D u‖`. The constant is not explicit. -/
theorem exists_norm_le_mul_norm {U X Y : Type*} [AddCommGroup U] [Module ℝ U]
    [FiniteDimensional ℝ U] [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (E : U →ₗ[ℝ] X) (D : U →ₗ[ℝ] Y)
    (h : ∀ u, ‖D u‖ = 0 → ‖E u‖ = 0) : ∃ C, 0 ≤ C ∧ ∀ u, ‖E u‖ ≤ C * ‖D u‖ := by
  let E' : U →ₗ[ℝ] SeparationQuotient X := (SeparationQuotient.mkCLM ℝ X).toLinearMap ∘ₗ E
  let D' : U →ₗ[ℝ] SeparationQuotient Y := (SeparationQuotient.mkCLM ℝ Y).toLinearMap ∘ₗ D
  have hE : ∀ u, ‖E' u‖ = ‖E u‖ := fun u => SeparationQuotient.norm_mk (E u)
  have hD : ∀ u, ‖D' u‖ = ‖D u‖ := fun u => SeparationQuotient.norm_mk (D u)
  have h1 : LinearMap.ker D' ≤ LinearMap.ker E' := fun u hu => by
    rw [LinearMap.mem_ker, ← norm_eq_zero, hE]
    exact h u (by rw [← hD, LinearMap.mem_ker.1 hu, norm_zero])
  let T : LinearMap.range D' →L[ℝ] SeparationQuotient X := LinearMap.toContinuousLinearMap
    ((LinearMap.ker D').liftQ E' h1 ∘ₗ D'.quotKerEquivRange.symm.toLinearMap)
  refine ⟨‖T‖, norm_nonneg _, fun u => ?_⟩
  have h2 : T ⟨D' u, u, rfl⟩ = E' u := by
    change (LinearMap.ker D').liftQ E' h1 (D'.quotKerEquivRange.symm ⟨D' u, u, rfl⟩) = _
    have h3 : D'.quotKerEquivRange.symm ⟨D' u, u, rfl⟩ = (LinearMap.ker D').mkQ u := by
      rw [LinearEquiv.symm_apply_eq]
      rfl
    rw [h3]
    rfl
  rw [← hE, ← h2, ← hD]
  exact T.le_opNorm _

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The node `(i, j)` of a grid of size `h` with origin `x₀`. -/
noncomputable def gridNode (o : OrthonormalBasis (Fin 2) ℝ V) (x₀ : V) (h : ℝ) (i j : ℕ) : V :=
  x₀ + (h * i) • o 0 + (h * j) • o 1

/-- **No displacement with zero divergence**: `A i j` and `B i j` are the affine displacements on
the lower and on the upper triangle of the cell `(i, j)`, with values `w` at the nodes. -/
theorem eq_zero_of_divergence_eq_zero (o : OrthonormalBasis (Fin 2) ℝ V) (x₀ : V) {h : ℝ}
    {N : ℕ} {w : ℕ → ℕ → V} {A B : ℕ → ℕ → V →ᵃ[ℝ] V}
    (hA : ∀ i < N, ∀ j < N, A i j (gridNode o x₀ h i j) = w i j ∧
      A i j (gridNode o x₀ h (i + 1) j) = w (i + 1) j ∧
      A i j (gridNode o x₀ h (i + 1) (j + 1)) = w (i + 1) (j + 1))
    (hB : ∀ i < N, ∀ j < N, B i j (gridNode o x₀ h i j) = w i j ∧
      B i j (gridNode o x₀ h i (j + 1)) = w i (j + 1) ∧
      B i j (gridNode o x₀ h (i + 1) (j + 1)) = w (i + 1) (j + 1))
    (hA0 : ∀ i < N, ∀ j < N, LinearMap.trace ℝ V (A i j).linear = 0)
    (hB0 : ∀ i < N, ∀ j < N, LinearMap.trace ℝ V (B i j).linear = 0)
    (hl : ∀ j ≤ N, w 0 j = 0) (hd : ∀ i ≤ N, w i 0 = 0) : ∀ j ≤ N, ∀ i ≤ N, w i j = 0 := by
  -- the differences between neighbours
  have h1 : ∀ i j, gridNode o x₀ h (i + 1) j - gridNode o x₀ h i j = h • o 0 := fun i j => by
    simp only [gridNode]
    push_cast
    module
  have h2 : ∀ i j, gridNode o x₀ h i (j + 1) - gridNode o x₀ h i j = h • o 1 := fun i j => by
    simp only [gridNode]
    push_cast
    module
  have h3 : ∀ (g : V →ᵃ[ℝ] V) (x y : V) k, y - x = h • o k →
      h * ⟪o k, g.linear (o k)⟫_ℝ = ⟪o k, g y - g x⟫_ℝ := fun g x y k hk => by
    have h4 := g.linear_apply_vsub y x
    rw [vsub_eq_sub, vsub_eq_sub, hk, map_smul] at h4
    rw [← h4, real_inner_smul_right]
  -- the divergence on the two triangles
  have h4 : ∀ i < N, ∀ j < N, ⟪o 0, w (i + 1) j - w i j⟫_ℝ +
      ⟪o 1, w (i + 1) (j + 1) - w (i + 1) j⟫_ℝ = 0 := fun i hi j hj => by
    obtain ⟨e1, e2, e3⟩ := hA i hi j hj
    have h5 := hA0 i hi j hj
    rw [LinearMap.trace_eq_sum_inner _ o, Fin.sum_univ_two] at h5
    rw [← e1, ← e2, ← e3, ← h3 _ _ _ 0 (h1 i j), ← h3 _ _ _ 1 (h2 (i + 1) j), ← mul_add, h5,
      mul_zero]
  have h5 : ∀ i < N, ∀ j < N, ⟪o 0, w (i + 1) (j + 1) - w i (j + 1)⟫_ℝ +
      ⟪o 1, w i (j + 1) - w i j⟫_ℝ = 0 := fun i hi j hj => by
    obtain ⟨e1, e2, e3⟩ := hB i hi j hj
    have h5 := hB0 i hi j hj
    rw [LinearMap.trace_eq_sum_inner _ o, Fin.sum_univ_two] at h5
    rw [← e1, ← e2, ← e3, ← h3 _ _ _ 0 (h1 i (j + 1)), ← h3 _ _ _ 1 (h2 i j), ← mul_add, h5,
      mul_zero]
  intro j
  induction j with
  | zero => exact fun _ => hd
  | succ j ihj =>
    intro hj i
    induction i with
    | zero => exact fun _ => hl _ hj
    | succ i ihi =>
      intro hi
      have h6 := h4 i hi j hj
      have h7 := h5 i hi j hj
      rw [ihj (by omega) (i + 1) hi, ihj (by omega) i (by omega), sub_zero, sub_zero,
        inner_zero_right, zero_add] at h6
      rw [ihi (by omega), ihj (by omega) i (by omega), sub_zero, sub_zero, inner_zero_right,
        add_zero] at h7
      rw [← o.sum_repr (w (i + 1) (j + 1)), Fin.sum_univ_two, o.repr_apply_apply,
        o.repr_apply_apply, h6, h7, zero_smul, zero_smul, add_zero]

end NumericalAnalysis
