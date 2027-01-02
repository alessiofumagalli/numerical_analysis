/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import Mathlib

/-!
# Diagonally dominant matrices and M-matrices

Vectors `ι → ℝ` carry the maximum norm.
-/

@[expose] public section

open Matrix

namespace NumericalAnalysis

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Strict diagonal dominance by rows. -/
def IsStrictDiagDominant (A : Matrix ι ι ℝ) : Prop :=
  ∀ i, ∑ j ∈ Finset.univ.erase i, |A i j| < |A i i|

/-- Nonsingular, nonpositive off-diagonal entries, entrywise nonnegative inverse. -/
structure IsMMatrix (A : Matrix ι ι ℝ) : Prop where
  isUnit : IsUnit A
  offDiag_nonpos : ∀ i j, i ≠ j → A i j ≤ 0
  inv_nonneg : ∀ i j, 0 ≤ A⁻¹ i j

/-- Discrete maximum principle. -/
theorem IsMMatrix.nonpos_of_mulVec_nonpos {A : Matrix ι ι ℝ} (hA : IsMMatrix A) {x : ι → ℝ}
    (hx : A *ᵥ x ≤ 0) : x ≤ 0 := by
  intro i
  have h : x = A⁻¹ *ᵥ (A *ᵥ x) := by
    rw [mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det A).mp hA.isUnit), one_mulVec]
  rw [h]
  exact Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hA.inv_nonneg i j) (hx j)

/-- The maximum principle where the sign of `A x` is known only at the points with `x i > 0`. -/
theorem IsMMatrix.nonpos_of_forall_pos {A : Matrix ι ι ℝ} (hA : IsMMatrix A) {x : ι → ℝ}
    (hx : ∀ i, 0 < x i → (A *ᵥ x) i ≤ 0) : x ≤ 0 := by
  have h1 : (fun i => max (x i) 0) ≤ 0 := hA.nonpos_of_mulVec_nonpos fun i => by
    rcases lt_or_ge 0 (x i) with hi | hi
    · refine (Finset.sum_le_sum fun j _ => ?_).trans (hx i hi)
      change A i j * max (x j) 0 ≤ A i j * x j
      rcases eq_or_ne i j with rfl | hij
      · rw [max_eq_left hi.le]
      · exact mul_le_mul_of_nonpos_left (le_max_left _ _) (hA.offDiag_nonpos i j hij)
    · refine Finset.sum_nonpos fun j _ => ?_
      change A i j * max (x j) 0 ≤ 0
      rcases eq_or_ne i j with rfl | hij
      · rw [max_eq_right hi, mul_zero]
      · exact mul_nonpos_of_nonpos_of_nonneg (hA.offDiag_nonpos i j hij) (le_max_right _ _)
  exact fun i => (le_max_left _ _).trans (h1 i)

/-- Strict row dominance with margin `δ` gives stability in the maximum norm, constant `1 / δ`. -/
theorem norm_le_of_diagDominant {A : Matrix ι ι ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hA : ∀ i, δ + ∑ j ∈ Finset.univ.erase i, |A i j| ≤ |A i i|) (x : ι → ℝ) :
    ‖x‖ ≤ 1 / δ * ‖A *ᵥ x‖ := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp [Subsingleton.elim x 0]
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => |x i|
  have hxi : ‖x‖ ≤ |x i| := (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr hi
  have hrow : (A *ᵥ x) i = A i i * x i + ∑ j ∈ Finset.univ.erase i, A i j * x j :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  have hoff : |∑ j ∈ Finset.univ.erase i, A i j * x j|
      ≤ (∑ j ∈ Finset.univ.erase i, |A i j|) * |x i| := by
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hi j) (abs_nonneg _)
  have hdiag : |A i i| * |x i| ≤ |(A *ᵥ x) i| + |∑ j ∈ Finset.univ.erase i, A i j * x j| := by
    rw [← abs_mul, eq_sub_of_add_eq hrow.symm]
    exact abs_sub _ _
  have hAx : |(A *ᵥ x) i| ≤ ‖A *ᵥ x‖ := norm_le_pi_norm (A *ᵥ x) i
  have hmul := mul_le_mul_of_nonneg_right (hA i) (abs_nonneg (x i))
  rw [one_div_mul_eq_div, le_div_iff₀ hδ]
  nlinarith

/-- Strict row dominance, positive diagonal, nonpositive off-diagonal entries: M-matrix. -/
theorem isMMatrix_of_diagDominant {A : Matrix ι ι ℝ}
    (hdom : IsStrictDiagDominant A)
    (hdiag : ∀ i, 0 < A i i) (hoff : ∀ i j, i ≠ j → A i j ≤ 0) : IsMMatrix A := by
  have hdet : IsUnit A.det :=
    (det_ne_zero_of_sum_row_lt_diag fun k => by simpa only [Real.norm_eq_abs] using hdom k).isUnit
  -- inverse positivity: `0 ≤ A x` implies `0 ≤ x`
  have hpos : ∀ x : ι → ℝ, 0 ≤ A *ᵥ x → 0 ≤ x := by
    intro x hx k
    by_contra hk
    have : Nonempty ι := ⟨k⟩
    obtain ⟨i, hi⟩ := Finite.exists_min x
    have hxi : x i < 0 := (hi k).trans_lt (not_le.mp hk)
    have hrow : (A *ᵥ x) i = A i i * x i + ∑ j ∈ Finset.univ.erase i, A i j * x j :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
    have hoff' : ∑ j ∈ Finset.univ.erase i, A i j * x j
        ≤ (∑ j ∈ Finset.univ.erase i, A i j) * x i := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun j hj =>
        mul_le_mul_of_nonpos_left (hi j) (hoff i j (Finset.ne_of_mem_erase hj).symm)
    have habs : ∑ j ∈ Finset.univ.erase i, |A i j| = -∑ j ∈ Finset.univ.erase i, A i j := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j hj =>
        abs_of_nonpos (hoff i j (Finset.ne_of_mem_erase hj).symm)
    have hd := hdom i
    rw [habs, abs_of_pos (hdiag i)] at hd
    have h0 : 0 ≤ (A *ᵥ x) i := hx i
    nlinarith
  refine ⟨(isUnit_iff_isUnit_det A).mpr hdet, hoff, fun i j => ?_⟩
  have h := hpos (A⁻¹ *ᵥ Pi.single j 1) (by
    rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
    exact Pi.single_nonneg.mpr zero_le_one) i
  simpa using h

end NumericalAnalysis
