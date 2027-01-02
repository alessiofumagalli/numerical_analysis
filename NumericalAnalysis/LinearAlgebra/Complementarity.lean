/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.LinearAlgebra.DiagonalDominance

/-!
# Linear complementarity problems

The discrete obstacle problem: `u ≥ ψ`, `A u ≥ b`, and at every point one of the two is an equality.

## Main results

* `isComplementary_iff`: equivalence with the variational inequality on `{v ≥ ψ}`.
* `IsComplementary.le_of_supersolution`: for an M-matrix the solution is the smallest `w ≥ ψ` with
  `A w ≥ b`.
* `IsComplementary.eq`: uniqueness.
* `IsComplementary.abs_sub_le`: stability in the maximum norm with respect to obstacle and load.
-/

@[expose] public section

open Matrix Finset

namespace NumericalAnalysis

variable {ι : Type*} [Fintype ι]

/-- `u` is above the obstacle `ψ`, and the residual `A u - b` is nonnegative and vanishes where `u`
is not in contact. -/
structure IsComplementary (A : Matrix ι ι ℝ) (b ψ u : ι → ℝ) : Prop where
  obstacle_le : ψ ≤ u
  load_le : b ≤ A *ᵥ u
  eq_or_eq (i : ι) : (A *ᵥ u) i = b i ∨ u i = ψ i

/-- **Complementarity and variational inequality** are equivalent, for any matrix. -/
theorem isComplementary_iff {A : Matrix ι ι ℝ} {b ψ u : ι → ℝ} : IsComplementary A b ψ u ↔
    ψ ≤ u ∧ ∀ v, ψ ≤ v → 0 ≤ (A *ᵥ u - b) ⬝ᵥ (v - u) := by
  classical
  refine ⟨fun h => ⟨h.obstacle_le, fun v hv => sum_nonneg fun i _ => ?_⟩, fun ⟨h1, h2⟩ => ?_⟩
  · rcases h.eq_or_eq i with h1 | h1
    · simp [h1]
    · exact mul_nonneg (sub_nonneg.mpr (h.load_le i)) (by simpa [h1] using hv i)
  · have h3 : b ≤ A *ᵥ u := fun i => by
      have h4 := h2 (u + Pi.single i 1)
        (h1.trans (le_add_of_nonneg_right (Pi.single_nonneg.mpr zero_le_one)))
      simpa using h4
    refine ⟨h1, h3, fun i => ?_⟩
    have h4 := h2 (Function.update u i (ψ i)) fun j => by
      rcases eq_or_ne j i with rfl | hj
      · simp
      · simpa [hj] using h1 j
    have h5 : Function.update u i (ψ i) - u = Pi.single i (ψ i - u i) := by
      ext j
      rcases eq_or_ne j i with rfl | hj
      · simp
      · simp [hj]
    rw [h5, dotProduct_single, Pi.sub_apply] at h4
    by_contra! h6
    exact h4.not_gt (mul_neg_of_pos_of_neg (sub_pos.mpr ((h3 i).lt_of_ne' h6.1))
      (sub_neg.mpr ((h1 i).lt_of_ne' h6.2)))

namespace IsComplementary

variable [DecidableEq ι] {A : Matrix ι ι ℝ} {b b' ψ ψ' u u' w : ι → ℝ}

/-- **The solution is the smallest supersolution above the obstacle**, for an M-matrix. In
particular it grows with the load and with the obstacle. -/
theorem le_of_supersolution (h : IsComplementary A b ψ u) (hA : IsMMatrix A) (hw : ψ ≤ w)
    (hbw : b ≤ A *ᵥ w) : u ≤ w := by
  refine sub_nonpos.mp (hA.nonpos_of_forall_pos fun i hi => ?_)
  have h1 : u i ≠ ψ i := ((hw i).trans_lt (sub_pos.mp hi)).ne'
  rw [mulVec_sub, Pi.sub_apply, (h.eq_or_eq i).resolve_right h1]
  exact sub_nonpos.mpr (hbw i)

/-- Uniqueness for an M-matrix. -/
theorem eq (h : IsComplementary A b ψ u) (hA : IsMMatrix A) (h' : IsComplementary A b ψ u') :
    u = u' :=
  le_antisymm (h.le_of_supersolution hA h'.obstacle_le h'.load_le)
    (h'.le_of_supersolution hA h.obstacle_le h.load_le)

/-- **Stability in the maximum norm**, for an M-matrix with nonnegative row sums. The constant of
the obstacle is one, that of the load is a function `e` with `A e ≥ 1`. -/
theorem abs_sub_le (h : IsComplementary A b ψ u) (hA : IsMMatrix A)
    (h' : IsComplementary A b' ψ' u') (hrow : ∀ i, 0 ≤ ∑ j, A i j) {e : ι → ℝ}
    (he : ∀ i, 1 ≤ (A *ᵥ e) i) (i : ι) : |u i - u' i| ≤ ‖ψ - ψ'‖ + ‖b - b'‖ * e i := by
  have he0 : 0 ≤ e := fun i => by
    have := hA.nonpos_of_mulVec_nonpos (x := -e) (fun i => by
      rw [mulVec_neg, Pi.neg_apply]; exact neg_nonpos.mpr (zero_le_one.trans (he i))) i
    simpa using this
  have key : ∀ {b b' ψ ψ' u u' : ι → ℝ}, IsComplementary A b ψ u → IsComplementary A b' ψ' u' →
      ∀ i, u i ≤ u' i + (‖ψ - ψ'‖ + ‖b - b'‖ * e i) := fun {b b' ψ ψ' u u'} h h' => by
    refine h.le_of_supersolution (w := fun i => u' i + (‖ψ - ψ'‖ + ‖b - b'‖ * e i)) hA
      (fun i => ?_) fun i => ?_
    · have h1 := (Real.le_norm_self _).trans (norm_le_pi_norm (ψ - ψ') i)
      have h2 := h'.obstacle_le i
      have h3 := mul_nonneg (norm_nonneg (b - b')) (he0 i)
      rw [Pi.sub_apply] at h1
      linarith
    · have h1 := (Real.le_norm_self _).trans (norm_le_pi_norm (b - b') i)
      have h2 := h'.load_le i
      have h3 := mul_le_mul_of_nonneg_left (he i) (norm_nonneg (b - b'))
      have h4 := mul_nonneg (norm_nonneg (ψ - ψ')) (hrow i)
      have h5 : (A *ᵥ fun i => u' i + (‖ψ - ψ'‖ + ‖b - b'‖ * e i)) i =
          (A *ᵥ u') i + ‖ψ - ψ'‖ * ∑ j, A i j + ‖b - b'‖ * (A *ᵥ e) i := by
        simp only [mulVec, dotProduct, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun j _ => by ring
      rw [Pi.sub_apply] at h1
      linarith
  rw [_root_.abs_sub_le_iff]
  have h1 := key h h' i
  have h2 := key h' h i
  rw [norm_sub_rev ψ', norm_sub_rev b'] at h2
  exact ⟨by linarith, by linarith⟩

end IsComplementary

end NumericalAnalysis
