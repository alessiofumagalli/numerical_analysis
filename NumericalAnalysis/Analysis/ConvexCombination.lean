/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Analysis.Taylor

/-!
# Convex combinations of the values of a function

In a normed space of any dimension, with a Lipschitz derivative.

## Main results

* `norm_sub_sub_fderiv_le`: first order Taylor formula, `M / 2 ‖y - x‖²`.
* `norm_sum_smul_sub_le`: a convex combination of values of `g` differs from the value at the
  barycentre by at most `M / 2` times the variance of the points.
* `sum_mul_norm_sub_sq_le`: the variance of `n` points at mutual distance at most `h` is at most
  `(1 - 1 / n) h² / 2`.
-/

@[expose] public section

open Set Finset
open scoped InnerProductSpace

namespace NumericalAnalysis

variable {X E ι : Type*} [NormedAddCommGroup X] [NormedAddCommGroup E] [NormedSpace ℝ E]

section Normed

variable [NormedSpace ℝ X] {s : Set X} {g : X → E} {g' : X → X →L[ℝ] E} {M : ℝ}

/-- First order Taylor formula on a convex set. -/
theorem norm_sub_sub_fderiv_le (hs : Convex ℝ s)
    (hg : ∀ x ∈ s, HasFDerivWithinAt g (g' x) s x)
    (hM : ∀ x ∈ s, ∀ y ∈ s, ‖g' y - g' x‖ ≤ M * ‖y - x‖) {x y : X} (hx : x ∈ s) (hy : y ∈ s) :
    ‖g y - g x - g' x (y - x)‖ ≤ M / 2 * ‖y - x‖ ^ 2 := by
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ s := fun t ht =>
    hs.add_smul_sub_mem hx hy ht
  have h := norm_sub_sub_smul_derivWithin_le (g := fun t : ℝ => g (x + t • (y - x)))
    (g' := fun t => g' (x + t • (y - x)) (y - x)) (L := M * ‖y - x‖ ^ 2) zero_le_one
    (fun t ht => by
      have h1 : HasDerivAt (fun t : ℝ => x + t • (y - x)) (y - x) t := by
        simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
      exact (hg _ (hseg t ht)).comp_hasDerivWithinAt t h1.hasDerivWithinAt hseg)
    (fun t ht => by
      rw [zero_smul, add_zero, ← sub_apply]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      have h2 := hM x hx _ (hseg t ht)
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1] at h2
      calc _ ≤ M * (t * ‖y - x‖) * ‖y - x‖ := by gcongr
        _ = _ := by ring)
  simp only [one_smul, zero_smul, add_zero, sub_zero, add_sub_cancel] at h
  exact h.trans (le_of_eq (by ring))

/-- A convex combination of values against the value at the barycentre `z`. -/
theorem norm_sum_smul_sub_le [Fintype ι] (hs : Convex ℝ s)
    (hg : ∀ x ∈ s, HasFDerivWithinAt g (g' x) s x)
    (hM : ∀ x ∈ s, ∀ y ∈ s, ‖g' y - g' x‖ ≤ M * ‖y - x‖) {w : ι → ℝ} {p : ι → X} {z : X}
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hz : ∑ i, w i • p i = z) (hp : ∀ i, p i ∈ s) :
    ‖∑ i, w i • g (p i) - g z‖ ≤ M / 2 * ∑ i, w i * ‖p i - z‖ ^ 2 := by
  have hzs : z ∈ s := hz ▸ hs.sum_mem (fun i _ => hw i) hw1 fun i _ => hp i
  have h1 : ∑ i, w i • (p i - z) = 0 := by
    simp only [smul_sub, sum_sub_distrib, ← sum_smul, hw1, hz, one_smul, sub_self]
  have h2 : ∑ i, w i • g (p i) - g z = ∑ i, w i • (g (p i) - g z - g' z (p i - z)) := by
    have h3 : ∑ i, w i • g' z (p i - z) = 0 := by
      simp only [← map_smul, ← map_sum, h1, map_zero]
    simp only [smul_sub, sum_sub_distrib, ← sum_smul, hw1, one_smul] at h3 ⊢
    rw [h3, sub_zero]
  rw [h2, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [norm_smul, Real.norm_of_nonneg (hw i)]
  calc _ ≤ w i * (M / 2 * ‖p i - z‖ ^ 2) := by
        gcongr
        exacts [hw i, norm_sub_sub_fderiv_le hs hg hM hzs (hp i)]
    _ = _ := by ring

end Normed

variable [InnerProductSpace ℝ X]

/-- The variance is the second moment minus the square of the mean. -/
theorem sum_mul_norm_sub_sq [Fintype ι] {w : ι → ℝ} {p : ι → X} {z : X} (hw1 : ∑ i, w i = 1)
    (hz : ∑ i, w i • p i = z) :
    ∑ i, w i * ‖p i - z‖ ^ 2 = ∑ i, w i * ‖p i‖ ^ 2 - ‖z‖ ^ 2 := by
  have h1 : ∑ i, w i * ⟪p i, z⟫_ℝ = ‖z‖ ^ 2 := by
    simp only [← real_inner_smul_left, ← sum_inner, hz, real_inner_self_eq_norm_sq]
  have h2 : ∀ i, w i * ‖p i - z‖ ^ 2 = w i * ‖p i‖ ^ 2 - 2 * (w i * ⟪p i, z⟫_ℝ) +
      w i * ‖z‖ ^ 2 := fun i => by rw [norm_sub_sq_real]; ring
  simp only [h2, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, h1, hw1]
  ring

/-- The variance in terms of the mutual distances. -/
theorem sum_mul_norm_sub_sq_eq [Fintype ι] {w : ι → ℝ} {p : ι → X} {z : X} (hw1 : ∑ i, w i = 1)
    (hz : ∑ i, w i • p i = z) :
    ∑ i, w i * ‖p i - z‖ ^ 2 = (∑ i, ∑ j, w i * w j * ‖p i - p j‖ ^ 2) / 2 := by
  have h1 : ∀ j, ∑ i, w i * ‖p i - p j‖ ^ 2 =
      ∑ i, w i * ‖p i - z‖ ^ 2 + ‖z - p j‖ ^ 2 := fun j => by
    have h2 : ∑ i, w i • (p i - p j) = z - p j := by
      simp only [smul_sub, sum_sub_distrib, ← sum_smul, hw1, hz, one_smul]
    have h3 := sum_mul_norm_sub_sq hw1 h2
    simp only [sub_sub_sub_cancel_right] at h3
    linarith
  rw [sum_comm]
  have h4 : ∀ j, ∑ i, w i * w j * ‖p i - p j‖ ^ 2 =
      w j * ∑ i, w i * ‖p i - z‖ ^ 2 + w j * ‖p j - z‖ ^ 2 := fun j => by
    rw [norm_sub_rev (p j) z, ← mul_add, ← h1 j, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  simp only [h4, sum_add_distrib, ← sum_mul, hw1]
  ring

/-- The variance of `n` points at mutual distance at most `h`. -/
theorem sum_mul_norm_sub_sq_le [Fintype ι] {w : ι → ℝ} {p : ι → X} {z : X} {h : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hz : ∑ i, w i • p i = z)
    (hp : ∀ i j, ‖p i - p j‖ ≤ h) :
    ∑ i, w i * ‖p i - z‖ ^ 2 ≤ (1 - 1 / Fintype.card ι) * h ^ 2 / 2 := by
  classical
  rw [sum_mul_norm_sub_sq_eq hw1 hz]
  have h1 : ∑ i, ∑ j, w i * w j * ‖p i - p j‖ ^ 2 ≤ (1 - ∑ i, w i ^ 2) * h ^ 2 := by
    have h2 : ∀ i j, w i * w j * ‖p i - p j‖ ^ 2 ≤
        w i * w j * h ^ 2 - if i = j then w i ^ 2 * h ^ 2 else 0 := fun i j => by
      split_ifs with hij
      · subst hij
        simp only [sub_self, norm_zero]
        exact le_of_eq (by ring)
      · rw [sub_zero]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hp i j) 2)
          (mul_nonneg (hw i) (hw j))
    refine (sum_le_sum fun i _ => sum_le_sum fun j _ => h2 i j).trans (le_of_eq ?_)
    simp only [sum_sub_distrib, sum_ite_eq, Finset.mem_univ, ite_true, ← sum_mul, ← mul_sum, hw1]
    ring
  have h3 : 1 / (Fintype.card ι : ℝ) ≤ ∑ i, w i ^ 2 := by
    have h4 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset ι)) (f := w)
    rw [hw1, one_pow, card_univ] at h4
    have h5 : 0 < (Fintype.card ι : ℝ) := by
      by_contra h6
      have : (Fintype.card ι : ℝ) = 0 := le_antisymm (not_lt.mp h6) (Nat.cast_nonneg _)
      rw [this, zero_mul] at h4
      linarith
    rwa [div_le_iff₀ h5, mul_comm]
  have h7 : (1 - ∑ i, w i ^ 2) * h ^ 2 ≤ (1 - 1 / Fintype.card ι) * h ^ 2 := by gcongr
  linarith

end NumericalAnalysis
