/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import Mathlib

/-!
# First order Taylor bound under a Lipschitz derivative

Vector valued, with the sharp constant `L / 2`; no second derivative is needed.
-/

@[expose] public section

open Set

namespace NumericalAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem norm_sub_sub_smul_deriv_le {g g' : ℝ → E} {a b L : ℝ} (hab : a ≤ b)
    (hg : ∀ t ∈ Icc a b, HasDerivAt g (g' t) t)
    (hL : ∀ t ∈ Icc a b, ‖g' t - g' a‖ ≤ L * (t - a)) :
    ‖g b - g a - (b - a) • g' a‖ ≤ L / 2 * (b - a) ^ 2 := by
  have hr : ∀ t ∈ Icc a b,
      HasDerivAt (fun s => g s - g a - (s - a) • g' a) (g' t - g' a) t := fun t ht => by
    have h := ((hg t ht).sub_const (g a)).sub (((hasDerivAt_id t).sub_const a).smul_const (g' a))
    rw [one_smul] at h
    exact h
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := fun s => g s - g a - (s - a) • g' a) (f' := fun t => g' t - g' a)
    (B := fun s => L / 2 * (s - a) ^ 2) (B' := fun s => L * (s - a))
    (fun t ht => (hr t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hr t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (by simp) (fun t => ?_)
    (fun t ht => hL t (Ico_subset_Icc_self ht)) (right_mem_Icc.mpr hab)
  have h := (((hasDerivAt_id t).sub_const a).pow 2).const_mul (L / 2)
  refine h.congr_deriv ?_
  change L / 2 * ((2 : ℕ) * (t - a) ^ 1 * 1) = L * (t - a)
  push_cast
  ring

end NumericalAnalysis
