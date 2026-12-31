/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import Mathlib

/-!
# Strang's lemmas

Error estimates for a discrete problem whose forms are not the restriction of the exact ones. The
discrete form has inf-sup constant `γ` on the discrete space.

## Main results

* `strang_third`: fully discrete formulation, with any interpolant of the exact solution.
* `strang_third_dual`: the estimate in a weaker norm, by duality.
* `strang_first`: conforming space, approximated forms.
* `strang_second`, `strang_second_of_bounded`: nonconforming space.
-/

@[expose] public section

namespace NumericalAnalysis

section Discrete

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] {ah : X →L[ℝ] Y →L[ℝ] ℝ} {γ : ℝ} {l : Y →L[ℝ] ℝ} {uh : X}

/-- **Third Strang lemma**: the distance of the discrete solution from any `z` is equivalent to the
dual norm of the consistency error `l - ah (z, ·)`. -/
theorem strang_third (hγ : 0 < γ) (h : ∀ x, γ * ‖x‖ ≤ ‖ah x‖) (hu : ah uh = l) (z : X) :
    ‖uh - z‖ ≤ ‖l - ah z‖ / γ ∧ ‖l - ah z‖ ≤ ‖ah‖ * ‖uh - z‖ := by
  rw [← hu, ← map_sub, le_div_iff₀ hγ, mul_comm]
  exact ⟨h _, ah.le_opNorm _⟩

/-- **Estimate in a weaker norm**: `r` reconstructs an element of `L` from a discrete one. For every
functional `g` of norm at most one, `w` is an interpolant of the solution of the dual problem, with
dual consistency error at most `δ`, and the primal consistency error at `w` is at most `ε`. -/
theorem strang_third_dual {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] (r : X →L[ℝ] L)
    (hu : ah uh = l) (z : X) {δ ε : ℝ}
    (h : ∀ g : L →L[ℝ] ℝ, ‖g‖ ≤ 1 → ∃ w, ‖g.comp r - ah.flip w‖ ≤ δ ∧ |(l - ah z) w| ≤ ε) :
    ‖r (uh - z)‖ ≤ δ * ‖uh - z‖ + ε := by
  obtain ⟨g, hg, hgr⟩ := exists_dual_vector'' ℝ (r (uh - z))
  obtain ⟨w, hw, hε⟩ := h g hg
  have h1 : g (r (uh - z)) = (g.comp r - ah.flip w) (uh - z) + (l - ah z) w := by
    rw [← hu]
    simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, map_sub]
    ring
  have h2 : ‖r (uh - z)‖ = g (r (uh - z)) := by simpa using hgr.symm
  rw [h2, h1]
  refine add_le_add ((Real.le_norm_self _).trans ?_) ((le_abs_self _).trans hε)
  exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)

end Discrete

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {Vh : Submodule ℝ W} {γ : ℝ}
  {lh : Vh →L[ℝ] ℝ} {uh : Vh} {u : W}

/-- **First Strang lemma**: `a` and `f` are the exact forms, `ah` and `lh` the discrete ones, on a
subspace `Vh` of the space of the solution. -/
theorem strang_first {a : W →L[ℝ] W →L[ℝ] ℝ} {f : W →L[ℝ] ℝ} {ah : Vh →L[ℝ] Vh →L[ℝ] ℝ}
    (hγ : 0 < γ) (h : ∀ v, γ * ‖v‖ ≤ ‖ah v‖) (hu : ∀ v ∈ Vh, a u v = f v) (huh : ah uh = lh)
    (vh : Vh) : ‖u - uh‖ ≤ (1 + ‖a‖ / γ) * ‖u - vh‖ +
      (‖(a vh).comp Vh.subtypeL - ah vh‖ + ‖f.comp Vh.subtypeL - lh‖) / γ := by
  have h1 : lh - ah vh = (a (u - vh)).comp Vh.subtypeL + ((a vh).comp Vh.subtypeL - ah vh) -
      (f.comp Vh.subtypeL - lh) := by
    ext v
    have h2 := hu v v.property
    simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
      map_sub]
    linarith
  have h3 : ‖(a (u - vh)).comp Vh.subtypeL‖ ≤ ‖a‖ * ‖u - vh‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (Submodule.norm_subtypeL_le Vh)).trans (a.le_opNorm _))
  have h4 : ‖lh - ah vh‖ ≤ ‖a‖ * ‖u - vh‖ + ‖(a vh).comp Vh.subtypeL - ah vh‖ +
      ‖f.comp Vh.subtypeL - lh‖ := by
    rw [h1]
    exact (norm_sub_le _ _).trans (by gcongr; exact (norm_add_le _ _).trans (by gcongr))
  have h5 := (strang_third hγ h huh vh).1
  calc ‖u - uh‖ ≤ ‖u - vh‖ + ‖(uh - vh : Vh)‖ := by
        rw [norm_sub_rev uh vh]
        exact norm_sub_le_norm_sub_add_norm_sub u (vh : W) uh
    _ ≤ ‖u - vh‖ + (‖a‖ * ‖u - vh‖ + ‖(a vh).comp Vh.subtypeL - ah vh‖ +
          ‖f.comp Vh.subtypeL - lh‖) / γ := by
        gcongr
        exact h5.trans (by gcongr)
    _ = _ := by ring

/-- **Second Strang lemma**: `W` contains the exact solution `u` and the discrete space. The form is
defined also for `u`, and `δ` bounds `ah (u - vh, ·)` in the dual of the discrete space, possibly by
a stronger norm of `u - vh`. -/
theorem strang_second {ah : W →ₗ[ℝ] Vh →L[ℝ] ℝ} (hγ : 0 < γ) (h : ∀ v : Vh, γ * ‖v‖ ≤ ‖ah v‖)
    (huh : ah uh = lh) (vh : Vh) {δ : ℝ} (hδ : ‖ah (u - vh)‖ ≤ δ) :
    ‖u - uh‖ ≤ ‖u - vh‖ + (δ + ‖lh - ah u‖) / γ := by
  have h1 : ah (uh - vh : Vh) = (lh - ah u) + ah (u - vh) := by
    rw [← huh, Submodule.coe_sub]
    simp only [map_sub]
    abel
  have h2 : ‖uh - vh‖ ≤ (δ + ‖lh - ah u‖) / γ := by
    rw [le_div_iff₀ hγ, mul_comm]
    refine (h _).trans ?_
    rw [h1]
    linarith [norm_add_le (lh - ah u) (ah (u - vh))]
  calc ‖u - uh‖ ≤ ‖u - vh‖ + ‖(uh - vh : Vh)‖ := by
        rw [norm_sub_rev uh vh]
        exact norm_sub_le_norm_sub_add_norm_sub u (vh : W) uh
    _ ≤ _ := by gcongr

/-- **Second Strang lemma** for a form bounded in the norm of `W`, with the lower bound: the
consistency error is a part of the error. -/
theorem strang_second_of_bounded {ah : W →L[ℝ] Vh →L[ℝ] ℝ} (hγ : 0 < γ)
    (h : ∀ v : Vh, γ * ‖v‖ ≤ ‖ah v‖) (huh : ah uh = lh) (vh : Vh) :
    ‖u - uh‖ ≤ (1 + ‖ah‖ / γ) * ‖u - vh‖ + ‖lh - ah u‖ / γ ∧
    ‖lh - ah u‖ ≤ ‖ah‖ * ‖u - uh‖ := by
  constructor
  · refine (strang_second (ah := (ah : W →ₗ[ℝ] Vh →L[ℝ] ℝ)) hγ h huh vh
      (ah.le_opNorm (u - vh))).trans_eq ?_
    simp only [ContinuousLinearMap.coe_coe]
    ring
  · rw [← huh, ← map_sub, norm_sub_rev u]
    exact ah.le_opNorm _

end NumericalAnalysis
