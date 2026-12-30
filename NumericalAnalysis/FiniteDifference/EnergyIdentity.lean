/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import Mathlib

/-!
# Energy identities for linear schemes of the transport equation

Schemes `(S u) j = a u (j - s) + b u j + c u (j + s)` on a finite commutative group `G`, for
instance `ZMod N` with `s = 1` (periodic grid). `ν` is the Courant number. The identities give the
stability in the discrete `L²` norm, and the failure of the centred scheme, without Fourier
analysis.

## Main results

* `upwind_energy`, `laxFriedrichs_energy`, `laxWendroff_energy`: the dissipation is the multiple
  `ν (1 - ν)`, `(1 - ν²) / 4`, `ν² (1 - ν²) / 4` of the norm of a difference of the solution.
* `centred_energy`: the explicit centred scheme increases the norm at every step.
-/

@[expose] public section

open Finset
open scoped InnerProductSpace

namespace NumericalAnalysis

variable {G E : Type*} [AddCommGroup G]

section Module

variable [AddCommGroup E] [Module ℝ E]

/-- A linear three-point scheme with shift `s`. -/
def threePoint (a b c : ℝ) (s : G) (u : G → E) : G → E :=
  fun j => a • u (j - s) + b • u j + c • u (j + s)

/-- The upwind scheme. -/
def upwind (ν : ℝ) (s : G) (u : G → E) : G → E := threePoint ν (1 - ν) 0 s u

/-- The Lax-Friedrichs scheme. -/
noncomputable def laxFriedrichs (ν : ℝ) (s : G) (u : G → E) : G → E :=
  threePoint ((1 + ν) / 2) 0 ((1 - ν) / 2) s u

/-- The Lax-Wendroff scheme. -/
noncomputable def laxWendroff (ν : ℝ) (s : G) (u : G → E) : G → E :=
  threePoint ((ν ^ 2 + ν) / 2) (1 - ν ^ 2) ((ν ^ 2 - ν) / 2) s u

/-- The explicit centred scheme. -/
noncomputable def centred (ν : ℝ) (s : G) (u : G → E) : G → E :=
  threePoint (ν / 2) 1 (-(ν / 2)) s u

end Module

variable [Fintype G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The norm of a three-point scheme in terms of the correlations of `u`. -/
theorem sum_norm_threePoint_sq (a b c : ℝ) (s : G) (u : G → E) :
    ∑ j, ‖threePoint a b c s u j‖ ^ 2 = (a ^ 2 + b ^ 2 + c ^ 2) * ∑ j, ‖u j‖ ^ 2 +
      2 * (b * (a + c)) * ∑ j, ⟪u j, u (j + s)⟫_ℝ +
      2 * (a * c) * ∑ j, ⟪u (j - s), u (j + s)⟫_ℝ := by
  have h1 : ∑ j, ‖u (j - s)‖ ^ 2 = ∑ j, ‖u j‖ ^ 2 :=
    Equiv.sum_comp (Equiv.subRight s) fun j => ‖u j‖ ^ 2
  have h2 : ∑ j, ‖u (j + s)‖ ^ 2 = ∑ j, ‖u j‖ ^ 2 :=
    Equiv.sum_comp (Equiv.addRight s) fun j => ‖u j‖ ^ 2
  have h3 : ∑ j, ⟪u (j - s), u j⟫_ℝ = ∑ j, ⟪u j, u (j + s)⟫_ℝ := by
    rw [← Equiv.sum_comp (Equiv.addRight s)]
    simp
  have h4 : ∀ j, ‖threePoint a b c s u j‖ ^ 2 = a ^ 2 * ‖u (j - s)‖ ^ 2 + b ^ 2 * ‖u j‖ ^ 2 +
      c ^ 2 * ‖u (j + s)‖ ^ 2 + 2 * (a * b) * ⟪u (j - s), u j⟫_ℝ +
      2 * (b * c) * ⟪u j, u (j + s)⟫_ℝ + 2 * (a * c) * ⟪u (j - s), u (j + s)⟫_ℝ := fun j => by
    rw [threePoint, norm_add_sq_real, norm_add_sq_real, inner_add_left]
    simp only [inner_smul_left, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      RCLike.conj_to_real]
    ring
  simp only [h4, sum_add_distrib, ← mul_sum, h1, h2, h3]
  ring

/-- **Upwind**: the dissipation is `ν (1 - ν)` times the norm of the first difference. -/
theorem upwind_energy (ν : ℝ) (s : G) (u : G → E) :
    ∑ j, ‖upwind ν s u j‖ ^ 2 = ∑ j, ‖u j‖ ^ 2 - ν * (1 - ν) * ∑ j, ‖u j - u (j - s)‖ ^ 2 := by
  have h : ∀ j, u j - u (j - s) = threePoint (-1) 1 0 s u j := fun j => by
    simp only [threePoint]; module
  simp only [upwind, h, sum_norm_threePoint_sq]
  ring

/-- **Lax-Friedrichs**: the dissipation is `(1 - ν²) / 4` times the norm of the centred
difference. -/
theorem laxFriedrichs_energy (ν : ℝ) (s : G) (u : G → E) :
    ∑ j, ‖laxFriedrichs ν s u j‖ ^ 2 =
      ∑ j, ‖u j‖ ^ 2 - (1 - ν ^ 2) / 4 * ∑ j, ‖u (j + s) - u (j - s)‖ ^ 2 := by
  have h : ∀ j, u (j + s) - u (j - s) = threePoint (-1) 0 1 s u j := fun j => by
    simp only [threePoint]; module
  simp only [laxFriedrichs, h, sum_norm_threePoint_sq]
  ring

/-- **Lax-Wendroff**: the dissipation is `ν² (1 - ν²) / 4` times the norm of the second
difference. -/
theorem laxWendroff_energy (ν : ℝ) (s : G) (u : G → E) :
    ∑ j, ‖laxWendroff ν s u j‖ ^ 2 = ∑ j, ‖u j‖ ^ 2 -
      ν ^ 2 * (1 - ν ^ 2) / 4 * ∑ j, ‖u (j + s) - (2 : ℝ) • u j + u (j - s)‖ ^ 2 := by
  have h : ∀ j, u (j + s) - (2 : ℝ) • u j + u (j - s) = threePoint 1 (-2) 1 s u j := fun j => by
    simp only [threePoint]; module
  simp only [laxWendroff, h, sum_norm_threePoint_sq]
  ring

/-- **The centred scheme** increases the norm for every `ν ≠ 0`. -/
theorem centred_energy (ν : ℝ) (s : G) (u : G → E) :
    ∑ j, ‖centred ν s u j‖ ^ 2 =
      ∑ j, ‖u j‖ ^ 2 + ν ^ 2 / 4 * ∑ j, ‖u (j + s) - u (j - s)‖ ^ 2 := by
  have h : ∀ j, u (j + s) - u (j - s) = threePoint (-1) 0 1 s u j := fun j => by
    simp only [threePoint]; module
  simp only [centred, h, sum_norm_threePoint_sq]
  ring

/-- Stability of the Lax-Wendroff scheme under the CFL condition. -/
theorem laxWendroff_energy_le {ν : ℝ} (hν : |ν| ≤ 1) (s : G) (u : G → E) :
    ∑ j, ‖laxWendroff ν s u j‖ ^ 2 ≤ ∑ j, ‖u j‖ ^ 2 := by
  rw [laxWendroff_energy]
  have : 0 ≤ 1 - ν ^ 2 := sub_nonneg.mpr ((sq_le_one_iff_abs_le_one ν).mpr hν)
  exact sub_le_self _ (by positivity)

/-- Stability of the Lax-Friedrichs scheme under the CFL condition. -/
theorem laxFriedrichs_energy_le {ν : ℝ} (hν : |ν| ≤ 1) (s : G) (u : G → E) :
    ∑ j, ‖laxFriedrichs ν s u j‖ ^ 2 ≤ ∑ j, ‖u j‖ ^ 2 := by
  rw [laxFriedrichs_energy]
  have : 0 ≤ 1 - ν ^ 2 := sub_nonneg.mpr ((sq_le_one_iff_abs_le_one ν).mpr hν)
  exact sub_le_self _ (by positivity)

end NumericalAnalysis
