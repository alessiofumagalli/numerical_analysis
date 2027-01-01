/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FiniteVolume.FluxLimiter

/-!
# Flux limiters with numbers
-/

@[expose] public section

open Finset

namespace NumericalAnalysis.Test

/-! ### Values of the limiters -/

theorem minmod_values : minmod (-1) = 0 ∧ minmod (1 / 2) = 1 / 2 ∧ minmod 3 = 1 := by
  norm_num [minmod]

theorem superbee_values : superbee (-1) = 0 ∧ superbee (1 / 4) = 1 / 2 ∧ superbee (3 / 4) = 1 ∧
    superbee (3 / 2) = 3 / 2 ∧ superbee 3 = 2 := by
  norm_num [superbee]

theorem monotonizedCentral_values : monotonizedCentral (1 / 4) = 1 / 2 ∧
    monotonizedCentral 1 = 1 ∧ monotonizedCentral 2 = 3 / 2 ∧ monotonizedCentral 4 = 2 := by
  norm_num [monotonizedCentral]

theorem vanLeer_values : vanLeer (-2) = 0 ∧ vanLeer 1 = 1 ∧ vanLeer 3 = 3 / 2 := by
  norm_num [vanLeer, abs_of_pos, abs_of_neg]

/-- All the limiters are one for equal jumps. -/
theorem IsLimiter.map_one {φ : ℝ → ℝ} (h : IsLimiter φ) : φ 1 = 1 := by
  simpa [sub_eq_zero] using h.abs_sub_one_le 1

theorem minmod_one : minmod 1 = 1 := IsLimiter.map_one isLimiter_minmod

theorem superbee_one : superbee 1 = 1 := IsLimiter.map_one isLimiter_superbee

/-- Lax and Wendroff is outside the region. -/
theorem not_isLimiter_one : ¬ IsLimiter 1 := fun h => by simpa using h.map_zero

/-- Beam and Warming is outside the region. -/
theorem not_isLimiter_id : ¬ IsLimiter id := fun h => by
  have := h.le_two 3
  norm_num at this

theorem superbee_ratio_bound : |superbee (1 / 4) / (1 / 4) - superbee 5| ≤ 2 :=
  isLimiter_superbee.abs_div_sub_le _ _

/-- The bound two is attained by superbee. -/
theorem superbee_ratio_sharp : |superbee (1 / 4) / (1 / 4) - superbee 0| = 2 := by
  norm_num [superbee]

/-- Lax and Wendroff does not satisfy the condition. -/
theorem one_ratio : ¬ ∀ a b : ℝ, |(1 : ℝ → ℝ) a / a - (1 : ℝ → ℝ) b| ≤ 2 := fun h => by
  have := h (1 / 4) 1
  norm_num at this

/-! ### A jump on the line -/

/-- One on the left of zero and zero on the right. -/
def stepDown (j : ℤ) : ℝ := if j ≤ 0 then 1 else 0

theorem antitone_jump : Antitone stepDown := fun i j hij => by
  unfold stepDown
  split_ifs <;> first | omega | norm_num

theorem monotone_neg_jump : Monotone fun j => -stepDown j := fun _ _ h =>
  neg_le_neg (antitone_jump h)

theorem jumpRatio_jump : jumpRatio 1 stepDown 0 = 0 ∧ jumpRatio 1 stepDown 1 = 0 := by
  norm_num [jumpRatio, stepDown]

theorem jumpRatio_sq : jumpRatio 1 (fun j : ℤ => (j : ℝ) ^ 2) 2 = 3 / 5 := by
  norm_num [jumpRatio]

/-- Lax and Wendroff with Courant number `1 / 2` creates the value `9 / 8`. -/
theorem laxWendroff_overshoot : limitedStep 1 (1 / 2) 1 stepDown 0 = 9 / 8 := by
  norm_num [limitedStep, stepDown]

/-- With a limiter the values are those of upwind. -/
theorem minmod_jump : limitedStep minmod (1 / 2) 1 stepDown 0 = 1 ∧
    limitedStep minmod (1 / 2) 1 stepDown 1 = 1 / 2 := by
  norm_num [limitedStep, stepDown, jumpRatio, minmod]

/-- On a parabola the limiter is active: `1 / 2` of the jump `3` and `1 / 8` of the correction. -/
theorem minmod_sq : limitedStep minmod (1 / 2) 1 (fun j : ℤ => (j : ℝ) ^ 2) 2 = 9 / 4 := by
  norm_num [limitedStep, jumpRatio, minmod]

theorem limitedStep_zero_jump : limitedStep 0 (1 / 4) 1 stepDown 1 = 1 / 4 := by
  rw [limitedStep_zero]
  norm_num [upwind, threePoint, stepDown]

theorem upwind_eq_limitedStep (u : ZMod 5 → ℝ) : upwind (1 / 3) 1 u = limitedStep 0 (1 / 3) 1 u :=
  (limitedStep_zero _ _ _).symm

theorem laxWendroff_eq_limitedStep (u : ZMod 5 → ℝ) :
    laxWendroff (1 / 3) 1 u = limitedStep 1 (1 / 3) 1 u := (limitedStep_one _ _ _).symm

theorem laxWendroff_jump : laxWendroff (1 / 2) 1 stepDown 0 = 9 / 8 := by
  rw [← limitedStep_one, laxWendroff_overshoot]

/-! ### Bounds -/

/-- The bound fails without limiter, as the value `9 / 8` shows. -/
theorem laxWendroff_not_mem : ¬ ∀ ν ∈ Set.Icc (0 : ℝ) 1, ∀ (u : ℤ → ℝ) (j : ℤ),
    limitedStep 1 ν 1 u j ∈ Set.uIcc (u (j - 1)) (u j) := fun h => by
  have h1 := h (1 / 2) ⟨by norm_num, by norm_num⟩ stepDown 0
  rw [laxWendroff_overshoot] at h1
  norm_num [stepDown] at h1

/-- Any function in place of the limiter with `φ 0 = 0` and too large values fails. -/
theorem triple_not_mem : ¬ ∀ ν ∈ Set.Icc (0 : ℝ) 1, ∀ (u : ℤ → ℝ) (j : ℤ),
    limitedStep (fun r => 3 * r) ν 1 u j ∈ Set.uIcc (u (j - 1)) (u j) := by
  rw [limitedStep_mem_uIcc_iff (by simp)]
  intro h
  have := h 1 0
  norm_num at this

theorem superbee_mem (ν : ℝ) (hν : ν ∈ Set.Icc 0 1) (u : ℤ → ℝ) (j : ℤ) :
    limitedStep superbee ν 1 u j ∈ Set.uIcc (u (j - 1)) (u j) :=
  (limitedStep_mem_uIcc_iff isLimiter_superbee.map_zero).mpr isLimiter_superbee.abs_div_sub_le
    ν hν u j

/-- In the plane, in the direction of the diagonal. -/
theorem vanLeer_mem (u : ℤ × ℤ → ℝ) (hu : ∀ j, u j ∈ Set.Icc 2 5) (j : ℤ × ℤ) :
    limitedStep vanLeer (1 / 3) (1, 1) u j ∈ Set.Icc 2 5 :=
  Set.uIcc_subset_Icc (hu _) (hu _) (limitedStep_mem_uIcc isLimiter_vanLeer.map_zero
    isLimiter_vanLeer.abs_div_sub_le ⟨by norm_num, by norm_num⟩ _ u j)

theorem monotonizedCentral_monotone :
    Monotone (limitedStep monotonizedCentral (1 / 2) 1 fun j => -stepDown j) :=
  monotone_limitedStep (ν := 1 / 2) isLimiter_monotonizedCentral.map_zero
    isLimiter_monotonizedCentral.abs_div_sub_le ⟨by norm_num, by norm_num⟩ monotone_neg_jump

theorem vanLeer_monotone_cube : Monotone (limitedStep vanLeer (1 / 3) 1 fun j : ℤ => (j : ℝ) ^ 3) :=
  monotone_limitedStep (ν := 1 / 3) isLimiter_vanLeer.map_zero isLimiter_vanLeer.abs_div_sub_le
    ⟨by norm_num, by norm_num⟩ fun i j hij => by
      have : (i : ℝ) ≤ j := by exact_mod_cast hij
      exact (Odd.strictMono_pow (by decide : Odd 3)).monotone this

/-- A periodic pulse: the variation is at most two. -/
theorem minmod_variation : ∑ j : ZMod 4, |limitedStep minmod (1 / 2) 1 (Pi.single 0 1) (j + 1) -
    limitedStep minmod (1 / 2) 1 (Pi.single 0 1) j| ≤ 2 := by
  refine (sum_abs_limitedStep_le (ν := 1 / 2) isLimiter_minmod.map_zero
    isLimiter_minmod.abs_div_sub_le ⟨by norm_num, by norm_num⟩ 1 _).trans (le_of_eq ?_)
  rw [show (univ : Finset (ZMod 4)) = {0, 1, 2, 3} from rfl]
  have h1 : (1 + 1 : ZMod 4) ≠ 0 ∧ (2 + 1 : ZMod 4) ≠ 0 ∧ (3 + 1 : ZMod 4) = 0 ∧
      (2 : ZMod 4) ≠ 0 ∧ (3 : ZMod 4) ≠ 0 ∧ (1 : ZMod 4) ≠ 0 := by decide
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
  simp only [Pi.single_apply, h1, zero_add, ite_true, ite_false]
  norm_num

theorem superbee_variation (u : ZMod 7 → ℝ) :
    ∑ j, |limitedStep superbee 1 1 u (j + 1) - limitedStep superbee 1 1 u j| ≤
      ∑ j, |u (j + 1) - u j| :=
  sum_abs_limitedStep_le isLimiter_superbee.map_zero isLimiter_superbee.abs_div_sub_le
    ⟨zero_le_one, le_rfl⟩ 1 u

theorem monotonizedCentral_variation (u : ZMod 7 → ℝ) :
    ∑ j, |limitedStep monotonizedCentral (2 / 3) 1 u (j + 1) -
      limitedStep monotonizedCentral (2 / 3) 1 u j| ≤ ∑ j, |u (j + 1) - u j| :=
  sum_abs_limitedStep_le (ν := 2 / 3) isLimiter_monotonizedCentral.map_zero
    isLimiter_monotonizedCentral.abs_div_sub_le ⟨by norm_num, by norm_num⟩ 1 u

theorem superbee_mass : ∑ j : ZMod 4, limitedStep superbee (1 / 2) 1 (Pi.single 0 3) j = 3 := by
  rw [sum_limitedStep, Finset.sum_pi_single']
  simp

theorem laxWendroff_mass (u : ZMod 5 × ZMod 3 → ℝ) :
    ∑ j, laxWendroff (1 / 2) (1, 0) u j = ∑ j, u j := by
  rw [← limitedStep_one, sum_limitedStep]

/-! ### Distance from Lax and Wendroff -/

/-- Linear data have no second differences and the shift is exact. -/
theorem vanLeer_linear (j : ℤ) : limitedStep vanLeer (1 / 3) 1 (fun j : ℤ => (j : ℝ)) j =
    laxWendroff (1 / 3) 1 (fun j : ℤ => (j : ℝ)) j := by
  have h1 := isLimiter_vanLeer.abs_limitedStep_sub_laxWendroff_le (ν := 1 / 3)
    ⟨by norm_num, by norm_num⟩ 1 (fun j : ℤ => (j : ℝ)) j
  have h2 : (j : ℝ) + 1 - 2 * j + (j - 1) = 0 := by ring
  have h3 : (j : ℝ) - 2 * (j - 1) + (j - 1 - 1) = 0 := by ring
  push_cast at h1
  rw [h2, h3, abs_zero, add_zero, mul_zero] at h1
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h1)

/-- For a parabola the second differences are two. -/
theorem superbee_parabola (j : ℤ) :
    |limitedStep superbee (1 / 2) 1 (fun j : ℤ => (j : ℝ) ^ 2) j -
      laxWendroff (1 / 2) 1 (fun j : ℤ => (j : ℝ) ^ 2) j| ≤ 1 / 2 := by
  have h1 := isLimiter_superbee.abs_limitedStep_sub_laxWendroff_le (ν := 1 / 2)
    ⟨by norm_num, by norm_num⟩ 1 (fun j : ℤ => (j : ℝ) ^ 2) j
  have h2 : ((j : ℝ) + 1) ^ 2 - 2 * (j : ℝ) ^ 2 + ((j : ℝ) - 1) ^ 2 = 2 := by ring
  have h3 : (j : ℝ) ^ 2 - 2 * ((j : ℝ) - 1) ^ 2 + ((j : ℝ) - 1 - 1) ^ 2 = 2 := by ring
  push_cast at h1
  rw [h2, h3] at h1
  exact h1.trans (by norm_num)

end NumericalAnalysis.Test
