/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FiniteDifference.Godunov
public import NumericalAnalysisTest.Plane

/-!
# Godunov's barrier with numbers
-/

@[expose] public section

open Finset Filter Topology Function
open scoped ContDiff

namespace NumericalAnalysis.Test

/-! ### The weights of upwind and of Lax and Wendroff with Courant number `1 / 2` -/

theorem injective_upwindPair : Injective ![(-1 : ℤ), 0] := by decide

theorem injective_centredTriple : Injective ![(-1 : ℤ), 0, 1] := by decide

theorem upwindPair_nonneg : ∀ i, 0 ≤ ![(1 / 2 : ℝ), 1 / 2] i := fun i => by
  fin_cases i <;> norm_num

theorem laxWendroffTriple_neg : ¬ ∀ i, 0 ≤ ![(3 / 8 : ℝ), 3 / 4, -1 / 8] i := fun h => by
  have := h 2
  norm_num at this

theorem upwindPair_comparison :
    Monotone (positiveStep ![(1 / 2 : ℝ), 1 / 2] ![(-1 : ℤ), 0] : (ℤ → ℝ) → ℤ → ℝ) :=
  (positiveStep_mono_iff injective_upwindPair _).mpr upwindPair_nonneg

theorem laxWendroff_no_comparison :
    ¬ Monotone (positiveStep ![(3 / 8 : ℝ), 3 / 4, -1 / 8] ![(-1 : ℤ), 0, 1] :
      (ℤ → ℝ) → ℤ → ℝ) := fun h =>
  laxWendroffTriple_neg ((positiveStep_mono_iff injective_centredTriple _).mp h)

/-- The values `1, 1, -1` give `3 / 8 + 3 / 4 + 1 / 8 > 1`. -/
theorem laxWendroff_exceeds_max : ¬ ∀ u : ℤ → ℝ, (∀ x, |u x| ≤ 1) →
    ∀ x, |positiveStep ![(3 / 8 : ℝ), 3 / 4, -1 / 8] ![(-1 : ℤ), 0, 1] u x| ≤ 1 := fun h =>
  laxWendroffTriple_neg ((positiveStep_abs_le_iff injective_centredTriple (by
    norm_num [Fin.sum_univ_three])).mp h)

theorem upwindPair_abs_le (x : ℤ) :
    |positiveStep ![(1 / 2 : ℝ), 1 / 2] ![(-1 : ℤ), 0] (fun j => Real.cos j) x| ≤ 1 :=
  (positiveStep_abs_le_iff injective_upwindPair (by norm_num [Fin.sum_univ_two])).mpr
    upwindPair_nonneg _ (fun _ => Real.abs_cos_le_one _) x

/-- Lax and Wendroff: an increasing jump does not stay increasing. -/
theorem laxWendroff_not_monotone : ¬ ∀ u : ℤ → ℝ, Monotone u →
    Monotone (positiveStep ![(3 / 8 : ℝ), 3 / 4, -1 / 8] ![(-1 : ℤ), 0, 1] u) := fun h =>
  laxWendroffTriple_neg ((positiveStep_monotone_iff injective_centredTriple _).mp h)

/-- The offsets can be real numbers. -/
theorem average_exp_monotone :
    Monotone (positiveStep ![(1 / 3 : ℝ), 2 / 3] ![(-√2 : ℝ), 1] Real.exp) :=
  (positiveStep_monotone_iff (fun i j hij => by
    have h1 : -√2 ≠ (1 : ℝ) := by linarith [Real.sqrt_nonneg 2]
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]) _).mpr
    (fun i => by fin_cases i <;> norm_num) _ Real.exp_monotone

/-! ### The error for the square -/

/-- Lax and Wendroff is exact. -/
theorem laxWendroff_sq (n : ℕ) (x : ℝ) :
    (positiveStep ![(3 / 8 : ℝ), 3 / 4, -1 / 8] ![(-1 : ℝ), 0, 1])^[n] (fun y => ‖y‖ ^ 2) x =
      (x - n / 2) ^ 2 := by
  rw [positiveStep_iterate_norm_sq (z := -1 / 2) (by norm_num [Fin.sum_univ_three])
    (by norm_num [Fin.sum_univ_three])]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, nsmul_eq_mul]
  simp
  ring

/-- Upwind adds `1 / 4` at every step. -/
theorem upwindPair_sq (n : ℕ) (x : ℝ) :
    (positiveStep ![(1 / 2 : ℝ), 1 / 2] ![(-1 : ℝ), 0])^[n] (fun y => ‖y‖ ^ 2) x =
      (x - n / 2) ^ 2 + n / 4 := by
  rw [positiveStep_iterate_norm_sq (z := -1 / 2) (by norm_num [Fin.sum_univ_two])
    (by norm_num [Fin.sum_univ_two])]
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, nsmul_eq_mul]
  simp
  ring

/-! ### Order two -/

/-- The average of two opposite points of the plane is not of order two for the velocity zero. -/
theorem average_not_order_two (e : Plane) (he : e ≠ 0) :
    ¬ ∀ g : Plane → ℝ, ContDiff ℝ ω g →
      (fun t : ℝ => ∑ i, ![(1 / 2 : ℝ), 1 / 2] i * g (t • ![e, -e] i) - g (t • 0))
        =o[𝓝[>] 0] fun t => t ^ 2 := fun h => by
  have h1 := (moments_of_isLittleO h).2.2
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, norm_neg] at h1
  have h2 : 0 < ‖e‖ ^ 2 := by positivity
  linarith

/-- An exact shift satisfies the hypotheses, also with an unused point. -/
theorem shift_order_two (g : ℝ → ℝ) :
    (fun t : ℝ => ∑ i, ![(1 : ℝ), 0] i * g (t * (![(-3 : ℤ), 5] i : ℤ)) - g (t * (-3)))
      =o[𝓝[>] 0] fun t => t ^ 2 := by
  simp

theorem shift_godunov : ∃ i : Fin 2, ((![(-3 : ℤ), 5] i : ℤ) : ℝ) = -3 ∧
    ![(1 : ℝ), 0] = Pi.single i 1 :=
  godunov (by decide) ((positiveStep_monotone_iff (by decide) _).mpr fun i => by
    fin_cases i <;> norm_num) fun g _ => shift_order_two g

/-- Upwind with Courant number `1 / 2` is not of order two. -/
theorem upwindPair_not_order_two : ¬ ∀ g : ℝ → ℝ, ContDiff ℝ ω g →
    (fun t : ℝ => ∑ i, ![(1 / 2 : ℝ), 1 / 2] i * g (t * (![(-1 : ℤ), 0] i : ℤ)) - g (t * (-1 / 2)))
      =o[𝓝[>] 0] fun t => t ^ 2 := fun h => by
  obtain ⟨i, -, hi⟩ := godunov injective_upwindPair
    ((positiveStep_monotone_iff injective_upwindPair _).mpr upwindPair_nonneg) h
  have h1 := congrFun hi i
  rw [Pi.single_eq_same] at h1
  fin_cases i <;> norm_num at h1

/-- A positive scheme in the plane: the only points are shifts. -/
theorem shift_plane (e : Plane) (he : e ≠ 0) :
    ∃ i : Fin 2, ![e, -e] i = e ∧ ![(1 : ℝ), 0] = Pi.single i 1 :=
  eq_single_of_isLittleO (fun i j hij => by
    have h1 : -e ≠ e := fun h => he (by
      have h2 : (2 : ℝ) • e = 0 := by rw [two_smul]; nth_rewrite 1 [← h]; simp
      simpa using h2)
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm])
    (fun i => by fin_cases i <;> norm_num) fun g _ => by simp

/-! ### The smallest variance -/

/-- Equality for upwind with Courant number `1 / 4` and spacing `3`. -/
theorem upwind_fract_eq :
    (3 : ℝ) ^ 2 * (Int.fract (-1 / 4 : ℝ) * (1 - Int.fract (-1 / 4 : ℝ))) = 27 / 16 ∧
      ∑ i, ![(1 / 4 : ℝ), 3 / 4] i * (3 * (![(-1 : ℝ), 0] i - (-1 / 4))) ^ 2 = 27 / 16 := by
  have h1 : Int.fract (-1 / 4 : ℝ) = 3 / 4 := by
    rw [Int.fract_eq_iff]; exact ⟨by norm_num, by norm_num, -1, by norm_num⟩
  rw [h1]
  norm_num [Fin.sum_univ_two]

/-- Lax and Friedrichs with Courant number `1 / 2` has variance `3 / 4`, upwind `1 / 4`. -/
theorem laxFriedrichs_fract (n : ℕ) (x : ℝ) : n * (1 / 4 : ℝ) ≤
    (positiveStep ![(3 / 4 : ℝ), 1 / 4] fun i => 1 * ((![(-1 : ℤ), 1] i : ℤ) : ℝ))^[n]
      (fun y => y ^ 2) x - (x + n * (1 * (-1 / 2))) ^ 2 := by
  have h1 : Int.fract (-1 / 2 : ℝ) = 1 / 2 := by
    rw [Int.fract_eq_iff]; exact ⟨by norm_num, by norm_num, -1, by norm_num⟩
  have h2 := le_positiveStep_iterate_sq (w := ![(3 / 4 : ℝ), 1 / 4]) (z := -1 / 2)
    (fun i => by fin_cases i <;> norm_num) (by norm_num [Fin.sum_univ_two]) ![(-1 : ℤ), 1]
    (by norm_num [Fin.sum_univ_two]) 1 n x
  rw [h1] at h2
  exact (le_of_eq (by norm_num)).trans h2

/-- Four steps of any positive scheme with displacement `1 / 3` and spacing `3`: here three points
with weights `1 / 6, 1 / 3, 1 / 2`. -/
theorem three_points_fract (x : ℝ) : 8 ≤
    (positiveStep ![(1 / 6 : ℝ), 1 / 3, 1 / 2] fun i => 3 * ((![(-1 : ℤ), 0, 1] i : ℤ) : ℝ))^[4]
      (fun y => y ^ 2) x - (x + 4) ^ 2 := by
  have h1 : Int.fract (1 / 3 : ℝ) = 1 / 3 := by
    rw [Int.fract_eq_iff]; exact ⟨by norm_num, by norm_num, 0, by norm_num⟩
  have h2 := le_positiveStep_iterate_sq (w := ![(1 / 6 : ℝ), 1 / 3, 1 / 2]) (z := 1 / 3)
    (fun i => by fin_cases i <;> norm_num) (by norm_num [Fin.sum_univ_three]) ![(-1 : ℤ), 0, 1]
    (by norm_num [Fin.sum_univ_three]) 3 4 x
  rw [h1] at h2
  norm_num at h2 ⊢
  exact h2

/-- With negative weights the bound fails: for Lax and Wendroff the variance is zero. -/
theorem laxWendroff_variance_zero :
    ∑ i, ![(3 / 8 : ℝ), 3 / 4, -1 / 8] i * (![(-1 : ℝ), 0, 1] i - (-1 / 2)) ^ 2 = 0 := by
  norm_num [Fin.sum_univ_three]

/-- The four corners of a square: equality in two directions, with Courant numbers `1 / 2`. -/
theorem corner_fract_eq :
    (∑ k : Fin 2, ![(1 : ℝ), 2] k ^ 2 * (Int.fract (1 / 2 : ℝ) * (1 - Int.fract (1 / 2 : ℝ))) ≤
      ∑ i : Fin 2 × Fin 2, 1 / 4 * ∑ k, (![(1 : ℝ), 2] k *
        (((![![0, 0], ![0, 1]] i.1 k + ![![0, 0], ![1, 0]] i.2 k : ℤ) : ℝ) - 1 / 2)) ^ 2) ∧
      ∑ i : Fin 2 × Fin 2, (1 / 4 : ℝ) * ∑ k, (![(1 : ℝ), 2] k *
        (((![![0, 0], ![0, 1]] i.1 k + ![![0, 0], ![1, 0]] i.2 k : ℤ) : ℝ) - 1 / 2)) ^ 2 =
        5 / 4 := by
  refine ⟨sum_fract_mul_le (fun _ => by norm_num) (by norm_num) (fun (i : Fin 2 × Fin 2) k =>
    ![![0, 0], ![0, 1]] i.1 k + ![![0, 0], ![1, 0]] i.2 k) (fun k => ?_) _, ?_⟩
  · fin_cases k <;> norm_num [Fintype.sum_prod_type, Fin.sum_univ_two]
  · norm_num [Fintype.sum_prod_type, Fin.sum_univ_two]

end NumericalAnalysis.Test
