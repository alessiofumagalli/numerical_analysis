/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Variational.AugmentedLagrangian
public import NumericalAnalysisTest.Inequalities

/-!
# Two springs in parallel, and a block with friction, with the displacements separated

The first spring has the displacement `u`, the second one `p`, and the multiplier is the force
between them. All the numbers can be found by hand.
-/

@[expose] public section

open Filter Topology Finset

namespace NumericalAnalysis.Test

/-- Two equal springs with the load two: the displacement and the force are one. -/
theorem twin_solution : IsSplitSolution (hooke 1) (hooke 1) (.id ℝ ℝ) (load 2) Set.univ Set.univ
    0 0 1 1 where
  fst := isVISolution_univ_iff.mpr fun v => by simp; ring
  snd := isVISolution_univ_iff.mpr fun v => by simp

/-- One step with `r = 1`, from any data. -/
theorem twin_step (ρ p₀ l₀ : ℝ) : IsADMMStep (hooke 1) (hooke 1) (.id ℝ ℝ) (load 2) Set.univ
    Set.univ 0 0 1 ρ p₀ l₀ ((2 - l₀ + p₀) / 2) ((l₀ + (2 - l₀ + p₀) / 2) / 2)
      (l₀ + ρ * ((2 - l₀ + p₀) / 2 - (l₀ + (2 - l₀ + p₀) / 2) / 2)) where
  fst := isVISolution_univ_iff.mpr fun v => by simp; ring
  snd := isVISolution_univ_iff.mpr fun v => by simp; ring
  multiplier := rfl

/-- The step where the two displacements are found together. -/
theorem twin_coupled (ρ l₀ : ℝ) : IsADMMStep (hooke 1) (hooke 1) (.id ℝ ℝ) (load 2) Set.univ
    Set.univ 0 0 1 ρ ((2 + l₀) / 3) l₀ ((4 - l₀) / 3) ((2 + l₀) / 3)
      (l₀ + ρ * ((4 - l₀) / 3 - (2 + l₀) / 3)) where
  fst := isVISolution_univ_iff.mpr fun v => by simp; ring
  snd := isVISolution_univ_iff.mpr fun v => by simp; ring
  multiplier := rfl

/-- A block with friction on a separate displacement: the load is three, the friction one. -/
theorem slip_solution : IsSplitSolution (hooke 1) (hooke 0) (.id ℝ ℝ) (load 3) Set.univ Set.univ
    0 (fun p => |p|) 2 1 where
  fst := isVISolution_univ_iff.mpr fun v => by simp; ring
  snd := ⟨trivial, fun q _ => by simp; linarith [le_abs_self q]⟩

/-- The separated problem gives the one of `friction_slip`. -/
theorem slip_primal (v : ℝ) : 3 * (v - 2) + 2 ≤ 2 * (v - 2) + |v| := by
  have h := slip_solution.primal (v := v) trivial trivial
  simp at h
  linarith

theorem twin_primal (v : ℝ) : 2 * (v - 1) ≤ (v - 1) + (v - 1) := by
  have h := twin_solution.primal (v := v) trivial trivial
  simp at h
  linarith

/-- Zero is not the displacement of the springs. -/
theorem not_twin_solution (l : ℝ) : ¬ IsSplitSolution (hooke 1) (hooke 1) (.id ℝ ℝ) (load 2)
    Set.univ Set.univ 0 0 0 l := fun h => by
  have h1 := h.primal (v := 1) trivial trivial
  norm_num at h1

/-- From zero with `r = ρ = 1`: the energy of the error goes from `2` to `1 / 2`, and the terms of
the step are exactly the difference. -/
theorem twin_energy : 2 * 1 * ‖(1 : ℝ) - 1‖ ^ 2 + 2 * 1 * ‖(1 / 2 : ℝ) - 1‖ ^ 2 +
    (‖(1 / 2 : ℝ) - 1‖ ^ 2 / 1 + 1 * ‖(1 / 2 : ℝ) - 1‖ ^ 2) + (2 * 1 - 1) * ‖(1 : ℝ) - 1 / 2‖ ^ 2 +
      2 * 1 * inner ℝ ((1 / 2 : ℝ) - 0) (1 - 1 / 2) + 1 * ‖(1 / 2 : ℝ) - 0‖ ^ 2 ≤ 2 := by
  have h := twin_step 1 0 0
  norm_num at h
  have h1 := h.energy_le twin_solution one_ne_zero (spring_mono 1) (spring_mono 1)
  norm_num at h1 ⊢

/-- With the two displacements together and `ρ = 3 / 2` one step gives the exact force, and the
inequality is an equality. -/
theorem twin_multipliers : 2 * 1 * ‖(4 / 3 : ℝ) - 1‖ ^ 2 + 2 * 1 * ‖(2 / 3 : ℝ) - 1‖ ^ 2 +
    (2 * 1 - 3 / 2) * ‖(4 / 3 : ℝ) - 2 / 3‖ ^ 2 + ‖(1 : ℝ) - 1‖ ^ 2 / (3 / 2) ≤
      ‖(0 : ℝ) - 1‖ ^ 2 / (3 / 2) ∧
    2 * 1 * ‖(4 / 3 : ℝ) - 1‖ ^ 2 + 2 * 1 * ‖(2 / 3 : ℝ) - 1‖ ^ 2 +
      (2 * 1 - 3 / 2) * ‖(4 / 3 : ℝ) - 2 / 3‖ ^ 2 + ‖(1 : ℝ) - 1‖ ^ 2 / (3 / 2) =
        ‖(0 : ℝ) - 1‖ ^ 2 / (3 / 2) := by
  have h := twin_coupled (3 / 2) 0
  norm_num at h
  have h1 := h.multipliers_le twin_solution (by norm_num) (spring_mono 1) (spring_mono 1)
  refine ⟨h1, ?_⟩
  norm_num [Real.norm_eq_abs, abs_of_neg]

/-- For all the multipliers, with the step two: the distance cannot increase. -/
theorem twin_multipliers_two (l₀ : ℝ) :
    |l₀ + 2 * ((4 - l₀) / 3 - (2 + l₀) / 3) - 1| ≤ |l₀ - 1| := by
  have h := (twin_coupled 2 l₀).multipliers_le twin_solution two_ne_zero (spring_mono 1)
    (spring_mono 1)
  refine sq_le_sq.mp ?_
  simp only [Real.norm_eq_abs, sq_abs, ContinuousLinearMap.id_apply] at h
  nlinarith [sq_nonneg ((4 - l₀) / 3 - 1), sq_nonneg ((2 + l₀) / 3 - 1)]

/-- With `ρ = 4 > 2 r` the distance grows by the factor `5 / 3`. -/
theorem twin_multipliers_diverge (l₀ : ℝ) :
    l₀ + 4 * ((4 - l₀) / 3 - (2 + l₀) / 3) - 1 = -5 / 3 * (l₀ - 1) := by ring

/-- Two steps with `ρ = 3 / 2`, over the value one of the penalty. -/
theorem twin_golden : (1 + 3 / 2 - (3 / 2) ^ 2 / 1 : ℝ) = 1 / 4 ∧
    ∃ u p l : ℝ, IsADMMStep (hooke 1) (hooke 1) (.id ℝ ℝ) (load 2) Set.univ Set.univ 0 0 1
      (3 / 2) (1 / 2) (3 / 4) u p l ∧ (l - 1) ^ 2 / (3 / 2) + (p - 1) ^ 2 ≤ 11 / 24 := by
  refine ⟨by norm_num, _, _, _, twin_step (3 / 2) (1 / 2) (3 / 4), ?_⟩
  have h₀ := twin_step (3 / 2) 0 0
  norm_num at h₀
  have h := h₀.golden_le (twin_step (3 / 2) (1 / 2) (3 / 4)) twin_solution one_pos (by norm_num)
    zero_le_one (spring_mono 1) (spring_mono 1)
  norm_num [Real.norm_eq_abs, sq_abs] at h ⊢

/-- The factor `1 / 2` of the theorem, with the exact energies `2` and `1 / 2`. -/
theorem twin_linear : ‖(1 / 2 : ℝ) - 1‖ ^ 2 / 1 + 1 * ‖(1 / 2 : ℝ) - 1‖ ^ 2 ≤
    (1 ^ 2 / 1 + 1) / (1 ^ 2 / 1 + 1 + 2 * 1) *
      (‖(0 : ℝ) - 1‖ ^ 2 / 1 + 1 * ‖(0 : ℝ) - 1‖ ^ 2) := by
  have h := twin_step 1 0 0
  norm_num at h
  have h1 := h.linear_le twin_solution one_pos zero_le_one zero_le_one (spring_mono 1)
    (spring_mono 1) (spring_lip zero_le_one)
  norm_num at h1 ⊢

/-- For any data in the first step. -/
theorem twin_linear_step (p₀ l₀ : ℝ) :
    let p := (l₀ + (2 - l₀ + p₀) / 2) / 2
    (p - 1) ^ 2 ≤ ((l₀ - 1) ^ 2 + (p₀ - 1) ^ 2) / 4 := by
  intro p
  have h1 := (twin_step 1 p₀ l₀).linear_le twin_solution one_pos zero_le_one zero_le_one
    (spring_mono 1) (spring_mono 1) (spring_lip zero_le_one)
  have h2 : l₀ + 1 * ((2 - l₀ + p₀) / 2 - p) = p := by simp only [p]; ring
  rw [show (l₀ + (2 - l₀ + p₀) / 2) / 2 = p from rfl, h2] at h1
  norm_num [Real.norm_eq_abs, sq_abs] at h1
  linarith

/-- With friction and loads of any size the step exists. -/
theorem slip_exists (F p₀ l₀ : ℝ) : ∃ u p l, IsADMMStep (hooke 1) (hooke 0) (.id ℝ ℝ) (load F)
    Set.univ Set.univ 0 (fun p => |p|) 1 1 p₀ l₀ u p l :=
  exists_admmStep (L := 1) (L' := 0) one_pos le_rfl one_pos (spring_mono 1)
    (spring_lip zero_le_one) (spring_mono 0) (spring_lip le_rfl) Set.univ_nonempty
    (convexOn_const 0 convex_univ)
    (by simpa using isClosed_le continuous_const continuous_snd) Set.univ_nonempty
    (convexOn_norm convex_univ) isClosed_abs_epigraph _ _ _ _

/-- The iterations with friction, from zero, with the golden ratio excluded only for the limit. -/
theorem slip_sequence : ∃ (U : ℕ → ℝ) (P Λ : ℕ → ℝ), P 0 = 0 ∧ Λ 0 = 0 ∧
    ∀ n, IsADMMStep (hooke 1) (hooke 0) (.id ℝ ℝ) (load 3) Set.univ Set.univ 0 (fun p => |p|) 1 1
      (P n) (Λ n) (U n) (P (n + 1)) (Λ (n + 1)) := by
  choose u p l h using slip_exists 3
  let S : ℕ → ℝ × ℝ := fun n => Nat.rec (0, 0) (fun _ s => (p s.1 s.2, l s.1 s.2)) n
  exact ⟨fun n => u (S n).1 (S n).2, fun n => (S n).1, fun n => (S n).2, rfl, rfl,
    fun n => h _ _⟩

/-- The iterations converge to the displacement two, where the friction does not vanish. -/
theorem slip_tendsto : ∃ (U : ℕ → ℝ) (P Λ : ℕ → ℝ), Tendsto U atTop (𝓝 2) ∧
    ∀ n, IsADMMStep (hooke 1) (hooke 0) (.id ℝ ℝ) (load 3) Set.univ Set.univ 0 (fun p => |p|) 1 1
      (P n) (Λ n) (U n) (P (n + 1)) (Λ (n + 1)) := by
  obtain ⟨U, P, Λ, -, -, h⟩ := slip_sequence
  exact ⟨U, P, Λ, admm_tendsto h slip_solution one_pos one_pos (by norm_num) one_pos le_rfl
    (spring_mono 1) (spring_mono 0), h⟩

/-- For two springs with `r = ρ = 1`, from zero: the second displacement is `1 - (1 / 2) ^ n`. -/
theorem twin_sequence (n : ℕ) : IsADMMStep (hooke 1) (hooke 1) (.id ℝ ℝ) (load 2) Set.univ
    Set.univ 0 0 1 1 (1 - (1 / 2) ^ n) (1 - (1 / 2) ^ n) 1 (1 - (1 / 2) ^ (n + 1))
      (1 - (1 / 2) ^ (n + 1)) := by
  have h := twin_step 1 (1 - (1 / 2) ^ n) (1 - (1 / 2) ^ n)
  have h1 : (2 - (1 - (1 / 2 : ℝ) ^ n) + (1 - (1 / 2) ^ n)) / 2 = 1 := by ring
  have h2 : (1 - (1 / 2 : ℝ) ^ n + 1) / 2 = 1 - (1 / 2) ^ (n + 1) := by rw [pow_succ]; ring
  have h3 : 1 - (1 / 2 : ℝ) ^ n + 1 * (1 - (1 - (1 / 2) ^ (n + 1))) = 1 - (1 / 2) ^ (n + 1) := by
    rw [pow_succ]; ring
  rw [h1, h2, h3] at h
  exact h

/-- The sum of the errors is bounded by `1 / 2`, for any number of steps. -/
theorem twin_sum (n : ℕ) : ∑ k ∈ range n, 3 * ((1 / 2 : ℝ) ^ (k + 2)) ^ 2 ≤ 1 / 2 := by
  have h := admm_sum_le twin_sequence twin_solution one_pos one_pos zero_le_one (spring_mono 1)
    (spring_mono 1) n
  refine (le_of_eq (sum_congr rfl fun k _ => ?_)).trans (h.trans (le_of_eq ?_))
  · simp only [ContinuousLinearMap.id_apply, Real.norm_eq_abs, sq_abs]
    ring
  · norm_num [Real.norm_eq_abs, sq_abs]

/-- With `ρ = 3 / 2` the displacement converges, from any data. -/
theorem twin_tendsto (p₀ l₀ : ℝ) : ∃ (U : ℕ → ℝ) (P Λ : ℕ → ℝ), P 0 = p₀ ∧ Λ 0 = l₀ ∧
    Tendsto U atTop (𝓝 1) ∧ ∀ n, U n = (2 - Λ n + P n) / 2 := by
  let S : ℕ → ℝ × ℝ := fun n => Nat.rec (p₀, l₀) (fun _ s =>
    ((s.2 + (2 - s.2 + s.1) / 2) / 2,
      s.2 + 3 / 2 * ((2 - s.2 + s.1) / 2 - (s.2 + (2 - s.2 + s.1) / 2) / 2))) n
  exact ⟨fun n => (2 - (S n).2 + (S n).1) / 2, fun n => (S n).1, fun n => (S n).2, rfl, rfl,
    admm_tendsto (fun n => twin_step (3 / 2) (S n).1 (S n).2) twin_solution one_pos (by norm_num)
      (by norm_num) one_pos zero_le_one (spring_mono 1) (spring_mono 1), fun _ => rfl⟩

end NumericalAnalysis.Test
