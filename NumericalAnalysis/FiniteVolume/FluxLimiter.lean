/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FiniteDifference.EnergyIdentity
public import NumericalAnalysis.FiniteVolume.Monotone

/-!
# Flux limiters for the transport equation

The upwind flux plus a multiple `φ r` of the correction of Lax and Wendroff, where `r` is the ratio
of the jumps on the two sides of the cell. The scheme is nonlinear, so that Godunov's barrier does
not apply. As in `EnergyIdentity`, `s` is a direction of a grid of any dimension and `ν` the Courant
number.

## Main results

* `limitedStep_zero`, `limitedStep_one`: the schemes upwind and of Lax and Wendroff.
* `limitedStep_mem_uIcc`: the new value is between the old one and the value upstream if
  `|φ a / a - φ b| ≤ 2`; `limitedStep_mem_uIcc_iff`: this condition is necessary.
* `sum_abs_limitedStep_le`, `sum_limitedStep`, `monotone_limitedStep`: total variation, mass and
  monotone data.
* `IsLimiter`: the region of Sweby, which contains minmod, superbee, the limiter of van Leer and
  the monotonized central one.
* `IsLimiter.abs_limitedStep_sub_laxWendroff_le`: the distance from the scheme of Lax and Wendroff
  is bounded by second differences.
-/

@[expose] public section

open Finset

namespace NumericalAnalysis

variable {G : Type*} [AddCommGroup G]

/-- The ratio between the jumps upstream and downstream of `j`, zero if the latter vanishes. -/
noncomputable def jumpRatio (s : G) (u : G → ℝ) (j : G) : ℝ := (u j - u (j - s)) / (u (j + s) - u j)

/-- One step with the limiter `φ` and the Courant number `ν`. -/
noncomputable def limitedStep (φ : ℝ → ℝ) (ν : ℝ) (s : G) (u : G → ℝ) (j : G) : ℝ :=
  u j - ν * (u j - u (j - s)) - ν * (1 - ν) / 2 *
    (φ (jumpRatio s u j) * (u (j + s) - u j) - φ (jumpRatio s u (j - s)) * (u j - u (j - s)))

/-- Without correction the scheme is upwind. -/
theorem limitedStep_zero (ν : ℝ) (s : G) (u : G → ℝ) : limitedStep 0 ν s u = upwind ν s u := by
  ext j
  simp only [limitedStep, upwind, threePoint, Pi.zero_apply, smul_eq_mul]
  ring

/-- With the whole correction the scheme is that of Lax and Wendroff. -/
theorem limitedStep_one (ν : ℝ) (s : G) (u : G → ℝ) : limitedStep 1 ν s u = laxWendroff ν s u := by
  ext j
  simp only [limitedStep, laxWendroff, threePoint, Pi.one_apply, smul_eq_mul]
  ring

/-- **Conservation of mass** on a periodic grid. -/
theorem sum_limitedStep [Fintype G] (φ : ℝ → ℝ) (ν : ℝ) (s : G) (u : G → ℝ) :
    ∑ j, limitedStep φ ν s u j = ∑ j, u j := by
  have h1 : ∀ f : G → ℝ, ∑ j, f (j - s) = ∑ j, f j := fun f => Equiv.sum_comp (Equiv.subRight s) f
  have h2 := h1 fun j => φ (jumpRatio s u j) * (u (j + s) - u j)
  simp only [sub_add_cancel] at h2
  simp only [limitedStep, sum_sub_distrib, ← mul_sum, h1 u, h2]
  ring

section TotalVariation

variable {φ : ℝ → ℝ} {ν : ℝ}

/-- The coefficient of the jump upstream in the form of Harten. -/
private noncomputable def limitedCoeff (φ : ℝ → ℝ) (ν : ℝ) (s : G) (u : G → ℝ) (j : G) : ℝ :=
  ν * (1 + (1 - ν) / 2 * (φ (jumpRatio s u j) / jumpRatio s u j - φ (jumpRatio s u (j - s))))

private theorem limitedStep_eq (h0 : φ 0 = 0) (ν : ℝ) (s : G) (u : G → ℝ) (j : G) :
    limitedStep φ ν s u j = u j - limitedCoeff φ ν s u j * (u j - u (j - s)) := by
  have h1 : φ (jumpRatio s u j) * (u (j + s) - u j) =
      φ (jumpRatio s u j) / jumpRatio s u j * (u j - u (j - s)) := by
    by_cases hr : jumpRatio s u j = 0
    · simp [hr, h0]
    · rw [div_mul_eq_mul_div, eq_div_iff hr, mul_assoc]
      congr 1
      exact mul_div_cancel₀ _ (div_ne_zero_iff.mp hr).2
  rw [limitedStep, h1, limitedCoeff]
  ring

private theorem limitedCoeff_mem (hφ : ∀ a b, |φ a / a - φ b| ≤ 2) (hν : ν ∈ Set.Icc 0 1) (s : G)
    (u : G → ℝ) (j : G) : limitedCoeff φ ν s u j ∈ Set.Icc 0 1 := by
  obtain ⟨h1, h2⟩ := abs_le.mp (hφ (jumpRatio s u j) (jumpRatio s u (j - s)))
  obtain ⟨h3, h4⟩ := hν
  rw [limitedCoeff]
  constructor
  · nlinarith [mul_nonneg h3 (sub_nonneg.mpr h4), mul_nonneg h3 h3]
  · nlinarith [mul_nonneg h3 (sub_nonneg.mpr h4), sq_nonneg (1 - ν)]

/-- **The new value is between the old one and the value upstream.** -/
theorem limitedStep_mem_uIcc (h0 : φ 0 = 0) (hφ : ∀ a b, |φ a / a - φ b| ≤ 2)
    (hν : ν ∈ Set.Icc 0 1) (s : G) (u : G → ℝ) (j : G) :
    limitedStep φ ν s u j ∈ Set.uIcc (u (j - s)) (u j) := by
  obtain ⟨h1, h2⟩ := limitedCoeff_mem hφ hν s u j
  rw [limitedStep_eq h0, Set.uIcc_comm, ← segment_eq_uIcc]
  exact ⟨1 - limitedCoeff φ ν s u j, limitedCoeff φ ν s u j, sub_nonneg.mpr h2, h1, by ring, by
    simp only [smul_eq_mul]; ring⟩

/-- **The condition on the limiter is necessary**: it is equivalent to the bound of the new values
with the old ones, for all data on a line and all Courant numbers between zero and one. -/
theorem limitedStep_mem_uIcc_iff (h0 : φ 0 = 0) :
    (∀ ν ∈ Set.Icc (0 : ℝ) 1, ∀ (u : ℤ → ℝ) (j : ℤ),
      limitedStep φ ν 1 u j ∈ Set.uIcc (u (j - 1)) (u j)) ↔ ∀ a b, |φ a / a - φ b| ≤ 2 := by
  refine ⟨fun h => ?_, fun h ν hν u j => limitedStep_mem_uIcc h0 h hν 1 u j⟩
  have h1 : ∀ a ≠ 0, ∀ b, ∀ ν ∈ Set.Icc (0 : ℝ) 1,
      ν * (1 + (1 - ν) / 2 * (φ a / a - φ b)) ∈ Set.Icc (0 : ℝ) 1 := fun a ha b ν hν => by
    let u : ℤ → ℝ := fun i => if i = 1 then 1 else if i = -1 then -a else
      if i = -2 then -a - b * a else 0
    have h2 : jumpRatio 1 u 0 = a := by simp [jumpRatio, u]
    have h3 : jumpRatio 1 u (0 - 1) = b := by simp [jumpRatio, u, ha]
    have h4 := h ν hν u 0
    rw [limitedStep_eq h0, limitedCoeff, h2, h3] at h4
    have h5 : u (0 - 1) = -a := by simp [u]
    have h6 : u 0 = 0 := by simp [u]
    rw [h5, h6, Set.mem_uIcc] at h4
    generalize ν * (1 + (1 - ν) / 2 * (φ a / a - φ b)) = c at h4 ⊢
    rcases ha.lt_or_gt with ha | ha
    · rcases h4 with h4 | h4 <;> constructor <;> nlinarith
    · rcases h4 with h4 | h4 <;> constructor <;> nlinarith
  have h2 : ∀ a ≠ 0, ∀ b, |φ a / a - φ b| ≤ 2 := fun a ha b => by
    by_contra! h3
    set D := φ a / a - φ b
    have hD : 0 < |D| := by linarith
    obtain ⟨q, h4, h5, h6⟩ : ∃ q, 0 < q ∧ q < 1 ∧ q * |D| = 2 :=
      ⟨2 / |D|, by positivity, (div_lt_one hD).mpr h3, div_mul_cancel₀ _ hD.ne'⟩
    have h7 : 0 < (1 - (1 + q) / 2) * ((1 + q) / 2 * |D| / 2 - 1) :=
      mul_pos (by linarith) (by linarith)
    obtain ⟨h8, -⟩ := h1 a ha b (1 - (1 + q) / 2) ⟨by linarith, by linarith⟩
    obtain ⟨-, h9⟩ := h1 a ha b ((1 + q) / 2) ⟨by linarith, by linarith⟩
    change 0 ≤ _ * (1 + _ * D) at h8
    change _ * (1 + _ * D) ≤ 1 at h9
    rcases abs_choice D with h | h <;> rw [h] at h7 <;> linarith
  intro a b
  rcases eq_or_ne a 0 with rfl | ha
  · rw [div_zero, zero_sub, abs_neg]
    by_contra! h3
    have h4 : ∀ c, |φ c| ≤ 2 + |φ 1| := fun c => by
      have := h2 1 one_ne_zero c
      rw [div_one] at this
      calc |φ c| = |φ 1 - (φ 1 - φ c)| := by rw [sub_sub_cancel]
        _ ≤ |φ 1| + |φ 1 - φ c| := abs_sub _ _
        _ ≤ _ := by linarith
    have hε : 0 < |φ b| - 2 := by linarith
    set x := (3 + |φ 1|) / (|φ b| - 2)
    have hx : 0 < x := div_pos (by positivity) hε
    have h5 : x * (|φ b| - 2) = 3 + |φ 1| := div_mul_cancel₀ _ hε.ne'
    have h6 := h2 x hx.ne' b
    have h7 : |φ b| - 2 ≤ |φ x / x| := by
      have := abs_sub_abs_le_abs_sub (φ b) (φ x / x)
      rw [abs_sub_comm] at this
      linarith
    rw [abs_div, abs_of_pos hx, le_div_iff₀ hx] at h7
    linarith [h4 x]
  · exact h2 a ha b

/-- **The total variation does not increase** on a periodic grid. -/
theorem sum_abs_limitedStep_le [Fintype G] (h0 : φ 0 = 0) (hφ : ∀ a b, |φ a / a - φ b| ≤ 2)
    (hν : ν ∈ Set.Icc 0 1) (s : G) (u : G → ℝ) :
    ∑ j, |limitedStep φ ν s u (j + s) - limitedStep φ ν s u j| ≤ ∑ j, |u (j + s) - u j| := by
  have h1 := harten (s := s) (u := u) (C := limitedCoeff φ ν s u) (D := 0)
    (fun j => (limitedCoeff_mem hφ hν s u j).1) (fun _ => le_rfl)
    (fun j => by simpa using (limitedCoeff_mem hφ hν s u (j + s)).2)
  simpa [limitedStep_eq h0] using h1

/-- **Monotone data stay monotone**: Godunov's theorem needs the scheme to be linear. -/
theorem monotone_limitedStep (h0 : φ 0 = 0) (hφ : ∀ a b, |φ a / a - φ b| ≤ 2)
    (hν : ν ∈ Set.Icc 0 1) {u : ℤ → ℝ} (hu : Monotone u) : Monotone (limitedStep φ ν 1 u) := by
  refine monotone_int_of_le_succ fun j => ?_
  have h1 := limitedStep_mem_uIcc h0 hφ hν 1 u j
  have h2 := limitedStep_mem_uIcc h0 hφ hν 1 u (j + 1)
  rw [Set.uIcc_of_le (hu (by simp))] at h1 h2
  rw [add_sub_cancel_right] at h2
  exact h1.2.trans h2.1

end TotalVariation

/-- **The region of Sweby**: the total variation does not increase and the scheme is close to that
of Lax and Wendroff where the jumps are almost equal. -/
structure IsLimiter (φ : ℝ → ℝ) : Prop where
  nonneg (r : ℝ) : 0 ≤ φ r
  le_two (r : ℝ) : φ r ≤ 2
  le_two_mul (r : ℝ) : φ r ≤ 2 * max r 0
  abs_sub_one_le (r : ℝ) : |φ r - 1| ≤ |r - 1|

namespace IsLimiter

variable {φ : ℝ → ℝ}

theorem map_zero (h : IsLimiter φ) : φ 0 = 0 :=
  le_antisymm (by simpa using h.le_two_mul 0) (h.nonneg 0)

/-- The condition of the theorems on the total variation. -/
theorem abs_div_sub_le (h : IsLimiter φ) (a b : ℝ) : |φ a / a - φ b| ≤ 2 := by
  have h1 : φ a / a ∈ Set.Icc 0 2 := by
    rcases le_or_gt a 0 with ha | ha
    · have h2 : φ a = 0 := le_antisymm (by simpa [ha] using h.le_two_mul a) (h.nonneg a)
      simp [h2]
    · exact ⟨div_nonneg (h.nonneg a) ha.le, (div_le_iff₀ ha).mpr (by
        simpa [ha.le] using h.le_two_mul a)⟩
  exact abs_le.mpr ⟨by linarith [h1.1, h.le_two b], by linarith [h1.2, h.nonneg b]⟩

/-- **Distance from the scheme of Lax and Wendroff**: it is bounded by the second differences at the
point and upstream. -/
theorem abs_limitedStep_sub_laxWendroff_le (h : IsLimiter φ) {ν : ℝ} (hν : ν ∈ Set.Icc 0 1) (s : G)
    (u : G → ℝ) (j : G) : |limitedStep φ ν s u j - laxWendroff ν s u j| ≤ ν * (1 - ν) / 2 *
      (|u (j + s) - 2 * u j + u (j - s)| + |u j - 2 * u (j - s) + u (j - s - s)|) := by
  have h1 : ∀ i, |φ (jumpRatio s u i) * (u (i + s) - u i) - (u (i + s) - u i)| ≤
      |u (i + s) - 2 * u i + u (i - s)| := fun i => by
    have h2 : φ (jumpRatio s u i) * (u (i + s) - u i) - (u (i + s) - u i) =
      (φ (jumpRatio s u i) - 1) * (u (i + s) - u i) := by ring
    rw [h2, abs_mul]
    by_cases h3 : u (i + s) - u i = 0
    · simp [h3]
    · refine (mul_le_mul_of_nonneg_right (h.abs_sub_one_le _) (abs_nonneg _)).trans (le_of_eq ?_)
      rw [← abs_mul, jumpRatio, sub_mul, div_mul_cancel₀ _ h3, one_mul, ← abs_neg]
      congr 1
      ring
  have h2 := h1 (j - s)
  rw [sub_add_cancel] at h2
  rw [← limitedStep_one]
  have h3 : limitedStep φ ν s u j - limitedStep 1 ν s u j = ν * (1 - ν) / 2 *
      ((φ (jumpRatio s u (j - s)) * (u j - u (j - s)) - (u j - u (j - s))) -
        (φ (jumpRatio s u j) * (u (j + s) - u j) - (u (j + s) - u j))) := by
    simp only [limitedStep, Pi.one_apply]
    ring
  have h4 : 0 ≤ ν * (1 - ν) / 2 := by have := mul_nonneg hν.1 (sub_nonneg.mpr hν.2); positivity
  rw [h3, abs_mul, abs_of_nonneg h4]
  refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) h4
  linarith [h1 j]

end IsLimiter

/-- The limiter minmod. -/
noncomputable def minmod (r : ℝ) : ℝ := max 0 (min 1 r)

/-- The limiter superbee of Roe. -/
noncomputable def superbee (r : ℝ) : ℝ := max 0 (max (min 1 (2 * r)) (min 2 r))

/-- The monotonized central limiter of van Leer. -/
noncomputable def monotonizedCentral (r : ℝ) : ℝ := max 0 (min ((1 + r) / 2) (min 2 (2 * r)))

/-- The smooth limiter of van Leer. -/
noncomputable def vanLeer (r : ℝ) : ℝ := (r + |r|) / (1 + |r|)

/-- Conditions for negative and positive ratios. -/
private theorem isLimiter_of_cases {φ : ℝ → ℝ} (h0 : ∀ r ≤ 0, φ r = 0)
    (h1 : ∀ r, 0 < r → 0 ≤ φ r ∧ φ r ≤ 2 ∧ φ r ≤ 2 * r ∧ |φ r - 1| ≤ |r - 1|) : IsLimiter φ where
  nonneg r := (le_or_gt r 0).elim (fun h => (h0 r h).ge) fun h => (h1 r h).1
  le_two r := (le_or_gt r 0).elim (fun h => by simp [h0 r h]) fun h => (h1 r h).2.1
  le_two_mul r := (le_or_gt r 0).elim (fun h => by simp [h0 r h]) fun h => by
    simpa [h.le] using (h1 r h).2.2.1
  abs_sub_one_le r := (le_or_gt r 0).elim
    (fun h => by rw [h0 r h, abs_of_nonpos (by linarith : r - 1 ≤ 0)]; norm_num; linarith)
    fun h => (h1 r h).2.2.2

theorem isLimiter_minmod : IsLimiter minmod :=
  isLimiter_of_cases (fun r hr => by simp [minmod, hr]) fun r hr => by
    rcases le_total 1 r with h | h
    · have h1 : minmod r = 1 := by simp [minmod, h]
      rw [h1]
      exact ⟨by norm_num, by norm_num, by linarith, by simp⟩
    · have h1 : minmod r = r := by simp [minmod, h, hr.le]
      rw [h1]
      exact ⟨hr.le, by linarith, by linarith, le_rfl⟩

theorem isLimiter_superbee : IsLimiter superbee :=
  isLimiter_of_cases (fun r hr => by
    simp only [superbee, max_eq_left_iff, max_le_iff, min_le_iff]
    exact ⟨Or.inr (by linarith), Or.inr hr⟩) fun r hr => by
    have h1 : superbee r = max (min 1 (2 * r)) (min 2 r) := max_eq_right (by positivity)
    rw [h1]
    rcases le_total r (1 / 2) with h | h
    · have h2 : max (min 1 (2 * r)) (min 2 r) = 2 * r := by
        rw [min_eq_right (by linarith), min_eq_right (by linarith), max_eq_left (by linarith)]
      rw [h2, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    rcases le_total r 1 with h' | h'
    · have h2 : max (min 1 (2 * r)) (min 2 r) = 1 := by
        rw [min_eq_left (by linarith), min_eq_right (by linarith), max_eq_left h']
      rw [h2]
      refine ⟨?_, ?_, ?_, by simp⟩ <;> linarith
    have h2 : max (min 1 (2 * r)) (min 2 r) = min 2 r := by
      rw [min_eq_left (by linarith), max_eq_right (le_min (by norm_num) h')]
    rw [h2, abs_of_nonneg (sub_nonneg.mpr (le_min (by norm_num) h')), abs_of_nonneg (by linarith)]
    exact ⟨by positivity, min_le_left _ _, (min_le_right _ _).trans (by linarith),
      sub_le_sub_right (min_le_right _ _) 1⟩

theorem isLimiter_monotonizedCentral : IsLimiter monotonizedCentral :=
  isLimiter_of_cases (fun r hr => by
    simp only [monotonizedCentral, max_eq_left_iff, min_le_iff]
    exact Or.inr (Or.inr (by linarith))) fun r hr => by
    have h1 : monotonizedCentral r = min ((1 + r) / 2) (min 2 (2 * r)) :=
      max_eq_right (by positivity)
    rw [h1]
    refine ⟨by positivity, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _), ?_⟩
    rcases le_total r 1 with h | h
    · rw [abs_of_nonpos (by linarith [min_le_left ((1 + r) / 2) (min 2 (2 * r))]),
        abs_of_nonpos (by linarith)]
      linarith [le_min (by linarith : r ≤ (1 + r) / 2)
        (le_min (by linarith : r ≤ 2) (by linarith : r ≤ 2 * r))]
    · rw [abs_of_nonneg (sub_nonneg.mpr (le_min (by linarith) (le_min (by norm_num)
        (by linarith)))), abs_of_nonneg (by linarith)]
      linarith [min_le_left ((1 + r) / 2) (min 2 (2 * r))]

theorem isLimiter_vanLeer : IsLimiter vanLeer :=
  isLimiter_of_cases (fun r hr => by simp [vanLeer, abs_of_nonpos hr]) fun r hr => by
    have h1 : vanLeer r = 2 * r / (1 + r) := by rw [vanLeer, abs_of_pos hr, two_mul]
    have h2 : 0 < 1 + r := by linarith
    rw [h1]
    refine ⟨by positivity, (div_le_iff₀ h2).mpr (by linarith), div_le_self (by linarith)
      (by linarith), ?_⟩
    rw [div_sub_one h2.ne', abs_div, abs_of_pos h2, show 2 * r - (1 + r) = r - 1 by ring]
    exact div_le_self (abs_nonneg _) (by linarith)

end NumericalAnalysis
