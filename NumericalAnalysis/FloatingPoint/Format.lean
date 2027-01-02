/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import Mathlib

/-!
# Floating point numbers and rounding to nearest

Numbers with `t` digits in base `β`. The exponents have no limits: there is no overflow and no
underflow.

## Main definitions

* `IsFloat β t`: the numbers with `t` digits in base `β`.
* `IsNearest β t x s`: `s` has `t` digits, and no number with `t` digits is closer to `x`. When two
  of them have the same distance, both are allowed.
* `roundTo β t`: a function that gives a nearest number.
* `unitRoundoff β t = β ^ (1 - t) / 2`.

## Main results

* `IsNearest.abs_sub_le`, `IsNearest.abs_sub_le_mul_abs`: the rounding error is at most
  `u / (1 + u) * |x|` and at most `u * |s|`, with `u` the roundoff unit.
* `IsNearest.exists_eq_mul`: the standard model, `s = x * (1 + δ)` with `|δ| ≤ u`.
* `isNearest_roundTo`: the function `roundTo` gives a nearest number.
-/

@[expose] public section

namespace NumericalAnalysis

variable {β t : ℕ} {x y s : ℝ}

/-- Floating point numbers with `t` digits in base `β`, without limits on the exponent. -/
def IsFloat (β t : ℕ) (x : ℝ) : Prop :=
  ∃ m e : ℤ, |m| < (β : ℤ) ^ t ∧ x = m * (β : ℝ) ^ e

/-- `s` is a floating point number nearest to `x`. In a tie both the numbers are allowed. -/
def IsNearest (β t : ℕ) (x s : ℝ) : Prop :=
  IsFloat β t s ∧ ∀ y, IsFloat β t y → |s - x| ≤ |y - x|

/-- Rounding to the nearest number with `t` significant digits in base `β`, unbounded exponent. -/
noncomputable def roundTo (β t : ℕ) (x : ℝ) : ℝ :=
  round (x / (β : ℝ) ^ (Int.log β |x| + 1 - t)) * (β : ℝ) ^ (Int.log β |x| + 1 - t)

/-- The roundoff unit: half of the distance between `1` and the next number. -/
noncomputable def unitRoundoff (β t : ℕ) : ℝ := (β : ℝ) ^ (1 - t : ℤ) / 2

theorem unitRoundoff_pos (hβ : 0 < β) : 0 < unitRoundoff β t :=
  half_pos (zpow_pos (by exact_mod_cast hβ) _)

theorem isFloat_zero (hβ : 0 < β) : IsFloat β t 0 :=
  ⟨0, 0, by simpa using pow_pos (by exact_mod_cast hβ : (0 : ℤ) < β) t, by simp⟩

theorem IsFloat.neg (h : IsFloat β t x) : IsFloat β t (-x) := by
  obtain ⟨m, e, hm, rfl⟩ := h
  exact ⟨-m, e, by rwa [abs_neg], by push_cast; ring⟩

/-- The mantissa can also be `β ^ t`. -/
theorem isFloat_of_abs_le (hβ : 1 < β) (ht : t ≠ 0) {m : ℤ} (hm : |m| ≤ (β : ℤ) ^ t) (e : ℤ) :
    IsFloat β t (m * (β : ℝ) ^ e) := by
  have hβ0 : (0 : ℝ) < β := by exact_mod_cast (by omega : 0 < β)
  rcases hm.lt_or_eq with h | h
  · exact ⟨m, e, h, rfl⟩
  · have h1 : (1 : ℤ) < (β : ℤ) ^ t := one_lt_pow₀ (by exact_mod_cast hβ) ht
    rcases abs_eq (by positivity) |>.mp h with h | h
    · refine ⟨1, t + e, by simpa using h1, ?_⟩
      rw [h, zpow_add₀ hβ0.ne']
      push_cast
      simp
    · refine ⟨-1, t + e, by simpa using h1, ?_⟩
      rw [h, zpow_add₀ hβ0.ne']
      push_cast
      simp

/-- The powers of the base. -/
theorem isFloat_zpow (hβ : 1 < β) (ht : t ≠ 0) (e : ℤ) : IsFloat β t ((β : ℝ) ^ e) :=
  ⟨1, e, by simpa using one_lt_pow₀ (by exact_mod_cast hβ : (1 : ℤ) < β) ht, by simp⟩

theorem IsNearest.neg (h : IsNearest β t x s) : IsNearest β t (-x) (-s) :=
  ⟨h.1.neg, fun y hy => by
    have h1 := h.2 (-y) hy.neg
    rwa [show -s - -x = -(s - x) by ring, abs_neg, ← abs_neg (y - -x),
      show -(y - -x) = -y - x by ring]⟩

/-- A floating point number is not changed. -/
theorem IsNearest.eq_of_isFloat (h : IsNearest β t x s) (hx : IsFloat β t x) : s = x := by
  have h1 := h.2 x hx
  rw [sub_self, abs_zero] at h1
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h1)

/-- The rounding does not go beyond a floating point number. -/
theorem IsNearest.le_of_le (h : IsNearest β t x s) (hy : IsFloat β t y) (hyx : y ≤ x) : y ≤ s := by
  by_contra! h1
  have h2 := h.2 y hy
  rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at h2
  linarith

theorem IsNearest.ge_of_ge (h : IsNearest β t x s) (hy : IsFloat β t y) (hxy : x ≤ y) : s ≤ y :=
  neg_le_neg_iff.mp (h.neg.le_of_le hy.neg (neg_le_neg hxy))

theorem abs_round_le {n : ℤ} (h : |x| ≤ n) : |round x| ≤ n := by
  obtain ⟨h1, h2⟩ := abs_le.mp h
  rw [abs_le, round_eq]
  exact ⟨Int.le_floor.mpr (by push_cast; linarith), Int.floor_le_iff.mpr (by linarith)⟩

/-- The error is at most half a unit in the last place. -/
theorem IsNearest.abs_sub_le_zpow (hβ : 1 < β) (ht : t ≠ 0) (h : IsNearest β t x s) {e : ℤ}
    (hx : |x| ≤ (β : ℝ) ^ t * (β : ℝ) ^ e) : |s - x| ≤ (β : ℝ) ^ e / 2 := by
  have he : 0 < (β : ℝ) ^ e := zpow_pos (by exact_mod_cast (by omega : 0 < β)) _
  have h1 : |round (x / (β : ℝ) ^ e)| ≤ (β : ℤ) ^ t := abs_round_le (by
    rw [abs_div, abs_of_pos he, div_le_iff₀ he]
    exact_mod_cast hx)
  refine (h.2 _ (isFloat_of_abs_le hβ ht h1 e)).trans ?_
  have h2 := abs_sub_round (x / (β : ℝ) ^ e)
  rw [← mul_le_mul_iff_of_pos_right he, ← abs_of_pos he, ← abs_mul, abs_of_pos he, sub_mul,
    div_mul_cancel₀ _ he.ne', abs_sub_comm] at h2
  linarith

/-- A power of the base not larger than the number and its rounding, which bounds the error. -/
theorem IsNearest.exists_zpow_le (hβ : 1 < β) (ht : t ≠ 0) (h : IsNearest β t x s) (hx : x ≠ 0) :
    ∃ e : ℤ, (β : ℝ) ^ e ≤ |x| ∧ (β : ℝ) ^ e ≤ |s| ∧ |s - x| ≤ unitRoundoff β t * (β : ℝ) ^ e ∧
      |s - x| ≤ |x| - (β : ℝ) ^ e := by
  have hβ0 : (0 : ℝ) < β := by exact_mod_cast (by omega : 0 < β)
  have h1 : (β : ℝ) ^ Int.log β |x| ≤ |x| := Int.zpow_log_le_self hβ (abs_pos.mpr hx)
  have h2 : |x| < (β : ℝ) ^ (Int.log β |x| + 1) := Int.lt_zpow_succ_log_self hβ _
  have h3 : |s - x| ≤ unitRoundoff β t * (β : ℝ) ^ Int.log β |x| := by
    refine (h.abs_sub_le_zpow hβ ht (e := Int.log β |x| + 1 - t) ?_).trans_eq ?_
    · rw [← zpow_natCast, ← zpow_add₀ hβ0.ne']
      exact h2.le.trans_eq (by congr 1; ring)
    · rw [show Int.log β |x| + 1 - (t : ℤ) = (1 - t) + Int.log β |x| by ring, zpow_add₀ hβ0.ne',
        unitRoundoff]
      ring
  generalize Int.log β |x| = e at *
  have h4 : IsFloat β t ((β : ℝ) ^ e) := isFloat_zpow hβ ht e
  refine ⟨e, h1, ?_, h3, ?_⟩
  · rcases le_total 0 x with h0 | h0
    · rw [abs_of_nonneg h0] at h1
      exact (h.le_of_le h4 h1).trans (le_abs_self s)
    · rw [abs_of_nonpos h0] at h1
      linarith [h.ge_of_ge h4.neg (by linarith), neg_abs_le s]
  · rcases le_total 0 x with h0 | h0
    · rw [abs_of_nonneg h0] at h1 ⊢
      simpa [abs_sub_comm _ x, abs_of_nonneg (sub_nonneg.mpr h1)] using h.2 _ h4
    · rw [abs_of_nonpos h0] at h1 ⊢
      have h5 := h.2 _ h4.neg
      rwa [show -(β : ℝ) ^ e - x = -x - (β : ℝ) ^ e by ring,
        abs_of_nonneg (sub_nonneg.mpr h1)] at h5

/-- **Relative error of rounding**, with the optimal constant `u / (1 + u)`. -/
theorem IsNearest.abs_sub_le (hβ : 1 < β) (ht : t ≠ 0) (h : IsNearest β t x s) :
    |s - x| ≤ unitRoundoff β t / (1 + unitRoundoff β t) * |x| := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [h.eq_of_isFloat (isFloat_zero (by omega))]
  obtain ⟨e, h1, -, h3, h4⟩ := h.exists_zpow_le hβ ht hx
  have hu := unitRoundoff_pos (t := t) (by omega : 0 < β)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  nlinarith

/-- The error relative to the rounded number. -/
theorem IsNearest.abs_sub_le_mul_abs (hβ : 1 < β) (ht : t ≠ 0) (h : IsNearest β t x s) :
    |s - x| ≤ unitRoundoff β t * |s| := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [h.eq_of_isFloat (isFloat_zero (by omega))]
  obtain ⟨e, -, h2, h3, -⟩ := h.exists_zpow_le hβ ht hx
  exact h3.trans (mul_le_mul_of_nonneg_left h2 (unitRoundoff_pos (by omega)).le)

/-- The standard model of the floating point arithmetic. -/
theorem IsNearest.exists_eq_mul (hβ : 1 < β) (ht : t ≠ 0) (h : IsNearest β t x s) :
    ∃ δ, |δ| ≤ unitRoundoff β t ∧ s = x * (1 + δ) := by
  have hu := unitRoundoff_pos (t := t) (by omega : 0 < β)
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨0, by simpa using hu.le, by simp [h.eq_of_isFloat (isFloat_zero (by omega))]⟩
  refine ⟨(s - x) / x, ?_, by field_simp; ring⟩
  rw [abs_div, div_le_iff₀ (abs_pos.mpr hx)]
  exact (h.abs_sub_le hβ ht).trans (mul_le_mul_of_nonneg_right
    (div_le_self hu.le (by linarith)) (abs_nonneg x))

/-- `roundTo` gives a nearest number. -/
theorem isNearest_roundTo (hβ : 1 < β) (ht : t ≠ 0) (x : ℝ) : IsNearest β t x (roundTo β t x) := by
  have hβ0 : (0 : ℝ) < β := by exact_mod_cast (by omega : 0 < β)
  rcases eq_or_ne x 0 with rfl | hx
  · simpa [roundTo] using ⟨isFloat_zero (t := t) (by omega : 0 < β), fun y _ => by simp⟩
  set e := Int.log β |x|
  have h1 : (β : ℝ) ^ e ≤ |x| := Int.zpow_log_le_self hβ (abs_pos.mpr hx)
  have h2 : |x| < (β : ℝ) ^ (e + 1) := Int.lt_zpow_succ_log_self hβ _
  set q := e + 1 - t
  have hq : 0 < (β : ℝ) ^ q := zpow_pos hβ0 _
  have h3 : (β : ℝ) ^ t * (β : ℝ) ^ q = (β : ℝ) ^ (e + 1) := by
    rw [← zpow_natCast, ← zpow_add₀ hβ0.ne']
    congr 1
    ring
  -- it is the nearest multiple of `β ^ q`
  have h4 : ∀ k : ℤ, |roundTo β t x - x| ≤ |k * (β : ℝ) ^ q - x| := fun k => by
    have h5 := mul_le_mul_of_nonneg_right (round_le (x / (β : ℝ) ^ q) k) (abs_nonneg ((β : ℝ) ^ q))
    rwa [← abs_mul, ← abs_mul, sub_mul, sub_mul, div_mul_cancel₀ _ hq.ne', abs_sub_comm,
      abs_sub_comm x] at h5
  refine ⟨isFloat_of_abs_le hβ ht (abs_round_le ?_) q, fun y hy => ?_⟩
  · rw [abs_div, abs_of_pos hq, div_le_iff₀ hq]
    exact_mod_cast h2.le.trans_eq h3.symm
  obtain ⟨m, l, hm, rfl⟩ := hy
  have hpow : ∀ {i : ℤ}, q ≤ i → (β : ℝ) ^ i = ((β : ℤ) ^ (i - q).toNat : ℤ) * (β : ℝ) ^ q :=
    fun {i} hi => by
    push_cast
    rw [← zpow_natCast, ← zpow_add₀ hβ0.ne']
    congr 1
    omega
  rcases le_or_gt q l with h5 | h5
  · rw [hpow h5, ← mul_assoc, ← Int.cast_mul]
    exact h4 _
  · -- smaller numbers are not closer than the power of the base below `|x|`
    have h6 : |(m : ℝ) * (β : ℝ) ^ l| ≤ (β : ℝ) ^ e := by
      rw [abs_mul, abs_of_pos (zpow_pos hβ0 l)]
      calc |(m : ℝ)| * (β : ℝ) ^ l ≤ (β : ℝ) ^ t * (β : ℝ) ^ (q - 1) := by
            gcongr
            · exact_mod_cast hm.le
            · exact_mod_cast hβ.le
            · omega
        _ = (β : ℝ) ^ e := by
            rw [← zpow_natCast, ← zpow_add₀ hβ0.ne']
            congr 1
            simp only [q]
            ring
    have h7 : |roundTo β t x - x| ≤ |x| - (β : ℝ) ^ e := by
      have h8 := hpow (i := e) (by omega)
      rcases le_total 0 x with h0 | h0
      · refine (h4 ((β : ℤ) ^ (e - q).toNat)).trans_eq ?_
        rw [← h8, abs_sub_comm, abs_of_nonneg h0, abs_of_nonneg]
        rwa [abs_of_nonneg h0, ← sub_nonneg] at h1
      · refine (h4 (-(β : ℤ) ^ (e - q).toNat)).trans_eq ?_
        rw [Int.cast_neg, neg_mul, ← h8, abs_of_nonpos h0, abs_of_nonneg]
        · ring
        · rw [abs_of_nonpos h0] at h1
          linarith
    have h8 := abs_sub_abs_le_abs_sub x (m * (β : ℝ) ^ l)
    rw [abs_sub_comm x] at h8
    linarith

end NumericalAnalysis
