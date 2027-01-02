/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FloatingPoint.ErrorFree

/-!
# Numbers with few digits

Formats, ties, bounds that are attained, and the algorithms that compute the rounding errors, with
two decimal digits or two bits.
-/

@[expose] public section

open AddSubgroup Finset

namespace NumericalAnalysis.Test

/-! ### Formats -/

/-- Double, single, half precision and bfloat16. -/
theorem unitRoundoff_binary : unitRoundoff 2 53 = 2⁻¹ ^ 53 ∧ unitRoundoff 2 24 = 2⁻¹ ^ 24 ∧
    unitRoundoff 2 11 = 2⁻¹ ^ 11 ∧ unitRoundoff 2 8 = 2⁻¹ ^ 8 := by
  norm_num [unitRoundoff]

/-- Three decimal digits. -/
theorem unitRoundoff_ten : unitRoundoff 10 3 = 1 / 200 := by norm_num [unitRoundoff]

/-- A number with two decimal digits is a multiple of ten, or it is smaller than one hundred. -/
theorem two_digits {y : ℝ} (h : IsFloat 10 2 y) : (∃ k : ℤ, y = 10 * k) ∨ |y| < 100 := by
  rcases h.mem_zmultiples_or (by norm_num) 0 with h | h
  · obtain ⟨k, hk⟩ := mem_zmultiples_iff.mp h
    exact Or.inl ⟨k, by rw [← hk]; norm_num [mul_comm]⟩
  · exact Or.inr (by norm_num at h; exact h)

/-- With two digits `99` and `100` are exact, `101` is not. -/
theorem isFloat_hundred : IsFloat 10 2 99 ∧ IsFloat 10 2 100 ∧ ¬ IsFloat 10 2 101 := by
  refine ⟨⟨99, 0, by norm_num, by norm_num⟩, ⟨1, 2, by norm_num, by norm_num⟩, fun h => ?_⟩
  rcases two_digits h with ⟨k, hk⟩ | h
  · have h1 : (101 : ℤ) = 10 * k := by exact_mod_cast hk
    omega
  · norm_num [abs_of_pos] at h

/-- **Half precision has all the integers up to `2048`**, but not `2049`. -/
theorem isFloat_half : (∀ m : ℤ, |m| ≤ 2048 → IsFloat 2 11 m) ∧ ¬ IsFloat 2 11 2049 := by
  refine ⟨fun m hm => ?_, fun h => ?_⟩
  · simpa using isFloat_of_abs_le (β := 2) (t := 11) (by norm_num) (by norm_num)
      (by norm_num; exact hm) 0
  rcases h.mem_zmultiples_or (by norm_num) 0 with h | h
  · obtain ⟨k, hk⟩ := mem_zmultiples_iff.mp h
    rw [zsmul_eq_mul] at hk
    norm_num at hk
    have h1 : k * 2 = (2049 : ℤ) := by exact_mod_cast hk
    omega
  · norm_num [abs_of_pos] at h

/-! ### Rounding -/

/-- From `100` to `1000` the nearest multiples of ten are the nearest numbers with two digits. -/
theorem isNearest_two_digits {x : ℝ} {k : ℤ} (h1 : 100 ≤ x) (hk : |k| ≤ 100)
    (h : |10 * k - x| ≤ 5) : IsNearest 10 2 x (10 * k) ∧
      (|10 * k - x| < 5 → ∀ s, IsNearest 10 2 x s → s = 10 * k) := by
  have h2 : ∀ j : ℤ, j ≠ k → 10 - |10 * k - x| ≤ |10 * (j : ℝ) - x| := fun j hj => by
    have h3 : (1 : ℝ) ≤ |(j : ℝ) - k| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hj)
    have h4 := abs_sub (10 * (j : ℝ) - x) (10 * k - x)
    rw [show 10 * (j : ℝ) - x - (10 * k - x) = 10 * (j - k) by ring, abs_mul,
      abs_of_pos (by norm_num)] at h4
    linarith
  have h3 : |10 * (k : ℝ) - x| ≤ x - 100 := by
    rcases eq_or_ne 10 k with rfl | hj
    · norm_num [abs_of_nonpos (sub_nonpos.mpr h1)]
    · have h4 := h2 10 hj
      norm_num [abs_of_nonpos (sub_nonpos.mpr h1)] at h4
      linarith
  have h4 : IsFloat 10 2 (10 * k) := by
    simpa [mul_comm] using isFloat_of_abs_le (β := 10) (t := 2) (by norm_num) (by norm_num)
      (by norm_num; exact hk) 1
  have h5 : ∀ y, IsFloat 10 2 y → y = 10 * k ∨ 10 - |10 * k - x| ≤ |y - x| ∨ x - 100 < |y - x| :=
    fun y hy => by
    rcases two_digits hy with ⟨j, rfl⟩ | h6
    · rcases eq_or_ne j k with rfl | hj
      exacts [Or.inl rfl, Or.inr (Or.inl (h2 j hj))]
    · refine Or.inr (Or.inr ?_)
      rw [abs_sub_comm]
      linarith [le_abs_self y, le_abs_self (x - y)]
  refine ⟨⟨h4, fun y hy => ?_⟩, fun h6 s hs => ?_⟩
  · rcases h5 y hy with rfl | h6 | h6 <;> linarith
  · have h7 := hs.2 _ h4
    rcases h5 s hs.1 with h8 | h8 | h8
    exacts [h8, by linarith, by linarith]

/-- **A tie**: both `120` and `130` are nearest to `125`. -/
theorem nearest_tie : IsNearest 10 2 125 120 ∧ IsNearest 10 2 125 130 := by
  have h1 := (isNearest_two_digits (x := 125) (k := 12) (by norm_num) (by norm_num)
    (by norm_num [abs_of_neg])).1
  have h2 := (isNearest_two_digits (x := 125) (k := 13) (by norm_num) (by norm_num)
    (by norm_num [abs_of_pos])).1
  norm_num at h1 h2
  exact ⟨h1, h2⟩

/-- **The bounds of the rounding error are attained** by `1 + u`, which can be rounded to one, for
any number of bits. -/
theorem rounding_attained {t : ℕ} (ht : t ≠ 0) :
    let u := unitRoundoff 2 t
    IsNearest 2 t (1 + u) 1 ∧ |1 - (1 + u)| = u / (1 + u) * |1 + u| ∧ |1 - (1 + u)| = u * |1| := by
  intro u
  have hu : 0 < u := unitRoundoff_pos (by norm_num)
  have hu1 : (2 : ℝ) ^ t * (2 : ℝ) ^ (-t : ℤ) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
    simp
  have hu2 : (2 : ℝ) ^ (-t : ℤ) = u := by
    simp only [u, unitRoundoff]
    rw [show (1 - t : ℤ) = -t + 1 by ring, zpow_add_one₀ (by norm_num)]
    push_cast
    ring
  have h1 : |1 - (1 + u)| = u := by rw [sub_add_cancel_left, abs_neg, abs_of_pos hu]
  refine ⟨⟨by simpa using isFloat_zpow one_lt_two ht 0, fun y hy => ?_⟩, ?_, by rw [h1]; simp⟩
  · rw [h1]
    rcases hy.mem_zmultiples_or one_lt_two (-t) with h2 | h2
    · obtain ⟨k, hk⟩ := mem_zmultiples_iff.mp h2
      rw [zpow_add_one₀ (by norm_num), zsmul_eq_mul] at hk
      push_cast at hk
      rw [hu2] at hk hu1
      -- an odd number of units
      have h3 : y - (1 + u) = ((2 * k - 2 ^ t - 1 : ℤ) : ℝ) * u := by
        push_cast
        rw [← hk]
        linear_combination hu1
      have h4 : (1 : ℤ) ≤ |2 * k - 2 ^ t - 1| := by
        refine Int.one_le_abs fun h => ?_
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht
        rw [pow_succ] at h
        omega
      rw [h3, abs_mul, abs_of_pos hu]
      have h5 : (1 : ℝ) ≤ |((2 * k - 2 ^ t - 1 : ℤ) : ℝ)| := by exact_mod_cast h4
      nlinarith
    · push_cast at h2
      rw [hu1] at h2
      rw [abs_sub_comm]
      linarith [le_abs_self y, le_abs_self (1 + u - y)]
  · rw [h1, abs_of_pos (by linarith)]
    field_simp

/-! ### Exact operations -/

/-- Three digits: `1.01 - 0.999` is exact, `10.1 - 0.999` is not, and the ratio is larger than
two. -/
theorem sterbenz_ten : IsFloat 10 3 (1.01 - 0.999) ∧ ¬ IsFloat 10 3 (10.1 - 0.999) := by
  have h1 : IsFloat 10 3 1.01 := ⟨101, -2, by norm_num, by norm_num⟩
  have h2 : IsFloat 10 3 0.999 := ⟨999, -3, by norm_num, by norm_num⟩
  refine ⟨h1.sub_of_le (by norm_num) (by norm_num) h2 (by norm_num) (by norm_num), fun h => ?_⟩
  rcases h.mem_zmultiples_or (by norm_num) (-3) with h | h
  · obtain ⟨k, hk⟩ := mem_zmultiples_iff.mp h
    rw [zsmul_eq_mul] at hk
    norm_num at hk
    have h3 : (k : ℝ) * 10 = (9101 : ℤ) := by push_cast; linarith
    have h4 : k * 10 = 9101 := by exact_mod_cast h3
    omega
  · norm_num [abs_of_pos] at h

/-- The difference of two numbers between `1` and `2` is exact with any number of bits. -/
theorem sterbenz_unit {t : ℕ} (ht : t ≠ 0) {x y : ℝ} (hx : IsFloat 2 t x) (hy : IsFloat 2 t y)
    (h1 : 1 ≤ x ∧ x ≤ 2) (h2 : 1 ≤ y ∧ y ≤ 2) : IsFloat 2 t (x - y) :=
  hx.sub_of_le one_lt_two ht hy (by linarith) (by linarith)

/-- **The error of a product with one more operation**, if `x * y - s` is rounded once. -/
theorem product_error {β t : ℕ} (hβ : 1 < β) (ht : t ≠ 0) {fl : ℝ → ℝ}
    (hfl : ∀ x, IsNearest β t x (fl x)) {x y : ℝ} (hx : IsFloat β t x) (hy : IsFloat β t y) :
    fl (x * y) + fl (x * y - fl (x * y)) = x * y := by
  rw [(hfl (x * y - fl (x * y))).eq_of_isFloat ((hfl _).isFloat_mul_sub hβ ht hx hy)]
  ring

/-- `13 * 17 = 221` with two digits is `220`, and the error `1` is exact. -/
theorem product_ten {fl : ℝ → ℝ} (hfl : ∀ x, IsNearest 10 2 x (fl x)) :
    fl (13 * 17) = 220 ∧ fl (13 * 17 - fl (13 * 17)) = 1 := by
  have h1 : fl (13 * 17) = 220 := by
    have h2 := (isNearest_two_digits (x := 13 * 17) (k := 22) (by norm_num) (by norm_num)
      (by norm_num [abs_of_neg])).2 (by norm_num [abs_of_neg]) _ (hfl _)
    rw [h2]
    norm_num
  have h3 := product_error (by norm_num) (by norm_num) hfl (x := 13) (y := 17)
    ⟨13, 0, by norm_num, by norm_num⟩ ⟨17, 0, by norm_num, by norm_num⟩
  exact ⟨h1, by rw [h1] at h3 ⊢; linarith⟩

/-- **The remainder of `1 / 3`** in any base: if `q` is the rounded quotient, `1 - 3 q` is exact. -/
theorem remainder_third {β t : ℕ} (hβ : 1 < β) (ht : t ≠ 0) (h3 : IsFloat β t 3) {q : ℝ}
    (h : IsNearest β t (1 / 3) q) : IsFloat β t (1 - q * 3) :=
  h.isFloat_sub_mul hβ ht (by simpa using isFloat_zpow hβ ht 0) h3 (by norm_num)

/-- The remainder of a division computed with two more operations gives the exact quotient. -/
theorem remainder_quotient {β t : ℕ} (hβ : 1 < β) (ht : t ≠ 0) {fl : ℝ → ℝ}
    (hfl : ∀ x, IsNearest β t x (fl x)) {x y : ℝ} (hx : IsFloat β t x) (hy : IsFloat β t y)
    (h0 : y ≠ 0) : fl (x / y) + fl (x - fl (x / y) * y) / y = x / y := by
  rw [(hfl (x - fl (x / y) * y)).eq_of_isFloat ((hfl _).isFloat_sub_mul hβ ht hx hy h0)]
  field_simp
  ring

/-! ### The error of a sum -/

/-- `99`, `-1`, `-2` with two decimal digits. -/
theorem isFloat_small {m : ℤ} (hm : |m| < 100) : IsFloat 10 2 m :=
  ⟨m, 0, by norm_num; exact hm, by simp⟩

/-- **`99 + 99` with two decimal digits**: `200` with the error `-2` if it is computed with six
operations; with the three operations of Dekker the error is `-1`, and the sum is lost. The base
cannot be larger than three in `fastTwoSum_eq`. -/
theorem sum_ten {fl : ℝ → ℝ} (hfl : ∀ x, IsNearest 10 2 x (fl x)) :
    fl (99 + 99) = 200 ∧ twoSumError fl 99 99 = -2 ∧ fl (99 - fl (fl (99 + 99) - 99)) = -1 := by
  have h1 : fl (99 + 99) = 200 := by
    have h2 := (isNearest_two_digits (x := 99 + 99) (k := 20) (by norm_num) (by norm_num)
      (by norm_num [abs_of_pos])).2 (by norm_num [abs_of_pos]) _ (hfl _)
    rw [h2]
    norm_num
  have h2 : fl (200 - 99) = 100 := by
    have h3 := (isNearest_two_digits (x := 200 - 99) (k := 10) (by norm_num) (by norm_num)
      (by norm_num [abs_of_neg])).2 (by norm_num [abs_of_neg]) _ (hfl _)
    rw [h3]
    norm_num
  have h3 : IsFloat 10 2 (99 : ℝ) := by exact_mod_cast isFloat_small (m := 99) (by norm_num)
  refine ⟨h1, ?_, ?_⟩
  · rw [twoSumError_eq (by norm_num) (by norm_num) hfl h3 h3, h1]
    norm_num
  · rw [h1, h2, (hfl _).eq_of_isFloat]
    · norm_num
    · rw [show (99 : ℝ) - 100 = ((-1 : ℤ) : ℝ) by norm_num]
      exact isFloat_small (by norm_num)

/-- A number with two bits is a multiple of four, or it is smaller than eight. -/
theorem two_bits {y : ℝ} (h : IsFloat 2 2 y) : (∃ k : ℤ, y = 4 * k) ∨ |y| < 8 ∧
    ((∃ k : ℤ, y = 2 * k) ∨ |y| < 4) := by
  rcases h.mem_zmultiples_or one_lt_two 1 with h1 | h1
  · obtain ⟨k, hk⟩ := mem_zmultiples_iff.mp h1
    exact Or.inl ⟨k, by rw [← hk]; norm_num [mul_comm]⟩
  · refine Or.inr ⟨by norm_num at h1; exact h1, ?_⟩
    rcases h.mem_zmultiples_or one_lt_two 0 with h2 | h2
    · obtain ⟨k, hk⟩ := mem_zmultiples_iff.mp h2
      exact Or.inl ⟨k, by rw [← hk]; norm_num [mul_comm]⟩
    · exact Or.inr (by norm_num at h2; exact h2)

/-- Both `4` and `6` are nearest to `5` with two bits. -/
theorem nearest_five : IsNearest 2 2 5 4 ∧ IsNearest 2 2 5 6 := by
  have h1 : ∀ y, IsFloat 2 2 y → 1 ≤ |y - 5| := fun y hy => by
    have h2 : (∃ k : ℤ, y = 2 * k) ∨ |y| < 4 := by
      rcases two_bits hy with ⟨k, rfl⟩ | h
      · exact Or.inl ⟨2 * k, by push_cast; ring⟩
      · exact h.2
    rcases h2 with ⟨k, rfl⟩ | h2
    · have h3 : (1 : ℤ) ≤ |2 * k - 5| := Int.one_le_abs (by omega)
      exact_mod_cast h3
    · rw [abs_sub_comm]
      linarith [le_abs_self y, le_abs_self (5 - y)]
  exact ⟨⟨⟨1, 2, by norm_num, by norm_num⟩, fun y hy => by norm_num [h1 y hy]⟩,
    ⟨⟨3, 1, by norm_num, by norm_num⟩, fun y hy => by norm_num [h1 y hy]⟩⟩

/-- **The algorithm of Dekker with both the choices for a tie**: `3 + 2` with two bits is `4 + 1`,
or `6 - 1`. -/
theorem fastTwoSum_tie {z e z' e' : ℝ} (hz : IsNearest 2 2 (4 - 3) z) (he : IsNearest 2 2 (2 - z) e)
    (hz' : IsNearest 2 2 (6 - 3) z') (he' : IsNearest 2 2 (2 - z') e') : e = 1 ∧ e' = -1 := by
  have h1 : IsFloat 2 2 3 := ⟨3, 0, by norm_num, by norm_num⟩
  have h2 : IsFloat 2 2 2 := ⟨1, 1, by norm_num, by norm_num⟩
  have h3 := nearest_five
  rw [show (5 : ℝ) = 3 + 2 by norm_num] at h3
  have h4 := fastTwoSum_eq one_lt_two (by norm_num) two_ne_zero h1 h2 (by norm_num) h3.1 hz he
  have h5 := fastTwoSum_eq one_lt_two (by norm_num) two_ne_zero h1 h2 (by norm_num) h3.2 hz' he'
  exact ⟨by linarith, by linarith⟩

/-- **The first number has to be the largest one**: for `1 + 6` with two bits, rounded to `8`, the
algorithm of Dekker can give the error `-2`. -/
theorem fastTwoSum_order : IsNearest 2 2 (1 + 6) 8 ∧ IsNearest 2 2 (8 - 1) 8 ∧
    IsNearest 2 2 (6 - 8) (-2) ∧ (8 : ℝ) + -2 ≠ 1 + 6 := by
  have h1 : IsNearest 2 2 7 8 := by
    refine ⟨⟨1, 3, by norm_num, by norm_num⟩, fun y hy => ?_⟩
    have h2 : (∃ k : ℤ, y = 2 * k) ∨ |y| < 4 := by
      rcases two_bits hy with ⟨k, rfl⟩ | h
      · exact Or.inl ⟨2 * k, by push_cast; ring⟩
      · exact h.2
    rcases h2 with ⟨k, rfl⟩ | h2
    · have h3 : (1 : ℤ) ≤ |2 * k - 7| := Int.one_le_abs (by omega)
      have h4 : (1 : ℝ) ≤ |2 * (k : ℝ) - 7| := by exact_mod_cast h3
      norm_num [h4]
    · rw [abs_sub_comm y]
      norm_num
      linarith [le_abs_self y, le_abs_self (7 - y)]
  refine ⟨by norm_num [h1], by norm_num [h1], ?_, by norm_num⟩
  rw [show (6 : ℝ) - 8 = -2 by norm_num]
  exact ⟨⟨-1, 1, by norm_num, by norm_num⟩, fun y _ => by simp⟩

/-- Dekker's algorithm in base three: `8 + 8` with two digits is `15 + 1`. -/
theorem fastTwoSum_three {s z e : ℝ} (hs : IsNearest 3 2 (8 + 8) s) (hz : IsNearest 3 2 (s - 8) z)
    (he : IsNearest 3 2 (8 - z) e) : s + e = 16 := by
  have h1 : IsFloat 3 2 8 := ⟨8, 0, by norm_num, by norm_num⟩
  rw [fastTwoSum_eq (by norm_num) le_rfl two_ne_zero h1 h1 le_rfl hs hz he]
  norm_num

/-- Without rounding there is no error, and the sum is the exact one. -/
theorem compensatedSum_id (x : ℕ → ℝ) (n : ℕ) : twoSumError id (x 0) (x 1) = 0 ∧
    compensatedSum id x n = (∑ i ∈ range (n + 1), x i, 0) := by
  have h1 : ∀ a b, twoSumError id a b = 0 := fun a b => by simp [twoSumError]
  refine ⟨h1 _ _, ?_⟩
  induction n with
  | zero => simp [compensatedSum]
  | succ n ih => simp [compensatedSum, ih, h1, sum_range_succ _ (n + 1)]

/-- **`99 + 99 - 200` with two decimal digits**: zero from left to right, and the exact result `-2`
with the compensation. -/
theorem compensatedSum_ten {fl : ℝ → ℝ} (hfl : ∀ x, IsNearest 10 2 x (fl x)) :
    let p := compensatedSum fl (fun i => if i = 2 then -200 else 99) 2
    p.1 = 0 ∧ fl (p.1 + p.2) = -2 := by
  intro p
  obtain ⟨h1, h2, -⟩ := sum_ten hfl
  rw [show (99 : ℝ) + 99 = 198 by norm_num] at h1
  have h3 : ∀ {m : ℤ}, |m| < 100 → fl m = m := fun hm => (hfl _).eq_of_isFloat (isFloat_small hm)
  have h4 : fl 0 = 0 := by exact_mod_cast h3 (m := 0) (by norm_num)
  have h5 : fl (-2) = -2 := by exact_mod_cast h3 (m := -2) (by norm_num)
  have h6 : twoSumError fl 200 (-200) = 0 := by
    rw [twoSumError_eq (by norm_num) (by norm_num) hfl ⟨2, 2, by norm_num, by norm_num⟩
      ⟨-2, 2, by norm_num, by norm_num⟩]
    norm_num [h4]
  have h7 : p = (0, -2) := by
    simp only [p, compensatedSum]
    norm_num [h1, h2, h5, h6, h4]
  rw [h7]
  norm_num [h5]

/-- **One thousand numbers in single precision**: the error is the rounding of the exact sum, plus
`2 ^ (-28)` times the sum of the absolute values. -/
theorem compensatedSum_single {fl : ℝ → ℝ} (hfl : ∀ x, IsNearest 2 24 x (fl x)) {x : ℕ → ℝ}
    (hx : ∀ i, IsFloat 2 24 (x i)) :
    let p := compensatedSum fl x 999
    |fl (p.1 + p.2) - ∑ i ∈ range 1000, x i| ≤
      2⁻¹ ^ 24 * |∑ i ∈ range 1000, x i| + 2⁻¹ ^ 28 * ∑ i ∈ range 1000, |x i| := by
  intro p
  refine (abs_compensatedSum_sub_le one_lt_two (by norm_num) hfl hx 998).trans ?_
  have h1 := one_add_pow_mul_sub_one_le (u := unitRoundoff 2 24) (v := 0)
    (unitRoundoff_pos (by norm_num)).le le_rfl (m := 0) (n := 998) (by norm_num [unitRoundoff])
  have h2 := one_add_pow_mul_sub_one_le (u := unitRoundoff 2 24) (v := 0)
    (unitRoundoff_pos (by norm_num)).le le_rfl (m := 0) (n := 999) (by norm_num [unitRoundoff])
  rw [unitRoundoff_binary.2.1] at *
  have h3 : 0 ≤ ∑ i ∈ range 1000, |x i| := sum_nonneg fun _ _ => abs_nonneg _
  rw [← mul_assoc]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ h3)
  simp only [pow_zero, one_mul] at h1 h2
  have h4 : (0 : ℝ) ≤ (1 + 2⁻¹ ^ 24) ^ 999 - 1 :=
    sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 h4 (by norm_num)) (by norm_num)).trans ?_
  norm_num

/-- **Thirty positive numbers in half precision**: the relative error is at most `1.41` times the
roundoff unit. From left to right without compensation there are `29` rounding errors. -/
theorem compensatedSum_half {fl : ℝ → ℝ} (hfl : ∀ x, IsNearest 2 11 x (fl x)) {x : ℕ → ℝ}
    (hx : ∀ i, IsFloat 2 11 (x i)) (h0 : ∀ i, 0 ≤ x i) :
    let p := compensatedSum fl x 29
    |fl (p.1 + p.2) - ∑ i ∈ range 30, x i| ≤ 1.41 * 2⁻¹ ^ 11 * ∑ i ∈ range 30, x i := by
  intro p
  refine (abs_compensatedSum_sub_le one_lt_two (by norm_num) hfl hx 28).trans ?_
  have h1 : 0 ≤ ∑ i ∈ range 30, x i := sum_nonneg fun i _ => h0 i
  rw [unitRoundoff_binary.2.2.1, sum_congr rfl fun i _ => abs_of_nonneg (h0 i), abs_of_nonneg h1,
    ← mul_assoc, ← add_mul]
  exact mul_le_mul_of_nonneg_right (by norm_num) h1

end NumericalAnalysis.Test
