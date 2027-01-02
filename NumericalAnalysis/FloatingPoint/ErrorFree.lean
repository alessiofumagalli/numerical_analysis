/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FloatingPoint.Format
public import NumericalAnalysis.FloatingPoint.Summation

/-!
# Error-free transformations

The rounding error of a sum and of a product is a floating point number, and it can be computed with
other operations in the same precision. The rounding is to a nearest number, with any rule for the
ties, and the exponents have no limits.

## Main results

* `IsFloat.sub_of_le`: theorem of Sterbenz, the difference of near numbers is exact.
* `IsNearest.isFloat_add_sub`, `IsNearest.isFloat_mul_sub`, `IsNearest.isFloat_sub_mul`: the
  rounding errors of a sum and of a product, and the remainder of a division, are floating point
  numbers.
* `fastTwoSum_eq`: three operations give the error of a sum, in bases two and three, if the first
  number is the largest (Dekker).
* `twoSum_eq`: six operations give it in any base and for any numbers (Møller, Knuth).
* `abs_compensatedSum_sub_le`: compensated sum, with all the operations in the same precision.
-/

@[expose] public section

open AddSubgroup

namespace NumericalAnalysis

variable {β t : ℕ} {a b x y s : ℝ} {e g : ℤ}

/-! ### Multiples of a power of the base -/

theorem zmultiples_zpow_anti (hβ : 0 < β) (h : g ≤ e) :
    zmultiples ((β : ℝ) ^ e) ≤ zmultiples ((β : ℝ) ^ g) := by
  rw [zmultiples_le, mem_zmultiples_iff]
  refine ⟨(β : ℤ) ^ (e - g).toNat, ?_⟩
  rw [zsmul_eq_mul]
  push_cast
  rw [← zpow_natCast, ← zpow_add₀ (by positivity)]
  congr 1
  omega

theorem isFloat_of_mem_zmultiples (hβ : 1 < β) (ht : t ≠ 0) (hx : x ∈ zmultiples ((β : ℝ) ^ g))
    (h : |x| ≤ (β : ℝ) ^ t * (β : ℝ) ^ g) : IsFloat β t x := by
  obtain ⟨m, rfl⟩ := mem_zmultiples_iff.mp hx
  have hg : 0 < (β : ℝ) ^ g := zpow_pos (by exact_mod_cast (by omega : 0 < β)) _
  rw [zsmul_eq_mul, abs_mul, abs_of_pos hg] at h
  rw [zsmul_eq_mul]
  exact isFloat_of_abs_le hβ ht (by exact_mod_cast le_of_mul_le_mul_right h hg) g

/-- A floating point number is a multiple of `β ^ (g + 1)`, or it is small. -/
theorem IsFloat.mem_zmultiples_or (hβ : 1 < β) (h : IsFloat β t x) (g : ℤ) :
    x ∈ zmultiples ((β : ℝ) ^ (g + 1)) ∨ |x| < (β : ℝ) ^ t * (β : ℝ) ^ g := by
  obtain ⟨m, e, hm, rfl⟩ := h
  have hβ0 : (0 : ℝ) < β := by exact_mod_cast (by omega : 0 < β)
  rcases lt_or_ge g e with h1 | h1
  · left
    exact zmultiples_zpow_anti (by omega) h1 (mem_zmultiples_iff.mpr ⟨m, zsmul_eq_mul _ _⟩)
  · right
    rw [abs_mul, abs_of_pos (zpow_pos hβ0 e)]
    exact mul_lt_mul (by exact_mod_cast hm) (zpow_le_zpow_right₀ (by exact_mod_cast hβ.le) h1)
      (zpow_pos hβ0 e) (by positivity)

/-- The rounding of a multiple of `β ^ g` is exact, or it is a multiple of the next power. -/
theorem IsNearest.eq_or (hβ : 1 < β) (ht : t ≠ 0) (h : IsNearest β t x s)
    (hx : x ∈ zmultiples ((β : ℝ) ^ g)) :
    s = x ∨ (β : ℝ) ^ t * (β : ℝ) ^ g < |x| ∧ (β : ℝ) ^ t * (β : ℝ) ^ g ≤ |s| ∧
      s ∈ zmultiples ((β : ℝ) ^ (g + 1)) := by
  rcases le_or_gt |x| ((β : ℝ) ^ t * (β : ℝ) ^ g) with h1 | h1
  · exact Or.inl (h.eq_of_isFloat (isFloat_of_mem_zmultiples hβ ht hx h1))
  have h2 : IsFloat β t ((β : ℝ) ^ t * (β : ℝ) ^ g) := by
    rw [← zpow_natCast, ← zpow_add₀ (by positivity)]
    exact isFloat_zpow hβ ht _
  have h3 : (β : ℝ) ^ t * (β : ℝ) ^ g ≤ |s| := by
    rcases lt_abs.mp h1 with h3 | h3
    · exact (h.le_of_le h2 h3.le).trans (le_abs_self s)
    · linarith [h.ge_of_ge h2.neg (by linarith), neg_abs_le s]
  exact Or.inr ⟨h1, h3, (h.1.mem_zmultiples_or hβ g).resolve_right h3.not_gt⟩

/-- The error of rounding a multiple of `β ^ g` is a floating point number, if it is not larger than
`β ^ (t + g)`. -/
theorem IsNearest.isFloat_sub (hβ : 1 < β) (ht : t ≠ 0) (h : IsNearest β t x s)
    (hx : x ∈ zmultiples ((β : ℝ) ^ g)) (hle : |x - s| ≤ (β : ℝ) ^ t * (β : ℝ) ^ g) :
    IsFloat β t (x - s) := by
  rcases h.eq_or hβ ht hx with rfl | ⟨-, -, h1⟩
  · simpa using isFloat_zero (by omega)
  · exact isFloat_of_mem_zmultiples hβ ht
      (sub_mem hx (zmultiples_zpow_anti (by omega) (by omega) h1)) hle

/-- Two floating point numbers are multiples of a same power, and one of them is small. -/
theorem IsFloat.exists_zmultiples (hβ : 1 < β) (ha : IsFloat β t a) (hb : IsFloat β t b) :
    ∃ g : ℤ, a ∈ zmultiples ((β : ℝ) ^ g) ∧ b ∈ zmultiples ((β : ℝ) ^ g) ∧
      (|a| < (β : ℝ) ^ t * (β : ℝ) ^ g ∨ |b| < (β : ℝ) ^ t * (β : ℝ) ^ g) := by
  obtain ⟨m, e, hm, rfl⟩ := ha
  obtain ⟨n, f, hn, rfl⟩ := hb
  have hβ0 : (0 : ℝ) < β := by exact_mod_cast (by omega : 0 < β)
  have h1 : ∀ (k i : ℤ), (k : ℝ) * (β : ℝ) ^ i ∈ zmultiples ((β : ℝ) ^ i) := fun k i =>
    mem_zmultiples_iff.mpr ⟨k, zsmul_eq_mul _ _⟩
  have h2 : ∀ (k i : ℤ), |k| < (β : ℤ) ^ t → |(k : ℝ) * (β : ℝ) ^ i| < (β : ℝ) ^ t * (β : ℝ) ^ i :=
    fun k i hk => by
    rw [abs_mul, abs_of_pos (zpow_pos hβ0 i)]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hk) (zpow_pos hβ0 i)
  rcases le_total e f with h | h
  · exact ⟨e, h1 m e, zmultiples_zpow_anti (by omega) h (h1 n f), Or.inl (h2 m e hm)⟩
  · exact ⟨f, zmultiples_zpow_anti (by omega) h (h1 m e), h1 n f, Or.inr (h2 n f hn)⟩

/-! ### Exact operations -/

/-- **Theorem of Sterbenz**: the difference of two numbers, neither more than twice the other, is
exact. -/
theorem IsFloat.sub_of_le (hβ : 1 < β) (ht : t ≠ 0) (hx : IsFloat β t x) (hy : IsFloat β t y)
    (h1 : x ≤ 2 * y) (h2 : y ≤ 2 * x) : IsFloat β t (x - y) := by
  obtain ⟨g, h3, h4, h5⟩ := hx.exists_zmultiples hβ hy
  refine isFloat_of_mem_zmultiples hβ ht (sub_mem h3 h4) ?_
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith : 0 ≤ y)] at h5
  rw [abs_le]
  constructor <;> rcases h5 with h5 | h5 <;> linarith

/-- **The rounding error of a sum is a floating point number.** -/
theorem IsNearest.isFloat_add_sub (hβ : 1 < β) (ht : t ≠ 0) (ha : IsFloat β t a)
    (hb : IsFloat β t b) (h : IsNearest β t (a + b) s) : IsFloat β t (a + b - s) := by
  obtain ⟨g, h1, h2, h3⟩ := ha.exists_zmultiples hβ hb
  refine h.isFloat_sub hβ ht (add_mem h1 h2) ?_
  have h4 := h.2 a ha
  have h5 := h.2 b hb
  rw [abs_sub_comm, show a - (a + b) = -b by ring, abs_neg] at h4
  rw [abs_sub_comm, show b - (a + b) = -a by ring, abs_neg] at h5
  rcases h3 with h3 | h3 <;> linarith

/-- **The rounding error of a product is a floating point number.** -/
theorem IsNearest.isFloat_mul_sub (hβ : 1 < β) (ht : t ≠ 0) (ha : IsFloat β t a)
    (hb : IsFloat β t b) (h : IsNearest β t (a * b) s) : IsFloat β t (a * b - s) := by
  obtain ⟨m, e, hm, rfl⟩ := ha
  obtain ⟨n, f, hn, rfl⟩ := hb
  have hβ0 : (0 : ℝ) < β := by exact_mod_cast (by omega : 0 < β)
  have h1 : (m * (β : ℝ) ^ e) * (n * (β : ℝ) ^ f) = (m * n : ℤ) • (β : ℝ) ^ (e + f) := by
    rw [zsmul_eq_mul, zpow_add₀ hβ0.ne']
    push_cast
    ring
  refine h.isFloat_sub (g := e + f) hβ ht (mem_zmultiples_iff.mpr ⟨_, h1.symm⟩) ?_
  rw [abs_sub_comm]
  refine (h.abs_sub_le_zpow hβ ht (e := t + (e + f)) ?_).trans ?_
  · rw [h1, zsmul_eq_mul, abs_mul, abs_of_pos (zpow_pos hβ0 _), zpow_add₀ hβ0.ne' t, zpow_natCast,
      ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (zpow_pos hβ0 _).le
    push_cast
    rw [abs_mul]
    exact mul_le_mul (by exact_mod_cast hm.le) (by exact_mod_cast hn.le) (abs_nonneg _)
      (by positivity)
  · rw [zpow_add₀ hβ0.ne', zpow_natCast]
    exact half_le_self (by positivity)

/-- **The remainder of a division is a floating point number.** -/
theorem IsNearest.isFloat_sub_mul (hβ : 1 < β) (ht : t ≠ 0) (ha : IsFloat β t a)
    (hb : IsFloat β t b) (hb0 : b ≠ 0) {q : ℝ} (h : IsNearest β t (a / b) q) :
    IsFloat β t (a - q * b) := by
  have hβ0 : (0 : ℝ) < β := by exact_mod_cast (by omega : 0 < β)
  rcases eq_or_ne a 0 with rfl | ha0
  · rw [zero_div] at h
    simpa [h.eq_of_isFloat (isFloat_zero (by omega))] using isFloat_zero (by omega : 0 < β)
  obtain ⟨l, -, h1, h2, -⟩ := h.exists_zpow_le hβ ht (div_ne_zero ha0 hb0)
  have h3 : a - q * b = (a / b - q) * b := by field_simp
  have h4 := h.2 0 (isFloat_zero (by omega))
  rw [zero_sub, abs_neg, abs_sub_comm, abs_div, le_div_iff₀ (abs_pos.mpr hb0), ← abs_mul,
    ← h3] at h4
  rw [abs_sub_comm, unitRoundoff] at h2
  obtain ⟨m, i, hm, rfl⟩ := ha
  obtain ⟨n, f, hn, rfl⟩ := hb
  -- the quotient is a multiple of its last unit
  have h5 : q ∈ zmultiples ((β : ℝ) ^ (1 - t + l)) := by
    have h6 := (h.1.mem_zmultiples_or hβ (l - t)).resolve_right (by
      rw [← zpow_natCast, ← zpow_add₀ hβ0.ne', not_lt]
      simpa using h1)
    rwa [show l - t + 1 = 1 - (t : ℤ) + l by ring] at h6
  have h6 : q * (n * (β : ℝ) ^ f) ∈ zmultiples ((β : ℝ) ^ (1 - t + l + f)) := by
    obtain ⟨k, rfl⟩ := mem_zmultiples_iff.mp h5
    refine mem_zmultiples_iff.mpr ⟨k * n, ?_⟩
    rw [zsmul_eq_mul, zsmul_eq_mul, zpow_add₀ hβ0.ne' _ f]
    push_cast
    ring
  have h7 : (m : ℝ) * (β : ℝ) ^ i ∈ zmultiples ((β : ℝ) ^ i) :=
    mem_zmultiples_iff.mpr ⟨m, zsmul_eq_mul _ _⟩
  rcases le_total (1 - (t : ℤ) + l + f) i with h8 | h8
  · refine isFloat_of_mem_zmultiples hβ ht
      (sub_mem (zmultiples_zpow_anti (by omega) h8 h7) h6) ?_
    rw [h3, abs_mul, abs_mul, abs_of_pos (zpow_pos hβ0 f), zpow_add₀ hβ0.ne' _ f]
    calc _ ≤ (β : ℝ) ^ (1 - t : ℤ) / 2 * (β : ℝ) ^ l * ((β : ℝ) ^ t * (β : ℝ) ^ f) := by
          gcongr
          exact_mod_cast hn.le
      _ = (β : ℝ) ^ t * ((β : ℝ) ^ (1 - t + l : ℤ) * (β : ℝ) ^ f) / 2 := by
          rw [zpow_add₀ hβ0.ne' _ l]
          ring
      _ ≤ _ := half_le_self (by positivity)
  · refine isFloat_of_mem_zmultiples hβ ht
      (sub_mem h7 (zmultiples_zpow_anti (by omega) h8 h6)) (h4.trans ?_)
    rw [abs_mul, abs_of_pos (zpow_pos hβ0 i)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm.le) (zpow_pos hβ0 i).le

/-! ### The error of a sum, in the same precision -/

/-- In bases two and three the difference between a rounded sum and its largest term is exact. It is
enough that the other term has less than `β ^ t` units `β ^ g`, and that the first one is a multiple
of the same unit. -/
theorem IsNearest.isFloat_sub_left (hβ : 1 < β) (hβ3 : β ≤ 3) (ht : t ≠ 0) (ha : IsFloat β t a)
    (hag : a ∈ zmultiples ((β : ℝ) ^ g)) (hbg : b ∈ zmultiples ((β : ℝ) ^ g))
    (hb : |b| < (β : ℝ) ^ t * (β : ℝ) ^ g) (h : IsNearest β t (a + b) s) :
    IsFloat β t (s - a) := by
  have hβ0 : (0 : ℝ) < β := by exact_mod_cast (by omega : 0 < β)
  have hβ1 : (2 : ℝ) ≤ β := by exact_mod_cast hβ
  have hg : 0 < (β : ℝ) ^ g := zpow_pos hβ0 g
  have hU : 0 < (β : ℝ) ^ t * (β : ℝ) ^ g := by positivity
  have hg1 : (β : ℝ) ^ (g + 1) = β * (β : ℝ) ^ g := by rw [zpow_add_one₀ hβ0.ne', mul_comm]
  have h1 := h.2 a ha
  rw [show a - (a + b) = -b by ring, abs_neg] at h1
  rcases h.eq_or hβ ht (add_mem hag hbg) with h2 | ⟨h2, h3, h4⟩
  · rw [h2, add_sub_cancel_left]
    exact isFloat_of_mem_zmultiples hβ ht hbg hb.le
  rcases ha.mem_zmultiples_or hβ g with h5 | h5
  · refine isFloat_of_mem_zmultiples hβ ht (sub_mem h4 h5) ?_
    have h6 : |s - a| ≤ 2 * |b| := by
      rw [show s - a = s - (a + b) + b by ring]
      linarith [abs_add_le (s - (a + b)) b]
    rw [hg1]
    nlinarith
  -- both the terms are small: the error of the sum is at most one unit
  have h6 : |s - (a + b)| ≤ 3 / 2 * (β : ℝ) ^ g := by
    have h7 := h.abs_sub_le_zpow hβ ht (e := g + 1) (by
      rw [hg1]
      nlinarith [abs_add_le a b])
    rw [hg1] at h7
    have h8 : (β : ℝ) ≤ 3 := by exact_mod_cast hβ3
    nlinarith
  obtain ⟨k, hk⟩ := mem_zmultiples_iff.mp (sub_mem (zmultiples_zpow_anti (by omega)
    (by omega : g ≤ g + 1) h4) hag)
  obtain ⟨n, hn⟩ := mem_zmultiples_iff.mp hbg
  rw [zsmul_eq_mul] at hk hn
  rw [← hk]
  refine isFloat_of_abs_le hβ ht ?_ g
  have h7 : |n| < (β : ℤ) ^ t := by
    rw [← hn, abs_mul, abs_of_pos hg] at hb
    exact_mod_cast lt_of_mul_lt_mul_right hb hg.le
  have h8 : |k - n| ≤ 1 := by
    rw [show s - (a + b) = (s - a) - b by ring, ← hk, ← hn, ← sub_mul, abs_mul, abs_of_pos hg] at h6
    have h9 : |((k - n : ℤ) : ℝ)| < 2 := by
      push_cast
      linarith [le_of_mul_le_mul_right h6 hg]
    have h10 : |k - n| < 2 := by exact_mod_cast h9
    omega
  calc |k| = |k - n + n| := by rw [sub_add_cancel]
    _ ≤ |k - n| + |n| := abs_add_le _ _
    _ ≤ (β : ℤ) ^ t := by omega

/-- A term that is not larger than the other one satisfies the hypotheses of the previous result. -/
theorem IsFloat.exists_zmultiples_of_abs_le (hβ : 1 < β) (ha : IsFloat β t a) (hb : IsFloat β t b)
    (hab : |b| ≤ |a|) : ∃ g : ℤ, a ∈ zmultiples ((β : ℝ) ^ g) ∧ b ∈ zmultiples ((β : ℝ) ^ g) ∧
      |b| < (β : ℝ) ^ t * (β : ℝ) ^ g := by
  obtain ⟨g, h1, h2, h3⟩ := ha.exists_zmultiples hβ hb
  exact ⟨g, h1, h2, h3.elim hab.trans_lt id⟩

/-- **The algorithm of Dekker**: if `|b| ≤ |a|`, in bases two and three `s + e` is exactly `a + b`,
where `s`, `z`, `e` are the rounded values of `a + b`, `s - a`, `b - z`. -/
theorem fastTwoSum_eq (hβ : 1 < β) (hβ3 : β ≤ 3) (ht : t ≠ 0) (ha : IsFloat β t a)
    (hb : IsFloat β t b) (hab : |b| ≤ |a|) {z e : ℝ} (hs : IsNearest β t (a + b) s)
    (hz : IsNearest β t (s - a) z) (he : IsNearest β t (b - z) e) : s + e = a + b := by
  obtain ⟨g, h1, h2, h3⟩ := ha.exists_zmultiples_of_abs_le hβ hb hab
  have h4 := hz.eq_of_isFloat (hs.isFloat_sub_left hβ hβ3 ht ha h1 h2 h3)
  have h5 := hs.isFloat_add_sub hβ ht ha hb
  rw [he.eq_of_isFloat (by rwa [h4, show b - (s - a) = a + b - s by ring]), h4]
  ring

/-- In any base, `a' - a` and `s - a'` are exact, where `s` and `a'` are the rounded values of
`a + b` and `s - b`. -/
theorem IsNearest.isFloat_sub_and (hβ : 1 < β) (ht : t ≠ 0) (ha : IsFloat β t a)
    (hb : IsFloat β t b) {a' : ℝ} (hs : IsNearest β t (a + b) s) (ha' : IsNearest β t (s - b) a') :
    IsFloat β t (a' - a) ∧ IsFloat β t (s - a') := by
  -- the sum is positive
  have key : ∀ {a b s a' : ℝ}, IsFloat β t a → IsFloat β t b → IsNearest β t (a + b) s →
      IsNearest β t (s - b) a' → 0 ≤ a + b → IsFloat β t (a' - a) ∧ IsFloat β t (s - a') := by
    intro a b s a' ha hb hs ha' h0
    have hβ0 : (0 : ℝ) < β := by exact_mod_cast (by omega : 0 < β)
    have hβ1 : (2 : ℝ) ≤ β := by exact_mod_cast hβ
    obtain ⟨g, hag, hbg, hab⟩ := ha.exists_zmultiples hβ hb
    have hg : 0 < (β : ℝ) ^ g := zpow_pos hβ0 g
    have hg1 : (β : ℝ) ^ (g + 1) = β * (β : ℝ) ^ g := by rw [zpow_add_one₀ hβ0.ne', mul_comm]
    have hanti := zmultiples_zpow_anti (g := g) (e := g + 1) (by omega : 0 < β) (by omega)
    set U := (β : ℝ) ^ t * (β : ℝ) ^ g with hU
    have hU0 : 0 < U := by positivity
    have hU1 : 2 * U ≤ (β : ℝ) ^ t * (β : ℝ) ^ (g + 1) := by
      rw [hg1, hU]
      nlinarith
    -- the error of the sum is not larger than the two terms
    have h1 : |s - (a + b)| ≤ |b| := by
      have := hs.2 a ha
      rwa [show a - (a + b) = -b by ring, abs_neg] at this
    have h2 : |s - (a + b)| ≤ |a| := by
      have := hs.2 b hb
      rwa [show b - (a + b) = -a by ring, abs_neg] at this
    have h3 : |a' - (s - b)| ≤ |s - (a + b)| := by
      have := ha'.2 a ha
      rwa [show a - (s - b) = -(s - (a + b)) by ring, abs_neg] at this
    -- it is enough that `a'` is exact
    have h4 : a' = s - b → IsFloat β t (a' - a) ∧ IsFloat β t (s - a') := fun h => by
      rw [h, show s - b - a = -(a + b - s) by ring, sub_sub_cancel]
      exact ⟨(hs.isFloat_add_sub hβ ht ha hb).neg, hb⟩
    rcases hs.eq_or hβ ht (add_mem hag hbg) with h5 | ⟨h5, h6, h7⟩
    · exact h4 (ha'.eq_of_isFloat (by rwa [h5, add_sub_cancel_right]))
    rcases ha'.eq_or hβ ht (sub_mem (hanti h7) hbg) with h8 | ⟨h8, h9, h10⟩
    · exact h4 h8
    -- one number small, the other one multiple of the next power
    have h11 : a ∈ zmultiples ((β : ℝ) ^ (g + 1)) → |b| < U →
        IsFloat β t (a' - a) ∧ IsFloat β t (s - a') := fun h hb' => by
      refine ⟨isFloat_of_mem_zmultiples hβ ht (sub_mem h10 h) ?_,
        isFloat_of_mem_zmultiples hβ ht (sub_mem h7 h10) ?_⟩
      · rw [show a' - a = a' - (s - b) + (s - (a + b)) by ring]
        linarith [abs_add_le (a' - (s - b)) (s - (a + b))]
      · rw [show s - a' = -(a' - (s - b)) + b by ring]
        linarith [abs_add_le (-(a' - (s - b))) b, abs_neg (a' - (s - b))]
    have h12 : b ∈ zmultiples ((β : ℝ) ^ (g + 1)) → |a| < U → a' = s - b := fun h ha' => by
      refine IsNearest.eq_of_isFloat ‹_› (isFloat_of_mem_zmultiples hβ ht (sub_mem h7 h) ?_)
      rw [show s - b = s - (a + b) + a by ring]
      linarith [abs_add_le (s - (a + b)) a]
    rcases ha.mem_zmultiples_or hβ g with h13 | h13
    · rcases hab with h14 | h14
      · rcases hb.mem_zmultiples_or hβ g with h15 | h15
        · exact h4 (h12 h15 h14)
        · exact h11 h13 h15
      · exact h11 h13 h14
    rcases hb.mem_zmultiples_or hβ g with h14 | h14
    · exact h4 (h12 h14 h13)
    -- both the numbers are small, and `a' = U`
    have hUe : U = (β : ℝ) ^ (t + g) := by rw [zpow_add₀ hβ0.ne', zpow_natCast]
    have hUf : IsFloat β t U := hUe ▸ isFloat_zpow hβ ht _
    have hUg : U ∈ zmultiples ((β : ℝ) ^ (g + 1)) := hUe ▸
      zmultiples_zpow_anti (by omega) (by omega) (mem_zmultiples _)
    have h15 : |s - (a + b)| ≤ (β : ℝ) ^ (g + 1) / 2 :=
      hs.abs_sub_le_zpow hβ ht (by linarith [abs_add_le a b])
    rw [abs_of_nonneg h0] at h5
    have h16 : 0 < a := by linarith [le_abs_self b]
    have h17 : 0 < b := by linarith [le_abs_self a]
    rw [abs_of_pos h16] at h13
    rw [abs_of_pos h17] at h14
    rw [abs_of_nonneg (hs.le_of_le (isFloat_zero (by omega)) h0)] at h6
    rw [abs_of_pos (by linarith)] at h8
    have h18 : a' = U := by
      have h19 := ha'.2 U hUf
      rw [abs_of_neg (sub_neg.mpr h8)] at h19
      have h20 : |a' - U| < (β : ℝ) ^ (g + 1) := by
        rw [show a' - U = a' - (s - b) + (s - b - U) by ring]
        linarith [abs_add_le (a' - (s - b)) (s - b - U), abs_of_pos (sub_pos.mpr h8),
          le_abs_self (s - (a + b))]
      obtain ⟨k, hk⟩ := mem_zmultiples_iff.mp (sub_mem h10 hUg)
      have hg2 : 0 < (β : ℝ) ^ (g + 1) := zpow_pos hβ0 _
      rw [← hk, zsmul_eq_mul, abs_mul, abs_of_pos hg2, mul_lt_iff_lt_one_left hg2] at h20
      have h21 : k = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast h20)
      rw [h21, zero_smul] at hk
      linarith
    have h19 : s ≤ 2 * U := by
      refine hs.ge_of_ge (isFloat_of_mem_zmultiples hβ ht (g := t + g) ?_ ?_) (by linarith)
      · rw [hUe]
        exact mem_zmultiples_iff.mpr ⟨2, by rw [zsmul_eq_mul]; norm_num⟩
      · rw [abs_of_pos (by linarith), ← hUe]
        refine mul_le_mul_of_nonneg_right ?_ hU0.le
        exact hβ1.trans (le_self_pow₀ (by linarith) ht)
    rw [h18]
    refine ⟨isFloat_of_mem_zmultiples hβ ht (sub_mem (hanti hUg) hag) ?_,
      isFloat_of_mem_zmultiples hβ ht (sub_mem (hanti h7) (hanti hUg)) ?_⟩
    · rw [abs_of_pos (by linarith)]
      linarith
    · rw [abs_of_nonneg (by linarith)]
      linarith
  rcases le_total 0 (a + b) with h | h
  · exact key ha hb hs ha' h
  · have h1 := key ha.neg hb.neg (s := -s) (a' := -a') (by rw [← neg_add]; exact hs.neg)
      (by rw [show -s - -b = -(s - b) by ring]; exact ha'.neg) (by linarith)
    rw [show a' - a = -(-a' - -a) by ring, show s - a' = -(-s - -a') by ring]
    exact ⟨h1.1.neg, h1.2.neg⟩

/-- **The algorithm of Møller and Knuth**: in any base and for any numbers, `s + e` is exactly
`a + b`. The letters are the rounded values of `s = a + b`, `a' = s - b`, `b' = s - a'`,
`c = a - a'`, `d = b - b'`, `e = c + d`. -/
theorem twoSum_eq (hβ : 1 < β) (ht : t ≠ 0) (ha : IsFloat β t a) (hb : IsFloat β t b)
    {a' b' c d e : ℝ} (hs : IsNearest β t (a + b) s) (ha' : IsNearest β t (s - b) a')
    (hb' : IsNearest β t (s - a') b') (hc : IsNearest β t (a - a') c)
    (hd : IsNearest β t (b - b') d) (he : IsNearest β t (c + d) e) : s + e = a + b := by
  obtain ⟨h1, h2⟩ := hs.isFloat_sub_and hβ ht ha hb ha'
  have h3 : b' = s - a' := hb'.eq_of_isFloat h2
  have h4 : c = a - a' := hc.eq_of_isFloat (by rw [← neg_sub]; exact h1.neg)
  have h5 : IsFloat β t (b - b') := by
    have := ha'.isFloat_add_sub (b := -b) hβ ht hs.1 hb.neg
    rw [h3, show b - (s - a') = -(s + -b - a') by ring]
    exact this.neg
  have h6 : c + d = a + b - s := by rw [h4, hd.eq_of_isFloat h5, h3]; ring
  rw [he.eq_of_isFloat (by rw [h6]; exact hs.isFloat_add_sub hβ ht ha hb), h6]
  ring

/-! ### Algorithms -/

/-- The error of `fl (a + b)`, computed with the operations of `twoSum_eq`. -/
def twoSumError (fl : ℝ → ℝ) (a b : ℝ) : ℝ :=
  let s := fl (a + b)
  let a' := fl (s - b)
  let b' := fl (s - a')
  fl (fl (a - a') + fl (b - b'))

theorem twoSumError_eq (hβ : 1 < β) (ht : t ≠ 0) {fl : ℝ → ℝ} (hfl : ∀ x, IsNearest β t x (fl x))
    (ha : IsFloat β t a) (hb : IsFloat β t b) : twoSumError fl a b = a + b - fl (a + b) :=
  eq_sub_of_add_eq' (twoSum_eq hβ ht ha hb (hfl _) (hfl _) (hfl _) (hfl _) (hfl _) (hfl _))

/-- Sum from left to right, together with the sum of the rounding errors. -/
def compensatedSum (fl : ℝ → ℝ) (x : ℕ → ℝ) : ℕ → ℝ × ℝ
  | 0 => (x 0, 0)
  | k + 1 => (fl ((compensatedSum fl x k).1 + x (k + 1)),
      fl ((compensatedSum fl x k).2 + twoSumError fl (compensatedSum fl x k).1 (x (k + 1))))

/-- **Compensated sum of floating point numbers**, with all the operations in the same precision:
the error is the one of the rounding of the exact sum, plus a term of the second order. -/
theorem abs_compensatedSum_sub_le (hβ : 1 < β) (ht : t ≠ 0) {fl : ℝ → ℝ}
    (hfl : ∀ x, IsNearest β t x (fl x)) {x : ℕ → ℝ} (hx : ∀ i, IsFloat β t (x i)) (n : ℕ) :
    let u := unitRoundoff β t
    let p := compensatedSum fl x (n + 1)
    |fl (p.1 + p.2) - ∑ i ∈ Finset.range (n + 2), x i| ≤
      u * |∑ i ∈ Finset.range (n + 2), x i| + (1 + u) * (((1 + u) ^ n - 1) *
        ((1 + u) ^ (n + 1) - 1) * ∑ i ∈ Finset.range (n + 2), |x i|) := by
  intro u p
  have h1 : ∀ k, IsFloat β t (compensatedSum fl x k).1 := fun k => by
    cases k with
    | zero => exact hx 0
    | succ k => exact (hfl _).1
  let q : ℕ → ℝ := fun k => (compensatedSum fl x k).1 + x (k + 1) - (compensatedSum fl x (k + 1)).1
  have h2 : ∀ k, twoSumError fl (compensatedSum fl x k).1 (x (k + 1)) = q k := fun k =>
    twoSumError_eq hβ ht hfl (h1 k) (hx (k + 1))
  choose δ hδ hδe using fun k => (hfl ((compensatedSum fl x k).1 + x (k + 1))).exists_eq_mul hβ ht
  choose δ' hδ' hδe' using fun k =>
    (hfl ((compensatedSum fl x (k + 1)).2 + q (k + 1))).exists_eq_mul hβ ht
  obtain ⟨ε, hε, hεe⟩ := (hfl (p.1 + p.2)).exists_eq_mul hβ ht
  have h3 : ∀ k, (compensatedSum fl x k).1 =
      (SumTree.sequential δ (fun i => SumTree.leaf 0 (x i)) k).eval := fun k => by
    induction k with
    | zero => simp [compensatedSum, SumTree.sequential, SumTree.eval]
    | succ k ih =>
      rw [compensatedSum, hδe, SumTree.sequential, SumTree.eval, ← ih]
      simp [SumTree.eval]
  have h4 : ∀ k, (compensatedSum fl x (k + 1)).2 =
      (SumTree.sequential δ' (fun i => SumTree.leaf 0 (q i)) k).eval := fun k => by
    induction k with
    | zero =>
      have h5 : IsFloat β t (q 0) := (hfl _).isFloat_add_sub hβ ht (h1 0) (hx 1)
      rw [compensatedSum, h2]
      simp [compensatedSum, SumTree.sequential, SumTree.eval, (hfl (q 0)).eq_of_isFloat h5]
    | succ k ih =>
      rw [compensatedSum, h2, hδe', SumTree.sequential, SumTree.eval, ← ih]
      simp [SumTree.eval]
  have h5 := abs_compensated_sequential_sub_le x hδ hδ' hε h3 (fun k => rfl) n
  rwa [hεe, show p.2 = _ from h4 n]

end NumericalAnalysis
