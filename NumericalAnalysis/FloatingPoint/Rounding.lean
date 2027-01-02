/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import Mathlib

/-!
# Rounding errors

The standard model of floating point arithmetic, without overflow and underflow.

## Main results

* `abs_roundTo_sub_le`: rounding to `t` digits in base `β` has relative error at most
  `β ^ (1 - t) / 2`, the roundoff unit.
* `abs_prod_sub_one_le`: a product of `n` factors `(1 + δ) ^ (± 1)`, `|δ| ≤ u`, differs from one by
  at most `n u / (1 - n u)`.
* `exists_floatDot_eq`: backward stability of the inner product computed from left to right.
* `abs_floatDot_sub_le`: forward error of a sum of products added to a number.
* `exists_floatDot_mul_eq`: the same for the number `(c + ∑ x k * y k) / d`, with `c` not perturbed.
-/

@[expose] public section

open Finset

namespace NumericalAnalysis

/-- Rounding to the nearest number with `t` significant digits in base `β`, unbounded exponent. -/
noncomputable def roundTo (β t : ℕ) (x : ℝ) : ℝ :=
  round (x / (β : ℝ) ^ (Int.log β |x| + 1 - t)) * (β : ℝ) ^ (Int.log β |x| + 1 - t)

/-- The relative error of rounding is at most the roundoff unit `β ^ (1 - t) / 2`. -/
theorem abs_roundTo_sub_le {β : ℕ} (hβ : 1 < β) (t : ℕ) (x : ℝ) :
    |roundTo β t x - x| ≤ (β : ℝ) ^ (1 - t : ℤ) / 2 * |x| := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [roundTo]
  have hβ0 : (0 : ℝ) < β := by exact_mod_cast (by omega : 0 < β)
  set e := Int.log β |x|
  have hs : 0 < (β : ℝ) ^ (e + 1 - t) := zpow_pos hβ0 _
  have h1 : (β : ℝ) ^ e ≤ |x| := Int.zpow_log_le_self hβ (abs_pos.mpr hx)
  have h2 : roundTo β t x - x =
      -((x / (β : ℝ) ^ (e + 1 - t) - round (x / (β : ℝ) ^ (e + 1 - t))) *
        (β : ℝ) ^ (e + 1 - t)) := by
    rw [roundTo, sub_mul, div_mul_cancel₀ _ hs.ne']; ring
  rw [h2, abs_neg, abs_mul, abs_of_pos hs]
  calc _ ≤ 1 / 2 * (β : ℝ) ^ (e + 1 - t) := by gcongr; exact abs_sub_round _
    _ = (β : ℝ) ^ (1 - t : ℤ) / 2 * (β : ℝ) ^ e := by
        rw [show e + 1 - (t : ℤ) = (1 - t) + e by ring, zpow_add₀ hβ0.ne']; ring
    _ ≤ _ := by gcongr

/-- Accumulation of `n` rounding errors: each factor is `1 + δ` or `(1 + δ)⁻¹` with `|δ| ≤ u`. -/
theorem abs_prod_sub_one_le {ι : Type*} (s : Finset ι) {c : ι → ℝ} {u : ℝ} (hu : 0 ≤ u)
    (hn : #s * u < 1)
    (hc : ∀ i ∈ s, ∃ δ, |δ| ≤ u ∧ (c i = 1 + δ ∨ c i = (1 + δ)⁻¹)) :
    |∏ i ∈ s, c i - 1| ≤ #s * u / (1 - #s * u) := by
  have hd : 0 < 1 - #s * u := sub_pos.mpr hn
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have hs1 : (1 : ℝ) ≤ #s := by exact_mod_cast hs.card_pos
  have hu1 : 0 < 1 - u := by nlinarith
  -- every factor lies between `1 - u` and `(1 - u)⁻¹`
  have hc' : ∀ i ∈ s, 1 - u ≤ c i ∧ c i ≤ (1 - u)⁻¹ := fun i hi => by
    obtain ⟨δ, hδ, h⟩ := hc i hi
    obtain ⟨h1, h2⟩ := abs_le.mp hδ
    have h3 : 1 + u ≤ (1 - u)⁻¹ := by
      rw [← one_div, le_div_iff₀ hu1]; nlinarith
    have h4 : 1 - u ≤ (1 + u)⁻¹ := by
      rw [← one_div, le_div_iff₀ (by linarith)]; nlinarith
    rcases h with h | h <;> rw [h]
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨h4.trans (inv_anti₀ (by linarith) (by linarith)), inv_anti₀ hu1 (by linarith)⟩
  have hb : 1 - #s * u ≤ (1 - u) ^ #s := by
    have := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -u) #s
    calc _ = 1 + #s * -u := by ring
      _ ≤ (1 + -u) ^ #s := this
      _ = _ := by rw [← sub_eq_add_neg]
  have hlow : 1 - #s * u ≤ ∏ i ∈ s, c i := by
    refine hb.trans ?_
    rw [← prod_const]
    exact prod_le_prod₀ (fun _ _ => hu1.le) fun i hi => (hc' i hi).1
  have hup : ∏ i ∈ s, c i ≤ (1 - #s * u)⁻¹ := by
    calc _ ≤ ∏ _i ∈ s, (1 - u)⁻¹ :=
          prod_le_prod₀ (fun i hi => hu1.le.trans (hc' i hi).1) fun i hi => (hc' i hi).2
      _ = ((1 - u) ^ #s)⁻¹ := by rw [prod_const, inv_pow]
      _ ≤ _ := inv_anti₀ hd hb
  have h5 : (1 - #s * u)⁻¹ - 1 = #s * u / (1 - #s * u) := by field_simp; ring
  have h6 : #s * u ≤ #s * u / (1 - #s * u) :=
    le_div_self (by positivity) hd (by nlinarith)
  rw [abs_le]
  constructor <;> linarith

/-- Inner product from left to right, added to `c`: `ε k` is the rounding error of the `k`-th
product and `δ k` the one of the sum that follows. -/
def floatDot (c : ℝ) (x y ε δ : ℕ → ℝ) : ℕ → ℝ
  | 0 => c
  | k + 1 => (floatDot c x y ε δ k + x k * y k * (1 + ε k)) * (1 + δ k)

/-- The computed sum with all its rounding errors. -/
theorem floatDot_eq_sum (c : ℝ) (x y ε δ : ℕ → ℝ) (n : ℕ) :
    floatDot c x y ε δ n = c * ∏ k ∈ range n, (1 + δ k) +
      ∑ i ∈ range n, x i * y i * ((1 + ε i) * ∏ k ∈ Ico i n, (1 + δ k)) := by
  induction n with
  | zero => simp [floatDot]
  | succ n ih =>
    have h1 : ∑ i ∈ range n, x i * y i * ((1 + ε i) * ∏ k ∈ Ico i (n + 1), (1 + δ k)) =
        (∑ i ∈ range n, x i * y i * ((1 + ε i) * ∏ k ∈ Ico i n, (1 + δ k))) * (1 + δ n) := by
      rw [sum_mul]
      refine sum_congr rfl fun i hi => ?_
      rw [prod_Ico_succ_top (mem_range.mp hi).le]; ring
    rw [floatDot, ih, sum_range_succ, h1, prod_range_succ, Nat.Ico_succ_singleton, prod_singleton]
    ring

/-- **Backward stability of the inner product**: the computed value is the exact inner product of
data with relative perturbations at most `n u / (1 - n u)`. The first sum is exact. -/
theorem exists_floatDot_eq (x y : ℕ → ℝ) {ε δ : ℕ → ℝ} {u : ℝ} {n : ℕ} (hu : 0 ≤ u)
    (hn : n * u < 1) (hε : ∀ k, |ε k| ≤ u) (hδ : ∀ k, |δ k| ≤ u) (hδ0 : δ 0 = 0) :
    ∃ θ : ℕ → ℝ, (∀ i < n, |θ i| ≤ n * u / (1 - n * u)) ∧
      floatDot 0 x y ε δ n = ∑ i ∈ range n, x i * y i * (1 + θ i) := by
  refine ⟨fun i => (1 + ε i) * ∏ k ∈ Ico i n, (1 + δ k) - 1, fun i hi => ?_, ?_⟩
  · -- the factors that are not trivially one are at most `n`
    let c : ℕ → ℝ := fun k => if k = 0 then 1 + ε i else if i ≤ k then 1 + δ k else 1
    have h1 : (1 + ε i) * ∏ k ∈ Ico i n, (1 + δ k) = ∏ k ∈ range n, c k := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      rw [prod_range_succ']
      have h2 : ∏ k ∈ Ico i (m + 1), (1 + δ k) =
          ∏ k ∈ range (m + 1), if i ≤ k then 1 + δ k else 1 := by
        rw [← prod_filter]
        congr 1
        ext k
        simp [and_comm]
      have h3 : (if i ≤ 0 then 1 + δ 0 else 1) = 1 := by simp [hδ0]
      rw [Nat.succ_eq_add_one, h2, prod_range_succ', h3, mul_one, mul_comm]
      simp [c]
    have h2 := abs_prod_sub_one_le (range n) (c := c) hu (by simpa using hn) fun k _ => by
      simp only [c]
      split_ifs
      · exact ⟨_, hε i, Or.inl rfl⟩
      · exact ⟨_, hδ k, Or.inl rfl⟩
      · exact ⟨0, by simpa using hu, Or.inl (by simp)⟩
    rw [card_range, ← h1] at h2
    exact h2
  · rw [floatDot_eq_sum, zero_mul, zero_add]
    exact sum_congr rfl fun i _ => by ring

/-- **Forward error of a sum of products** added to `c`. -/
theorem abs_floatDot_sub_le (c : ℝ) (x y : ℕ → ℝ) {ε δ : ℕ → ℝ} {u : ℝ} {n : ℕ} (hu : 0 ≤ u)
    (hn : (n + 1) * u < 1) (hε : ∀ k, |ε k| ≤ u) (hδ : ∀ k, |δ k| ≤ u) :
    |floatDot c x y ε δ n - (c + ∑ i ∈ range n, x i * y i)| ≤
      (n + 1) * u / (1 - (n + 1) * u) * (|c| + ∑ i ∈ range n, |x i * y i|) := by
  -- at most `n + 1` factors are different from one
  have key : ∀ {t : ℝ} (i : ℕ), |t| ≤ u →
      |(1 + t) * ∏ k ∈ Ico i n, (1 + δ k) - 1| ≤ (n + 1) * u / (1 - (n + 1) * u) :=
    fun {t} i ht => by
    have h1 := abs_prod_sub_one_le (range (n + 1))
      (c := fun k => if k = n then 1 + t else if i ≤ k then 1 + δ k else 1) hu
      (by simpa using hn) fun k _ => by
        split_ifs
        · exact ⟨_, ht, Or.inl rfl⟩
        · exact ⟨_, hδ k, Or.inl rfl⟩
        · exact ⟨0, by simpa using hu, Or.inl (by simp)⟩
    have h2 : ∏ k ∈ range n, (if k = n then 1 + t else if i ≤ k then 1 + δ k else 1) =
        ∏ k ∈ Ico i n, (1 + δ k) := by
      rw [show Ico i n = (range n).filter (i ≤ ·) by ext k; simp [and_comm], prod_filter]
      exact prod_congr rfl fun k hk => ite_eq_right (mem_range.mp hk).ne
    rw [card_range, prod_range_succ, h2, ite_eq_left rfl, mul_comm, Nat.cast_add_one] at h1
    exact h1
  have h1 : floatDot c x y ε δ n - (c + ∑ i ∈ range n, x i * y i) =
      c * ((1 + 0) * ∏ k ∈ Ico 0 n, (1 + δ k) - 1) +
        ∑ i ∈ range n, x i * y i * ((1 + ε i) * ∏ k ∈ Ico i n, (1 + δ k) - 1) := by
    simp only [floatDot_eq_sum, mul_sub, sum_sub_distrib, mul_one, add_zero, one_mul,
      Nat.Ico_zero_eq_range]
    ring
  rw [h1, mul_add, mul_sum]
  refine (abs_add_le _ _).trans (add_le_add ?_ ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun i _ => ?_)))
  · rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (key 0 (by simpa using hu)) (abs_nonneg _)
  · rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (key i (hε i)) (abs_nonneg _)

/-- **Backward error of a sum followed by a division.** -/
theorem exists_floatDot_mul_eq (c : ℝ) (x y : ℕ → ℝ) {ε δ : ℕ → ℝ} {η u : ℝ} {m n : ℕ}
    (hu : 0 ≤ u) (hn : n * u < 1) (hm : m < n) (hε : ∀ k, |ε k| ≤ u) (hδ : ∀ k, |δ k| ≤ u)
    (hη : |η| ≤ u) : ∃ θ : ℕ → ℝ, (∀ i, |θ i| ≤ n * u / (1 - n * u)) ∧
      floatDot c x y ε δ m * (1 + η) * (1 + θ m) =
        c + ∑ i ∈ range m, x i * y i * (1 + θ i) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.zero_le m).trans_lt hm
  have h0 : ∀ {t : ℝ}, |t| ≤ u → 1 + t ≠ 0 := fun {t} ht => by
    have := (abs_le.mp ht).1
    nlinarith
  have hexp : ∀ m, floatDot c x y ε δ m * ∏ k ∈ range m, (1 + δ k)⁻¹ =
      c + ∑ i ∈ range m, x i * y i * ((1 + ε i) * ∏ k ∈ range i, (1 + δ k)⁻¹) := fun m => by
    induction m with
    | zero => simp [floatDot]
    | succ m ih =>
      rw [sum_range_succ, ← add_assoc, ← ih, prod_range_succ, floatDot]
      field_simp [h0 (hδ m)]
  -- at most `n` factors are different from one
  have hbound : ∀ {t : ℝ} {i : ℕ}, i < n → (∃ δ, |δ| ≤ u ∧ (t = 1 + δ ∨ t = (1 + δ)⁻¹)) →
      |t * ∏ k ∈ range i, (1 + δ k)⁻¹ - 1| ≤ n * u / (1 - n * u) := fun {t i} hi ht => by
    have h1 := abs_prod_sub_one_le (range n)
      (c := fun k => if k < i then (1 + δ k)⁻¹ else if k = i then t else 1) hu (by simpa using hn)
      fun k _ => by
        split_ifs
        · exact ⟨_, hδ k, Or.inr rfl⟩
        · exact ht
        · exact ⟨0, by simpa using hu, Or.inl (by simp)⟩
    rw [card_range, ← prod_subset (range_subset_range.mpr hi) fun k _ hk => by
      have := mem_range.not.mp hk
      rw [ite_eq_right (by omega), ite_eq_right (by omega)], prod_range_succ] at h1
    rw [mul_comm]
    convert h1 using 4
    · exact prod_congr rfl fun k hk => (ite_eq_left (mem_range.mp hk)).symm
    · simp
  have hγ : 0 ≤ n * u / (1 - n * u) := div_nonneg (by positivity) (sub_nonneg.mpr hn.le)
  refine ⟨fun i => if i < m then (1 + ε i) * ∏ k ∈ range i, (1 + δ k)⁻¹ - 1 else
    if i = m then (1 + η)⁻¹ * ∏ k ∈ range m, (1 + δ k)⁻¹ - 1 else 0, fun i => ?_, ?_⟩
  · beta_reduce
    split_ifs with h1 h2
    · exact hbound (h1.trans hm) ⟨_, hε i, Or.inl rfl⟩
    · exact hbound hm ⟨_, hη, Or.inr rfl⟩
    · simpa using hγ
  · beta_reduce
    rw [ite_eq_right (lt_irrefl m), ite_eq_left rfl, add_sub_cancel]
    rw [show floatDot c x y ε δ m * (1 + η) * ((1 + η)⁻¹ * ∏ k ∈ range m, (1 + δ k)⁻¹) =
      floatDot c x y ε δ m * ∏ k ∈ range m, (1 + δ k)⁻¹ by field_simp [h0 hη], hexp]
    congr 1
    exact sum_congr rfl fun i hi => by rw [ite_eq_left (mem_range.mp hi), add_sub_cancel]

end NumericalAnalysis
