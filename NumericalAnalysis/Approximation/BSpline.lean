/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import Mathlib

/-!
# B-splines

The knots are a nondecreasing sequence `t : ℕ → ℝ`, also with repetitions. The B-spline of degree
`k` with index `i` depends on the knots `t i, …, t (i + k + 1)`.

## Main results

* `bspline_of_lt`, `bspline_of_ge`, `bspline_pos`: support and sign.
* `sum_bspline_succ_smul`: one step of de Boor's algorithm.
* `sum_bspline`, `sum_bspline_mul_prod`: partition of unity and Marsden's identity.
* `sum_bspline_mul_sum`, `sum_bspline_mul_sum_sq`: first and second moment of the knots.
* `sum_bspline_smul_mem`: a spline curve is in the convex hull of the coefficients of the B-splines
  that are not zero.
-/

@[expose] public section

open Finset

namespace NumericalAnalysis

/-- **B-spline** of degree `k` with the knots `t i ≤ … ≤ t (i + k + 1)`, with the recursion of Cox
and de Boor. The quotients with denominator zero are zero. -/
noncomputable def bspline (t : ℕ → ℝ) : ℕ → ℕ → ℝ → ℝ
  | 0, i, x => if t i ≤ x ∧ x < t (i + 1) then 1 else 0
  | k + 1, i, x =>
    (x - t i) / (t (i + k + 1) - t i) * bspline t k i x +
      (t (i + 1 + k + 1) - x) / (t (i + 1 + k + 1) - t (i + 1)) * bspline t k (i + 1) x

variable {t : ℕ → ℝ} {k i n : ℕ} {x : ℝ}

/-! ### Support and sign -/

theorem bspline_of_lt (ht : Monotone t) (hx : x < t i) : bspline t k i x = 0 := by
  induction k generalizing i with
  | zero => simp [bspline, hx.not_ge]
  | succ k ih => rw [bspline, ih hx, ih (hx.trans_le (ht i.le_succ)), mul_zero, mul_zero, add_zero]

theorem bspline_of_ge (ht : Monotone t) (hx : t (i + k + 1) ≤ x) : bspline t k i x = 0 := by
  induction k generalizing i with
  | zero => simp [bspline, hx.not_gt]
  | succ k ih =>
    rw [bspline, ih ((ht (by omega)).trans hx), ih ((ht (by omega)).trans hx), mul_zero, mul_zero,
      add_zero]

/-- The support is in `[t i, t (i + k + 1))`. -/
theorem mem_Ico_of_bspline_ne_zero (ht : Monotone t) (h : bspline t k i x ≠ 0) :
    x ∈ Set.Ico (t i) (t (i + k + 1)) :=
  ⟨not_lt.mp fun hx => h (bspline_of_lt ht hx), not_le.mp fun hx => h (bspline_of_ge ht hx)⟩

theorem bspline_nonneg (ht : Monotone t) (k i : ℕ) (x : ℝ) : 0 ≤ bspline t k i x := by
  induction k generalizing i with
  | zero =>
    rw [bspline]
    split_ifs <;> norm_num
  | succ k ih =>
    rw [bspline]
    refine add_nonneg ?_ ?_
    · rcases lt_or_ge x (t i) with h | h
      · rw [bspline_of_lt ht h, mul_zero]
      · exact mul_nonneg (div_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (ht (by omega)))) (ih i)
    · rcases lt_or_ge x (t (i + 1 + k + 1)) with h | h
      · exact mul_nonneg (div_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr (ht (by omega)))) (ih _)
      · rw [bspline_of_ge ht h, mul_zero]

/-- A B-spline is positive inside its support, and in the first knot if this is repeated `k + 1`
times. -/
theorem bspline_pos (ht : Monotone t) (h1 : t i ≤ x) (h2 : x < t (i + k + 1))
    (h : t i < x ∨ t (i + k) ≤ x) : 0 < bspline t k i x := by
  induction k generalizing i with
  | zero => simp [bspline, h1, h2]
  | succ k ih =>
    rw [bspline]
    rcases lt_or_ge x (t (i + k + 1)) with h3 | h3
    · have h4 : t i < x := h.resolve_right (not_le.mpr h3)
      refine add_pos_of_pos_of_nonneg (mul_pos (div_pos (sub_pos.mpr h4) (sub_pos.mpr
        (h4.trans h3))) (ih h1 h3 (.inl h4))) (mul_nonneg (div_nonneg (sub_nonneg.mpr ?_)
        (sub_nonneg.mpr (ht (by omega)))) (bspline_nonneg ht k _ x))
      exact h3.le.trans (ht (by omega))
    · have h4 : x < t (i + 1 + k + 1) := h2.trans_eq (congrArg t (by omega))
      have h5 : t (i + 1) ≤ x := (ht (by omega)).trans h3
      refine add_pos_of_nonneg_of_pos (mul_nonneg (div_nonneg (sub_nonneg.mpr h1)
        (sub_nonneg.mpr (ht (by omega)))) (bspline_nonneg ht k i x)) (mul_pos (div_pos
        (sub_pos.mpr h4) (sub_pos.mpr (h5.trans_lt h4))) (ih h5 h4 (.inr ?_)))
      exact (congrArg t (by omega : i + 1 + k = i + k + 1)).trans_le h3

/-! ### De Boor's algorithm -/

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **One step of de Boor's algorithm**: the value of a combination of B-splines is the one of a
combination of degree one less, with the means of two consecutive coefficients. -/
theorem sum_bspline_succ_smul (ht : Monotone t) (c d : ℕ → E) (h1 : t (k + 1) ≤ x) (h2 : x < t n)
    (hd : ∀ i, bspline t k (i + 1) x ≠ 0 →
      ((x - t (i + 1)) / (t (i + 1 + k + 1) - t (i + 1))) • c (i + 1) +
        ((t (i + 1 + k + 1) - x) / (t (i + 1 + k + 1) - t (i + 1))) • c i = d (i + 1)) :
    ∑ i ∈ range n, bspline t (k + 1) i x • c i = ∑ i ∈ range n, bspline t k i x • d i := by
  let f : ℕ → E := fun i => bspline t k i x • ((x - t i) / (t (i + k + 1) - t i)) • c i
  let g : ℕ → E := fun i => bspline t k i x • d i
  have h0 : bspline t k 0 x = 0 := bspline_of_ge ht (by rwa [Nat.zero_add])
  have hn : bspline t k n x = 0 := bspline_of_lt ht h2
  -- shift the indices in the first part of the recursion
  have h3 : ∀ q : ℕ → E, q 0 = 0 → q n = 0 →
      ∑ i ∈ range n, q i = ∑ i ∈ range n, q (i + 1) := fun q hq0 hqn => by
    have h4 := sum_range_succ' q n
    rwa [sum_range_succ, hqn, hq0, add_zero, add_zero] at h4
  have h5 : ∀ i, bspline t (k + 1) i x • c i = f i + (g (i + 1) - f (i + 1)) := fun i => by
    have h6 : g (i + 1) - f (i + 1) =
        ((t (i + 1 + k + 1) - x) / (t (i + 1 + k + 1) - t (i + 1)) * bspline t k (i + 1) x) •
          c i := by
      by_cases h : bspline t k (i + 1) x = 0
      · simp only [f, g, h, zero_smul, mul_zero, sub_zero]
      · simp only [f, g, ← hd i h]
        module
    rw [h6, bspline, add_smul]
    congr 1
    simp only [f]
    rw [smul_smul, mul_comm]
  simp only [h5, sum_add_distrib, sum_sub_distrib]
  rw [← h3 g (by simp [g, h0]) (by simp [g, hn]), ← h3 f (by simp [f, h0]) (by simp [f, hn])]
  abel

/-- The two weights have sum one and the mean of the knots is the point. -/
theorem weights_of_bspline_ne_zero (ht : Monotone t) (h : bspline t k i x ≠ 0) :
    (x - t i) / (t (i + k + 1) - t i) + (t (i + k + 1) - x) / (t (i + k + 1) - t i) = 1 ∧
      (x - t i) / (t (i + k + 1) - t i) * t (i + k + 1) +
        (t (i + k + 1) - x) / (t (i + k + 1) - t i) * t i = x := by
  have h1 := mem_Ico_of_bspline_ne_zero ht h
  have h2 : t (i + k + 1) - t i ≠ 0 := (sub_pos.mpr (h1.1.trans_lt h1.2)).ne'
  constructor <;> field_simp <;> ring

/-- **Partition of unity**. -/
theorem sum_bspline (ht : Monotone t) (h1 : t k ≤ x) (h2 : x < t n) :
    ∑ i ∈ range n, bspline t k i x = 1 := by
  induction k with
  | zero =>
    have h3 : ∀ m, ∑ i ∈ range m, bspline t 0 i x = if x < t m then 1 else 0 := fun m => by
      induction m with
      | zero => simp [h1.not_gt]
      | succ m ih =>
        rw [sum_range_succ, ih, bspline]
        have h4 := ht m.le_succ
        by_cases h5 : x < t m
        · simp [h5, h5.not_ge, h5.trans_le h4]
        · simp [h5, not_lt.mp h5]
    rw [h3, ite_eq_left h2]
  | succ k ih =>
    have h3 := sum_bspline_succ_smul ht (fun _ => (1 : ℝ)) (fun _ => 1) h1 h2 fun i hi => by
      rw [smul_eq_mul, smul_eq_mul, mul_one, mul_one, (weights_of_bspline_ne_zero ht hi).1]
    simp only [smul_eq_mul, mul_one] at h3
    exact h3.trans (ih ((ht k.le_succ).trans h1))

/-- **Marsden's identity**. -/
theorem sum_bspline_mul_prod (ht : Monotone t) (h1 : t k ≤ x) (h2 : x < t n) (y : ℝ) :
    ∑ i ∈ range n, bspline t k i x * ∏ j ∈ range k, (y - t (i + j + 1)) = (y - x) ^ k := by
  induction k with
  | zero => simpa using sum_bspline ht h1 h2
  | succ k ih =>
    have h3 := sum_bspline_succ_smul ht (fun i => ∏ j ∈ range (k + 1), (y - t (i + j + 1)))
      (fun i => (∏ j ∈ range k, (y - t (i + j + 1))) * (y - x)) h1 h2 fun i hi => by
        obtain ⟨h4, h5⟩ := weights_of_bspline_ne_zero ht hi
        have h6 : ∏ j ∈ range (k + 1), (y - t (i + j + 1)) =
            (∏ j ∈ range k, (y - t (i + 1 + j + 1))) * (y - t (i + 1)) := by
          rw [prod_range_succ']
          exact congrArg₂ _ (prod_congr rfl fun j _ => by
            rw [show i + (j + 1) = i + 1 + j by omega]) rfl
        rw [smul_eq_mul, smul_eq_mul, h6, prod_range_succ]
        linear_combination (∏ j ∈ range k, (y - t (i + 1 + j + 1))) * (y * h4 - h5)
    simp only [smul_eq_mul, ← mul_assoc, ← sum_mul] at h3
    rw [h3, ih ((ht k.le_succ).trans h1), pow_succ]

/-- The sum of the interior knots. -/
theorem sum_range_succ_knots (f : ℝ → ℝ) (k i : ℕ) : ∑ j ∈ range (k + 1), f (t (i + j + 1)) =
    ∑ j ∈ range k, f (t (i + 1 + j + 1)) + f (t (i + 1)) := by
  rw [sum_range_succ']
  exact congrArg₂ _ (sum_congr rfl fun j _ => by rw [show i + (j + 1) = i + 1 + j by omega]) rfl

/-- **First moment**: the means of the interior knots give the identity. -/
theorem sum_bspline_mul_sum (ht : Monotone t) (h1 : t k ≤ x) (h2 : x < t n) :
    ∑ i ∈ range n, bspline t k i x * ∑ j ∈ range k, t (i + j + 1) = k * x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h3 := sum_bspline_succ_smul ht (fun i => ∑ j ∈ range (k + 1), t (i + j + 1))
      (fun i => ∑ j ∈ range k, t (i + j + 1) + x) h1 h2 fun i hi => by
        obtain ⟨h4, h5⟩ := weights_of_bspline_ne_zero ht hi
        have h6 := sum_range_succ_knots (t := t) id k i
        simp only [id] at h6
        rw [smul_eq_mul, smul_eq_mul, h6, sum_range_succ]
        linear_combination (∑ j ∈ range k, t (i + 1 + j + 1)) * h4 + h5
    have h7 := (ht k.le_succ).trans h1
    simp only [smul_eq_mul, mul_add, sum_add_distrib, ← sum_mul] at h3
    rw [h3, ih h7, sum_bspline ht h7 h2]
    push_cast
    ring

/-- **Second moment**, with the products of two different interior knots. -/
theorem sum_bspline_mul_sum_sq (ht : Monotone t) (h1 : t k ≤ x) (h2 : x < t n) :
    ∑ i ∈ range n, bspline t k i x *
      ((∑ j ∈ range k, t (i + j + 1)) ^ 2 - ∑ j ∈ range k, t (i + j + 1) ^ 2) =
        k * (k - 1) * x ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h3 := sum_bspline_succ_smul ht
      (fun i => (∑ j ∈ range (k + 1), t (i + j + 1)) ^ 2 - ∑ j ∈ range (k + 1), t (i + j + 1) ^ 2)
      (fun i => (∑ j ∈ range k, t (i + j + 1)) ^ 2 - ∑ j ∈ range k, t (i + j + 1) ^ 2 +
        (∑ j ∈ range k, t (i + j + 1)) * (2 * x)) h1 h2 fun i hi => by
        obtain ⟨h4, h5⟩ := weights_of_bspline_ne_zero ht hi
        have h6 := sum_range_succ_knots (t := t) id k i
        simp only [id] at h6
        rw [smul_eq_mul, smul_eq_mul, h6, sum_range_succ_knots (t := t) (fun y => y ^ 2) k i,
          sum_range_succ, sum_range_succ]
        linear_combination ((∑ j ∈ range k, t (i + 1 + j + 1)) ^ 2 -
          ∑ j ∈ range k, t (i + 1 + j + 1) ^ 2) * h4 + 2 * (∑ j ∈ range k, t (i + 1 + j + 1)) * h5
    have h7 := (ht k.le_succ).trans h1
    simp only [smul_eq_mul, mul_add, sum_add_distrib] at h3
    simp only [← mul_assoc _ _ (2 * x), ← sum_mul] at h3
    rw [h3, ih h7, sum_bspline_mul_sum ht h7 h2]
    push_cast
    ring

/-- **Convex hull property**: the value is in every convex set that contains the coefficients of the
B-splines that are not zero in the point. -/
theorem sum_bspline_smul_mem (ht : Monotone t) (h1 : t k ≤ x) (h2 : x < t n) {c : ℕ → E} {s : Set E}
    (hs : Convex ℝ s) (hc : ∀ i < n, x ∈ Set.Ico (t i) (t (i + k + 1)) → c i ∈ s) :
    ∑ i ∈ range n, bspline t k i x • c i ∈ s := by
  have h3 : ∀ i ∈ range n, i ∉ (range n).filter (fun i => bspline t k i x ≠ 0) →
      bspline t k i x = 0 := fun i hi h => by
    by_contra h4
    exact h (mem_filter.mpr ⟨hi, h4⟩)
  have h4 := sum_subset (filter_subset (fun i => bspline t k i x ≠ 0) (range n))
    fun i hi h => show bspline t k i x • c i = 0 by rw [h3 i hi h, zero_smul]
  rw [← h4]
  refine hs.sum_mem (fun i _ => bspline_nonneg ht k i x) ?_ fun i hi => ?_
  · rw [sum_subset (filter_subset _ _) h3, sum_bspline ht h1 h2]
  · obtain ⟨h5, h6⟩ := mem_filter.mp hi
    exact hc i (mem_range.mp h5) (mem_Ico_of_bspline_ne_zero ht h6)

end NumericalAnalysis
