/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FloatingPoint.KahanSummation
public import NumericalAnalysis.FloatingPoint.Summation

/-!
# Sums with numbers

Sums with three decimal digits, where the order of the additions and the compensation change the
result; rounding errors for which the bounds are attained.
-/

@[expose] public section

open Finset

namespace NumericalAnalysis.Test

open SumTree

/-! ### Trees -/

/-- `((1 + 2) + 3) + 4` with different errors in the additions. -/
noncomputable def smallTree : SumTree :=
  node (1 / 10) (node 0 (node (1 / 100) (leaf 0 1) (leaf 0 2)) (leaf 0 3)) (leaf (1 / 2) 4)

theorem smallTree_values : smallTree.eval = 13.233 ∧ smallTree.sum = 10 ∧ smallTree.absSum = 10 ∧
    smallTree.absError = 3.233 ∧ smallTree.growth = 1.65 := by
  norm_num [smallTree, eval, sum, absSum, absError, growth, abs_of_pos, max_def]

/-- The general bounds on the tree above. -/
theorem smallTree_bounds : |smallTree.eval - smallTree.sum| ≤ smallTree.absError ∧
    smallTree.absError ≤ (smallTree.growth - 1) * smallTree.absSum ∧
      |smallTree.eval - smallTree.sum| ≤ 6.5 := by
  refine ⟨smallTree.abs_eval_sub_sum_le_absError, smallTree.absError_le, ?_⟩
  refine smallTree.abs_eval_sub_sum_le.trans_eq ?_
  norm_num [smallTree_values]

/-- Exact additions of exact data give the exact sum, in every order. -/
theorem eval_eq_sum {t : SumTree} (h : t.growth = 1) : t.eval = t.sum := by
  have h1 := t.abs_eval_sub_sum_le
  rw [h, sub_self, zero_mul] at h1
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h1)

/-- **The bound is attained for every order of the additions**: one datum, and all the errors
positive. -/
theorem growth_attained {u : ℝ} (hu : 0 ≤ u) (n : ℕ) :
    let t := sequential (fun _ => u) (fun i => leaf 0 (if i = 0 then 1 else 0)) n
    t.growth = (1 + u) ^ n ∧ |t.eval - t.sum| = (t.growth - 1) * t.absSum := by
  have h1 : ∀ n, let t := sequential (fun _ => u) (fun i => leaf 0 (if i = 0 then 1 else 0)) n
      t.growth = (1 + u) ^ n ∧ t.eval = (1 + u) ^ n ∧ t.sum = 1 ∧ t.absSum = 1 := fun n => by
    induction n with
    | zero => simp [sequential, growth, eval, sum, absSum]
    | succ n ih =>
      have h2 : 1 ≤ (1 + u) ^ n := one_le_pow₀ (by linarith)
      simp [sequential, growth, eval, sum, absSum, ih, abs_of_nonneg hu, h2, pow_succ, mul_comm]
  obtain ⟨h2, h3, h4, h5⟩ := h1 n
  refine ⟨h2, ?_⟩
  rw [h2, h3, h4, h5, mul_one, abs_of_nonneg (sub_nonneg.mpr (one_le_pow₀ (by linarith)))]

/-! ### Order of the additions, with three decimal digits -/

/-- `1.00 + 0.004 + 0.004 + 0.004`. -/
noncomputable def smallTerms (i : ℕ) : SumTree := leaf 0 (if i = 0 then 1 else 0.004)

/-- From left to right each sum is rounded to `1.00`, by halves the result is `1.01`. The exact sum
is `1.012`. -/
theorem sum_order : (sequential (fun _ => -1 / 251) smallTerms 3).eval = 1 ∧
    (pairwise (fun k i => if k = 0 ∧ i = 0 then -1 / 251 else if k = 1 then 1 / 504 else 0)
      smallTerms 2 0).eval = 1.01 ∧ (sequential (fun _ => -1 / 251) smallTerms 3).sum = 1.012 := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [sequential, eval, smallTerms]
  · norm_num [pairwise, eval, smallTerms]
  · norm_num [sequential, sum, smallTerms]

/-- The errors above are at most the roundoff unit with three digits, and the theorems apply. -/
theorem sum_order_bounds :
    |(1 : ℝ) - 1.012| ≤ ((1 + 1 / 200) ^ 3 - 1) * 1.012 ∧
      |(1.01 : ℝ) - 1.012| ≤ ((1 + 1 / 200) ^ 2 - 1) * 1.012 := by
  refine ⟨?_, ?_⟩
  · have h1 := abs_sequential_sub_le (fun i => if i = 0 then 1 else 0.004)
      (δ := fun _ => -1 / 251) (u := 1 / 200) (fun _ => by norm_num [abs_of_neg, abs_div]) 3
    rw [show (fun i : ℕ => leaf 0 (if i = 0 then (1 : ℝ) else 0.004)) = smallTerms from rfl,
      sum_order.1] at h1
    norm_num [sum_range_succ, abs_of_pos] at h1 ⊢
  · have h1 := abs_pairwise_sub_le (fun i => if i = 0 then 1 else 0.004)
      (δ := fun k i => if k = 0 ∧ i = 0 then -1 / 251 else if k = 1 then 1 / 504 else 0)
      (u := 1 / 200) (fun k i => by split_ifs <;> norm_num [abs_of_pos, abs_div]) 2
    rw [show (fun i : ℕ => leaf 0 (if i = 0 then (1 : ℝ) else 0.004)) = smallTerms from rfl,
      sum_order.2.1] at h1
    norm_num [sum_range_succ, abs_of_pos] at h1 ⊢

/-- **Eight terms, errors of ten percent**: by halves the error is at most a third of the sum; from
left to right it can be more than one half. -/
theorem sum_eight {δ : ℕ → ℕ → ℝ} (hδ : ∀ k i, |δ k i| ≤ 1 / 10) :
    |(pairwise δ (fun _ => leaf 0 1) 3 0).eval - 8| ≤ 2.648 ∧
      (sequential (fun _ => 1 / 10) (fun _ => leaf 0 1) 7).eval - 8 > 4.3 := by
  refine ⟨?_, ?_⟩
  · have h1 := abs_pairwise_sub_le (fun _ => 1) hδ 3
    norm_num at h1 ⊢
    exact h1
  · norm_num [sequential, eval]

/-- **Ten terms equal to one tenth, in single precision**: nine rounding errors. -/
theorem sum_tenths {δ : ℕ → ℝ} (hδ : ∀ k, |δ k| ≤ 2⁻¹ ^ 24) :
    |(sequential δ (fun _ => leaf 0 (1 / 10)) 9).eval - 1| ≤ 9.01 * 2⁻¹ ^ 24 := by
  have h1 := abs_sequential_sub_le (fun _ => 1 / 10) hδ 9
  norm_num at h1 ⊢
  linarith

/-! ### Two precisions -/

/-- **1024 numbers in half and single precision**: with blocks of 32 numbers the constant is
`31.5 * 2 ^ (-11)`; only half precision, from left to right, would give more than
`1000 * 2 ^ (-11)`. -/
theorem blocked_half_single (x : ℕ → ℕ → ℝ) {δ : ℕ → ℕ → ℝ} {η : ℕ → ℝ}
    (hδ : ∀ j k, |δ j k| ≤ 2⁻¹ ^ 11) (hη : ∀ k, |η k| ≤ 2⁻¹ ^ 24) :
    |(sequential η (fun j => sequential (δ j) (fun i => leaf 0 (x j i)) 31) 31).eval -
        ∑ j ∈ range 32, ∑ i ∈ range 32, x j i| ≤
      31.5 * 2⁻¹ ^ 11 * ∑ j ∈ range 32, ∑ i ∈ range 32, |x j i| := by
  refine (abs_blocked_sub_le x hδ hη 31 31).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  refine (one_add_pow_mul_sub_one_le (by positivity) (by positivity) (by norm_num)).trans ?_
  norm_num

/-- Exact sums of the blocks leave only the additions in the other precision. -/
theorem blocked_exact (x : ℕ → ℕ → ℝ) {η : ℕ → ℝ} (hη : ∀ k, |η k| ≤ 1 / 100) :
    |(sequential η (fun j => sequential 0 (fun i => leaf 0 (x j i)) 9) 1).eval -
        ∑ j ∈ range 2, ∑ i ∈ range 10, x j i| ≤
      1 / 100 * ∑ j ∈ range 2, ∑ i ∈ range 10, |x j i| := by
  have h1 := abs_blocked_sub_le x (δ := 0) (u := 0) (by simp) hη 9 1
  norm_num at h1 ⊢
  exact h1

/-- **Adaptive precision**: two terms near one in double precision, two terms smaller than
`2 ^ (-29)` in single precision, and the accuracy is the one of double precision. -/
theorem adaptive_single_double (x : ℕ → ℕ → ℝ) {θ δ : ℕ → ℕ → ℝ} {η : ℕ → ℝ}
    (h0 : ∀ i, |x 0 i| ≤ 1) (h1 : ∀ j i, |x (j + 1) i| ≤ 2⁻¹ ^ 29)
    (hθ : ∀ i, |θ 0 i| ≤ 2⁻¹ ^ 53 ∧ ∀ j, |θ (j + 1) i| ≤ 2⁻¹ ^ 24)
    (hδ : ∀ i, |δ 0 i| ≤ 2⁻¹ ^ 53 ∧ ∀ j, |δ (j + 1) i| ≤ 2⁻¹ ^ 24)
    (hη : ∀ k, |η k| ≤ 2⁻¹ ^ 53) :
    |(sequential η (fun j => sequential (δ j) (fun i => leaf (θ j i) (x j i)) 1) 1).eval -
        ∑ j ∈ range 2, ∑ i ∈ range 2, x j i| ≤
      2⁻¹ ^ 53 * (∑ j ∈ range 2, ∑ i ∈ range 2, |x j i| + 9) := by
  have h2 := abs_adaptive_sub_le x (θ := θ) (δ := δ) (η := η)
    (u := fun j => if j = 0 then 2⁻¹ ^ 53 else 2⁻¹ ^ 24) (v := 2⁻¹ ^ 53) (w := 2⁻¹ ^ 24)
    (ε := 2⁻¹ ^ 53) (fun j i => ?_) (fun j i => ?_) hη (fun j => ?_) (fun j i => ?_) 1 1
  · refine h2.trans ?_
    norm_num
    linarith
  · rcases j with _ | j
    exacts [(hθ i).1, (hθ i).2 j]
  · rcases j with _ | j
    exacts [(hδ i).1, (hδ i).2 j]
  · split_ifs <;> norm_num
  · rcases j with _ | j
    · simpa using h0 i
    · have := h1 j i
      norm_num at this ⊢
      linarith

/-- With the same precision everywhere the adaptive bound is a bound for the plain sum. -/
theorem adaptive_uniform {δ : ℕ → ℝ} (hδ : ∀ k, |δ k| ≤ 1 / 100) :
    |(sequential 0 (fun _ => sequential δ (fun _ => leaf 0 1) 1) 0).eval - 2| ≤ 0.0404 := by
  have h1 := abs_adaptive_sub_le (fun _ _ => 1) (θ := 0) (δ := fun _ => δ) (η := 0)
    (u := fun _ => 1 / 100) (v := 0) (w := 1 / 100) (ε := 1 / 100) (by simp) (fun _ => hδ) (by simp)
    (fun _ => le_rfl) (by simp) 1 0
  norm_num [sum_range_succ] at h1 ⊢
  exact h1

/-! ### Compensated sums -/

/-- The sum above with three digits, corrected with the sum of the three errors `0.004`: the result
is the exact sum, rounded once. -/
theorem compensated_digits :
    ((sequential (fun _ => -1 / 251) smallTerms 3).eval +
        (sequential 0 (fun _ => leaf 0 0.004) 2).eval) * (1 + -1 / 506) = 1.01 ∧
      |(1.01 : ℝ) - 1.012| ≤ 1 / 200 * 1.012 + (1 + 1 / 200) *
        (((1 + 1 / 200) ^ 2 - 1) * ((1 + 1 / 200) ^ 3 - 1) * 1.012) := by
  have h1 : ((sequential (fun _ => -1 / 251) smallTerms 3).eval +
      (sequential 0 (fun _ => leaf 0 0.004) 2).eval) * (1 + -1 / 506) = 1.01 := by
    norm_num [sequential, eval, smallTerms]
  refine ⟨h1, ?_⟩
  have h2 := abs_compensated_sub_le (t := sequential (fun _ => -1 / 251) smallTerms 3)
    (r := sequential 0 (fun _ => leaf 0 0.004) 2) (ε := -1 / 506) (u := 1 / 200)
    (g := (1 + 1 / 200) ^ 2 - 1) (h := (1 + 1 / 200) ^ 3 - 1)
    (by norm_num [sequential, eval, sum, smallTerms])
    (by norm_num [sequential, eval, absSum, absError, smallTerms, abs_of_pos, abs_of_neg])
    (by norm_num) (by norm_num [sequential, eval, absSum, absError])
    (by norm_num [sequential, eval, absSum, absError, smallTerms, abs_of_pos, abs_of_neg])
    (by norm_num [abs_of_neg, abs_div])
  rw [h1] at h2
  norm_num [sequential, sum, absSum, smallTerms, abs_of_pos] at h2 ⊢

/-- **A compensated sum in single precision** of one thousand numbers is as accurate as one in
double precision: besides the last rounding, the constant is `2 ^ (-28)`. -/
theorem compensated_single (x : ℕ → ℝ) {δ δ' p q : ℕ → ℝ} {ε : ℝ} (hδ : ∀ k, |δ k| ≤ 2⁻¹ ^ 24)
    (hδ' : ∀ k, |δ' k| ≤ 2⁻¹ ^ 24) (hε : |ε| ≤ 2⁻¹ ^ 24)
    (hp : ∀ k, p k = (sequential δ (fun i => leaf 0 (x i)) k).eval)
    (hq : ∀ k, q k = p k + x (k + 1) - p (k + 1)) :
    |(p 999 + (sequential δ' (fun k => leaf 0 (q k)) 998).eval) * (1 + ε) -
        ∑ i ∈ range 1000, x i| ≤
      2⁻¹ ^ 24 * |∑ i ∈ range 1000, x i| + 2⁻¹ ^ 28 * ∑ i ∈ range 1000, |x i| := by
  refine (abs_compensated_sequential_sub_le x hδ hδ' hε hp hq 998).trans
    (add_le_add le_rfl ?_)
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have h1 := one_add_pow_mul_sub_one_le (u := 2⁻¹ ^ 24) (v := 0) (m := 0) (n := 998)
    (by positivity) le_rfl (by norm_num)
  have h2 := one_add_pow_mul_sub_one_le (u := 2⁻¹ ^ 24) (v := 0) (m := 0) (n := 999)
    (by positivity) le_rfl (by norm_num)
  have h3 : ((1 : ℝ) + 2⁻¹ ^ 24) ^ 998 - 1 ≤ 998 * 2⁻¹ ^ 24 * 1.0001 :=
    (by simpa using h1 : _ ≤ _).trans (by norm_num)
  have h4 : ((1 : ℝ) + 2⁻¹ ^ 24) ^ 999 - 1 ≤ 999 * 2⁻¹ ^ 24 * 1.0001 :=
    (by simpa using h2 : _ ≤ _).trans (by norm_num)
  calc _ ≤ (1 + (2⁻¹ : ℝ) ^ 24) * ((998 * 2⁻¹ ^ 24 * 1.0001) * (999 * 2⁻¹ ^ 24 * 1.0001)) := by
        gcongr
        exact sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    _ ≤ _ := by norm_num

/-- Without rounding errors in the corrections, two terms are summed with one rounding. -/
theorem compensated_two (x : ℕ → ℝ) {δ p q : ℕ → ℝ} (hδ : ∀ k, |δ k| ≤ 1 / 10)
    (hp : ∀ k, p k = (sequential δ (fun i => leaf 0 (x i)) k).eval)
    (hq : ∀ k, q k = p k + x (k + 1) - p (k + 1)) :
    |p 1 + q 0 - ∑ i ∈ range 2, x i| ≤ 1 / 10 * |∑ i ∈ range 2, x i| := by
  have h1 := abs_compensated_sequential_sub_le x (δ' := 0) (ε := 0) hδ (by simp) (by simp) hp hq 0
  simpa [sequential, eval] using h1

/-! ### Kahan's sum -/

/-- Without rounding errors the sum is exact and the correction is zero. -/
theorem kahanSum_exact (x : ℕ → ℝ) (n : ℕ) :
    kahanSum x 0 0 0 0 n = (∑ i ∈ range n, x i, 0) := by
  induction n with
  | zero => simp [kahanSum]
  | succ n ih => simp [kahanSum, ih, sum_range_succ]

/-- **Kahan's sum with three decimal digits**: for `1.00 + 0.004 + 0.004 + 0.004` the state is
`(1.01, -0.002)`, and the corrected sum is exact. -/
theorem kahanSum_digits :
    kahanSum (fun i => if i = 0 then 1 else 0.004) 0
      (fun k => if k = 1 then -1 / 251 else if k = 2 then 1 / 504 else
        if k = 3 then -1 / 506 else 0) 0 0 4 = (1.01, -0.002) := by
  norm_num [kahanSum]

/-- **The constants are attained at the first order**: for the data `1, 0` the error of `s - c` is
`(1 + u) ^ 2 - 1`, the one of `s` is `(1 + u) ^ 3 - 1`. -/
theorem kahanSum_attained (u : ℝ) :
    let s := kahanSum (fun i => if i = 0 then 1 else 0) (fun k => if k = 0 then u else 0)
      (fun k => if k = 1 then u else 0) (fun k => if k = 0 then -u else 0) 0 2
    s.1 - s.2 = (1 + u) ^ 2 ∧ s.1 = (1 + u) ^ 3 := by
  simp only [kahanSum]
  constructor <;> norm_num <;> ring

/-- Five terms with errors of one percent: `2.5` percent for the corrected sum, `3.5` percent
without the correction. From left to right it would be `4.1` percent. -/
theorem kahanSum_five (x : ℕ → ℝ) {η σ γ δ : ℕ → ℝ} (hη : ∀ k, |η k| ≤ 1 / 100)
    (hσ : ∀ k, |σ k| ≤ 1 / 100) (hγ : ∀ k, |γ k| ≤ 1 / 100) (hδ : ∀ k, |δ k| ≤ 1 / 100) :
    |(kahanSum x η σ γ δ 5).1 - (kahanSum x η σ γ δ 5).2 - ∑ i ∈ range 5, x i| ≤
        0.025 * ∑ i ∈ range 5, |x i| ∧
      |(kahanSum x η σ γ δ 5).1 - ∑ i ∈ range 5, x i| ≤ 0.035 * ∑ i ∈ range 5, |x i| := by
  have h1 := (abs_kahanSum_sub_le (x := x) hη hσ hγ hδ 5 (by norm_num)).1
  have h2 := abs_kahanSum_fst_sub_le (x := x) hη hσ hγ hδ 5 (by norm_num)
  have h3 := abs_sum_le_sum_abs x (range 5)
  norm_num at h1 h2 ⊢
  exact ⟨h1, by linarith⟩

/-- **One million terms in double precision**: the constant is practically `2 u`, or `3 u` for
positive terms without the correction. -/
theorem kahanSum_double (x : ℕ → ℝ) {η σ γ δ : ℕ → ℝ} (hη : ∀ k, |η k| ≤ 2⁻¹ ^ 53)
    (hσ : ∀ k, |σ k| ≤ 2⁻¹ ^ 53) (hγ : ∀ k, |γ k| ≤ 2⁻¹ ^ 53) (hδ : ∀ k, |δ k| ≤ 2⁻¹ ^ 53) :
    |(kahanSum x η σ γ δ (10 ^ 6)).1 - (kahanSum x η σ γ δ (10 ^ 6)).2 -
        ∑ i ∈ range (10 ^ 6), x i| ≤ 2.00001 * 2⁻¹ ^ 53 * ∑ i ∈ range (10 ^ 6), |x i| ∧
      |(kahanSum x η σ γ δ (10 ^ 6)).1 - ∑ i ∈ range (10 ^ 6), x i| ≤
        3.00001 * 2⁻¹ ^ 53 * ∑ i ∈ range (10 ^ 6), |x i| := by
  have h0 : ((10 ^ 6 : ℕ) : ℝ) * 2⁻¹ ^ 53 ≤ 1 / 20 := by norm_num
  have h1 := (abs_kahanSum_sub_le (x := x) hη hσ hγ hδ (10 ^ 6) h0).1
  have h2 := abs_kahanSum_fst_sub_le (x := x) hη hσ hγ hδ (10 ^ 6) h0
  have h3 := abs_sum_le_sum_abs x (range (10 ^ 6))
  have h4 : 2 * (2⁻¹ : ℝ) ^ 53 + 10 * ((10 ^ 6 : ℕ) * 2⁻¹ ^ 53) * 2⁻¹ ^ 53 ≤
      2.00001 * 2⁻¹ ^ 53 := by norm_num
  generalize ∑ i ∈ range (10 ^ 6), |x i| = T at *
  have hT : 0 ≤ T := (abs_nonneg _).trans h3
  have h5 := mul_le_mul_of_nonneg_right h4 hT
  refine ⟨h1.trans h5, h2.trans ?_⟩
  have h6 : (2⁻¹ : ℝ) ^ 53 * |∑ i ∈ range (10 ^ 6), x i| ≤ 2⁻¹ ^ 53 * T := by gcongr
  refine (add_le_add h6 h5).trans_eq ?_
  ring

end NumericalAnalysis.Test
