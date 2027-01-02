/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FloatingPoint.Rounding

/-!
# Rounding errors of the sums

A sum is a binary tree: the leaves are the data and the nodes are the additions. Every leaf and
every node has its own relative error, hence its own precision.

## Main definitions

* `SumTree`, with the computed value `eval`, the exact value `sum`, the sum of the absolute values
  `absSum`, the sum `absError` of the absolute values of all the rounding errors, and `growth`, the
  largest product of the factors `1 + |δ|` from the root to a leaf.
* `SumTree.sequential`, `SumTree.pairwise`: additions from left to right, and by halves.

## Main results

* `SumTree.abs_eval_sub_sum_le`: the error is at most `(growth - 1) * absSum`, for every order of
  the additions.
* `SumTree.absError_sequential_le`, `SumTree.absError_pairwise_le`: sums of sums, each with its own
  errors.
* `abs_sequential_sub_le`, `abs_pairwise_sub_le`, `abs_blocked_sub_le`, `abs_adaptive_sub_le`: `n`
  additions in a row, `log n` levels, blocks in two precisions, blocks with a precision that depends
  on the size of their terms.
* `abs_compensated_sub_le`, `abs_compensated_sequential_sub_le`: if the rounding errors of the
  additions are known, their computed sum gives a correction as accurate as a sum in twice the
  precision.
* `abs_floatDot_sub_le`: sums of products.
-/

@[expose] public section

open Finset

namespace NumericalAnalysis

/-- A sum with the order of its additions. Each datum `x` and each addition has its own relative
error `δ`. -/
inductive SumTree : Type
  | leaf (δ x : ℝ) : SumTree
  | node (δ : ℝ) (s t : SumTree) : SumTree

namespace SumTree

/-- The computed sum. -/
def eval : SumTree → ℝ
  | leaf δ x => x * (1 + δ)
  | node δ s t => (s.eval + t.eval) * (1 + δ)

/-- The exact sum. -/
def sum : SumTree → ℝ
  | leaf _ x => x
  | node _ s t => s.sum + t.sum

/-- The sum of the absolute values of the data. -/
def absSum : SumTree → ℝ
  | leaf _ x => |x|
  | node _ s t => s.absSum + t.absSum

/-- The sum of the absolute values of all the rounding errors. -/
def absError : SumTree → ℝ
  | leaf δ x => |δ * x|
  | node δ s t => s.absError + t.absError + |δ * (s.eval + t.eval)|

/-- The largest product of the factors `1 + |δ|` from the root to a leaf. -/
def growth : SumTree → ℝ
  | leaf δ _ => 1 + |δ|
  | node δ s t => (1 + |δ|) * max s.growth t.growth

theorem absSum_nonneg : ∀ t : SumTree, 0 ≤ t.absSum
  | leaf _ x => abs_nonneg x
  | node _ s t => add_nonneg s.absSum_nonneg t.absSum_nonneg

theorem absError_nonneg : ∀ t : SumTree, 0 ≤ t.absError
  | leaf _ _ => abs_nonneg _
  | node _ s t => add_nonneg (add_nonneg s.absError_nonneg t.absError_nonneg) (abs_nonneg _)

theorem abs_sum_le : ∀ t : SumTree, |t.sum| ≤ t.absSum
  | leaf _ _ => le_rfl
  | node _ s t => (abs_add_le _ _).trans (add_le_add s.abs_sum_le t.abs_sum_le)

/-- The error is at most the sum of the rounding errors. -/
theorem abs_eval_sub_sum_le_absError : ∀ t : SumTree, |t.eval - t.sum| ≤ t.absError
  | leaf δ x => by rw [eval, sum, absError, mul_one_add, add_sub_cancel_left, mul_comm]
  | node δ s t => by
    rw [eval, sum, absError, show (s.eval + t.eval) * (1 + δ) - (s.sum + t.sum) =
      s.eval - s.sum + (t.eval - t.sum) + δ * (s.eval + t.eval) by ring]
    exact (abs_add_le _ _).trans (add_le_add_left ((abs_add_le _ _).trans
      (add_le_add s.abs_eval_sub_sum_le_absError t.abs_eval_sub_sum_le_absError)) _)

/-- One addition more. -/
theorem absError_node_le {δ u : ℝ} (hδ : |δ| ≤ u) (s t : SumTree) :
    (node δ s t).absError ≤
      (1 + u) * (s.absError + t.absError) + u * (s.absSum + t.absSum) := by
  have h1 : |s.eval + t.eval| ≤ s.absSum + t.absSum + (s.absError + t.absError) := by
    have h2 := abs_le.mp s.abs_eval_sub_sum_le_absError
    have h3 := abs_le.mp t.abs_eval_sub_sum_le_absError
    have h4 := abs_le.mp s.abs_sum_le
    have h5 := abs_le.mp t.abs_sum_le
    rw [abs_le]
    constructor <;> linarith [h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2]
  rw [absError, abs_mul]
  calc _ ≤ s.absError + t.absError + u * (s.absSum + t.absSum + (s.absError + t.absError)) := by
        gcongr
        exact (abs_nonneg _).trans hδ
    _ = _ := by ring

/-- **Sum of all the rounding errors**, for every order of the additions. -/
theorem absError_le : ∀ t : SumTree, t.absError ≤ (t.growth - 1) * t.absSum
  | leaf δ x => by rw [absError, growth, absSum, abs_mul, add_sub_cancel_left]
  | node δ s t => by
    have h1 : s.absError + t.absError ≤
        (max s.growth t.growth - 1) * (s.absSum + t.absSum) := by
      rw [mul_add]
      refine add_le_add (s.absError_le.trans ?_) (t.absError_le.trans ?_)
      · exact mul_le_mul_of_nonneg_right (sub_le_sub_right (le_max_left _ _) _) s.absSum_nonneg
      · exact mul_le_mul_of_nonneg_right (sub_le_sub_right (le_max_right _ _) _) t.absSum_nonneg
    rw [growth, absSum]
    calc _ ≤ (1 + |δ|) * ((max s.growth t.growth - 1) * (s.absSum + t.absSum)) +
          |δ| * (s.absSum + t.absSum) := (absError_node_le le_rfl s t).trans (by gcongr)
      _ = _ := by ring

/-- **Error of a sum**, for every order of the additions. -/
theorem abs_eval_sub_sum_le (t : SumTree) : |t.eval - t.sum| ≤ (t.growth - 1) * t.absSum :=
  t.abs_eval_sub_sum_le_absError.trans t.absError_le

/-- The partial sums `s 0 + s 1 + … + s n`, from left to right. -/
def sequential (δ : ℕ → ℝ) (s : ℕ → SumTree) : ℕ → SumTree
  | 0 => s 0
  | n + 1 => node (δ n) (sequential δ s n) (s (n + 1))

/-- The sum of the block `i` of `2 ^ k` terms, by halves. -/
def pairwise (δ : ℕ → ℕ → ℝ) (s : ℕ → SumTree) : ℕ → ℕ → SumTree
  | 0, i => s i
  | k + 1, i => node (δ k i) (pairwise δ s k (2 * i)) (pairwise δ s k (2 * i + 1))

theorem sequential_sum (δ : ℕ → ℝ) (s : ℕ → SumTree) (n : ℕ) :
    (sequential δ s n).sum = ∑ i ∈ range (n + 1), (s i).sum ∧
      (sequential δ s n).absSum = ∑ i ∈ range (n + 1), (s i).absSum := by
  induction n with
  | zero => simp [sequential]
  | succ n ih => simp [sequential, sum, absSum, ih, sum_range_succ _ (n + 1)]

/-- **A sum of sums from left to right**: the errors of the terms are amplified by the `n`
additions, which add their own errors. -/
theorem absError_sequential_le {δ : ℕ → ℝ} {u : ℝ} (hδ : ∀ k, |δ k| ≤ u) (s : ℕ → SumTree)
    (n : ℕ) : (sequential δ s n).absError ≤ (1 + u) ^ n * ∑ i ∈ range (n + 1), (s i).absError +
      ((1 + u) ^ n - 1) * ∑ i ∈ range (n + 1), (s i).absSum := by
  have hu : 0 ≤ u := (abs_nonneg _).trans (hδ 0)
  induction n with
  | zero => simp [sequential]
  | succ n ih =>
    refine (absError_node_le (hδ n) _ _).trans ?_
    rw [(sequential_sum _ _ _).2, sum_range_succ _ (n + 1), sum_range_succ _ (n + 1)]
    have h1 : 1 ≤ (1 + u) ^ n := one_le_pow₀ (by linarith)
    have h2 := (s (n + 1)).absError_nonneg
    have h3 := (s (n + 1)).absSum_nonneg
    calc _ ≤ (1 + u) * ((1 + u) ^ n * ∑ i ∈ range (n + 1), (s i).absError +
          ((1 + u) ^ n - 1) * ∑ i ∈ range (n + 1), (s i).absSum +
            (1 + u) ^ n * (s (n + 1)).absError) +
          (u * ∑ i ∈ range (n + 1), (s i).absSum +
            ((1 + u) ^ (n + 1) - 1) * (s (n + 1)).absSum) := by
          rw [mul_add u]
          gcongr
          · exact le_mul_of_one_le_left h2 h1
          · rw [pow_succ]
            nlinarith
      _ = _ := by ring

theorem pairwise_sum (δ : ℕ → ℕ → ℝ) (s : ℕ → SumTree) (k i : ℕ) :
    (pairwise δ s k i).sum = ∑ j ∈ range (2 ^ k), (s (2 ^ k * i + j)).sum ∧
      (pairwise δ s k i).absSum = ∑ j ∈ range (2 ^ k), (s (2 ^ k * i + j)).absSum := by
  induction k generalizing i with
  | zero => simp [pairwise]
  | succ k ih =>
    have h1 : ∀ f : ℕ → ℝ, ∑ j ∈ range (2 ^ (k + 1)), f (2 ^ (k + 1) * i + j) =
        ∑ j ∈ range (2 ^ k), f (2 ^ k * (2 * i) + j) +
          ∑ j ∈ range (2 ^ k), f (2 ^ k * (2 * i + 1) + j) := fun f => by
      rw [pow_succ, mul_two, sum_range_add]
      congr 1 <;> exact sum_congr rfl fun j _ => by congr 1; ring
    rw [pairwise, sum, absSum, (ih _).1, (ih _).1, (ih _).2, (ih _).2]
    exact ⟨(h1 fun j => (s j).sum).symm, (h1 fun j => (s j).absSum).symm⟩

/-- **A sum of sums by halves.** -/
theorem absError_pairwise_le {δ : ℕ → ℕ → ℝ} {u : ℝ} (hδ : ∀ k i, |δ k i| ≤ u) (s : ℕ → SumTree)
    (k i : ℕ) :
    (pairwise δ s k i).absError ≤ (1 + u) ^ k * ∑ j ∈ range (2 ^ k), (s (2 ^ k * i + j)).absError +
      ((1 + u) ^ k - 1) * ∑ j ∈ range (2 ^ k), (s (2 ^ k * i + j)).absSum := by
  have hu : 0 ≤ u := (abs_nonneg _).trans (hδ 0 0)
  induction k generalizing i with
  | zero => simp [pairwise]
  | succ k ih =>
    have h1 : ∀ f : ℕ → ℝ, ∑ j ∈ range (2 ^ (k + 1)), f (2 ^ (k + 1) * i + j) =
        ∑ j ∈ range (2 ^ k), f (2 ^ k * (2 * i) + j) +
          ∑ j ∈ range (2 ^ k), f (2 ^ k * (2 * i + 1) + j) := fun f => by
      rw [pow_succ, mul_two, sum_range_add]
      congr 1 <;> exact sum_congr rfl fun j _ => by congr 1; ring
    refine (absError_node_le (hδ k i) _ _).trans ?_
    rw [(pairwise_sum _ _ _ _).2, (pairwise_sum _ _ _ _).2, h1 fun j => (s j).absError,
      h1 fun j => (s j).absSum]
    exact (add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add (ih _) (ih _)) (by linarith))
      _).trans_eq (by ring)

end SumTree

open SumTree

/-- **Sum from left to right** of `n + 1` numbers: `n` rounding errors for the first one. -/
theorem abs_sequential_sub_le (x : ℕ → ℝ) {δ : ℕ → ℝ} {u : ℝ} (hδ : ∀ k, |δ k| ≤ u) (n : ℕ) :
    |(sequential δ (fun i => leaf 0 (x i)) n).eval - ∑ i ∈ range (n + 1), x i| ≤
      ((1 + u) ^ n - 1) * ∑ i ∈ range (n + 1), |x i| := by
  have h1 := (abs_eval_sub_sum_le_absError _).trans
    (absError_sequential_le hδ (fun i => leaf 0 (x i)) n)
  simpa [(sequential_sum _ _ _).1, sum, absSum, absError] using h1

/-- **Sum by halves** of `2 ^ k` numbers: `k` rounding errors for each one. -/
theorem abs_pairwise_sub_le (x : ℕ → ℝ) {δ : ℕ → ℕ → ℝ} {u : ℝ} (hδ : ∀ k i, |δ k i| ≤ u) (k : ℕ) :
    |(pairwise δ (fun i => leaf 0 (x i)) k 0).eval - ∑ i ∈ range (2 ^ k), x i| ≤
      ((1 + u) ^ k - 1) * ∑ i ∈ range (2 ^ k), |x i| := by
  have h1 := (abs_eval_sub_sum_le_absError _).trans
    (absError_pairwise_le hδ (fun i => leaf 0 (x i)) k 0)
  simpa [(pairwise_sum _ _ _ _).1, sum, absSum, absError] using h1

/-- **Sum by blocks in two precisions**: `m + 1` blocks of `b + 1` numbers are summed with roundoff
`u`, and their sums are added with roundoff `v`. -/
theorem abs_blocked_sub_le (x : ℕ → ℕ → ℝ) {δ : ℕ → ℕ → ℝ} {η : ℕ → ℝ} {u v : ℝ}
    (hδ : ∀ j k, |δ j k| ≤ u) (hη : ∀ k, |η k| ≤ v) (b m : ℕ) :
    |(sequential η (fun j => sequential (δ j) (fun i => leaf 0 (x j i)) b) m).eval -
        ∑ j ∈ range (m + 1), ∑ i ∈ range (b + 1), x j i| ≤
      ((1 + v) ^ m * (1 + u) ^ b - 1) * ∑ j ∈ range (m + 1), ∑ i ∈ range (b + 1), |x j i| := by
  have hv : 0 ≤ v := (abs_nonneg _).trans (hη 0)
  have h1 := (abs_eval_sub_sum_le_absError _).trans
    (absError_sequential_le hη (fun j => sequential (δ j) (fun i => leaf 0 (x j i)) b) m)
  simp only [(sequential_sum _ _ _).1, (sequential_sum _ _ _).2] at h1
  refine h1.trans ?_
  have h2 : ∑ j ∈ range (m + 1), (sequential (δ j) (fun i => leaf 0 (x j i)) b).absError ≤
      ((1 + u) ^ b - 1) * ∑ j ∈ range (m + 1), ∑ i ∈ range (b + 1), |x j i| := by
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    simpa [absError, absSum] using absError_sequential_le (hδ j) (fun i => leaf 0 (x j i)) b
  refine (add_le_add_left (mul_le_mul_of_nonneg_left h2 (by positivity)) _).trans_eq ?_
  simp only [absSum]
  ring

/-- **Adaptive precision**: the block `j` is stored and summed with a roundoff `u j` such that
`u j * |x| ≤ ε` for its terms, so that small terms need only a low precision. -/
theorem abs_adaptive_sub_le (x : ℕ → ℕ → ℝ) {θ δ : ℕ → ℕ → ℝ} {η u : ℕ → ℝ} {v w ε : ℝ}
    (hθ : ∀ j i, |θ j i| ≤ u j) (hδ : ∀ j k, |δ j k| ≤ u j) (hη : ∀ k, |η k| ≤ v)
    (hw : ∀ j, u j ≤ w) (hx : ∀ j i, u j * |x j i| ≤ ε) (b m : ℕ) :
    |(sequential η (fun j => sequential (δ j) (fun i => leaf (θ j i) (x j i)) b) m).eval -
        ∑ j ∈ range (m + 1), ∑ i ∈ range (b + 1), x j i| ≤
      ((1 + v) ^ m - 1) * ∑ j ∈ range (m + 1), ∑ i ∈ range (b + 1), |x j i| +
        (1 + v) ^ m * ((m + 1) * (b + 1) ^ 2 * (1 + w) ^ b * ε) := by
  have hv : 0 ≤ v := (abs_nonneg _).trans (hη 0)
  have hu : ∀ j, 0 ≤ u j := fun j => (abs_nonneg _).trans (hδ j 0)
  have hε : 0 ≤ ε := (mul_nonneg (hu 0) (abs_nonneg _)).trans (hx 0 0)
  have hw0 : 0 ≤ w := (hu 0).trans (hw 0)
  have h1 := (abs_eval_sub_sum_le_absError _).trans
    (absError_sequential_le hη (fun j => sequential (δ j) (fun i => leaf (θ j i) (x j i)) b) m)
  simp only [(sequential_sum _ _ _).1, (sequential_sum _ _ _).2] at h1
  refine h1.trans ?_
  rw [add_comm]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have h2 : ∀ j, (sequential (δ j) (fun i => leaf (θ j i) (x j i)) b).absError ≤
      (b + 1) ^ 2 * (1 + w) ^ b * ε := fun j => by
    have h3 := absError_sequential_le (hδ j) (fun i => leaf (θ j i) (x j i)) b
    have h4 : ∑ i ∈ range (b + 1), |θ j i * x j i| ≤ (b + 1) * ε := by
      refine (sum_le_card_nsmul _ _ ε fun i _ => ?_).trans_eq (by simp)
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right (hθ j i) (abs_nonneg _)).trans (hx j i)
    have h5 : u j * ∑ i ∈ range (b + 1), |x j i| ≤ (b + 1) * ε := by
      rw [mul_sum]
      exact (sum_le_card_nsmul _ _ ε fun i _ => hx j i).trans_eq (by simp)
    have h6 : (1 + u j) ^ b - 1 ≤ b * (1 + w) ^ b * u j := by
      have h7 := geom_sum_mul (1 + u j) b
      rw [← h7, add_sub_cancel_left]
      refine mul_le_mul_of_nonneg_right ((sum_le_card_nsmul _ _ ((1 + w) ^ b)
        fun i hi => ?_).trans_eq (by simp)) (hu j)
      exact (pow_le_pow_left₀ (by linarith [hu j]) (by linarith [hw j]) _).trans
        (pow_le_pow_right₀ (by linarith) (mem_range.mp hi).le)
    calc _ ≤ (1 + w) ^ b * ((b + 1) * ε) +
          b * (1 + w) ^ b * (u j * ∑ i ∈ range (b + 1), |x j i|) := by
          refine h3.trans (add_le_add (mul_le_mul (pow_le_pow_left₀ (by linarith [hu j])
            (by linarith [hw j]) _) h4 (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)) ?_)
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right h6 (sum_nonneg fun _ _ => abs_nonneg _)
      _ ≤ (1 + w) ^ b * ((b + 1) * ε) + b * (1 + w) ^ b * ((b + 1) * ε) := by gcongr
      _ = _ := by ring
  exact (sum_le_card_nsmul _ _ _ fun j _ => h2 j).trans_eq (by simp; ring)

/-- **Compensated sum.** The sum `t` has rounding errors with sum `t.sum - t.eval`; they are added
in any order, by the tree `r`, and the result corrects `t.eval`. The error is the one of the last
addition, plus a term of the second order. -/
theorem abs_compensated_sub_le {t r : SumTree} {ε u g h : ℝ} (hr : r.sum = t.sum - t.eval)
    (hr' : r.absSum ≤ t.absError) (hg : 0 ≤ g) (hrg : r.absError ≤ g * r.absSum)
    (hth : t.absError ≤ h * t.absSum) (hε : |ε| ≤ u) :
    |(t.eval + r.eval) * (1 + ε) - t.sum| ≤ u * |t.sum| + (1 + u) * (g * h * t.absSum) := by
  have h1 : |r.eval - r.sum| ≤ g * h * t.absSum := by
    rw [mul_assoc]
    exact r.abs_eval_sub_sum_le_absError.trans (hrg.trans
      (mul_le_mul_of_nonneg_left (hr'.trans hth) hg))
  have h2 : |1 + ε| ≤ 1 + u := (abs_add_le _ _).trans (by rw [abs_one]; gcongr)
  rw [show (t.eval + r.eval) * (1 + ε) - t.sum = ε * t.sum + (1 + ε) * (r.eval - r.sum) by
    rw [hr]; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  gcongr
  exact (abs_nonneg _).trans h2

/-- **The algorithm of Ogita, Rump and Oishi**: sum from left to right, where the exact error `q k`
of each addition is known, sum of these errors, and one correction at the end. -/
theorem abs_compensated_sequential_sub_le (x : ℕ → ℝ) {δ δ' p q : ℕ → ℝ} {ε u : ℝ}
    (hδ : ∀ k, |δ k| ≤ u) (hδ' : ∀ k, |δ' k| ≤ u) (hε : |ε| ≤ u)
    (hp : ∀ k, p k = (sequential δ (fun i => leaf 0 (x i)) k).eval)
    (hq : ∀ k, q k = p k + x (k + 1) - p (k + 1)) (n : ℕ) :
    |(p (n + 1) + (sequential δ' (fun k => leaf 0 (q k)) n).eval) * (1 + ε) -
        ∑ i ∈ range (n + 2), x i| ≤ u * |∑ i ∈ range (n + 2), x i| +
      (1 + u) * (((1 + u) ^ n - 1) * ((1 + u) ^ (n + 1) - 1) * ∑ i ∈ range (n + 2), |x i|) := by
  have hu : 0 ≤ u := (abs_nonneg _).trans hε
  have h1 : ∀ m, (sequential δ (fun i => leaf 0 (x i)) m).absError = ∑ k ∈ range m, |q k| :=
    fun m => by
    induction m with
    | zero => simp [sequential, absError]
    | succ m ih =>
      have h2 : q m = -(δ m * (p m + x (m + 1))) := by
        rw [hq, hp (m + 1), sequential, eval, ← hp, eval]
        ring
      rw [sequential, absError, ih, sum_range_succ, h2, abs_neg, ← hp]
      simp [absError, eval]
  have h2 : ∀ (f : ℕ → SumTree) (g : ℕ → ℝ) (m : ℕ), (∀ i, f i = leaf 0 (g i)) → ∀ η : ℕ → ℝ,
      (∀ k, |η k| ≤ u) → (sequential η f m).sum = ∑ i ∈ range (m + 1), g i ∧
        (sequential η f m).absSum = ∑ i ∈ range (m + 1), |g i| ∧
        (sequential η f m).absError ≤ ((1 + u) ^ m - 1) * (sequential η f m).absSum := by
    intro f g m hf η hη
    have h3 := absError_sequential_le hη f m
    rw [← (sequential_sum η f m).2] at h3
    exact ⟨by simp [(sequential_sum _ _ _).1, hf, sum],
      by simp [(sequential_sum _ _ _).2, hf, absSum], by simpa [hf, absError] using h3⟩
  obtain ⟨h3, h4, h5⟩ := h2 (fun i => leaf 0 (x i)) x (n + 1) (fun _ => rfl) δ hδ
  obtain ⟨h6, h7, h8⟩ := h2 (fun i => leaf 0 (q i)) q n (fun _ => rfl) δ' hδ'
  have h9 := abs_compensated_sub_le (ε := ε) (by
    rw [h6, h3, ← hp, sum_range_succ' x (n + 1)]
    have h10 : p 0 = x 0 := by simp [hp, sequential, eval]
    simp only [hq, sum_sub_distrib, sum_add_distrib]
    have h11 := sum_range_sub p (n + 1)
    rw [sum_sub_distrib] at h11
    linarith) (h7.trans (h1 (n + 1)).symm).le
    (sub_nonneg.mpr (one_le_pow₀ (by linarith))) h8 h5 hε
  rwa [← hp, h3, h4] at h9

/-- From powers to quotients: `m` errors at most `v` and `n` errors at most `u`. -/
theorem one_add_pow_mul_sub_one_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) {m n : ℕ}
    (h : m * v + n * u < 1) :
    (1 + v) ^ m * (1 + u) ^ n - 1 ≤ (m * v + n * u) / (1 - (m * v + n * u)) := by
  have h1 : (1 + v) ^ m * (1 + u) ^ n ≤ Real.exp (m * v + n * u) := by
    rw [Real.exp_add, Real.exp_natCast_mul, Real.exp_natCast_mul]
    gcongr <;> linarith [Real.add_one_le_exp u, Real.add_one_le_exp v]
  have h2 : Real.exp (m * v + n * u) ≤ (1 - (m * v + n * u))⁻¹ := by
    rw [← neg_neg (m * v + n * u), Real.exp_neg, neg_neg]
    exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp (-(m * v + n * u))])
  calc _ ≤ (1 - (m * v + n * u))⁻¹ - 1 := by linarith
    _ = _ := by have := sub_pos.mpr h; field_simp; ring

/-- **Forward error of a sum of products** added to `c`. -/
theorem abs_floatDot_sub_le (c : ℝ) (x y : ℕ → ℝ) {ε δ : ℕ → ℝ} {u : ℝ} {n : ℕ} (hu : 0 ≤ u)
    (hn : (n + 1) * u < 1) (hε : ∀ k, |ε k| ≤ u) (hδ : ∀ k, |δ k| ≤ u) :
    |floatDot c x y ε δ n - (c + ∑ i ∈ range n, x i * y i)| ≤
      (n + 1) * u / (1 - (n + 1) * u) * (|c| + ∑ i ∈ range n, |x i * y i|) := by
  let s : ℕ → SumTree := fun k => k.casesOn (leaf 0 c) fun k => leaf (ε k) (x k * y k)
  have h1 : ∀ n, floatDot c x y ε δ n = (sequential δ s n).eval := fun n => by
    induction n with
    | zero => simp [floatDot, sequential, s, eval]
    | succ n ih =>
      rw [floatDot, ih]
      rfl
  have h2 := (abs_eval_sub_sum_le_absError _).trans (absError_sequential_le hδ s n)
  have h3 : ∑ i ∈ range (n + 1), (s i).absError ≤ u * ∑ i ∈ range (n + 1), (s i).absSum := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rcases i with _ | i
    · simpa [s, absError, absSum] using mul_nonneg hu (abs_nonneg c)
    · simp only [s, absError, absSum]
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hε i) (abs_nonneg _)
  have h4 : ∀ f : SumTree → ℝ, ∑ i ∈ range (n + 1), f (s i) =
      f (leaf 0 c) + ∑ i ∈ range n, f (leaf (ε i) (x i * y i)) := fun f =>
    (sum_range_succ' _ n).trans (add_comm _ _)
  rw [(sequential_sum _ _ _).1, h4 sum, ← h1] at h2
  rw [h4 absSum] at h2 h3
  have h5 := one_add_pow_mul_sub_one_le hu hu (m := n) (n := 1) (by push_cast; linarith)
  rw [pow_one, Nat.cast_one, ← add_mul] at h5
  refine h2.trans ?_
  have h6 : 0 ≤ |c| + ∑ i ∈ range n, |x i * y i| := by positivity
  calc _ ≤ (1 + u) ^ n * (u * (|c| + ∑ i ∈ range n, |x i * y i|)) +
        ((1 + u) ^ n - 1) * (|c| + ∑ i ∈ range n, |x i * y i|) :=
        add_le_add (mul_le_mul_of_nonneg_left h3 (by positivity)) le_rfl
    _ = ((1 + u) ^ n * (1 + u) - 1) * (|c| + ∑ i ∈ range n, |x i * y i|) := by ring
    _ ≤ _ := by gcongr

end NumericalAnalysis
