/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Analysis.ConvexCombination
public import NumericalAnalysis.Approximation.BSpline

/-!
# Schoenberg's operator

The values of `f` at the means of `k` consecutive knots are taken as coefficients of the B-splines
of degree `k`. The operator has nonnegative weights and keeps the affine functions, so its error is
bounded with the variance of the means of the knots.

## Main results

* `sum_bspline_mul_knotMean_sq`: **the variance**, a mean of the squared distances of the knots.
* `norm_schoenbergOp_sub_le`: if the knots have distance at most `h` and `f'` is Lipschitz with
  constant `M`, for `k ≥ 2` the error is at most `M (k + 1) / 24 h ^ 2`. With equispaced knots it is
  attained by `x ^ 2`.
* `norm_schoenbergOp_sub_le_of_mem_Icc`: on fixed knots in `[a, b]` the error is at most
  `M (b - a) ^ 2 / (8 (k - 1))`, and the operator converges when the degree grows.
-/

@[expose] public section

open Finset

namespace NumericalAnalysis

variable {t : ℕ → ℝ} {k n : ℕ} {x : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The mean of the interior knots of a B-spline. -/
noncomputable def knotMean (t : ℕ → ℝ) (k i : ℕ) : ℝ := (∑ j ∈ range k, t (i + j + 1)) / k

/-- **Schoenberg's operator.** -/
noncomputable def schoenbergOp (t : ℕ → ℝ) (k n : ℕ) (f : ℝ → E) (x : ℝ) : E :=
  ∑ i ∈ range n, bspline t k i x • f (knotMean t k i)

theorem sum_bspline_mul_knotMean (ht : Monotone t) (h1 : t k ≤ x) (h2 : x < t n) (hk : k ≠ 0) :
    ∑ i ∈ range n, bspline t k i x * knotMean t k i = x := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  simp only [knotMean, mul_div_assoc', ← sum_div]
  rw [sum_bspline_mul_sum ht h1 h2, mul_div_cancel_left₀ _ hk0]

/-- The affine functions do not change. -/
theorem schoenbergOp_affine (ht : Monotone t) (h1 : t k ≤ x) (h2 : x < t n) (hk : k ≠ 0) (c d : E) :
    schoenbergOp t k n (fun y => c + y • d) x = c + x • d := by
  simp only [schoenbergOp, smul_add, sum_add_distrib, smul_smul, ← sum_smul]
  rw [sum_bspline ht h1 h2, sum_bspline_mul_knotMean ht h1 h2 hk, one_smul]

theorem sum_sum_sub_sq (a : ℕ → ℝ) (k : ℕ) : ∑ p ∈ range k, ∑ q ∈ range k, (a p - a q) ^ 2 =
    2 * k * ∑ p ∈ range k, a p ^ 2 - 2 * (∑ p ∈ range k, a p) ^ 2 := by
  have h1 : ∀ p q, (a p - a q) ^ 2 = a p ^ 2 + a q ^ 2 - 2 * (a p * a q) := fun p q => by ring
  simp only [h1, sum_sub_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum,
    ← sum_mul]
  ring

/-- **Variance of the means of the knots**: a mean of the squared distances of the interior knots
of each B-spline. -/
theorem sum_bspline_mul_knotMean_sq (ht : Monotone t) (h1 : t k ≤ x) (h2 : x < t n) (hk : 2 ≤ k) :
    ∑ i ∈ range n, bspline t k i x * (knotMean t k i - x) ^ 2 =
      (∑ i ∈ range n, bspline t k i x *
        ∑ p ∈ range k, ∑ q ∈ range k, (t (i + p + 1) - t (i + q + 1)) ^ 2) /
          (2 * k ^ 2 * (k - 1)) := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : (k : ℝ) - 1 ≠ 0 := by linarith
  have hk0 : (k : ℝ) ≠ 0 := by linarith
  have e2 := sum_bspline_mul_sum_sq ht h1 h2
  simp only [mul_sub, sum_sub_distrib] at e2
  have h3 : ∑ i ∈ range n, bspline t k i x * (knotMean t k i - x) ^ 2 =
      (∑ i ∈ range n, bspline t k i x * (∑ j ∈ range k, t (i + j + 1)) ^ 2) / k ^ 2 -
        2 * x / k * ∑ i ∈ range n, bspline t k i x * ∑ j ∈ range k, t (i + j + 1) +
          x ^ 2 * ∑ i ∈ range n, bspline t k i x := by
    rw [sum_div, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [knotMean]
    field_simp
    ring
  have h4 : ∑ i ∈ range n, bspline t k i x *
      ∑ p ∈ range k, ∑ q ∈ range k, (t (i + p + 1) - t (i + q + 1)) ^ 2 =
        2 * k * ∑ i ∈ range n, bspline t k i x * ∑ j ∈ range k, t (i + j + 1) ^ 2 -
          2 * ∑ i ∈ range n, bspline t k i x * (∑ j ∈ range k, t (i + j + 1)) ^ 2 := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_sum_sub_sq fun p => t (i + p + 1)]
    ring
  rw [h3, h4, sum_bspline ht h1 h2, sum_bspline_mul_sum ht h1 h2]
  field_simp
  linear_combination (k : ℝ) * e2

/-- If the squared distances of the interior knots of each B-spline have sum at most `D`. -/
theorem sum_bspline_mul_knotMean_sq_le_of_forall (ht : Monotone t) (h1 : t k ≤ x) (h2 : x < t n)
    (hk : 2 ≤ k) {D : ℝ}
    (hD : ∀ i < n, ∑ p ∈ range k, ∑ q ∈ range k, (t (i + p + 1) - t (i + q + 1)) ^ 2 ≤ D) :
    ∑ i ∈ range n, bspline t k i x * (knotMean t k i - x) ^ 2 ≤ D / (2 * k ^ 2 * (k - 1)) := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : (0 : ℝ) < k - 1 := by linarith
  rw [sum_bspline_mul_knotMean_sq ht h1 h2 hk]
  gcongr
  calc _ ≤ ∑ i ∈ range n, bspline t k i x * D := sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (hD i (mem_range.mp hi)) (bspline_nonneg ht k i x)
    _ = D := by rw [← sum_mul, sum_bspline ht h1 h2, one_mul]

theorem sum_sum_natCast_sub_sq (k : ℕ) :
    ∑ p ∈ range k, ∑ q ∈ range k, ((p : ℝ) - q) ^ 2 = k ^ 2 * (k ^ 2 - 1) / 6 := by
  have h1 : ∀ m : ℕ, ∑ p ∈ range m, (p : ℝ) = m * (m - 1) / 2 := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, ih]; push_cast; ring
  have h2 : ∀ m : ℕ, ∑ p ∈ range m, (p : ℝ) ^ 2 = m * (m - 1) * (2 * m - 1) / 6 := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, ih]; push_cast; ring
  rw [sum_sum_sub_sq (fun p => (p : ℝ)), h1, h2]
  ring

/-- **The variance with knots of distance at most `h`.** -/
theorem sum_bspline_mul_knotMean_sq_le (ht : Monotone t) (h1 : t k ≤ x) (h2 : x < t n) (hk : 2 ≤ k)
    {h : ℝ} (hh : ∀ i, i + 1 < n + k → t (i + 1) - t i ≤ h) :
    ∑ i ∈ range n, bspline t k i x * (knotMean t k i - x) ^ 2 ≤ (k + 1) * h ^ 2 / 12 := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : (k : ℝ) - 1 ≠ 0 := by linarith
  have hk0 : (k : ℝ) ≠ 0 := by linarith
  have h3 : ∀ m i, i + m < n + k → t (i + m) - t i ≤ m * h := fun m i => by
    induction m with
    | zero => simp
    | succ m ih =>
      intro hm
      have h4 := ih (by omega)
      have h5 := hh (i + m) (by omega)
      rw [← add_assoc]
      push_cast
      linarith
  have h4 : ∀ i < n, ∀ p < k, ∀ q < k, (t (i + p + 1) - t (i + q + 1)) ^ 2 ≤
      ((p : ℝ) - q) ^ 2 * h ^ 2 := by
    have h5 : ∀ i < n, ∀ p < k, ∀ q ≤ p, (t (i + p + 1) - t (i + q + 1)) ^ 2 ≤
        ((p : ℝ) - q) ^ 2 * h ^ 2 := fun i hi p hp q hq => by
      have h6 := h3 (p - q) (i + q + 1) (by omega)
      rw [show i + q + 1 + (p - q) = i + p + 1 by omega, Nat.cast_sub hq] at h6
      rw [← mul_pow]
      exact pow_le_pow_left₀ (sub_nonneg.mpr (ht (by omega))) h6 2
    intro i hi p hp q hq
    rcases le_total q p with h6 | h6
    · exact h5 i hi p hp q h6
    · rw [← neg_sub, neg_sq, ← neg_sub (q : ℝ), neg_sq]
      exact h5 i hi q hq p h6
  refine (sum_bspline_mul_knotMean_sq_le_of_forall ht h1 h2 hk fun i hi =>
    (sum_le_sum fun p hp => sum_le_sum fun q hq =>
      h4 i hi p (mem_range.mp hp) q (mem_range.mp hq)).trans_eq ?_).trans_eq
        (b := k ^ 2 * (k ^ 2 - 1) / 6 * h ^ 2 / (2 * k ^ 2 * (k - 1))) ?_
  · simp only [← sum_mul, sum_sum_natCast_sub_sq]
  · field_simp
    ring

/-- **The variance with knots in `[a, b]`**: it vanishes when the degree grows. -/
theorem sum_bspline_mul_knotMean_sq_le_of_mem_Icc (ht : Monotone t) (h1 : t k ≤ x) (h2 : x < t n)
    (hk : 2 ≤ k) {a b : ℝ} (hab : ∀ i, 0 < i → i < n + k → t i ∈ Set.Icc a b) :
    ∑ i ∈ range n, bspline t k i x * (knotMean t k i - x) ^ 2 ≤ (b - a) ^ 2 / (4 * (k - 1)) := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : (k : ℝ) - 1 ≠ 0 := by linarith
  have hk0 : (k : ℝ) ≠ 0 := by linarith
  refine (sum_bspline_mul_knotMean_sq_le_of_forall ht h1 h2 hk
    (D := k ^ 2 * (b - a) ^ 2 / 2) fun i hi => ?_).trans_eq ?_
  · -- the distances from the midpoint
    have h3 : ∀ p q : ℕ, (t (i + p + 1) - t (i + q + 1)) ^ 2 =
        ((t (i + p + 1) - (a + b) / 2) - (t (i + q + 1) - (a + b) / 2)) ^ 2 := fun p q => by ring
    simp only [h3]
    rw [sum_sum_sub_sq fun p => t (i + p + 1) - (a + b) / 2]
    have h4 : ∑ p ∈ range k, (t (i + p + 1) - (a + b) / 2) ^ 2 ≤ k * ((b - a) ^ 2 / 4) := by
      refine (sum_le_card_nsmul _ _ ((b - a) ^ 2 / 4) fun p hp => ?_).trans_eq (by simp)
      obtain ⟨h5, h6⟩ := hab (i + p + 1) (by omega) (by have := mem_range.mp hp; omega)
      nlinarith [mul_nonneg (sub_nonneg.mpr h5) (sub_nonneg.mpr h6)]
    have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 2 * k)
    linarith [sq_nonneg (∑ p ∈ range k, (t (i + p + 1) - (a + b) / 2))]
  · field_simp
    ring

/-! ### Error -/

section Error

variable {f f' : ℝ → E} {s : Set ℝ} {M : ℝ}

/-- The error against the variance of the means of the knots. -/
theorem norm_schoenbergOp_sub_le_variance (ht : Monotone t) (h1 : t k ≤ x) (h2 : x < t n)
    (hk : k ≠ 0) (hs : Convex ℝ s) (hf : ∀ y ∈ s, HasDerivWithinAt f (f' y) s y)
    (hM : ∀ y ∈ s, ∀ z ∈ s, ‖f' z - f' y‖ ≤ M * ‖z - y‖) (hts : ∀ i < n, knotMean t k i ∈ s) :
    ‖schoenbergOp t k n f x - f x‖ ≤
      M / 2 * ∑ i ∈ range n, bspline t k i x * (knotMean t k i - x) ^ 2 := by
  have h3 := norm_sum_smul_sub_le (ι := Fin n) hs (fun y hy => (hf y hy).hasFDerivWithinAt)
    (M := M) (fun y hy z hz => by
      rw [← ContinuousLinearMap.toSpanSingleton_sub, ContinuousLinearMap.norm_toSpanSingleton]
      exact hM y hy z hz)
    (w := fun i => bspline t k i x) (p := fun i => knotMean t k i) (z := x)
    (fun i => bspline_nonneg ht k i x)
    ((Fin.sum_univ_eq_sum_range (fun i : ℕ => bspline t k i x) n).trans (sum_bspline ht h1 h2))
    ((Fin.sum_univ_eq_sum_range (fun i : ℕ => bspline t k i x • knotMean t k i) n).trans
      (sum_bspline_mul_knotMean ht h1 h2 hk)) fun i => hts i i.isLt
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => bspline t k i x • f (knotMean t k i)),
    Fin.sum_univ_eq_sum_range (fun i : ℕ => bspline t k i x * ‖knotMean t k i - x‖ ^ 2)] at h3
  simpa only [schoenbergOp, Real.norm_eq_abs, sq_abs] using h3

/-- **Error of Schoenberg's operator**: order two in the distance of the knots. -/
theorem norm_schoenbergOp_sub_le (ht : Monotone t) (h1 : t k ≤ x) (h2 : x < t n) (hk : 2 ≤ k)
    (hs : Convex ℝ s) (hf : ∀ y ∈ s, HasDerivWithinAt f (f' y) s y) (hM0 : 0 ≤ M)
    (hM : ∀ y ∈ s, ∀ z ∈ s, ‖f' z - f' y‖ ≤ M * ‖z - y‖) (hts : ∀ i < n, knotMean t k i ∈ s)
    {h : ℝ} (hh : ∀ i, i + 1 < n + k → t (i + 1) - t i ≤ h) :
    ‖schoenbergOp t k n f x - f x‖ ≤ M * (k + 1) / 24 * h ^ 2 := by
  have h3 := mul_le_mul_of_nonneg_left (sum_bspline_mul_knotMean_sq_le ht h1 h2 hk hh)
    (by positivity : 0 ≤ M / 2)
  have h4 := norm_schoenbergOp_sub_le_variance ht h1 h2 (by omega) hs hf hM hts
  linarith

/-- **Error of Schoenberg's operator on fixed knots**: order one in the inverse of the degree. -/
theorem norm_schoenbergOp_sub_le_of_mem_Icc (ht : Monotone t) (h1 : t k ≤ x) (h2 : x < t n)
    (hk : 2 ≤ k) {a b : ℝ} (hab : ∀ i, 0 < i → i < n + k → t i ∈ Set.Icc a b)
    (hf : ∀ y ∈ Set.Icc a b, HasDerivWithinAt f (f' y) (Set.Icc a b) y) (hM0 : 0 ≤ M)
    (hM : ∀ y ∈ Set.Icc a b, ∀ z ∈ Set.Icc a b, ‖f' z - f' y‖ ≤ M * ‖z - y‖) :
    ‖schoenbergOp t k n f x - f x‖ ≤ M * (b - a) ^ 2 / (8 * (k - 1)) := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : (k : ℝ) - 1 ≠ 0 := by linarith
  have hts : ∀ i < n, knotMean t k i ∈ Set.Icc a b := fun i hi => by
    have h3 := (convex_Icc a b).sum_mem (t := range k) (w := fun _ => (1 : ℝ) / k)
      (fun _ _ => by positivity) (by simp [hk0]) (z := fun j => t (i + j + 1)) fun j hj =>
        hab _ (by omega) (by have := mem_range.mp hj; omega)
    rwa [← smul_sum, smul_eq_mul, one_div, mul_comm, ← div_eq_mul_inv] at h3
  have h3 := mul_le_mul_of_nonneg_left (sum_bspline_mul_knotMean_sq_le_of_mem_Icc ht h1 h2 hk hab)
    (by positivity : 0 ≤ M / 2)
  have h4 := norm_schoenbergOp_sub_le_variance ht h1 h2 (by omega) (convex_Icc a b) hf hM hts
  refine (h4.trans h3).trans_eq ?_
  field_simp
  ring

end Error

end NumericalAnalysis
