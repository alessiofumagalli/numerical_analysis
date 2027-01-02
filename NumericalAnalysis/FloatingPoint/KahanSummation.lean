/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import Mathlib

/-!
# Kahan's compensated sum

A second variable keeps an approximation of the rounding error of the last addition, and corrects
the next term. All the operations follow the standard model: arbitrary relative errors, at most `u`.

## Main results

* `abs_kahanSum_sub_le`: the corrected sum `s - c` has error at most `2 u + 10 n u²`, relative to
  the sum of the absolute values: the number `n` of terms is not in the part of the first order.
* `abs_kahanSum_fst_sub_le`: the error of `s` has also the rounding error of the last addition, `u`
  relative to the sum.
-/

@[expose] public section

open Finset

namespace NumericalAnalysis

/-- **Kahan's compensated sum**, with the relative errors of the four operations of each step:
`y = x k - c`, `s' = s + y`, `c' = (s' - s) - y`. The state is `(s, c)`. -/
def kahanSum (x η σ γ δ : ℕ → ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, 0)
  | k + 1 =>
    let p := kahanSum x η σ γ δ k
    let y := (x k - p.2) * (1 + η k)
    let s := (p.1 + y) * (1 + σ k)
    (s, ((s - p.1) * (1 + γ k) - y) * (1 + δ k))

variable {x η σ γ δ : ℕ → ℝ} {u : ℝ}

/-- The change of the error of `s - c` in one step: no term of the first order contains the partial
sum. -/
theorem kahanSum_step (k : ℕ) :
    let p := kahanSum x η σ γ δ k
    let y := (x k - p.2) * (1 + η k)
    let q := kahanSum x η σ γ δ (k + 1)
    q.1 - q.2 = p.1 - p.2 + x k + η k * (x k - p.2) -
        γ k * (1 + δ k) * (y + σ k * (p.1 + y)) - δ k * (σ k * (p.1 + y)) ∧
      q.2 = (σ k * (p.1 + y) * (1 + γ k) + γ k * y) * (1 + δ k) := by
  simp only [kahanSum]
  constructor <;> ring

/-- The inequalities between the sums of the errors, in closed form: `T` is the sum of the data, `A`
of the corrected data, `R` of the rounding errors of the additions. -/
theorem kahan_aux {T A R E t : ℝ} (hT : 0 ≤ T) (hA : 0 ≤ A) (hR : 0 ≤ R) (hu : 0 ≤ u)
    (hut : u ≤ t) (ht : t ≤ 1 / 20) (h1 : A ≤ T + (1 + u) ^ 2 * R + u * (1 + u) ^ 2 * A)
    (h2 : R ≤ 9 / 8 * t * T + u ^ 2 * A)
    (h3 : E ≤ u * (1 + (1 + u) ^ 2) * A + u * (2 + u) * R) :
    A ≤ (1 + 51 / 20 * t) * T ∧ E ≤ (2 * u + 10 * t * u) * T := by
  have ht0 : 0 ≤ t := hu.trans hut
  have hp : (1 + u) ^ 2 ≤ 1 + 41 / 20 * t := by nlinarith
  have hp1 : (1 + u) ^ 2 ≤ 441 / 400 := by nlinarith
  have hu2 : u ^ 2 ≤ 1 / 20 * t := by nlinarith
  have hRA : (1 + u) ^ 2 * R ≤ 441 / 400 * (9 / 8 * t * T + 1 / 20 * t * A) := by
    refine mul_le_mul hp1 (h2.trans ?_) hR (by norm_num)
    gcongr
  have hAA : u * (1 + u) ^ 2 * A ≤ 441 / 400 * t * A := by
    have : u * (1 + u) ^ 2 ≤ t * (441 / 400) := mul_le_mul hut hp1 (by positivity) ht0
    nlinarith
  have h4 : A * (1 - 1157625 / 1000000 * t) ≤ T * (1 + 12403125 / 10000000 * t) := by
    nlinarith
  have h5 : A ≤ (1 + 51 / 20 * t) * T := by
    have h6 : 0 < 1 - 1157625 / 1000000 * t := by linarith
    refine le_of_mul_le_mul_right (h4.trans ?_) h6
    have h7 : 0 ≤ T * (t * (1 / 20 - t)) := by
      have : 0 ≤ 1 / 20 - t := by linarith
      positivity
    have h8 : 0 ≤ T * t := by positivity
    nlinarith
  refine ⟨h5, h3.trans ?_⟩
  have h6 : R ≤ 12 / 10 * t * T := by
    have h7 : u ^ 2 * A ≤ 1 / 20 * t * (6 / 5 * T) := by
      refine mul_le_mul hu2 (h5.trans ?_) hA (by positivity)
      gcongr
      linarith
    nlinarith [mul_nonneg ht0 hT]
  have h7 : (1 + (1 + u) ^ 2) * A ≤ (2 + 41 / 20 * t) * ((1 + 51 / 20 * t) * T) :=
    mul_le_mul (by linarith) h5 hA (by positivity)
  have h8 : (2 + u) * R ≤ 41 / 20 * (12 / 10 * t * T) :=
    mul_le_mul (by linarith) h6 hR (by norm_num)
  have h9 : (2 + 41 / 20 * t) * ((1 + 51 / 20 * t) * T) + 41 / 20 * (12 / 10 * t * T) ≤
      (2 + 10 * t) * T := by
    have h10 : 0 ≤ T * (t * (1 / 20 - t)) := by
      have : 0 ≤ 1 / 20 - t := by linarith
      positivity
    nlinarith [mul_nonneg ht0 hT]
  calc _ = u * ((1 + (1 + u) ^ 2) * A + (2 + u) * R) := by ring
    _ ≤ u * ((2 + 10 * t) * T) := by
        gcongr
        linarith
    _ = _ := by ring

/-- **Kahan's compensated sum**: the corrected sum `s - c` has an error of the first order which
does not depend on the number of terms. The second bound is on the correction. -/
theorem abs_kahanSum_sub_le (hη : ∀ k, |η k| ≤ u) (hσ : ∀ k, |σ k| ≤ u) (hγ : ∀ k, |γ k| ≤ u)
    (hδ : ∀ k, |δ k| ≤ u) (n : ℕ) (hn : n * u ≤ 1 / 20) :
    |(kahanSum x η σ γ δ n).1 - (kahanSum x η σ γ δ n).2 - ∑ i ∈ range n, x i| ≤
        (2 * u + 10 * (n * u) * u) * ∑ i ∈ range n, |x i| ∧
      |(kahanSum x η σ γ δ n).2| ≤ 3 * u * ∑ i ∈ range n, |x i| := by
  have hu : 0 ≤ u := (abs_nonneg _).trans (hη 0)
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp [kahanSum]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
    have hut : u ≤ n * u := le_mul_of_one_le_left hu hn1
    let p k := kahanSum x η σ γ δ k
    let y k := (x k - (p k).2) * (1 + η k)
    let ρ k := σ k * ((p k).1 + y k)
    let e k := (p k).1 - (p k).2 - ∑ i ∈ range k, x i
    let a k := |x k - (p k).2|
    set T := ∑ i ∈ range n, |x i|
    set A := ∑ k ∈ range n, a k with hA
    set R := ∑ k ∈ range n, |ρ k| with hR
    have hT : 0 ≤ T := sum_nonneg fun _ _ => abs_nonneg _
    have hTk : ∀ k ≤ n, ∑ i ∈ range k, |x i| ≤ T := fun k hk =>
      sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hk) fun _ _ _ => abs_nonneg _
    have hy : ∀ k, |y k| ≤ (1 + u) * a k := fun k => by
      rw [abs_mul, mul_comm]
      gcongr
      exact (abs_add_le _ _).trans (by rw [abs_one]; gcongr; exact hη k)
    have hδ1 : ∀ k, |1 + δ k| ≤ 1 + u := fun k =>
      (abs_add_le _ _).trans (by rw [abs_one]; gcongr; exact hδ k)
    have hγ1 : ∀ k, |1 + γ k| ≤ 1 + u := fun k =>
      (abs_add_le _ _).trans (by rw [abs_one]; gcongr; exact hγ k)
    -- the error before the last step
    have he : ∀ k < n, |e k| ≤ T / 8 := fun k hk => by
      have hkn : (k : ℝ) * u ≤ n * u := by gcongr
      refine ((ih k hk (hkn.trans hn)).1.trans (mul_le_mul_of_nonneg_left (hTk k hk.le)
        (by positivity))).trans ?_
      have h1 : 10 * (k * u) * u ≤ 10 * (1 / 20) * (1 / 20) := by
        gcongr
        · exact hkn.trans hn
        · exact hut.trans hn
      nlinarith [hut.trans hn]
    -- the corrections
    have hc : ∀ k, |(p (k + 1)).2| ≤ (1 + u) ^ 2 * |ρ k| + u * (1 + u) ^ 2 * a k := fun k => by
      have h1 : (p (k + 1)).2 = (ρ k * (1 + γ k) + γ k * y k) * (1 + δ k) := (kahanSum_step k).2
      rw [h1, abs_mul]
      calc _ ≤ (|ρ k| * (1 + u) + u * ((1 + u) * a k)) * (1 + u) := by
            gcongr
            · refine (abs_add_le _ _).trans ?_
              rw [abs_mul (ρ k), abs_mul (γ k)]
              gcongr
              exacts [hγ1 k, hγ k, hy k]
            · exact hδ1 k
        _ = _ := by ring
    have h1 : A ≤ T + (1 + u) ^ 2 * R + u * (1 + u) ^ 2 * A := by
      have h2 : ∑ k ∈ range n, |(p k).2| ≤ ∑ k ∈ range n, |(p (k + 1)).2| := by
        have h3 := sum_range_succ' (fun k => |(p k).2|) n
        have h4 := sum_range_succ (fun k => |(p k).2|) n
        have h5 : |(p 0).2| = 0 := by simp [p, kahanSum]
        linarith [abs_nonneg (p n).2]
      calc A ≤ ∑ k ∈ range n, (|x k| + |(p k).2|) := sum_le_sum fun k _ => abs_sub _ _
        _ ≤ T + ∑ k ∈ range n, ((1 + u) ^ 2 * |ρ k| + u * (1 + u) ^ 2 * a k) := by
            rw [sum_add_distrib]
            exact add_le_add le_rfl (h2.trans (sum_le_sum fun k _ => hc k))
        _ = _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]; ring
    have hρ : ∀ k < n, |ρ k| ≤ u * (9 / 8 * T + u * a k) := fun k hk => by
      have h2 : (p k).1 + y k = ∑ i ∈ range (k + 1), x i + e k + η k * (x k - (p k).2) := by
        simp only [y, e, sum_range_succ]
        ring
      rw [abs_mul, h2]
      refine mul_le_mul (hσ k) ?_ (abs_nonneg _) hu
      have h3 : |∑ i ∈ range (k + 1), x i| ≤ T := (abs_sum_le_sum_abs _ _).trans (hTk _ hk)
      have h4 : |η k * (x k - (p k).2)| ≤ u * a k := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hη k) (abs_nonneg _)
      linarith [abs_add_le (∑ i ∈ range (k + 1), x i + e k) (η k * (x k - (p k).2)),
        abs_add_le (∑ i ∈ range (k + 1), x i) (e k), he k hk]
    have h2 : R ≤ 9 / 8 * (n * u) * T + u ^ 2 * A := by
      refine (sum_le_sum fun k hk => hρ k (mem_range.mp hk)).trans_eq ?_
      simp only [← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
      ring
    have h3 : |e n| ≤ u * (1 + (1 + u) ^ 2) * A + u * (2 + u) * R := by
      have h4 : e n = ∑ k ∈ range n, (e (k + 1) - e k) := by
        rw [sum_range_sub]
        simp [e, p, kahanSum]
      rw [h4, hA, hR, mul_sum, mul_sum, ← sum_add_distrib]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
      have h5 : e (k + 1) - e k = η k * (x k - (p k).2) - γ k * (1 + δ k) * (y k + ρ k) -
          δ k * ρ k := by
        have h6 : (p (k + 1)).1 - (p (k + 1)).2 = (p k).1 - (p k).2 + x k +
          η k * (x k - (p k).2) - γ k * (1 + δ k) * (y k + ρ k) - δ k * ρ k := (kahanSum_step k).1
        simp only [e, h6, sum_range_succ]
        ring
      calc |e (k + 1) - e k| ≤ |η k| * a k + |γ k| * |1 + δ k| * |y k + ρ k| + |δ k| * |ρ k| := by
            rw [h5]
            simp only [a, ← abs_mul]
            exact (abs_sub _ _).trans (by gcongr; exact abs_sub _ _)
        _ ≤ u * a k + u * (1 + u) * ((1 + u) * a k + |ρ k|) + u * |ρ k| := by
            gcongr
            exacts [hη k, hγ k, hδ1 k, (abs_add_le _ _).trans (by gcongr; exact hy k), hδ k]
        _ = _ := by ring
    have hA0 : 0 ≤ A := sum_nonneg fun _ _ => abs_nonneg _
    obtain ⟨h4, h5⟩ := kahan_aux hT hA0 (sum_nonneg fun _ _ => abs_nonneg _) hu hut hn h1 h2 h3
    refine ⟨h5, ?_⟩
    have h6 : A ≤ 6 / 5 * T := h4.trans (by gcongr; linarith)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0.ne'
    replace h6 : a m ≤ 6 / 5 * T :=
      (single_le_sum (f := a) (fun _ _ => abs_nonneg _) (self_mem_range_succ m)).trans h6
    have h7 : (1 + u) ^ 2 ≤ 441 / 400 := by nlinarith [hut.trans hn]
    calc _ ≤ (1 + u) ^ 2 * (u * (9 / 8 * T + u * a m)) + u * (1 + u) ^ 2 * a m :=
          (hc m).trans (by gcongr; exact hρ m (Nat.lt_succ_self m))
      _ = (1 + u) ^ 2 * (u * (9 / 8 * T + (1 + u) * a m)) := by ring
      _ ≤ 441 / 400 * (u * (9 / 8 * T + (1 + 1 / 20) * (6 / 5 * T))) := by
          gcongr
          exact hut.trans hn
      _ ≤ _ := by nlinarith [mul_nonneg hu hT]

/-- **Kahan's compensated sum**, error of `s`: the rounding of the last addition, which is relative
to the sum, and the error of the corrected sum. -/
theorem abs_kahanSum_fst_sub_le (hη : ∀ k, |η k| ≤ u) (hσ : ∀ k, |σ k| ≤ u) (hγ : ∀ k, |γ k| ≤ u)
    (hδ : ∀ k, |δ k| ≤ u) (n : ℕ) (hn : n * u ≤ 1 / 20) :
    |(kahanSum x η σ γ δ n).1 - ∑ i ∈ range n, x i| ≤
      u * |∑ i ∈ range n, x i| + (2 * u + 10 * (n * u) * u) * ∑ i ∈ range n, |x i| := by
  have hu : 0 ≤ u := (abs_nonneg _).trans (hη 0)
  rcases n with _ | n
  · simp [kahanSum]
  push_cast at hn ⊢
  have hnu : 0 ≤ n * u := by positivity
  obtain ⟨h1, h2⟩ := abs_kahanSum_sub_le (x := x) hη hσ hγ hδ n (by linarith)
  set p := kahanSum x η σ γ δ n
  rw [sum_range_succ (fun i => |x i|)]
  set s := ∑ i ∈ range (n + 1), x i with hs
  set T := ∑ i ∈ range n, |x i|
  have hT : 0 ≤ T := sum_nonneg fun _ _ => abs_nonneg _
  have h3 : (kahanSum x η σ γ δ (n + 1)).1 - s = σ n * s +
      (1 + σ n) * (p.1 - p.2 - ∑ i ∈ range n, x i + η n * (x n - p.2)) := by
    simp only [kahanSum, hs, sum_range_succ, p]
    ring
  have h4 : |1 + σ n| ≤ 1 + u := (abs_add_le _ _).trans (by rw [abs_one]; gcongr; exact hσ n)
  have h5 : |x n - p.2| ≤ |x n| + 3 * u * T := (abs_sub _ _).trans (by gcongr)
  calc _ ≤ |σ n| * |s| + |1 + σ n| * (|p.1 - p.2 - ∑ i ∈ range n, x i| + |η n| * |x n - p.2|) := by
        rw [h3, ← abs_mul, ← abs_mul (η n)]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul (1 + σ n)]
        gcongr
        exact abs_add_le _ _
    _ ≤ u * |s| + (1 + u) * ((2 * u + 10 * (n * u) * u) * T + u * (|x n| + 3 * u * T)) := by
        gcongr
        exacts [hσ n, hη n]
    _ ≤ _ := by
        have h6 : (1 + u) * ((2 * u + 10 * (n * u) * u) * T + u * (|x n| + 3 * u * T)) =
            u * ((2 + 10 * (n * u) + 5 * u + 10 * (n * u) * u + 3 * u ^ 2) * T +
              (1 + u) * |x n|) := by ring
        have h7 : (2 * u + 10 * ((n + 1) * u) * u) * (T + |x n|) =
            u * ((2 + 10 * (n * u) + 10 * u) * (T + |x n|)) := by ring
        rw [h6, h7]
        have h8 : 10 * (n * u) * u + 3 * u ^ 2 ≤ 5 * u := by nlinarith
        have h9 := abs_nonneg (x n)
        gcongr
        nlinarith [mul_nonneg hu hT, mul_nonneg hnu h9, mul_nonneg hu h9]

end NumericalAnalysis
