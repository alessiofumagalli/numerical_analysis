/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import Mathlib
public import NumericalAnalysis.Analysis.Taylor

/-!
# Midpoint and trapezoidal rules

Vector valued. The derivative is assumed Lipschitz with constant `M`; for a `C²` function `M` is a
bound of the second derivative.
-/

@[expose] public section

open Set intervalIntegral MeasureTheory Finset

namespace NumericalAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem integral_sub_midpoint_sq (a b : ℝ) :
    ∫ t in a..b, (t - (a + b) / 2) ^ 2 = (b - a) ^ 3 / 12 := by
  rw [intervalIntegral.integral_comp_sub_right (fun t => t ^ 2), integral_pow]
  norm_num
  ring

/-- Midpoint rule on one interval, constant `M / 24`. -/
theorem norm_integral_sub_midpoint_le [CompleteSpace E] {f f' : ℝ → E} {a b M : ℝ} (hab : a ≤ b)
    (hf : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (hM : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, ‖f' t - f' s‖ ≤ M * |t - s|) :
    ‖(∫ t in a..b, f t) - (b - a) • f ((a + b) / 2)‖ ≤ M / 24 * (b - a) ^ 3 := by
  set c := (a + b) / 2
  have hc : c ∈ Set.Icc a b := ⟨by simp only [c]; linarith, by simp only [c]; linarith⟩
  have hfc : ContinuousOn f (Set.uIcc a b) := by
    rw [uIcc_of_le hab]
    exact fun t ht => (hf t ht).continuousAt.continuousWithinAt
  -- pointwise Taylor bound at the midpoint
  have hT : ∀ t ∈ Set.Icc a b, ‖f t - f c - (t - c) • f' c‖ ≤ M / 2 * (t - c) ^ 2 := by
    intro t ht
    rcases le_total c t with h | h
    · exact norm_sub_sub_smul_deriv_le h (fun s hs => hf s ⟨hc.1.trans hs.1, hs.2.trans ht.2⟩)
        fun s hs => by
          have := hM c hc s ⟨hc.1.trans hs.1, hs.2.trans ht.2⟩
          rwa [abs_of_nonneg (sub_nonneg.mpr hs.1)] at this
    · -- reflect the interval
      have h1 := norm_sub_sub_smul_deriv_le (g := fun s => f (-s)) (g' := fun s => -f' (-s))
        (a := -c) (b := -t) (L := M) (neg_le_neg h)
        (fun s hs => by
          have hs' : -s ∈ Set.Icc a b := ⟨by linarith [hs.2, ht.1], by linarith [hs.1, hc.2]⟩
          have h2 := (hf (-s) hs').scomp s (hasDerivAt_neg s)
          rw [neg_one_smul] at h2
          exact h2)
        (fun s hs => by
          have hs' : -s ∈ Set.Icc a b := ⟨by linarith [hs.2, ht.1], by linarith [hs.1, hc.2]⟩
          have h2 := hM c hc (-s) hs'
          rw [abs_of_nonpos (by linarith [hs.1])] at h2
          rw [neg_neg, ← norm_neg]
          refine (le_of_eq (congrArg norm (by abel))).trans (h2.trans (le_of_eq (by ring))))
      simp only [neg_neg] at h1
      convert h1 using 2
      · congr 1
        rw [smul_neg, ← neg_smul]
        congr 2
        ring
      · ring
  have hint : (∫ t in a..b, f t) - (b - a) • f c = ∫ t in a..b, (f t - f c - (t - c) • f' c) := by
    have hl : ∫ t in a..b, (t - c) • f' c = 0 := by
      rw [intervalIntegral.integral_smul_const,
        intervalIntegral.integral_comp_sub_right (fun t => t), integral_id]
      have : ((b - c) ^ 2 - (a - c) ^ 2) / 2 = 0 := by simp only [c]; ring
      rw [this, zero_smul]
    rw [intervalIntegral.integral_sub (hfc.intervalIntegrable.sub intervalIntegrable_const)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_sub hfc.intervalIntegrable intervalIntegrable_const, hl,
      intervalIntegral.integral_const, sub_zero]
  rw [hint]
  calc _ ≤ ∫ t in a..b, M / 2 * (t - c) ^ 2 :=
        intervalIntegral.norm_integral_le_of_norm_le hab
          (ae_of_all _ fun t ht => hT t (Ioc_subset_Icc_self ht))
          (Continuous.intervalIntegrable (by fun_prop) _ _)
    _ = M / 24 * (b - a) ^ 3 := by
        rw [intervalIntegral.integral_const_mul, integral_sub_midpoint_sq]
        ring

/-- Trapezoidal rule on one interval, constant `M / 12`. -/
theorem norm_integral_sub_trapezoid_le [CompleteSpace E] {f f' : ℝ → E} {a b M : ℝ} (hab : a ≤ b)
    (hf : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t) (hf' : ContinuousOn f' (Set.Icc a b))
    (hM : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, ‖f' t - f' s‖ ≤ M * |t - s|) :
    ‖(∫ t in a..b, f t) - ((b - a) / 2) • (f a + f b)‖ ≤ M / 12 * (b - a) ^ 3 := by
  set c := (a + b) / 2
  have hc : c ∈ Set.Icc a b := ⟨by simp only [c]; linarith, by simp only [c]; linarith⟩
  have hI : IntervalIntegrable f' volume a b := by
    rw [← uIcc_of_le hab] at hf'
    exact hf'.intervalIntegrable
  -- integration by parts against `t - c`
  have hparts : (∫ t in a..b, f t) - ((b - a) / 2) • (f a + f b)
      = -∫ t in a..b, (t - c) • (f' t - f' c) := by
    have h1 := intervalIntegral.integral_smul_deriv_eq_deriv_smul (a := a) (b := b)
      (u := fun t => t - c) (u' := fun _ => (1 : ℝ)) (v := f) (v' := f')
      (fun t _ => (hasDerivAt_id t).sub_const c)
      (fun t ht => hf t (by rwa [uIcc_of_le hab] at ht)) intervalIntegrable_const hI
    have hl : ∫ t in a..b, (t - c) • f' c = 0 := by
      rw [intervalIntegral.integral_smul_const,
        intervalIntegral.integral_comp_sub_right (fun t => t), integral_id]
      have : ((b - c) ^ 2 - (a - c) ^ 2) / 2 = 0 := by simp only [c]; ring
      rw [this, zero_smul]
    have hI' : IntervalIntegrable (fun t => (t - c) • f' t) volume a b :=
      hI.continuousOn_smul (by fun_prop)
    simp only [smul_sub]
    rw [intervalIntegral.integral_sub hI' (Continuous.intervalIntegrable (by fun_prop) _ _), hl,
      sub_zero, h1]
    have hb : b - c = (b - a) / 2 := by simp only [c]; ring
    have ha : a - c = -((b - a) / 2) := by simp only [c]; ring
    simp only [one_smul, hb, ha, neg_smul, smul_add]
    abel
  rw [hparts, norm_neg]
  calc _ ≤ ∫ t in a..b, M * (t - c) ^ 2 :=
        intervalIntegral.norm_integral_le_of_norm_le hab
          (ae_of_all _ fun t ht => by
            rw [norm_smul, Real.norm_eq_abs]
            calc |t - c| * ‖f' t - f' c‖ ≤ |t - c| * (M * |t - c|) := by
                  gcongr
                  exact hM c hc t (Ioc_subset_Icc_self ht)
              _ = M * (t - c) ^ 2 := by rw [← sq_abs (t - c)]; ring)
          (Continuous.intervalIntegrable (by fun_prop) _ _)
    _ = M / 12 * (b - a) ^ 3 := by
        rw [intervalIntegral.integral_const_mul, integral_sub_midpoint_sq]
        ring

/-- From one interval to `N` intervals of length `h`: a local error `K h ^ (p + 1)` gives the global
error `K (N h) h ^ p`. The rule `R` takes the end points of an interval. -/
theorem norm_integral_sub_composite_le {f : ℝ → E} {a h K : ℝ} {p N : ℕ} (hh : 0 ≤ h)
    (hf : ContinuousOn f (Set.Icc a (a + N * h))) (R : ℝ → ℝ → E)
    (hR : ∀ k < N, ‖(∫ t in (a + k * h)..(a + (k + 1 : ℕ) * h), f t)
      - R (a + k * h) (a + (k + 1 : ℕ) * h)‖ ≤ K * h ^ (p + 1)) :
    ‖(∫ t in a..(a + N * h), f t) - ∑ k ∈ range N, R (a + k * h) (a + (k + 1 : ℕ) * h)‖
      ≤ K * (N * h) * h ^ p := by
  have hsum : ∑ k ∈ range N, ∫ t in (a + k * h)..(a + (k + 1 : ℕ) * h), f t
      = ∫ t in a..(a + N * h), f t := by
    have h1 := intervalIntegral.sum_integral_adjacent_intervals (f := f) (μ := volume)
      (a := fun k : ℕ => a + k * h) (n := N) (fun k hk => by
        refine (hf.mono ?_).intervalIntegrable
        have hle : a + k * h ≤ a + (k + 1 : ℕ) * h := by push_cast; linarith
        rw [uIcc_of_le hle]
        have hk1 : ((k + 1 : ℕ) : ℝ) * h ≤ N * h := by
          gcongr
          exact_mod_cast hk
        exact Icc_subset_Icc (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hh])
          (by linarith))
    simpa using h1
  rw [← hsum, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ k ∈ range N, K * h ^ (p + 1) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => hR k (Finset.mem_range.mp hk))
    _ = K * (N * h) * h ^ p := by
        rw [Finset.sum_const, card_range, nsmul_eq_mul]
        ring

end NumericalAnalysis
