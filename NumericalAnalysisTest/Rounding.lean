/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FloatingPoint.Format
public import NumericalAnalysis.FloatingPoint.Rounding
public import NumericalAnalysis.Stability.Convergence
public import NumericalAnalysis.Stability.WellPosed

/-!
# Rounding, consistency, stability and convergence with numbers
-/

@[expose] public section

open Filter Finset Topology

namespace NumericalAnalysis.Test

/-! ### Rounding -/

/-- The position of the first digit, from two powers of the base. -/
theorem log_eq {β : ℕ} (hβ : 1 < β) {x : ℝ} {k : ℤ} (h1 : (β : ℝ) ^ k ≤ x)
    (h2 : x < (β : ℝ) ^ (k + 1)) : Int.log β x = k := by
  have h0 : 0 < x := (zpow_pos (by exact_mod_cast (by omega : 0 < β)) k).trans_le h1
  exact le_antisymm (Int.lt_add_one_iff.1 ((Int.lt_zpow_iff_log_lt hβ h0).1 h2))
    ((Int.zpow_le_iff_le_log hβ h0).1 h1)

/-- `12.7` with two decimal digits is `13`. -/
theorem roundTo_ten : roundTo 10 2 (127 / 10) = 13 := by
  rw [roundTo, abs_of_pos (by norm_num), log_eq (k := 1) (by norm_num) (by norm_num) (by norm_num)]
  norm_num [round_eq]

/-- Zero is rounded to zero, with any base. -/
theorem roundTo_zero (β t : ℕ) : roundTo β t 0 = 0 := by simp [roundTo]

/-- **Double precision**: the relative error is at most `1 / (2 ^ 53 + 1)`, a bit less than the
roundoff unit, and at most `2 ^ (-53)` if it is referred to the rounded number. -/
theorem roundTo_double (x : ℝ) : |roundTo 2 53 x - x| ≤ |x| / (2 ^ 53 + 1) ∧
    |roundTo 2 53 x - x| ≤ 2⁻¹ ^ 53 * |roundTo 2 53 x| := by
  have h := isNearest_roundTo one_lt_two (t := 53) (by norm_num) x
  refine ⟨(h.abs_sub_le one_lt_two (by norm_num)).trans_eq ?_,
    (h.abs_sub_le_mul_abs one_lt_two (by norm_num)).trans_eq ?_⟩
  · norm_num [unitRoundoff]
    ring
  · norm_num [unitRoundoff]

/-- Single precision, and the error `3 / 10` of `roundTo_ten` with the bounds `127 / 210` and
`13 / 20`. -/
theorem roundTo_single (x : ℝ) : (∃ δ, |δ| ≤ 2⁻¹ ^ 24 ∧ roundTo 2 24 x = x * (1 + δ)) ∧
    |(13 : ℝ) - 127 / 10| ≤ 127 / 210 ∧ |(13 : ℝ) - 127 / 10| ≤ 13 / 20 := by
  have h := isNearest_roundTo (β := 10) (t := 2) (by norm_num) (by norm_num) (127 / 10)
  rw [roundTo_ten] at h
  refine ⟨?_, (h.abs_sub_le (by norm_num) (by norm_num)).trans_eq ?_,
    (h.abs_sub_le_mul_abs (by norm_num) (by norm_num)).trans_eq ?_⟩
  · obtain ⟨δ, h1, h2⟩ := (isNearest_roundTo one_lt_two (t := 24) (by norm_num) x).exists_eq_mul
      one_lt_two (by norm_num)
    exact ⟨δ, h1.trans_eq (by norm_num [unitRoundoff]), h2⟩
  · norm_num [unitRoundoff, abs_of_pos]
  · norm_num [unitRoundoff]

/-- Without errors the algorithm gives the scalar product, here `1 * 3 + 2 * 4`. -/
theorem floatDot_exact (x y : ℕ → ℝ) (n : ℕ) :
    floatDot 0 x y 0 0 n = ∑ i ∈ range n, x i * y i := by
  induction n with
  | zero => simp [floatDot]
  | succ n ih => simp [floatDot, ih, sum_range_succ]

/-- The products `1 * 3` and `2 * 4` with the relative error `1 / 100` in each operation, except
the first sum: `(3.03 + 8.08) * 1.01`. -/
theorem floatDot_two :
    let x : ℕ → ℝ := fun k => k + 1
    let y : ℕ → ℝ := fun k => k + 3
    let δ : ℕ → ℝ := fun k => if k = 0 then 0 else 1 / 100
    floatDot 0 x y (fun _ => 1 / 100) δ 2 = 112211 / 10000 := by
  norm_num [floatDot]

/-- The estimate for these numbers: `n u / (1 - n u) = 1 / 49`, and the error is not zero. -/
theorem floatDot_two_le {ε δ : ℕ → ℝ} (hε : ∀ k, |ε k| ≤ 1 / 100) (hδ : ∀ k, |δ k| ≤ 1 / 100)
    (hδ0 : δ 0 = 0) :
    |floatDot 0 (fun k => k + 1) (fun k => k + 3) ε δ 2 - 11| ≤ 11 / 49 := by
  obtain ⟨θ, hθ, h⟩ := exists_floatDot_eq (fun k => k + 1) (fun k => k + 3) (n := 2)
    (by norm_num) (by norm_num) hε hδ hδ0
  have h0 := abs_le.1 (hθ 0 (by norm_num))
  have h1 := abs_le.1 (hθ 1 (by norm_num))
  rw [h, sum_range_succ, sum_range_one, abs_le]
  norm_num at h0 h1 ⊢
  constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]

/-- **The scalar product in double precision**, for a thousand terms: the error relative to the sum
of the absolute values is less than `1.2e-13`. -/
theorem floatDot_double (x y : ℕ → ℝ) {ε δ : ℕ → ℝ} (hε : ∀ k, |ε k| ≤ 2⁻¹ ^ 53)
    (hδ : ∀ k, |δ k| ≤ 2⁻¹ ^ 53) (hδ0 : δ 0 = 0) :
    |floatDot 0 x y ε δ 1000 - ∑ i ∈ range 1000, x i * y i| ≤
      12 / 10 ^ 14 * ∑ i ∈ range 1000, |x i * y i| := by
  obtain ⟨θ, hθ, h⟩ := exists_floatDot_eq x y (n := 1000) (by positivity) (by norm_num) hε hδ hδ0
  rw [h, ← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [mul_add, mul_one, add_sub_cancel_left, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right ((hθ i (mem_range.1 hi)).trans (by norm_num)) (abs_nonneg _)

/-! ### Conditioning of a problem -/

/-- **Cancellation**: the relative condition number of `x - 1` at `1001 / 1000` is `1001`, even if
the absolute one is `1`. -/
theorem cancellation : condAbs (fun x : ℝ => x - 1) Set.univ (1001 / 1000) = 1 ∧
    condRel (fun x : ℝ => x - 1) Set.univ (1001 / 1000) = 1001 := by
  have h1 : condAbs (fun x : ℝ => x - 1) Set.univ (1001 / 1000) = 1 := by
    refine le_antisymm ?_ ?_
    · rw [← ENNReal.ofReal_one]
      refine (condAbs_le_iff _ _ _ zero_le_one).2 fun e _ => ?_
      rw [sub_sub_sub_cancel_right, one_mul]
    · have h := enorm_fderiv_le_condAbs (G := fun x : ℝ => x - 1) (d := 1001 / 1000)
        (G' := .id ℝ ℝ) (S := Set.univ) univ_mem ((hasFDerivAt_id _).sub_const 1)
      refine le_trans (le_of_eq ?_) h
      rw [← ofReal_norm, ContinuousLinearMap.norm_id, ENNReal.ofReal_one]
  refine ⟨h1, ?_⟩
  rw [condRel_eq _ _ (by norm_num) (by norm_num), h1, one_mul, ← ofReal_norm, ← ofReal_norm,
    ← ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num [abs_of_pos]

/-- A multiplication is well conditioned: the relative condition number is one. -/
theorem condRel_mul {a d : ℝ} (ha : 0 < a) (hd : 0 < d) :
    condRel (fun x : ℝ => a * x) Set.univ d = 1 := by
  have h1 : condAbs (fun x : ℝ => a * x) Set.univ d = ENNReal.ofReal a := by
    refine le_antisymm ((condAbs_le_iff _ _ _ ha.le).2 fun e _ => ?_) ?_
    · rw [← mul_sub, norm_mul, Real.norm_of_nonneg ha.le]
    · have h := enorm_fderiv_le_condAbs (G := fun x : ℝ => a * x) (d := d)
        (G' := a • .id ℝ ℝ) (S := Set.univ) univ_mem ((hasFDerivAt_id _).const_mul a)
      refine le_trans (le_of_eq ?_) h
      rw [← ofReal_norm, norm_smul, ContinuousLinearMap.norm_id, mul_one,
        Real.norm_of_nonneg ha.le]
  rw [condRel_eq _ _ hd.ne' (by positivity), h1, ← ofReal_norm, ← ofReal_norm,
    Real.norm_of_nonneg hd.le, Real.norm_of_nonneg (by positivity),
    ← ENNReal.ofReal_div_of_pos (by positivity), ← ENNReal.ofReal_mul ha.le]
  rw [show a * (d / (a * d)) = 1 by field_simp, ENNReal.ofReal_one]

/-- **The square root is not Lipschitz at zero**: no constant is enough, its condition number is
not finite. -/
theorem condAbs_sqrt : condAbs Real.sqrt (Set.Ici 0) 0 = ⊤ ∧
    ∀ K, ¬ DependsLipschitzAt Real.sqrt (Set.Ici 0) K 0 := by
  have h (K : ℝ) : ¬ DependsLipschitzAt Real.sqrt (Set.Ici 0) K 0 := fun h => by
    have h1 := h (1 / (|K| + 1) ^ 2) (Set.mem_Ici.2 (by positivity))
    rw [Real.sqrt_zero, sub_zero, sub_zero, Real.sqrt_div zero_le_one, Real.sqrt_one,
      Real.sqrt_sq (by positivity), Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity), mul_one_div, div_le_div_iff₀ (by positivity)
      (by positivity)] at h1
    nlinarith [le_abs_self K, abs_nonneg K]
  refine ⟨?_, h⟩
  by_contra h1
  refine h (condAbs Real.sqrt (Set.Ici 0) 0).toReal
    ((condAbs_le_iff _ _ _ ENNReal.toReal_nonneg).1 ?_)
  rw [ENNReal.ofReal_toReal h1]

/-- The square is Lipschitz at `1` on `[0, 2]`, with the constant `3`. -/
theorem dependsLipschitzAt_sq :
    DependsLipschitzAt (fun x : ℝ => x ^ 2) (Set.Icc 0 2) 3 1 := fun e he => by
  have h1 : e ^ 2 - 1 ^ 2 = (e + 1) * (e - 1) := by ring
  rw [h1, norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [Real.norm_of_nonneg (by linarith [he.1])]
  linarith [he.2]

/-! ### Consistency, stability and convergence -/

/-- **The scheme `u = 1 / (n + 1)` for the equation `u = 0`**: consistent and stable with constant
`1`, then convergent. -/
theorem scheme_convergent :
    let F : ℕ → ℝ → ℝ := fun n u => u - 1 / (n + 1)
    IsConsistent F 0 ∧ IsStable F 1 ∧ IsConvergent F 0 ∧ ¬ IsStronglyConsistent F 0 := by
  intro F
  have h1 : IsConsistent F 0 := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).norm
    rw [norm_zero] at h
    exact h.congr fun n => by simp [F]
  have h2 : IsStable F 1 := fun n u v => by simp [F]
  refine ⟨h1, h2, h2.isConvergent h1, fun h => ?_⟩
  have h3 := h 0
  norm_num [F] at h3

/-- **Consistent but not stable, and not convergent**: the scheme `u / (n + 1) = 0` is satisfied by
the solution, and by `u = 1` with a residual that goes to zero. -/
theorem scheme_not_convergent :
    let F : ℕ → ℝ → ℝ := fun n u => u / (n + 1)
    IsStronglyConsistent F 0 ∧ IsConsistent F 0 ∧ ¬ IsConvergent F 0 ∧ ∀ C, ¬ IsStable F C := by
  intro F
  have h1 : IsStronglyConsistent F 0 := fun n => by simp [F]
  have h2 : ¬ IsConvergent F 0 := fun h => by
    have h3 := h (fun _ => 1) (by
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).norm
      rwa [norm_zero] at h)
    norm_num at h3
  exact ⟨h1, h1.isConsistent, h2, fun C h => h2 (h.isConvergent h1.isConsistent)⟩

/-- A scheme that the solution satisfies, and stable: `2 u = 2 x`. -/
theorem scheme_exact (x : ℝ) :
    let F : ℕ → ℝ → ℝ := fun _ u => 2 * u - 2 * x
    IsStronglyConsistent F (fun _ => x) ∧ IsStable F (1 / 2) ∧ IsConvergent F fun _ => x := by
  intro F
  have h1 : IsStronglyConsistent F (fun _ => x) := fun n => sub_self _
  have h2 : IsStable F (1 / 2) := fun n u v => by
    rw [show F n u - F n v = 2 * (u - v) by simp only [F]; ring, norm_mul, Real.norm_ofNat]
    linarith
  exact ⟨h1, h2, h2.isConvergent h1.isConsistent⟩

/-- **From bounded operators and convergence on a dense set to convergence everywhere.** -/
theorem lax_bounded (b : ℝ) :
    Tendsto (fun n : ℕ => ((1 + 1 / (n + 1) : ℝ) • ContinuousLinearMap.id ℝ ℝ) b) atTop (𝓝 b) := by
  refine (lax_equivalence (fun n : ℕ => (1 + 1 / (n + 1) : ℝ) • ContinuousLinearMap.id ℝ ℝ)
    (.id ℝ ℝ) dense_univ fun d _ => ?_).2 ⟨2, fun n => ?_⟩ b
  · have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1 |>.mul_const d
    rw [add_zero, one_mul] at h
    exact h
  · rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_of_nonneg (by positivity)]
    have h : (1 : ℝ) / (n + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [n.cast_nonneg (α := ℝ)]
    linarith

/-- **Convergence on a dense set is not enough**: on the sequences with finite sum of the squares,
`n x_n` converges to zero if `x` has a finite number of terms, but not for every `x`. -/
theorem lax_unbounded : ¬ ∀ x : lp (fun _ : ℕ => ℝ) 2,
    Tendsto (fun n : ℕ => (n : ℝ) * x n) atTop (𝓝 0) := by
  intro h
  let D : Set (lp (fun _ : ℕ => ℝ) 2) := {x | ∀ᶠ n in atTop, x n = 0}
  have hD : Dense D := fun x => by
    refine mem_closure_of_tendsto (lp.hasSum_single ENNReal.ofNat_ne_top x)
      (Eventually.of_forall fun s => ?_)
    filter_upwards [eventually_gt_atTop (s.sup id)] with n hn
    rw [FunLike.coe_sum, Finset.sum_apply]
    refine sum_eq_zero fun i hi => ?_
    exact lp.single_apply_ne _ _ _ (by
      have := le_sup (f := id) hi
      simp only [id] at this
      omega)
  obtain ⟨C, hC⟩ := (lax_equivalence
    (fun n : ℕ => (n : ℝ) • lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 n) 0 hD fun d hd =>
      tendsto_const_nhds.congr' (by
        filter_upwards [hd] with n hn
        change (0 : ℝ) = n * d n
        rw [hn, mul_zero])).1 h
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have h1 := ((n : ℝ) • lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 n).le_opNorm (lp.single 2 n 1)
  rw [lp.norm_single (by norm_num), norm_one, mul_one] at h1
  have h2 : ((n : ℝ) • lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 n) (lp.single 2 n 1) = n := by
    change (n : ℝ) * (lp.single 2 n (1 : ℝ) : ∀ _ : ℕ, ℝ) n = n
    rw [lp.single_apply_self, mul_one]
  rw [h2, Real.norm_natCast] at h1
  linarith [hC n]

end NumericalAnalysis.Test
