/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FloatingPoint.RandomErrors

/-!
# Random rounding errors: probability of large errors

With rounding errors at most `u` and zero mean given the past, an error of `t * √n * u` after `n`
operations has probability at most `2 * exp (-t ^ 2 / 2)`, while the worst case is `n * u`.

## Main results

* `hasSubgaussianMGF_sum`: inequality of Azuma and Hoeffding.
* `abs_prod_zpow_sub_one_le`: a product of factors `1 + δ` or `1 / (1 + δ)`, with the sum of the
  errors with their signs.
* `IsRandomRounding.measure_prod_gt_le`: the same product with random errors.
* `IsRandomRounding.measure_floatDot_gt_le_exp`: a computed sum of products.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset

namespace NumericalAnalysis

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}

/-- The exponential is below its chord. -/
theorem exp_mul_le_cosh_add {c d : ℝ} (hd : |d| ≤ c) (t : ℝ) :
    Real.exp (t * d) ≤ Real.cosh (t * c) + d * (Real.sinh (t * c) / c) := by
  rcases (abs_nonneg d).trans hd |>.eq_or_lt with rfl | hc
  · simp [abs_nonpos_iff.mp hd]
  obtain ⟨h1, h2⟩ := abs_le.mp hd
  have h3 : Real.exp (((c - d) / (2 * c)) • -(t * c) + ((c + d) / (2 * c)) • (t * c)) ≤
      ((c - d) / (2 * c)) • Real.exp (-(t * c)) + ((c + d) / (2 * c)) • Real.exp (t * c) :=
    convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) (div_nonneg (by linarith) (by linarith))
      (div_nonneg (by linarith) (by linarith)) (by field_simp; ring)
  rw [show ((c - d) / (2 * c)) • -(t * c) + ((c + d) / (2 * c)) • (t * c) = t * d by
    simp only [smul_eq_mul]; field_simp; ring] at h3
  simp only [smul_eq_mul] at h3
  refine h3.trans_eq ?_
  rw [Real.cosh_eq, Real.sinh_eq]
  field_simp
  ring

/-- **Inequality of Azuma and Hoeffding**: a sum of numbers bounded by `c k`, with zero mean given
the past, is sub-Gaussian with constant `∑ c k ^ 2`. -/
theorem hasSubgaussianMGF_sum [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} {D : ℕ → Ω → ℝ}
    {c : ℕ → ℝ} (hD : ∀ k, StronglyMeasurable[ℱ (k + 1)] (D k))
    (hc : ∀ k, ∀ᵐ ω ∂μ, |D k ω| ≤ c k) (h0 : ∀ k, μ[D k | ℱ k] =ᵐ[μ] 0) (n : ℕ) :
    HasSubgaussianMGF (fun ω => ∑ k ∈ range n, D k ω) (∑ k ∈ range n, ‖c k‖₊ ^ 2) μ := by
  have h1 : ∀ n, StronglyMeasurable[ℱ n] (fun ω => ∑ k ∈ range n, D k ω) := fun n =>
    Finset.stronglyMeasurable_fun_sum _ fun k hk =>
      (hD k).mono (ℱ.mono (by have := mem_range.mp hk; omega))
  have h2 : ∀ n t, Integrable (fun ω => Real.exp (t * ∑ k ∈ range n, D k ω)) μ := fun n t => by
    refine integrable_exp_mul_of_mem_Icc (a := -∑ k ∈ range n, c k) (b := ∑ k ∈ range n, c k)
      ((h1 n).mono (ℱ.le n)).measurable.aemeasurable ?_
    filter_upwards [ae_all_iff.mpr hc] with ω h3
    exact abs_le.mp ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => h3 k))
  refine ⟨h2 n, fun t => ?_⟩
  rw [mgf]
  induction n with
  | zero => simp
  | succ n ih =>
    have hk := ℱ.le n
    have hDn := ((hD n).mono (ℱ.le (n + 1))).aestronglyMeasurable (μ := μ)
    have h3 : Integrable (D n) μ :=
      (MemLp.of_bound hDn (c n) (by simpa using hc n) (p := 1)).integrable le_rfl
    set E := fun ω => Real.exp (t * ∑ k ∈ range n, D k ω)
    have hE : StronglyMeasurable[ℱ n] E :=
      Real.continuous_exp.comp_stronglyMeasurable ((h1 n).const_mul t)
    have h4 : Integrable (fun ω => E ω * D n ω) μ := by
      refine ((h2 n t).norm.const_mul (c n)).mono' ((h2 n t).aestronglyMeasurable.mul hDn) ?_
      filter_upwards [hc n] with ω h5
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right h5 (norm_nonneg _)
    have h5 : ∫ ω, E ω * D n ω ∂μ = 0 := by
      rw [← integral_condExp hk]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [condExp_mul_of_stronglyMeasurable_left hE h4 h3, h0 n] with ω h6 h7
      have h8 : μ[fun ω => E ω * D n ω | ℱ n] ω = E ω * μ[D n | ℱ n] ω := h6
      rw [h8, h7]
      simp
    calc ∫ ω, Real.exp (t * ∑ k ∈ range (n + 1), D k ω) ∂μ
        ≤ ∫ ω, (E ω * Real.cosh (t * c n) + E ω * D n ω * (Real.sinh (t * c n) / c n)) ∂μ := by
          refine integral_mono_ae (h2 (n + 1) t) (((h2 n t).mul_const _).add (h4.mul_const _)) ?_
          filter_upwards [hc n] with ω h6
          rw [sum_range_succ, mul_add, Real.exp_add]
          calc _ ≤ E ω * (Real.cosh (t * c n) + D n ω * (Real.sinh (t * c n) / c n)) :=
                mul_le_mul_of_nonneg_left (exp_mul_le_cosh_add h6 t) (Real.exp_pos _).le
            _ = _ := by ring
      _ = Real.cosh (t * c n) * ∫ ω, E ω ∂μ := by
          rw [integral_add ((h2 n t).mul_const _) (h4.mul_const _), integral_mul_const,
            integral_mul_const, h5, zero_mul, add_zero, mul_comm]
      _ ≤ Real.exp ((t * c n) ^ 2 / 2) *
          Real.exp ((∑ k ∈ range n, ‖c k‖₊ ^ 2 : NNReal) * t ^ 2 / 2) :=
          mul_le_mul (Real.cosh_le_exp_half_sq _) ih
            (integral_nonneg fun ω => (Real.exp_pos _).le) (Real.exp_pos _).le
      _ = _ := by
          rw [← Real.exp_add, sum_range_succ]
          push_cast
          rw [Real.norm_eq_abs, sq_abs]
          congr 1
          ring

/-- The logarithm of `1 + d` differs from `d` by at most `u ^ 2 / (2 * (1 - u))`. -/
theorem abs_log_one_add_sub_le {d u : ℝ} (hd : |d| ≤ u) (hu : u < 1) :
    |Real.log (1 + d) - d| ≤ u ^ 2 / (2 * (1 - u)) := by
  obtain ⟨h1, h2⟩ := abs_le.mp hd
  have h3 : 0 < 1 + d := by linarith
  have h4 : d ^ 2 ≤ u ^ 2 := sq_le_sq' h1 h2
  have h5 := Real.log_le_sub_one_of_pos h3
  rw [abs_of_nonpos (by linarith), neg_sub, le_div_iff₀ (by linarith)]
  rcases le_total 0 d with h | h
  · have h6 := Real.le_log_one_add_of_nonneg h
    have h7 : d - Real.log (1 + d) ≤ d ^ 2 / (d + 2) := by
      refine (sub_le_sub_left h6 d).trans_eq ?_
      field_simp
      ring
    have h8 : d ^ 2 / (d + 2) ≤ d ^ 2 / 2 := by gcongr; linarith
    nlinarith
  · -- for `s = 1 + d` it is `y ≤ sinh y` with `y = -log s`
    have h6 : -Real.log (1 + d) ≤ Real.sinh (-Real.log (1 + d)) :=
      Real.self_le_sinh_iff.mpr (by linarith)
    rw [Real.sinh_neg, Real.sinh_log h3] at h6
    have h7 : d - Real.log (1 + d) ≤ d ^ 2 / (2 * (1 + d)) := by
      have h8 : d ^ 2 / (2 * (1 + d)) = d + -((1 + d - (1 + d)⁻¹) / 2) := by field_simp; ring
      rw [h8]
      linarith
    have h8 : d ^ 2 / (2 * (1 + d)) ≤ u ^ 2 / (2 * (1 - u)) := by
      gcongr
      linarith
    have h9 := h7.trans h8
    rwa [le_div_iff₀ (by linarith)] at h9

theorem abs_exp_sub_one_le_exp (z : ℝ) : |Real.exp z - 1| ≤ Real.exp |z| - 1 := by
  rcases le_total 0 z with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (by linarith [Real.add_one_le_exp z])]
  · rw [abs_of_nonpos h, abs_of_nonpos (by linarith [Real.exp_le_one_iff.mpr h])]
    linarith [Real.add_one_le_exp z, Real.add_one_le_exp (-z)]

/-- **A product of factors `1 + δ` or `1 / (1 + δ)`** is near to one when the sum of the `± δ` is
small. -/
theorem abs_prod_zpow_sub_one_le {δ : ℕ → ℝ} {u a : ℝ} {n : ℕ} (hδ : ∀ k < n, |δ k| ≤ u)
    (hu : u < 1) (ρ : ℕ → ℤˣ) (ha : |∑ k ∈ range n, ((ρ k : ℤ) : ℝ) * δ k| ≤ a) :
    |∏ k ∈ range n, (1 + δ k) ^ (ρ k : ℤ) - 1| ≤
      Real.exp (a + n * (u ^ 2 / (2 * (1 - u)))) - 1 := by
  have h1 : ∀ k ∈ range n, 0 < 1 + δ k := fun k hk => by
    linarith [(abs_le.mp (hδ k (mem_range.mp hk))).1]
  have h2 : ∏ k ∈ range n, (1 + δ k) ^ (ρ k : ℤ) =
      Real.exp (∑ k ∈ range n, ((ρ k : ℤ) : ℝ) * Real.log (1 + δ k)) := by
    rw [Real.exp_sum]
    refine prod_congr rfl fun k hk => ?_
    rw [← Real.log_zpow, Real.exp_log (zpow_pos (h1 k hk) _)]
  rw [h2]
  refine (abs_exp_sub_one_le_exp _).trans (sub_le_sub_right (Real.exp_le_exp.mpr ?_) 1)
  have h3 : ∑ k ∈ range n, ((ρ k : ℤ) : ℝ) * Real.log (1 + δ k) =
      ∑ k ∈ range n, ((ρ k : ℤ) : ℝ) * δ k +
        ∑ k ∈ range n, ((ρ k : ℤ) : ℝ) * (Real.log (1 + δ k) - δ k) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun k _ => by ring
  rw [h3]
  refine (abs_add_le _ _).trans (add_le_add ha ((abs_sum_le_sum_abs _ _).trans
    ((sum_le_card_nsmul _ _ (u ^ 2 / (2 * (1 - u))) fun k hk => ?_).trans_eq (by simp))))
  have h4 : |((ρ k : ℤ) : ℝ)| = 1 := by
    rcases Int.units_eq_one_or (ρ k) with h | h <;> simp [h]
  rw [abs_mul, h4, one_mul]
  exact abs_log_one_add_sub_le (hδ k (mem_range.mp hk)) hu

/-- Both the tails of a sub-Gaussian number with constant at most `C`. -/
theorem measure_abs_gt_le [IsFiniteMeasure μ] {X : Ω → ℝ} {c : NNReal}
    (h : HasSubgaussianMGF X c μ) {C t : ℝ} (hc : c ≤ C) (ht : 0 ≤ t) :
    μ.real {ω | t * √C < |X ω|} ≤ 2 * Real.exp (-t ^ 2 / 2) := by
  rcases (c.coe_nonneg.trans hc).eq_or_lt with rfl | hC
  · have h1 : c = 0 := le_antisymm (by exact_mod_cast hc) zero_le
    have h2 : μ {ω | t * √0 < |X ω|} = 0 := by
      rw [h1] at h
      refine measure_eq_zero_iff_ae_notMem.mpr ?_
      filter_upwards [h.ae_eq_zero_of_hasSubgaussianMGF_zero] with ω h3
      simp [h3]
    rw [measureReal_def, h2]
    simpa using (Real.exp_pos _).le
  have h1 : 0 ≤ t * √C := by positivity
  have h2 : ∀ {Y : Ω → ℝ}, HasSubgaussianMGF Y c μ →
      μ.real {ω | t * √C ≤ Y ω} ≤ Real.exp (-t ^ 2 / 2) := fun {Y} hY => by
    have h3 : HasSubgaussianMGF Y C.toNNReal μ :=
      ⟨hY.integrable_exp_mul, fun s => (hY.mgf_le s).trans (Real.exp_le_exp.mpr (by
        rw [Real.coe_toNNReal C hC.le]
        gcongr))⟩
    refine (h3.measure_ge_le h1).trans_eq ?_
    rw [Real.coe_toNNReal C hC.le, mul_pow, Real.sq_sqrt hC.le]
    congr 1
    field_simp
  have h3 : {ω | t * √C < |X ω|} ⊆ {ω | t * √C ≤ X ω} ∪ {ω | t * √C ≤ (-X) ω} := fun ω hω => by
    have h4 : t * √C < |X ω| := hω
    exact (lt_abs.mp h4).imp le_of_lt le_of_lt
  calc _ ≤ μ.real ({ω | t * √C ≤ X ω} ∪ {ω | t * √C ≤ (-X) ω}) := measureReal_mono h3
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := (add_le_add (h2 h) (h2 h.neg)).trans_eq (by ring)

variable {ℱ : Filtration ℕ m0} {δ : ℕ → Ω → ℝ} {c v : ℕ → ℝ}

/-- **Products of factors `1 + δ` or `1 / (1 + δ)` with random errors**: with probability at least
`1 - 2 * exp (-t ^ 2 / 2)` the product differs from one by `t * √n * u`, up to terms of the second
order. -/
theorem IsRandomRounding.measure_prod_gt_le [IsProbabilityMeasure μ]
    (h : IsRandomRounding μ ℱ δ c v) {u : ℝ} (hc : ∀ k, c k ≤ u) (hu : u < 1) (ρ : ℕ → ℤˣ) (n : ℕ)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | Real.exp (t * √(n * u ^ 2) + n * (u ^ 2 / (2 * (1 - u)))) - 1 <
      |∏ k ∈ range n, (1 + δ k ω) ^ (ρ k : ℤ) - 1|} ≤ 2 * Real.exp (-t ^ 2 / 2) := by
  have h1 : ∀ᵐ ω ∂μ, ∀ k, |δ k ω| ≤ u :=
    ae_all_iff.mpr fun k => (h.bound k).mono fun ω h2 => h2.trans (hc k)
  have hρ : ∀ k, |((ρ k : ℤ) : ℝ)| = 1 := fun k => by
    rcases Int.units_eq_one_or (ρ k) with h | h <;> simp [h]
  have h2 := hasSubgaussianMGF_sum (μ := μ) (ℱ := ℱ) (D := fun k ω => ((ρ k : ℤ) : ℝ) * δ k ω)
    (c := fun _ => u) (fun k => (h.stronglyMeasurable k).const_mul _)
    (fun k => h1.mono fun ω h3 => by rw [abs_mul, hρ, one_mul]; exact h3 k)
    (fun k => (h.condExp_mul_eq_zero k stronglyMeasurable_const (memLp_const _)).2) n
  refine le_trans ?_ (measure_abs_gt_le h2 (C := n * u ^ 2) (by simp) ht)
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [h1] with ω h3 h4
  by_contra h5
  exact (not_lt.mpr (abs_prod_zpow_sub_one_le (fun k _ => h3 k) hu ρ (not_lt.mp h5))) h4

/-- **Sum of products with random errors**: with probability at least `1 - 2 * exp (-t ^ 2 / 2)` the
error is at most `t * √(n + 1) * u * (1 + u) ^ n` times the sum of the absolute values. -/
theorem IsRandomRounding.measure_floatDot_gt_le_exp [IsProbabilityMeasure μ]
    (h : IsRandomRounding μ ℱ δ c v) {u : ℝ} (hc : ∀ k, c k ≤ u) (s₀ : ℝ) (x y : ℕ → ℝ) (n : ℕ)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t * √((n + 1) * (u * (1 + u) ^ n * (|s₀| + ∑ i ∈ range n, |x i * y i|)) ^ 2) <
      |floatDot s₀ x y (fun k => δ (2 * k) ω) (fun k => δ (2 * k + 1) ω) n -
        (s₀ + ∑ i ∈ range n, x i * y i)|} ≤ 2 * Real.exp (-t ^ 2 / 2) := by
  have h1 : ∀ᵐ ω ∂μ, ∀ k, |δ k ω| ≤ u :=
    ae_all_iff.mpr fun k => (h.bound k).mono fun ω h2 => h2.trans (hc k)
  obtain ⟨ω₀, hω₀⟩ := h1.exists
  have hu : 0 ≤ u := (abs_nonneg _).trans (hω₀ 0)
  have h2 := isRandomRounding_of_abs_le h.stronglyMeasurable (ae_all_iff.mp h1) h.condExp_eq_zero
  let S : ℕ → Ω → ℝ := fun k ω => floatDot s₀ x y (fun i => δ (2 * i) ω)
    (fun i => δ (2 * i + 1) ω) k
  let q : ℕ → ℝ := fun k => x k * y k
  let σ : ℕ → ℝ := fun k => |s₀| + ∑ i ∈ range k, |q i|
  -- the number that is rounded by the operation `j`
  let W : ℕ → Ω → ℝ := fun j ω => if Even j then q (j / 2) else S (j / 2) ω + q (j / 2) *
    (1 + δ (j - 1) ω)
  let C : ℕ → ℝ := fun j => if Even j then |q (j / 2)| else (1 + u) ^ (j / 2 + 1) * σ (j / 2 + 1)
  have hS : ∀ k, StronglyMeasurable[ℱ (2 * k)] (S k) ∧ MemLp (S k) 2 μ := fun k => by
    obtain ⟨h3, h4, -⟩ := h2.integral_floatDot (w := u) (u := u) (fun _ => (abs_of_nonneg hu).le)
      (fun _ => (abs_of_nonneg hu).le) s₀ x y k
    exact ⟨h3, h4⟩
  have hE : ∀ k, W (2 * k) = fun _ => q k := fun k => by funext ω; simp [W]
  have hO : ∀ k, W (2 * k + 1) = fun ω => S k ω + q k * (1 + δ (2 * k) ω) := fun k => by
    funext ω
    simp [W, show (2 * k + 1) / 2 = k by omega]
  have hW : ∀ j, StronglyMeasurable[ℱ j] (W j) ∧ MemLp (W j) 2 μ := fun j => by
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' j
    · rw [hE]
      exact ⟨stronglyMeasurable_const, memLp_const _⟩
    · rw [hO]
      have h3 := h.stronglyMeasurable (2 * k)
      refine ⟨((hS k).1.mono (ℱ.mono (by omega))).add
          ((stronglyMeasurable_const.add h3).const_mul _),
        (hS k).2.add (((memLp_const 1).add (MemLp.of_bound
          (h3.mono (ℱ.le _)).aestronglyMeasurable u ?_)).const_mul _)⟩
      exact h1.mono fun ω h4 => h4 (2 * k)
  have hCE : ∀ k, C (2 * k) = |q k| := fun k => by simp [C]
  have hCO : ∀ k, C (2 * k + 1) = (1 + u) ^ (k + 1) * σ (k + 1) := fun k => by
    simp [C, show (2 * k + 1) / 2 = k by omega]
  have hσ : ∀ k, σ (k + 1) = σ k + |q k| := fun k => by simp only [σ, sum_range_succ, add_assoc]
  have hσ0 : ∀ k, 0 ≤ σ k := fun k => by positivity
  have hWC : ∀ᵐ ω ∂μ, ∀ j, |W j ω| ≤ C j := by
    filter_upwards [h1] with ω h3
    have h4 : ∀ i, |1 + δ i ω| ≤ 1 + u := fun i =>
      (abs_add_le _ _).trans (by rw [abs_one]; exact add_le_add le_rfl (h3 i))
    have h5 : ∀ k, |S k ω| ≤ (1 + u) ^ (k + 1) * σ k →
        |S k ω + q k * (1 + δ (2 * k) ω)| ≤ (1 + u) ^ (k + 1) * σ (k + 1) := fun k h6 => by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, hσ, mul_add, mul_comm |q k|]
      refine add_le_add h6 (mul_le_mul_of_nonneg_right ((h4 _).trans ?_) (abs_nonneg _))
      exact le_self_pow₀ (by linarith) k.succ_ne_zero
    have h6 : ∀ k, |S k ω| ≤ (1 + u) ^ (k + 1) * σ k := fun k => by
      induction k with
      | zero =>
        simp only [S, floatDot, σ, range_zero, sum_empty, add_zero, zero_add, pow_one]
        nlinarith [abs_nonneg s₀]
      | succ k ih =>
        have h7 : S (k + 1) ω = (S k ω + q k * (1 + δ (2 * k) ω)) * (1 + δ (2 * k + 1) ω) := rfl
        rw [h7, abs_mul, show (1 + u) ^ (k + 1 + 1) * σ (k + 1) =
          (1 + u) ^ (k + 1) * σ (k + 1) * (1 + u) by ring]
        exact mul_le_mul (h5 k ih) (h4 _) (abs_nonneg _) (by have := hσ0 (k + 1); positivity)
    intro j
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' j
    · rw [hE, hCE]
    · rw [hO, hCO]
      exact h5 k (h6 k)
  have hsum : ∀ ω, ∑ j ∈ range (2 * n), W j ω * δ j ω =
      S n ω - (s₀ + ∑ i ∈ range n, x i * y i) := fun ω => by
    clear_value C
    induction n with
    | zero => simp [S, floatDot]
    | succ n ih =>
      have h7 : S (n + 1) ω = (S n ω + q n * (1 + δ (2 * n) ω)) * (1 + δ (2 * n + 1) ω) := rfl
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih, hE, hO, h7,
        sum_range_succ (fun i => x i * y i)]
      simp only [q]
      ring
  have h3 := hasSubgaussianMGF_sum (μ := μ) (ℱ := ℱ) (D := fun j ω => W j ω * δ j ω)
    (c := fun j => C j * u)
    (fun j => ((hW j).1.mono (ℱ.mono j.le_succ)).mul (h.stronglyMeasurable j))
    (fun j => by
      filter_upwards [h1, hWC] with ω h4 h5
      rw [abs_mul]
      exact mul_le_mul (h5 j) (h4 j) (abs_nonneg _) ((abs_nonneg _).trans (h5 j)))
    (fun j => (h.condExp_mul_eq_zero j (hW j).1 (hW j).2).2) (2 * n)
  simp only [hsum] at h3
  refine measure_abs_gt_le h3 ?_ ht
  have h4 : ∀ (f : ℕ → ℝ) (n : ℕ), ∑ j ∈ range (2 * n), f j =
      ∑ k ∈ range n, f (2 * k) + ∑ k ∈ range n, f (2 * k + 1) := fun f n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
        sum_range_succ, sum_range_succ]
      ring
  have hσm : ∀ k < n, σ (k + 1) ≤ σ n := fun k hk => add_le_add le_rfl
    (sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ => abs_nonneg _)
  have hpow : 1 ≤ (1 + u) ^ n := one_le_pow₀ (by linarith)
  have h5 : ∑ k ∈ range n, (|q k| * u) ^ 2 ≤ (u * (1 + u) ^ n * σ n) ^ 2 := by
    refine (sum_sq_le_sq_sum_of_nonneg fun k _ => by positivity).trans
      (pow_le_pow_left₀ (sum_nonneg fun k _ => by positivity) ?_ 2)
    rw [← sum_mul, mul_comm, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hu
    have h6 : ∑ k ∈ range n, |q k| ≤ σ n := le_add_of_nonneg_left (abs_nonneg _)
    exact h6.trans (le_mul_of_one_le_left (hσ0 n) hpow)
  have h6 : ∑ k ∈ range n, ((1 + u) ^ (k + 1) * σ (k + 1) * u) ^ 2 ≤
      n * (u * (1 + u) ^ n * σ n) ^ 2 := by
    refine (sum_le_card_nsmul _ _ ((u * (1 + u) ^ n * σ n) ^ 2) fun k hk => ?_).trans_eq (by simp)
    have h7 := mem_range.mp hk
    refine pow_le_pow_left₀ (by have := hσ0 (k + 1); positivity) ?_ 2
    rw [mul_comm _ u, ← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) h7) hu)
      (hσm k h7) (hσ0 _) (by positivity)
  push_cast
  simp only [Real.norm_eq_abs, sq_abs]
  rw [h4]
  simp only [hCE, hCO]
  linarith

end NumericalAnalysis
