/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import Mathlib.Probability.Independence.InfinitePi
public import NumericalAnalysis.FloatingPoint.StochasticRounding
public import NumericalAnalysisTest.Rounding

/-!
# Random rounding errors with numbers

Independent uniform random numbers and random signs on a product space, for which the bounds of mean
and variance are attained; stochastic rounding with few digits, and in half precision.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset

namespace NumericalAnalysis.Test

/-! ### Independent random numbers -/

/-- The law of independent uniform random numbers in `[0, 1)`. -/
noncomputable def uniforms : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ => volume.restrict (Set.Ico 0 1)

instance : IsProbabilityMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) := ⟨by simp⟩

instance : IsProbabilityMeasure uniforms :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))

/-- **The hypotheses on the random numbers can be satisfied.** -/
theorem uniforms_spec : (∀ k, Measurable fun ω : ℕ → ℝ => ω k) ∧
    (∀ k, uniforms.map (fun ω => ω k) = volume.restrict (Set.Ico 0 1)) ∧
    iIndepFun (fun k (ω : ℕ → ℝ) => ω k) uniforms :=
  ⟨fun k => measurable_pi_apply k, fun k => Measure.infinitePi_map_eval _ k,
    iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id⟩

/-- Random signs: `u` or `-u`, with the same probability. -/
noncomputable def signs (u : ℝ) (k : ℕ) (ω : ℕ → ℝ) : ℝ := if ω k < 1 / 2 then u else -u

theorem measurable_signs (u : ℝ) (k : ℕ) : Measurable (signs u k) :=
  Measurable.ite (measurableSet_lt (measurable_pi_apply k) measurable_const) measurable_const
    measurable_const

theorem signs_spec (u : ℝ) : iIndepFun (signs u) uniforms ∧ (∀ k ω, |signs u k ω| = |u|) ∧
    (∀ k ω, signs u k ω ^ 2 = u ^ 2) ∧ ∀ k, ∫ ω, signs u k ω ∂uniforms = 0 := by
  have h1 : Measurable fun x : ℝ => if x < 1 / 2 then u else -u :=
    Measurable.ite measurableSet_Iio measurable_const measurable_const
  refine ⟨iIndepFun_infinitePi (X := fun _ x => if x < 1 / 2 then u else -u) fun _ => h1,
    fun k ω => ?_, fun k ω => ?_, fun k => ?_⟩
  · unfold signs
    split_ifs <;> simp
  · unfold signs
    split_ifs <;> ring
  · have h2 := integral_map (μ := uniforms) (φ := fun ω : ℕ → ℝ => ω k)
      (measurable_pi_apply k).aemeasurable h1.aestronglyMeasurable
    rw [uniforms_spec.2.1 k] at h2
    refine h2.symm.trans ?_
    have h3 : (fun x : ℝ => if x < 1 / 2 then u else -u) =
        fun x => (Set.Iio (1 / 2)).indicator (fun _ => 2 * u) x - u := by
      funext x
      simp only [Set.indicator, Set.mem_Iio]
      split_ifs <;> ring
    have h4 : Set.Ico (0 : ℝ) 1 ∩ Set.Iio (1 / 2) = Set.Ico 0 (1 / 2) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_Iio]
      constructor
      · exact fun h => ⟨h.1.1, h.2⟩
      · exact fun h => ⟨⟨h.1, h.2.trans (by norm_num)⟩, h.2⟩
    rw [h3, integral_sub ((integrable_const _).indicator measurableSet_Iio) (integrable_const _),
      setIntegral_indicator measurableSet_Iio, h4]
    simp

theorem signs_isRandomRounding (u : ℝ) :
    IsRandomRounding uniforms (history (signs u) (measurable_signs u)) (signs u) (fun _ => |u|)
      (fun _ => |u|) :=
  isRandomRounding_of_iIndepFun (measurable_signs u)
    (fun k => .of_forall fun ω => ((signs_spec u).2.1 k ω).le) (signs_spec u).1 (signs_spec u).2.2.2

theorem memLp_signs (u : ℝ) (k : ℕ) : MemLp (signs u k) 2 uniforms :=
  MemLp.of_bound (measurable_signs u k).aestronglyMeasurable |u|
    (.of_forall fun ω => ((signs_spec u).2.1 k ω).le)

/-- At the beginning nothing is known, and the past is the natural filtration. -/
theorem history_values (u : ℝ) (k : ℕ) :
    history (signs u) (measurable_signs u) 0 = (⊥ : MeasurableSpace (ℕ → ℝ)) ∧
      history (signs u) (measurable_signs u) (k + 1) =
        Filtration.natural (signs u) (fun j => (measurable_signs u j).stronglyMeasurable) k := by
  constructor
  · simp [history]
  · change ⨆ j ∈ Set.Iio (k + 1), _ = ⨆ j ≤ k, _
    simp only [Set.mem_Iio, Nat.lt_succ_iff]

/-- Errors with a mean different from zero are not allowed. -/
theorem not_isRandomRounding_one (ℱ : Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (ℕ → ℝ)))
    (c v : ℕ → ℝ) : ¬ IsRandomRounding uniforms ℱ (fun _ _ => 1) c v := fun h => by
  have h1 := h.condExp_eq_zero 0
  rw [condExp_const (ℱ.le 0)] at h1
  obtain ⟨ω, h2⟩ := h1.exists
  exact one_ne_zero h2

/-! ### Mean and variance -/

/-- Two independent errors: the squares are added. -/
theorem integral_two_signs (u v : ℝ) :
    ∫ ω, (signs u 0 ω + v * signs 1 1 ω) ^ 2 ∂uniforms = u ^ 2 + v ^ 2 := by
  have h1 := signs_isRandomRounding 1
  have h2 : StronglyMeasurable[history (signs 1) (measurable_signs 1) 1] (signs u 0) := by
    have h3 : signs u 0 = fun ω => u * signs 1 0 ω := by
      funext ω
      unfold signs
      split_ifs <;> ring
    rw [h3]
    exact ((measurable_history _ zero_lt_one).const_mul u).stronglyMeasurable
  obtain ⟨h3, h4⟩ := h1.condExp_mul_eq_zero 1 (stronglyMeasurable_const (b := v)) (memLp_const v)
  have h5 := integral_norm_add_sq ((history (signs 1) (measurable_signs 1)).le 1) h2
    (memLp_signs u 0) h3 h4
  simpa [mul_pow, (signs_spec _).2.2.1] using h5

/-- A one-step scheme in which the error of each step is a random sign. -/
theorem signs_scheme (u : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) {Y : ℕ → (ℕ → ℝ) → ℝ} (h0 : Y 0 = 0)
    (hY : ∀ k ω, Y (k + 1) ω = ρ * Y k ω + signs u k ω) (n : ℕ) :
    ∫ ω, Y n ω ^ 2 ∂uniforms ≤ ∑ k ∈ range n, (ρ ^ 2) ^ (n - 1 - k) * u ^ 2 := by
  have h1 := integral_norm_sub_sq_le (μ := uniforms) (history (signs u) (measurable_signs u))
    (Ψ := fun _ x => ρ * x) (ρ := ρ) (y := 0) (Y := Y) (η := signs u)
    (fun _ x y => by rw [← mul_sub, norm_mul, Real.norm_of_nonneg hρ]) (by simp) hY
    (by rw [h0]; exact stronglyMeasurable_const) (by rw [h0]; exact memLp_const _)
    (fun k => (measurable_history _ k.lt_succ_self).stronglyMeasurable) (memLp_signs u)
    (signs_isRandomRounding u).condExp_eq_zero n
  simpa [(signs_spec u).2.2.1, h0] using h1

/-- **A random walk**: the sum of `n` errors `± u` can be `n * u`, but the mean of its square is at
most `n * u ^ 2`. -/
theorem random_walk (u : ℝ) (n : ℕ) :
    ∫ ω, (∑ k ∈ range n, signs u k ω) ^ 2 ∂uniforms ≤ n * u ^ 2 := by
  refine (signs_scheme u zero_le_one (Y := fun n ω => ∑ k ∈ range n, signs u k ω) (by ext; simp)
    (fun k ω => by rw [sum_range_succ, one_mul]) n).trans_eq ?_
  simp

/-- With a contraction the errors do not grow with the number of steps. -/
theorem random_contraction (u : ℝ) {Y : ℕ → (ℕ → ℝ) → ℝ} (h0 : Y 0 = 0)
    (hY : ∀ k ω, Y (k + 1) ω = 1 / 2 * Y k ω + signs u k ω) (n : ℕ) :
    ∫ ω, Y n ω ^ 2 ∂uniforms ≤ 4 / 3 * u ^ 2 := by
  refine (signs_scheme u (by norm_num) h0 hY n).trans ?_
  rw [← sum_mul, sum_range_reflect (fun k => ((1 / 2 : ℝ) ^ 2) ^ k) n]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg u)
  rw [geom_sum_eq (by norm_num), div_le_iff_of_neg (by norm_num)]
  have h1 : (0 : ℝ) ≤ ((1 / 2) ^ 2) ^ n := by positivity
  linarith

/-- **The bound of the variance is attained**: one product and one sum, with errors `± u`. -/
theorem variance_attained (u : ℝ) :
    let S := fun ω => floatDot 0 1 1 (fun k => signs u (2 * k) ω) (fun k => signs u (2 * k + 1) ω) 1
    ∫ ω, S ω ∂uniforms = 1 ∧
      ∫ ω, (S ω - 1) ^ 2 ∂uniforms = (1 + u ^ 2) * (1 + u ^ 2) ^ 1 - 1 ∧
      ∫ ω, (S ω - 1) ^ 2 ∂uniforms ≤ (1 + u ^ 2) * (1 + u ^ 2) ^ 1 - 1 := by
  intro S
  obtain ⟨-, h1, h2, h3⟩ := (signs_isRandomRounding u).integral_floatDot (u := |u|) (w := |u|)
    (fun _ => (abs_abs u).le) (fun _ => (abs_abs u).le) 0 1 1 1
  simp only [range_one, sum_singleton, Pi.one_apply, mul_one, zero_add, abs_zero, abs_one, one_pow,
    sq_abs] at h2 h3
  refine ⟨h2, ?_, h3⟩
  have h4 : ∀ k, Integrable (signs u k) uniforms := fun k => (memLp_signs u k).integrable one_le_two
  have h5 : ∫ ω, signs u 0 ω * signs u 1 ω ∂uniforms = 0 := by
    rw [((signs_spec u).1.indepFun zero_ne_one).integral_fun_mul_eq_mul_integral
      (measurable_signs u 0).aestronglyMeasurable (measurable_signs u 1).aestronglyMeasurable,
      (signs_spec u).2.2.2 0, zero_mul]
  have h6 : Integrable (fun ω => signs u 0 ω * signs u 1 ω) uniforms :=
    (memLp_signs u 0).integrable_mul (memLp_signs u 1)
  have h7 : ∀ ω, (S ω - 1) ^ 2 = ((1 + u ^ 2) ^ 2 - 1) + (2 * u ^ 2 * signs u 0 ω +
      (2 * u ^ 2 * signs u 1 ω + 2 * (signs u 0 ω * signs u 1 ω))) := fun ω => by
    have h8 := (signs_spec u).2.2.1 0 ω
    have h9 := (signs_spec u).2.2.1 1 ω
    simp only [S, floatDot, Pi.one_apply, mul_zero, zero_add, mul_one, one_mul]
    linear_combination (1 + signs u 1 ω) ^ 2 * h8 + (1 + u ^ 2 + 2 * signs u 0 ω) * h9
  have h10 : Integrable (fun ω => 2 * u ^ 2 * signs u 1 ω + 2 * (signs u 0 ω * signs u 1 ω))
      uniforms := ((h4 1).const_mul _).add (h6.const_mul 2)
  have h11 : Integrable (fun ω => 2 * u ^ 2 * signs u 0 ω + (2 * u ^ 2 * signs u 1 ω +
      2 * (signs u 0 ω * signs u 1 ω))) uniforms := ((h4 0).const_mul _).add h10
  simp only [h7]
  rw [integral_add (integrable_const _) h11,
    integral_add ((h4 0).const_mul _) h10, integral_add ((h4 1).const_mul _) (h6.const_mul 2),
    integral_const_mul, integral_const_mul, integral_const_mul, h5, (signs_spec u).2.2.2,
    (signs_spec u).2.2.2]
  simp
  ring

/-- **One thousand products in half precision**, with roundoff unit `2 ^ (-11)`: the bound for the
worst case is almost one half, but an error of one tenth has probability less than `1 / 40`. -/
theorem dot_half_precision (x y : ℕ → ℝ) (h : ∑ i ∈ range 1000, |x i * y i| = 1) :
    uniforms.real {ω | 1 / 10 ≤ |floatDot 0 x y (fun k => signs (2⁻¹ ^ 11) (2 * k) ω)
      (fun k => signs (2⁻¹ ^ 11) (2 * k + 1) ω) 1000 - (0 + ∑ i ∈ range 1000, x i * y i)|} ≤
      1 / 40 := by
  refine ((signs_isRandomRounding (2⁻¹ ^ 11)).measure_floatDot_ge_le (u := 2⁻¹ ^ 11)
    (w := 2⁻¹ ^ 11) (fun _ => by norm_num [abs_of_pos]) (fun _ => by norm_num [abs_of_pos]) 0 x y
      1000 (by norm_num)).trans ?_
  rw [h, show 1000 = 250 * 4 by norm_num, pow_mul]
  norm_num

/-- One product and one sum, with errors `± 1 / 10`: an error of `1 / 2` never happens, and the
bound of its probability is less than one tenth. -/
theorem one_product_tail : uniforms.real {ω | 1 / 2 ≤ |floatDot 0 1 1
    (fun k => signs (1 / 10) (2 * k) ω) (fun k => signs (1 / 10) (2 * k + 1) ω) 1 -
      (0 + ∑ i ∈ range 1, (1 : ℕ → ℝ) i * (1 : ℕ → ℝ) i)|} ≤ 1 / 10 := by
  refine ((signs_isRandomRounding (1 / 10)).measure_floatDot_ge_le (u := 1 / 10) (w := 1 / 10)
    (fun _ => by norm_num [abs_of_pos]) (fun _ => by norm_num [abs_of_pos]) 0 1 1 1
      (by norm_num)).trans ?_
  norm_num

/-! ### Probability of large errors -/

/-- The logarithm of two is at most `3 / 4`, and the one of `1.1` at least `0.1 - 1 / 180`. -/
theorem log_bounds : Real.log 2 ≤ 3 / 4 ∧ 1 / 10 - 1 / 180 ≤ Real.log (11 / 10) := by
  have h1 := abs_log_one_add_sub_le (d := -1 / 2) (u := 1 / 2) (by norm_num [abs_of_pos])
    (by norm_num)
  have h2 := abs_log_one_add_sub_le (d := 1 / 10) (u := 1 / 10) (by norm_num [abs_of_pos])
    (by norm_num)
  rw [show (1 : ℝ) + -1 / 2 = 2⁻¹ by norm_num, Real.log_inv] at h1
  norm_num at h1 h2
  constructor <;> linarith [(abs_le.mp h1).1, (abs_le.mp h2).1]

/-- The quotient `(1 + 1 / 2) / (1 - 1 / 2) = 3`, and the bound for two errors `± 1 / 2`. -/
theorem quotient_le : (3 : ℝ) - 1 ≤ Real.exp (3 / 2) - 1 := by
  have h := abs_prod_zpow_sub_one_le (δ := fun k => if k = 0 then 1 / 2 else -1 / 2) (u := 1 / 2)
    (n := 2) (a := 1) (fun k _ => by split_ifs <;> norm_num [abs_of_pos]) (by norm_num)
    (fun k => if k = 0 then 1 else -1) (by norm_num [sum_range_succ])
  norm_num [prod_range_succ] at h
  linarith

/-- The chord is above the exponential, and it is equal at the end. -/
theorem exp_bounds (t : ℝ) : Real.exp (t * 1) ≤ Real.cosh (t * 2) + 1 * (Real.sinh (t * 2) / 2) ∧
    Real.exp (t * 1) = Real.cosh (t * 1) + 1 * (Real.sinh (t * 1) / 1) ∧
      |Real.exp (-1) - 1| ≤ Real.exp 1 - 1 := by
  refine ⟨exp_mul_le_cosh_add (by norm_num) t, ?_, ?_⟩
  · rw [div_one, one_mul, Real.cosh_add_sinh]
  · simpa using abs_exp_sub_one_le_exp (-1)

/-- **Products of one thousand factors `1 + δ` in half precision**: in the worst case the distance
from one is more than `3 / 5`, but more than `1 / 20` has probability at most
`2 * exp (-9 / 2) < 1 / 40`. The same if some factors are at the denominator. -/
theorem product_half_precision (ρ : ℕ → ℤˣ) : (3 / 5 : ℝ) < (1 + 2⁻¹ ^ 11) ^ 1000 - 1 ∧
    uniforms.real {ω | 1 / 20 < |∏ k ∈ range 1000, (1 + signs (2⁻¹ ^ 11) k ω) ^ (ρ k : ℤ) - 1|} ≤
      2 * Real.exp (-3 ^ 2 / 2) := by
  refine ⟨by rw [show 1000 = 250 * 4 by norm_num, pow_mul]; norm_num,
    le_trans (measureReal_mono fun ω h => ?_)
    ((signs_isRandomRounding (2⁻¹ ^ 11)).measure_prod_gt_le (u := 2⁻¹ ^ 11)
      (fun _ => by norm_num [abs_of_pos]) (by norm_num) ρ 1000 (t := 3) (by norm_num))⟩
  have h0 : 1 / 20 < |∏ k ∈ range 1000, (1 + signs (2⁻¹ ^ 11) k ω) ^ (ρ k : ℤ) - 1| := h
  refine lt_of_le_of_lt ?_ h0
  have h1 : √((1000 : ℕ) * (2⁻¹ ^ 11) ^ 2) ≤ (1 / 64 : ℝ) := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have h2 : 3 * √((1000 : ℕ) * (2⁻¹ ^ 11) ^ 2) +
      (1000 : ℕ) * ((2⁻¹ ^ 11) ^ 2 / (2 * (1 - 2⁻¹ ^ 11))) ≤ (47 / 1000 + 3 / 10000 : ℝ) := by
    norm_num at h1 ⊢
    linarith
  have h3 := Real.add_one_le_exp (-(47 / 1000 + 3 / 10000 : ℝ))
  have h4 := Real.exp_le_exp.mpr h2
  have h5 : Real.exp (47 / 1000 + 3 / 10000) * Real.exp (-(47 / 1000 + 3 / 10000)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  nlinarith [Real.exp_pos (47 / 1000 + 3 / 10000)]

/-- **One million factors in single precision**: the distance from one can be more than `1 / 20`,
but more than `1 / 4000` has probability at most `2 * exp (-8)`. -/
theorem product_single_precision : (1 / 20 : ℝ) < (1 + 2⁻¹ ^ 24) ^ 1000000 - 1 ∧
    uniforms.real {ω | 1 / 4000 < |∏ k ∈ range 1000000, (1 + signs (2⁻¹ ^ 24) k ω) ^
      (((fun _ => 1 : ℕ → ℤˣ) k : ℤˣ) : ℤ) - 1|} ≤ 2 * Real.exp (-4 ^ 2 / 2) := by
  constructor
  · have h := one_add_mul_le_pow (a := (2⁻¹ ^ 24 : ℝ)) (by norm_num) 1000000
    have h1 : (1 / 20 : ℝ) < (1000000 : ℕ) * 2⁻¹ ^ 24 := by norm_num
    generalize (1 + 2⁻¹ ^ 24 : ℝ) ^ 1000000 = z at *
    linarith
  refine le_trans (measureReal_mono fun ω h => ?_)
    ((signs_isRandomRounding (2⁻¹ ^ 24)).measure_prod_gt_le (u := 2⁻¹ ^ 24)
      (fun _ => by norm_num [abs_of_pos]) (by norm_num) (fun _ => 1) 1000000 (t := 4) (by norm_num))
  have h0 : 1 / 4000 < |∏ k ∈ range 1000000, (1 + signs (2⁻¹ ^ 24) k ω) ^
      (((fun _ => 1 : ℕ → ℤˣ) k : ℤˣ) : ℤ) - 1| := h
  refine lt_of_le_of_lt ?_ h0
  have h1 : √(((1000000 : ℕ) : ℝ) * (2⁻¹ ^ 24) ^ 2) = 1000 * 2⁻¹ ^ 24 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    norm_num
  have h2 : 4 * √(((1000000 : ℕ) : ℝ) * (2⁻¹ ^ 24) ^ 2) +
      (1000000 : ℕ) * ((2⁻¹ ^ 24) ^ 2 / (2 * (1 - 2⁻¹ ^ 24))) ≤ (1 / 4001 : ℝ) := by
    rw [h1]
    norm_num
  have h3 := Real.add_one_le_exp (-(1 / 4001 : ℝ))
  have h4 := Real.exp_le_exp.mpr h2
  have h5 : Real.exp (1 / 4001) * Real.exp (-(1 / 4001)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  nlinarith [Real.exp_pos (1 / 4001)]

/-- One hundred products in half precision, with errors `± u`: more than `1 / 60` of the sum of the
absolute values has probability at most `2 * exp (-9 / 2)`. -/
theorem dot_half_precision_exp (x y : ℕ → ℝ) (h : ∑ i ∈ range 100, |x i * y i| = 1) :
    uniforms.real {ω | 1 / 60 < |floatDot 0 x y (fun k => signs (2⁻¹ ^ 11) (2 * k) ω)
      (fun k => signs (2⁻¹ ^ 11) (2 * k + 1) ω) 100 - (0 + ∑ i ∈ range 100, x i * y i)|} ≤
      2 * Real.exp (-3 ^ 2 / 2) := by
  refine le_trans (measureReal_mono fun ω h5 => ?_)
    ((signs_isRandomRounding (2⁻¹ ^ 11)).measure_floatDot_gt_le_exp (u := 2⁻¹ ^ 11)
      (fun _ => by norm_num [abs_of_pos]) 0 x y 100 (t := 3) (by norm_num))
  have h6 : 1 / 60 < |floatDot 0 x y (fun k => signs (2⁻¹ ^ 11) (2 * k) ω)
    (fun k => signs (2⁻¹ ^ 11) (2 * k + 1) ω) 100 - (0 + ∑ i ∈ range 100, x i * y i)| := h5
  refine lt_of_le_of_lt ?_ h6
  rw [h]
  refine le_trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr
    ⟨(by norm_num : (0 : ℝ) ≤ 1 / 180), ?_⟩) (by norm_num)) (by norm_num)
  norm_num

/-- The sum of signs: the probability of more than `3 * √n * u` is at most `2 * exp (-9 / 2)`. -/
theorem random_walk_tail (u : ℝ) (n : ℕ) :
    uniforms.real {ω | 3 * √(n * u ^ 2) < |∑ k ∈ range n, signs u k ω|} ≤
      2 * Real.exp (-3 ^ 2 / 2) :=
  measure_abs_gt_le (hasSubgaussianMGF_sum (c := fun _ => |u|)
    (signs_isRandomRounding u).stronglyMeasurable (signs_isRandomRounding u).bound
      (signs_isRandomRounding u).condExp_eq_zero n) (by simp) (by norm_num)

/-! ### Stochastic rounding -/

/-- `0.37` with one digit becomes `0.3` or `0.4`, and `-0.37` becomes `-0.4` or `-0.3`. -/
theorem stochastic_one_digit {u : ℝ} (hu : u ∈ Set.Ico 0 1) :
    stochasticRound 10 1 u (37 / 100) = (if 3 / 10 ≤ u then 4 / 10 else 3 / 10) ∧
      stochasticRound 10 1 u (-37 / 100) = if 7 / 10 ≤ u then -3 / 10 else -4 / 10 := by
  have h1 : Int.log 10 |(37 / 100 : ℝ)| = -1 := by
    rw [abs_of_pos (by norm_num), log_eq (k := -1) (by norm_num) (by norm_num) (by norm_num)]
  have h2 : Int.log 10 |(-37 / 100 : ℝ)| = -1 := by rw [neg_div, abs_neg, h1]
  have h3 : Int.fract (37 / 10 : ℝ) = 7 / 10 := Int.fract_eq_iff.mpr
    ⟨by norm_num, by norm_num, 3, by norm_num⟩
  have h4 : Int.fract (-(37 / 10) : ℝ) = 3 / 10 := Int.fract_eq_iff.mpr
    ⟨by norm_num, by norm_num, -4, by norm_num⟩
  have h5 : ⌊(37 / 10 : ℝ)⌋ = 3 := by norm_num
  have h6 : ⌊(-(37 / 10) : ℝ)⌋ = -4 := by norm_num
  have h7 : (37 / 100 : ℝ) / ((10 : ℕ) : ℝ) ^ (-1 + 1 - ((1 : ℕ) : ℤ)) = 37 / 10 := by norm_num
  have h8 : (-37 / 100 : ℝ) / ((10 : ℕ) : ℝ) ^ (-1 + 1 - ((1 : ℕ) : ℤ)) = -(37 / 10) := by norm_num
  constructor
  · rw [stochasticRound, h1, h7, floor_add_eq_ite hu, h3, h5]
    norm_num
  · rw [stochasticRound, h2, h8, floor_add_eq_ite hu, h4, h6]
    norm_num

/-- The relative error for these numbers, and the bounds; here the roundoff unit is `1 / 2`. -/
theorem stochasticError_one_digit : stochasticError 10 1 (1 / 2) (37 / 100) = 3 / 37 ∧
    stochasticError 10 1 (1 / 5) (37 / 100) = -7 / 37 ∧ unitRoundoff 10 1 = 1 / 2 ∧
      |stochasticError 10 1 (1 / 5) (37 / 100)| ≤ 1 := by
  have h1 : (1 / 5 : ℝ) ∈ Set.Ico 0 1 := by constructor <;> norm_num
  refine ⟨?_, ?_, by norm_num [unitRoundoff],
    (abs_stochasticError_le (by norm_num) h1 _).trans_eq (by norm_num [unitRoundoff])⟩
  · rw [stochasticError, (stochastic_one_digit (by constructor <;> norm_num)).1]
    norm_num
  · rw [stochasticError, (stochastic_one_digit h1).1]
    norm_num

/-- The result has one digit, and it is the exact number if this has one digit. -/
theorem stochastic_isFloat {u : ℝ} (hu : u ∈ Set.Ico 0 1) (x : ℝ) :
    IsFloat 10 1 (stochasticRound 10 1 u x) ∧ stochasticRound 10 1 u 300 = 300 ∧
      stochasticRound 2 2 u (3 / 4) = 3 / 4 :=
  ⟨isFloat_stochasticRound (by norm_num) one_ne_zero hu x,
    stochasticRound_of_isFloat (by norm_num) hu ⟨3, 2, by norm_num, by norm_num⟩,
    stochasticRound_of_isFloat (by norm_num) hu ⟨3, -2, by norm_num, by norm_num⟩⟩

/-- Rounding twice, also with different random numbers, is the same as rounding once. -/
theorem stochasticRound_twice {β t : ℕ} (hβ : 1 < β) (ht : t ≠ 0) {u v : ℝ} (hu : u ∈ Set.Ico 0 1)
    (hv : v ∈ Set.Ico 0 1) (x : ℝ) :
    stochasticRound β t v (stochasticRound β t u x) = stochasticRound β t u x :=
  stochasticRound_of_isFloat hβ hv (isFloat_stochasticRound hβ ht hu x)

/-- **The mean of the rounded number is the number.** -/
theorem integral_stochasticRound {β t : ℕ} (hβ : 1 < β) (x : ℝ) :
    ∫ u in Set.Ico (0 : ℝ) 1, stochasticRound β t u x = x := by
  rw [setIntegral_congr_fun measurableSet_Ico fun u hu => stochasticRound_eq hu x]
  have h1 : IntegrableOn (fun u => stochasticError β t u x) (Set.Ico 0 1) :=
    Measure.integrableOn_of_bounded (M := 2 * unitRoundoff β t) (by simp)
      ((measurable_stochasticError β t).comp measurable_prodMk_right).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ico).mono fun u hu => abs_stochasticError_le hβ hu x)
  rw [integral_const_mul, integral_add (integrable_const _) h1, (integral_stochasticError hβ x).1]
  simp

/-- **No stagnation in the mean**: with one digit `10 + 0.1` is always rounded to `10` by the
rounding to nearest, and the sum never grows, while the mean with stochastic rounding is right. -/
theorem stagnation : (∀ s, IsNearest 10 1 (10 + 1 / 10) s → s = 10) ∧
    ∫ u in Set.Ico (0 : ℝ) 1, stochasticRound 10 1 u (10 + 1 / 10) = 10 + 1 / 10 := by
  refine ⟨fun s hs => ?_, integral_stochasticRound (by norm_num) _⟩
  have h1 : IsFloat 10 1 10 := ⟨1, 1, by norm_num, by norm_num⟩
  have h2 := hs.2 10 h1
  have h3 := hs.le_of_le h1 (by norm_num)
  rw [abs_of_nonpos (by norm_num : (10 : ℝ) - (10 + 1 / 10) ≤ 0)] at h2
  obtain ⟨m, e, hm, h4⟩ := hs.1
  have h5 : s ≤ 10 + 2 / 10 := by linarith [(abs_le.mp h2).2]
  rcases lt_or_ge e 1 with he | he
  · -- a number with one digit and exponent at most zero is less than ten
    have h6 : s ≤ 9 * 1 := by
      rw [h4]
      have h7 : ((10 : ℕ) : ℝ) ^ e ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
      have h8 : (m : ℝ) ≤ 9 := by
        exact_mod_cast Int.lt_add_one_iff.mp ((le_abs_self m).trans_lt hm)
      have h9 : (0 : ℝ) < ((10 : ℕ) : ℝ) ^ e := by positivity
      nlinarith
    linarith
  · -- a multiple of ten
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, e = k + 1 := ⟨(e - 1).toNat, by omega⟩
    have h6 : s = 10 * ((m * 10 ^ k : ℤ) : ℝ) := by
      rw [h4, zpow_add₀ (by norm_num), zpow_one, zpow_natCast]
      push_cast
      ring
    have h7 : m * 10 ^ k < 2 := by
      have : ((m * 10 ^ k : ℤ) : ℝ) < 2 := by linarith
      exact_mod_cast this
    have h8 : 0 < m * 10 ^ k := by
      have : (0 : ℝ) < ((m * 10 ^ k : ℤ) : ℝ) := by linarith
      exact_mod_cast this
    rw [h6, show m * 10 ^ k = 1 by omega]
    norm_num

/-- The variance of the rounding down of `z + u`: the largest value `1 / 4` is in the middle. -/
theorem variance_floor : ∫ u in Set.Ico (0 : ℝ) 1, ((⌊1 / 2 + u⌋ : ℝ) - 1 / 2) ^ 2 = 1 / 4 ∧
    ∫ u in Set.Ico (0 : ℝ) 1, ((⌊9 / 4 + u⌋ : ℝ) - 9 / 4) ^ 2 = 3 / 16 := by
  have h1 : Int.fract (1 / 2 : ℝ) = 1 / 2 := Int.fract_eq_self.mpr (by norm_num)
  have h2 : Int.fract (9 / 4 : ℝ) = 1 / 4 := Int.fract_eq_iff.mpr
    ⟨by norm_num, by norm_num, 2, by norm_num⟩
  rw [(integral_floor_add_sub _).2, (integral_floor_add_sub _).2, h1, h2]
  norm_num

/-! ### Sums of products with stochastic rounding -/

/-- Two random numbers for `10 + 0.1` with one digit: `10`, or rarely `20`. -/
theorem stochasticDot_values :
    stochasticDot 10 1 10 (fun _ => 1 / 10) 1 (fun _ => 1 / 2) 1 = 10 ∧
      stochasticDot 10 1 10 (fun _ => 1 / 10) 1 (fun _ => 199 / 200) 1 = 20 := by
  have h1 : ∀ {u : ℝ}, u ∈ Set.Ico 0 1 → stochasticRound 10 1 u (1 / 10) = 1 / 10 := fun hu =>
    stochasticRound_of_isFloat (by norm_num) hu ⟨1, -1, by norm_num, by norm_num⟩
  have h2 : Int.log 10 |(10 + 1 / 10 : ℝ)| = 1 := by
    rw [abs_of_pos (by norm_num), log_eq (k := 1) (by norm_num) (by norm_num) (by norm_num)]
  constructor
  · rw [stochasticDot, stochasticDot, Pi.one_apply, mul_one, h1 (by constructor <;> norm_num),
      stochasticRound, h2]
    norm_num
  · rw [stochasticDot, stochasticDot, Pi.one_apply, mul_one, h1 (by constructor <;> norm_num),
      stochasticRound, h2]
    norm_num

/-- **The sum of `n` numbers equal to `0.1`, starting from `10` and with one digit**: the mean is
exact for every `n`. With rounding to nearest the result is `10`. -/
theorem sum_tenths_stochastic (n : ℕ) :
    ∫ ω, stochasticDot 10 1 10 (fun _ => 1 / 10) 1 ω n ∂uniforms = 10 + n / 10 := by
  obtain ⟨h1, h2, h3⟩ := uniforms_spec
  refine (integral_stochasticDot (by norm_num) 1 h1 h2 h3 10 _ _ n).1.trans ?_
  simp
  ring

/-- **One hundred products in half precision with stochastic rounding**: the standard deviation is
at most `1 / 200` of the sum of the absolute values, and an error of more than `1 / 30` of it has
probability at most `2 * exp (-9 / 2) < 1 / 40`. -/
theorem stochasticDot_half (x y : ℕ → ℝ) (h : ∑ i ∈ range 100, |x i * y i| = 1) :
    ∫ ω, (stochasticDot 2 11 0 x y ω 100 - (0 + ∑ i ∈ range 100, x i * y i)) ^ 2 ∂uniforms ≤
        (1 / 200) ^ 2 ∧
      uniforms.real {ω | 1 / 30 <
        |stochasticDot 2 11 0 x y ω 100 - (0 + ∑ i ∈ range 100, x i * y i)|} ≤
        2 * Real.exp (-3 ^ 2 / 2) := by
  obtain ⟨h1, h2, h3⟩ := uniforms_spec
  have h4 : unitRoundoff 2 11 = 2⁻¹ ^ 11 := by norm_num [unitRoundoff]
  constructor
  · refine (integral_stochasticDot one_lt_two 11 h1 h2 h3 0 x y 100).2.trans ?_
    rw [h, h4]
    norm_num
  · refine le_trans (measureReal_mono fun ω h5 => ?_)
      (measure_stochasticDot_gt_le one_lt_two 11 h1 h2 h3 0 x y 100 (a := 3) (by norm_num))
    have h6 : 1 / 30 < |stochasticDot 2 11 0 x y ω 100 - (0 + ∑ i ∈ range 100, x i * y i)| := h5
    refine lt_of_le_of_lt ?_ h6
    rw [h, h4]
    refine le_trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr
      ⟨(by norm_num : (0 : ℝ) ≤ 1 / 90), ?_⟩) (by norm_num)) (by norm_num)
    norm_num

/-- Ten products with eight bits, as in the format `bfloat16`. -/
theorem stochasticDot_bfloat (x y : ℕ → ℝ) (h : ∑ i ∈ range 10, |x i * y i| = 1) :
    uniforms.real {ω | 1 / 17 <
      |stochasticDot 2 8 0 x y ω 10 - (0 + ∑ i ∈ range 10, x i * y i)|} ≤
      2 * Real.exp (-2 ^ 2 / 2) := by
  obtain ⟨h1, h2, h3⟩ := uniforms_spec
  refine le_trans (measureReal_mono fun ω h5 => ?_)
    (measure_stochasticDot_gt_le one_lt_two 8 h1 h2 h3 0 x y 10 (a := 2) (by norm_num))
  have h6 : 1 / 17 < |stochasticDot 2 8 0 x y ω 10 - (0 + ∑ i ∈ range 10, x i * y i)| := h5
  refine lt_of_le_of_lt ?_ h6
  rw [h, show unitRoundoff 2 8 = 2⁻¹ ^ 8 by norm_num [unitRoundoff]]
  refine le_trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr
    ⟨(by norm_num : (0 : ℝ) ≤ 1 / 34), ?_⟩) (by norm_num)) (by norm_num)
  norm_num

end NumericalAnalysis.Test
