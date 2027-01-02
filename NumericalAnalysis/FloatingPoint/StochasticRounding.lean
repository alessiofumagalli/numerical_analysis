/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FloatingPoint.ErrorFree
public import NumericalAnalysis.FloatingPoint.RandomTails

/-!
# Stochastic rounding

A number is rounded to one of the two floating point numbers around it, at random, with
probabilities such that the mean of the result is the number itself. In the mean there is no
stagnation, and the errors of `n` operations grow as `√n`.

## Main definitions

* `stochasticRound β t u x`: rounding to `t` digits in base `β` with the random number `u`.
* `stochasticError β t u x`: its relative error.
* `stochasticDot β t s₀ x y U`: sum of products from left to right, all the operations rounded.

## Main results

* `floor_add_eq_ite`: which of the two numbers is chosen.
* `integral_stochasticError`: zero mean error, with standard deviation at most the roundoff unit.
* `condExp_comp_of_indep`: conditional mean of a function of something known and of an independent
  random number.
* `isRandomRounding_stochasticError`, `exists_isRandomRounding_stochasticDot`: with independent
  uniform random numbers, the hypotheses on the random errors are satisfied.
* `integral_stochasticDot`, `measure_stochasticDot_gt_le`: mean, variance and probability of a large
  error for a sum of products.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset

namespace NumericalAnalysis

/-- **Stochastic rounding** to `t` digits in base `β`: a random part `u` of the last unit is added,
and the result is rounded down. -/
noncomputable def stochasticRound (β t : ℕ) (u x : ℝ) : ℝ :=
  ⌊x / (β : ℝ) ^ (Int.log β |x| + 1 - t) + u⌋ * (β : ℝ) ^ (Int.log β |x| + 1 - t)

/-- The relative error of stochastic rounding. -/
noncomputable def stochasticError (β t : ℕ) (u x : ℝ) : ℝ := (stochasticRound β t u x - x) / x

variable {β t : ℕ} {u x : ℝ}

/-- The last unit of `x` is at most `2 * unitRoundoff β t * |x|`. -/
theorem zpow_log_le (hβ : 1 < β) (hx : x ≠ 0) :
    (β : ℝ) ^ (Int.log β |x| + 1 - t) ≤ 2 * unitRoundoff β t * |x| := by
  have hβ0 : (0 : ℝ) < β := by exact_mod_cast (by omega : 0 < β)
  rw [show Int.log β |x| + 1 - (t : ℤ) = (1 - t) + Int.log β |x| by ring, zpow_add₀ hβ0.ne',
    unitRoundoff, mul_div_cancel₀ _ two_ne_zero]
  exact mul_le_mul_of_nonneg_left (Int.zpow_log_le_self hβ (abs_pos.mpr hx)) (by positivity)

theorem stochasticRound_eq (hu : u ∈ Set.Ico 0 1) (x : ℝ) :
    stochasticRound β t u x = x * (1 + stochasticError β t u x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [stochasticRound, Int.floor_eq_zero_iff.mpr hu]
  · rw [stochasticError]
    field_simp
    ring

/-- The result is a floating point number. -/
theorem isFloat_stochasticRound (hβ : 1 < β) (ht : t ≠ 0) (hu : u ∈ Set.Ico 0 1) (x : ℝ) :
    IsFloat β t (stochasticRound β t u x) := by
  have hβ0 : (0 : ℝ) < β := by exact_mod_cast (by omega : 0 < β)
  refine isFloat_of_abs_le hβ ht ?_ _
  have h1 : |x / (β : ℝ) ^ (Int.log β |x| + 1 - t)| < (β : ℝ) ^ t := by
    rw [abs_div, abs_of_pos (zpow_pos hβ0 _), div_lt_iff₀ (zpow_pos hβ0 _), ← zpow_natCast,
      ← zpow_add₀ hβ0.ne']
    refine (Int.lt_zpow_succ_log_self hβ |x|).trans_eq ?_
    congr 1
    ring
  obtain ⟨h2, h3⟩ := abs_lt.mp h1
  rw [abs_le]
  constructor
  · exact Int.le_floor.mpr (by push_cast; linarith [hu.1])
  · exact Int.floor_le_iff.mpr (by push_cast; linarith [hu.2])

/-- Floating point numbers do not change. -/
theorem stochasticRound_of_isFloat (hβ : 1 < β) (hu : u ∈ Set.Ico 0 1) (hx : IsFloat β t x) :
    stochasticRound β t u x = x := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp [stochasticRound, Int.floor_eq_zero_iff.mpr hu]
  have hβ0 : (0 : ℝ) < β := by exact_mod_cast (by omega : 0 < β)
  rcases hx.mem_zmultiples_or hβ (Int.log β |x| - t) with h | h
  · obtain ⟨m, h1⟩ := AddSubgroup.mem_zmultiples_iff.mp h
    rw [zsmul_eq_mul, show Int.log β |x| - t + 1 = Int.log β |x| + 1 - (t : ℤ) by ring] at h1
    rw [stochasticRound]
    generalize hg : (β : ℝ) ^ (Int.log β |x| + 1 - t) = g at *
    have hg0 : g ≠ 0 := hg ▸ (zpow_pos hβ0 _).ne'
    rw [← h1, mul_div_cancel_right₀ _ hg0, Int.floor_intCast_add, Int.floor_eq_zero_iff.mpr hu,
      add_zero]
  · rw [← zpow_natCast, ← zpow_add₀ hβ0.ne', add_sub_cancel] at h
    exact absurd h (not_lt.mpr (Int.zpow_log_le_self hβ (abs_pos.mpr hx0)))

/-- The relative error is at most twice the roundoff unit. -/
theorem abs_stochasticError_le (hβ : 1 < β) (hu : u ∈ Set.Ico 0 1) (x : ℝ) :
    |stochasticError β t u x| ≤ 2 * unitRoundoff β t := by
  have h0 := unitRoundoff_pos (t := t) (by omega : 0 < β)
  rcases eq_or_ne x 0 with rfl | hx
  · simpa [stochasticError] using h0.le
  have hg : 0 < (β : ℝ) ^ (Int.log β |x| + 1 - t) :=
    zpow_pos (by exact_mod_cast (by omega : 0 < β)) _
  rw [stochasticError, abs_div, div_le_iff₀ (abs_pos.mpr hx)]
  refine le_trans ?_ (zpow_log_le (t := t) hβ hx)
  rw [stochasticRound]
  generalize (β : ℝ) ^ (Int.log β |x| + 1 - t) = g at *
  have h1 := Int.floor_le (x / g + u)
  have h2 := Int.lt_floor_add_one (x / g + u)
  have h3 : ⌊x / g + u⌋ * g - x = (⌊x / g + u⌋ - x / g) * g := by field_simp
  rw [h3, abs_mul, abs_of_pos hg]
  refine mul_le_of_le_one_left hg.le (abs_le.mpr ?_)
  constructor <;> linarith [hu.1, hu.2]

/-! ### Mean and variance with a uniform random number -/

/-- **Which of the two numbers is chosen**: the larger one when `u` is at least `1 - f`, where `f`
is the fractional part, and so with probability `f`. -/
theorem floor_add_eq_ite (hu : u ∈ Set.Ico 0 1) (z : ℝ) :
    ⌊z + u⌋ = if 1 - Int.fract z ≤ u then ⌊z⌋ + 1 else ⌊z⌋ := by
  have h1 := Int.fract_nonneg z
  have h2 := Int.fract_lt_one z
  have h3 := Int.floor_add_fract z
  split_ifs with h
  · exact Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith [hu.2]⟩
  · exact Int.floor_eq_iff.mpr ⟨by linarith [hu.1], by linarith⟩

/-- Rounding down `z + u`, with `u` uniform in `[0, 1)`: the mean is `z`, and the variance is
`f * (1 - f)` where `f` is the fractional part of `z`. -/
theorem integral_floor_add_sub (z : ℝ) : ∫ u in Set.Ico (0 : ℝ) 1, ((⌊z + u⌋ : ℝ) - z) = 0 ∧
    ∫ u in Set.Ico (0 : ℝ) 1, ((⌊z + u⌋ : ℝ) - z) ^ 2 = Int.fract z * (1 - Int.fract z) := by
  have hf := Int.fract_nonneg z
  have hf1 := Int.fract_lt_one z
  have h0 : ∀ u ∈ Set.Ico (0 : ℝ) 1, _ := fun u hu => floor_add_eq_ite hu z
  have hz := Int.floor_add_fract z
  set f := Int.fract z
  let I : ℝ → ℝ := (Set.Ico (1 - f) 1).indicator 1
  have h1 : ∀ u ∈ Set.Ico (0 : ℝ) 1, (⌊z + u⌋ : ℝ) - z = I u - f := fun u hu => by
    rw [h0 u hu]
    split_ifs with h3
    · rw [show I u = 1 from Set.indicator_of_mem (Set.mem_Ico.mpr ⟨h3, hu.2⟩) _]
      push_cast
      linarith
    · rw [show I u = 0 from Set.indicator_of_notMem (fun h => h3 (Set.mem_Ico.mp h).1) _]
      linarith
  have h2 : ∫ u in Set.Ico (0 : ℝ) 1, I u = f := by
    have h3 : Set.Ico (0 : ℝ) 1 ∩ Set.Ico (1 - f) 1 = Set.Ico (1 - f) 1 :=
      Set.inter_eq_right.mpr (Set.Ico_subset_Ico_left (by linarith))
    rw [setIntegral_indicator measurableSet_Ico, h3]
    simp [hf]
  have h3 : IntegrableOn I (Set.Ico (0 : ℝ) 1) := by
    refine Integrable.indicator ?_ measurableSet_Ico
    exact integrableOn_const (by simp)
  refine ⟨?_, ?_⟩
  · rw [setIntegral_congr_fun measurableSet_Ico h1, integral_sub h3 (integrableOn_const (by simp)),
      h2]
    simp
  · have h4 : ∀ u ∈ Set.Ico (0 : ℝ) 1, ((⌊z + u⌋ : ℝ) - z) ^ 2 = (1 - 2 * f) * I u + f ^ 2 :=
      fun u hu => by
      rw [h1 u hu]
      by_cases h5 : u ∈ Set.Ico (1 - f) 1
      · rw [show I u = 1 from Set.indicator_of_mem h5 _]
        ring
      · rw [show I u = 0 from Set.indicator_of_notMem h5 _]
        ring
    rw [setIntegral_congr_fun measurableSet_Ico h4,
      integral_add (h3.const_mul _) (integrableOn_const (by simp)), integral_const_mul, h2]
    simp
    ring

/-- **Stochastic rounding has zero mean error**, and the standard deviation of the relative error is
at most the roundoff unit. -/
theorem integral_stochasticError (hβ : 1 < β) (x : ℝ) :
    ∫ u in Set.Ico (0 : ℝ) 1, stochasticError β t u x = 0 ∧
      ∫ u in Set.Ico (0 : ℝ) 1, stochasticError β t u x ^ 2 ≤ unitRoundoff β t ^ 2 := by
  have h0 := unitRoundoff_pos (t := t) (by omega : 0 < β)
  rcases eq_or_ne x 0 with rfl | hx
  · simpa [stochasticError] using sq_nonneg _
  have hg : 0 < (β : ℝ) ^ (Int.log β |x| + 1 - t) :=
    zpow_pos (by exact_mod_cast (by omega : 0 < β)) _
  have h1 := zpow_log_le (t := t) hβ hx
  simp only [stochasticError, stochasticRound]
  generalize (β : ℝ) ^ (Int.log β |x| + 1 - t) = g at *
  obtain ⟨h2, h3⟩ := integral_floor_add_sub (x / g)
  have h4 : ∀ u : ℝ, (⌊x / g + u⌋ * g - x) / x = (⌊x / g + u⌋ - x / g) * (g / x) := fun u => by
    field_simp
  simp only [h4, mul_pow]
  rw [integral_mul_const, integral_mul_const, h2, h3]
  refine ⟨zero_mul _, ?_⟩
  have h5 : Int.fract (x / g) * (1 - Int.fract (x / g)) ≤ 1 / 4 := by
    nlinarith [sq_nonneg (Int.fract (x / g) - 1 / 2)]
  have h6 : (g / x) ^ 2 ≤ (2 * unitRoundoff β t) ^ 2 := by
    rw [← sq_abs, abs_div, abs_of_pos hg]
    exact pow_le_pow_left₀ (by positivity) ((div_le_iff₀ (abs_pos.mpr hx)).mpr h1) 2
  calc _ ≤ 1 / 4 * (2 * unitRoundoff β t) ^ 2 := by gcongr
    _ = _ := by ring

/-! ### Independent random numbers -/

/-- The rounded number is measurable in both the variables. -/
theorem measurable_stochasticRound (β t : ℕ) :
    Measurable (Function.uncurry (stochasticRound β t)) := by
  have h1 : Measurable fun x : ℝ => Int.log β |x| := by
    have h2 : (fun x : ℝ => Int.log β |x|) = fun x => ⌊Real.logb β |x|⌋ := by
      funext x
      exact (Real.floor_logb_natCast (abs_nonneg x)).symm
    rw [h2]
    exact Int.measurable_floor.comp (by unfold Real.logb; fun_prop)
  have h2 : Measurable fun x : ℝ => (β : ℝ) ^ (Int.log β |x| + 1 - t) :=
    (measurable_from_top (f := fun k : ℤ => (β : ℝ) ^ (k + 1 - t))).comp h1
  exact (measurable_from_top.comp (Int.measurable_floor.comp
    ((measurable_snd.div (h2.comp measurable_snd)).add measurable_fst))).mul
      (h2.comp measurable_snd)

theorem measurable_stochasticError (β t : ℕ) :
    Measurable (Function.uncurry (stochasticError β t)) :=
  ((measurable_stochasticRound β t).sub measurable_snd).div measurable_snd

variable {Ω : Type*} {m m0 : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Freezing lemma**: given the past, the mean of `f U Y`, where `Y` depends on the past and `U`
does not, is computed with `Y` constant. -/
theorem condExp_comp_of_indep [IsProbabilityMeasure μ] (hm : m ≤ m0) {U Y : Ω → ℝ}
    (hY : Measurable[m] Y) (hU : Measurable U)
    (hind : Indep m (MeasurableSpace.comap U inferInstance) μ) {f : ℝ → ℝ → ℝ}
    (hf : Measurable (Function.uncurry f)) {C : ℝ} (hC : ∀ u y, |f u y| ≤ C) :
    μ[fun ω => f (U ω) (Y ω) | m] =ᵐ[μ] fun ω => ∫ u, f u (Y ω) ∂(μ.map U) := by
  have hY0 : Measurable Y := hY.mono hm le_rfl
  have hfUY : Measurable fun ω => f (U ω) (Y ω) := hf.comp (hU.prodMk hY0)
  have hG : StronglyMeasurable fun y => ∫ u, f u y ∂(μ.map U) :=
    hf.stronglyMeasurable.integral_prod_left'
  have hG' : StronglyMeasurable[m] fun ω => ∫ u, f u (Y ω) ∂(μ.map U) := hG.comp_measurable hY
  have hGC : ∀ y, ‖∫ u, f u y ∂(μ.map U)‖ ≤ C := fun y => by
    simpa using norm_integral_le_of_norm_le_const (μ := μ.map U) (f := fun u => f u y) (C := C)
      (.of_forall fun u => hC u y)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm
    (.of_bound hfUY.aestronglyMeasurable C (.of_forall fun ω => hC _ _)) (fun A _ _ =>
      (Integrable.of_bound (hG'.mono hm).aestronglyMeasurable C
        (.of_forall fun ω => hGC _)).integrableOn) (fun A hA _ => ?_)
      hG'.aestronglyMeasurable).symm
  -- the indicator of `A` and `Y` are independent of `U`
  let J : Ω → ℝ := A.indicator fun _ => 1
  have hJ : Measurable[m] J := (stronglyMeasurable_const.indicator hA).measurable
  have hZ : Measurable[m] fun ω => (J ω, Y ω) := hJ.prodMk hY
  have hZ0 : Measurable fun ω => (J ω, Y ω) := hZ.mono hm le_rfl
  have h1 : IndepFun (fun ω => (J ω, Y ω)) U μ :=
    indep_of_indep_of_le_left hind (measurable_iff_comap_le.mp hZ)
  have h2 := (indepFun_iff_map_prod_eq_prod_map_map hZ0.aemeasurable hU.aemeasurable).mp h1
  let F : (ℝ × ℝ) × ℝ → ℝ := fun p => p.1.1 * f p.2 p.1.2
  have hF : Measurable F := (measurable_fst.comp measurable_fst).mul
    (hf.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
  have h3 : ∀ h : Ω → ℝ, ∫ ω in A, h ω ∂μ = ∫ ω, J ω * h ω ∂μ := fun h => by
    rw [← integral_indicator (hm A hA)]
    congr with ω
    by_cases h4 : ω ∈ A <;> simp [J, h4]
  have h4 : Integrable F ((μ.map fun ω => (J ω, Y ω)).prod (μ.map U)) := by
    rw [← h2, integrable_map_measure hF.aestronglyMeasurable (hZ0.prodMk hU).aemeasurable]
    refine .of_bound (hF.comp (hZ0.prodMk hU)).aestronglyMeasurable C (.of_forall fun ω => ?_)
    have h5 : ‖J ω‖ ≤ 1 := by by_cases h6 : ω ∈ A <;> simp [J, h6]
    simp only [F, Function.comp_apply, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) h5).trans (hC _ _)
  rw [h3, h3]
  calc ∫ ω, J ω * ∫ u, f u (Y ω) ∂(μ.map U) ∂μ
      = ∫ z, ∫ u, F (z, u) ∂(μ.map U) ∂(μ.map fun ω => (J ω, Y ω)) := by
        rw [integral_map hZ0.aemeasurable]
        · simp only [F, integral_const_mul]
        · exact hF.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    _ = ∫ ω, J ω * f (U ω) (Y ω) ∂μ := by
        rw [← integral_prod F h4, ← h2, integral_map (hZ0.prodMk hU).aemeasurable
          hF.aestronglyMeasurable]

/-- **Stochastic rounding satisfies the hypotheses on the random errors**: the operation `k` rounds
the number `Y k`, which depends on the past, with a new uniform random number `U k`. -/
theorem isRandomRounding_stochasticError [IsProbabilityMeasure μ] (hβ : 1 < β) (t : ℕ)
    {ℱ : Filtration ℕ m0} {U Y : ℕ → Ω → ℝ} (hU : ∀ k, Measurable[ℱ (k + 1)] (U k))
    (hlaw : ∀ k, μ.map (U k) = volume.restrict (Set.Ico 0 1))
    (hind : ∀ k, Indep (ℱ k) (MeasurableSpace.comap (U k) inferInstance) μ)
    (hY : ∀ k, Measurable[ℱ k] (Y k)) :
    IsRandomRounding μ ℱ (fun k ω => stochasticError β t (U k ω) (Y k ω))
      (fun _ => 2 * unitRoundoff β t) (fun _ => unitRoundoff β t) := by
  have h0 := unitRoundoff_pos (t := t) (by omega : 0 < β)
  have hU0 : ∀ k, Measurable (U k) := fun k => (hU k).mono (ℱ.le _) le_rfl
  have h1 : ∀ k, ∀ᵐ ω ∂μ, U k ω ∈ Set.Ico (0 : ℝ) 1 := fun k =>
    ae_of_ae_map (hU0 k).aemeasurable (by rw [hlaw]; exact ae_restrict_mem measurableSet_Ico)
  -- the error, and its square, with a bound for every random number
  let f : ℕ → ℝ → ℝ → ℝ := fun i u y =>
    (Set.Ico (0 : ℝ) 1).indicator (fun u => stochasticError β t u y ^ i) u
  have hf : ∀ i, Measurable (Function.uncurry (f i)) := fun i => by
    have h2 : Function.uncurry (f i) = (Set.Ico (0 : ℝ) 1 ×ˢ Set.univ).indicator
        fun p => Function.uncurry (stochasticError β t) p ^ i := by
      funext ⟨u, y⟩
      by_cases h3 : u ∈ Set.Ico (0 : ℝ) 1 <;> simp [f, h3]
    rw [h2]
    exact ((measurable_stochasticError β t).pow_const i).indicator
      (measurableSet_Ico.prod .univ)
  have hfC : ∀ i u y, |f i u y| ≤ (2 * unitRoundoff β t) ^ i := fun i u y => by
    by_cases h3 : u ∈ Set.Ico (0 : ℝ) 1
    · simp only [f, Set.indicator_of_mem h3, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_stochasticError_le hβ h3 y) i
    · simp only [f, Set.indicator_of_notMem h3, abs_zero]
      positivity
  have h2 : ∀ i k, μ[fun ω => stochasticError β t (U k ω) (Y k ω) ^ i | ℱ k] =ᵐ[μ]
      fun ω => ∫ u in Set.Ico (0 : ℝ) 1, stochasticError β t u (Y k ω) ^ i := fun i k => by
    have h3 : (fun ω => stochasticError β t (U k ω) (Y k ω) ^ i) =ᵐ[μ]
        fun ω => f i (U k ω) (Y k ω) := (h1 k).mono fun ω h4 => by
      simp only [f, Set.indicator_of_mem h4]
    refine (condExp_congr_ae h3).trans ((condExp_comp_of_indep (ℱ.le k) (hY k) (hU0 k) (hind k)
      (hf i) (hfC i)).trans (.of_forall fun ω => ?_))
    simp only [hlaw, f]
    rw [integral_indicator measurableSet_Ico, Measure.restrict_restrict measurableSet_Ico,
      Set.inter_self]
  refine ⟨fun k => ?_, fun k => (h1 k).mono fun ω h3 => abs_stochasticError_le hβ h3 _,
    fun k => ?_, fun k => ?_⟩
  · exact ((measurable_stochasticError β t).comp
      ((hU k).prodMk ((hY k).mono (ℱ.mono k.le_succ) le_rfl))).stronglyMeasurable
  · refine (EventuallyEq.of_eq ?_).trans ((h2 1 k).trans (.of_forall fun ω => ?_))
    · simp
    · simpa using (integral_stochasticError (t := t) hβ (Y k ω)).1
  · exact (h2 2 k).trans_le (.of_forall fun ω => (integral_stochasticError hβ (Y k ω)).2)

/-! ### Sum of products -/

/-- **Sum of products from left to right with stochastic rounding**: the operation `j` uses the
random number `U j`, even numbers for the products and odd ones for the sums. -/
noncomputable def stochasticDot (β t : ℕ) (s₀ : ℝ) (x y U : ℕ → ℝ) : ℕ → ℝ
  | 0 => s₀
  | k + 1 => stochasticRound β t (U (2 * k + 1))
      (stochasticDot β t s₀ x y U k + stochasticRound β t (U (2 * k)) (x k * y k))

/-- **With independent uniform random numbers the errors of a sum of products are random errors**
with zero mean given the past, and standard deviation at most the roundoff unit. -/
theorem exists_isRandomRounding_stochasticDot [IsProbabilityMeasure μ] (hβ : 1 < β) (t : ℕ)
    {U : ℕ → Ω → ℝ} (hU : ∀ k, Measurable (U k))
    (hlaw : ∀ k, μ.map (U k) = volume.restrict (Set.Ico 0 1)) (hind : iIndepFun U μ)
    (s₀ : ℝ) (x y : ℕ → ℝ) :
    ∃ (ℱ : Filtration ℕ m0) (δ : ℕ → Ω → ℝ),
      IsRandomRounding μ ℱ δ (fun _ => 2 * unitRoundoff β t) (fun _ => unitRoundoff β t) ∧
      ∀ᵐ ω ∂μ, ∀ n, stochasticDot β t s₀ x y (fun k => U k ω) n =
        floatDot s₀ x y (fun k => δ (2 * k) ω) (fun k => δ (2 * k + 1) ω) n := by
  have hℱ : ∀ {j k}, j < k → Measurable[history U hU k] (U j) := measurable_history hU
  have h1 := indep_history hU hind
  generalize history U hU = ℱ at hℱ h1
  have hR : ∀ {k} {V Z : Ω → ℝ}, Measurable[ℱ k] V → Measurable[ℱ k] Z →
      Measurable[ℱ k] fun ω => stochasticRound β t (V ω) (Z ω) := fun hV hZ =>
    (measurable_stochasticRound β t).comp (hV.prodMk hZ)
  let S : ℕ → Ω → ℝ := fun k ω => stochasticDot β t s₀ x y (fun j => U j ω) k
  let P : ℕ → Ω → ℝ := fun k ω => S k ω + stochasticRound β t (U (2 * k) ω) (x k * y k)
  let Y : ℕ → Ω → ℝ := fun j ω => if Even j then x (j / 2) * y (j / 2) else P (j / 2) ω
  have hYE : ∀ k, Y (2 * k) = fun _ => x k * y k := fun k => by funext ω; simp [Y]
  have hYO : ∀ k, Y (2 * k + 1) = P k := fun k => by
    funext ω
    simp [Y, show (2 * k + 1) / 2 = k by omega]
  have hP : ∀ k, Measurable[ℱ (2 * k)] (S k) → Measurable[ℱ (2 * k + 1)] (P k) := fun k h =>
    (h.mono (ℱ.mono (by omega)) le_rfl).add (hR (hℱ (by omega)) measurable_const)
  have hS : ∀ k, Measurable[ℱ (2 * k)] (S k) := fun k => by
    induction k with
    | zero => exact measurable_const
    | succ k ih => exact hR (hℱ (by omega)) ((hP k ih).mono (ℱ.mono (by omega)) le_rfl)
  have hY : ∀ j, Measurable[ℱ j] (Y j) := fun j => by
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' j
    · rw [hYE]
      exact measurable_const
    · rw [hYO]
      exact hP k (hS k)
  refine ⟨ℱ, _, isRandomRounding_stochasticError hβ t (fun k => hℱ k.lt_succ_self) hlaw h1 hY, ?_⟩
  have h2 : ∀ᵐ ω ∂μ, ∀ k, U k ω ∈ Set.Ico (0 : ℝ) 1 := ae_all_iff.mpr fun k =>
    ae_of_ae_map (hU k).aemeasurable (by rw [hlaw]; exact ae_restrict_mem measurableSet_Ico)
  filter_upwards [h2] with ω h3 n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [stochasticDot, floatDot, ← ih, stochasticRound_eq (h3 _), hYE, hYO,
      stochasticRound_eq (h3 _) (x n * y n)]
    simp only [P, S, stochasticRound_eq (h3 _) (x n * y n)]

/-- **Mean and variance of a sum of products with stochastic rounding.** -/
theorem integral_stochasticDot [IsProbabilityMeasure μ] (hβ : 1 < β) (t : ℕ)
    {U : ℕ → Ω → ℝ} (hU : ∀ k, Measurable (U k))
    (hlaw : ∀ k, μ.map (U k) = volume.restrict (Set.Ico 0 1)) (hind : iIndepFun U μ)
    (s₀ : ℝ) (x y : ℕ → ℝ) (n : ℕ) :
    ∫ ω, stochasticDot β t s₀ x y (fun k => U k ω) n ∂μ = s₀ + ∑ i ∈ range n, x i * y i ∧
    ∫ ω, (stochasticDot β t s₀ x y (fun k => U k ω) n -
        (s₀ + ∑ i ∈ range n, x i * y i)) ^ 2 ∂μ ≤
      ((1 + unitRoundoff β t ^ 2) ^ (n + 1) - 1) * (|s₀| + ∑ i ∈ range n, |x i * y i|) ^ 2 := by
  obtain ⟨ℱ, δ, h1, h2⟩ := exists_isRandomRounding_stochasticDot hβ t hU hlaw hind s₀ x y
  have h0 := (abs_of_pos (unitRoundoff_pos (t := t) (by omega : 0 < β))).le
  obtain ⟨-, -, h3, h4⟩ := h1.integral_floatDot (fun _ => h0) (fun _ => h0) s₀ x y n
  refine ⟨(integral_congr_ae (h2.mono fun ω h => h n)).trans h3,
    (integral_congr_ae (h2.mono fun ω h => ?_)).trans_le (h4.trans_eq (by ring))⟩
  simp only [h n]

/-- **Probability of a large error with stochastic rounding**: with probability at least
`1 - 2 * exp (-a ^ 2 / 2)` the error of a sum of `n` products grows as `√n`. -/
theorem measure_stochasticDot_gt_le [IsProbabilityMeasure μ] (hβ : 1 < β) (t : ℕ)
    {U : ℕ → Ω → ℝ} (hU : ∀ k, Measurable (U k))
    (hlaw : ∀ k, μ.map (U k) = volume.restrict (Set.Ico 0 1)) (hind : iIndepFun U μ)
    (s₀ : ℝ) (x y : ℕ → ℝ) (n : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    μ.real {ω | a * √((n + 1) * (2 * unitRoundoff β t * (1 + 2 * unitRoundoff β t) ^ n *
        (|s₀| + ∑ i ∈ range n, |x i * y i|)) ^ 2) <
      |stochasticDot β t s₀ x y (fun k => U k ω) n - (s₀ + ∑ i ∈ range n, x i * y i)|} ≤
      2 * Real.exp (-a ^ 2 / 2) := by
  obtain ⟨ℱ, δ, h1, h2⟩ := exists_isRandomRounding_stochasticDot hβ t hU hlaw hind s₀ x y
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
    (h1.measure_floatDot_gt_le_exp (fun _ => le_rfl) s₀ x y n ha)
  filter_upwards [h2] with ω h h3
  have h4 : _ < |stochasticDot β t s₀ x y (fun k => U k ω) n - _| := h3
  rw [h n] at h4
  exact h4

end NumericalAnalysis
