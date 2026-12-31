/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.MeasureTheory.DivergenceSimplex

/-!
# Poincaré's inequality on a convex set

For functions of class `C¹` on a compact convex set, with an explicit constant that depends only on
the dimension and on the diameter. The proof compares the values in two points along the segment
that joins them, and changes variables with a homothety.

## Main results

* `setIntegral_comp_homothety_le`: the change of variables.
* `integral_integral_norm_sub_sq`: twice the variance is the mean square of the differences.
* `poincare_convex`: **Poincaré's inequality**, `‖u - ū‖² ≤ C h² ‖u'‖²` in `L²`.
* `poincare_simplex`: the same on a simplex, with averages; `h` bounds the lengths of the edges.
* `poincareConstant_eq`: `C = (2 ^ (d - 1) - 1) / (d - 1)` for `d ≥ 2`.
-/

@[expose] public section

open MeasureTheory Set Module

namespace NumericalAnalysis

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure] {S : Set X}

/-- **Change of variables**: the homothety of centre `y` and ratio `s` maps a convex set into
itself. -/
theorem setIntegral_comp_homothety_le (hS : Convex ℝ S) (hc : IsCompact S) {G : X → ℝ}
    (hG : ContinuousOn G S) (hG0 : ∀ x ∈ S, 0 ≤ G x) {y : X} (hy : y ∈ S) {s : ℝ} (hs : 0 < s)
    (hs1 : s ≤ 1) :
    ∫ x in S, G (s • x + (1 - s) • y) ∂μ ≤ (s ^ finrank ℝ X)⁻¹ * ∫ x in S, G x ∂μ := by
  have hi : Integrable (S.indicator G) μ :=
    (hG.integrableOn_compact hc).integrable_indicator hc.measurableSet
  have hmem : ∀ x ∈ S, s • x + (1 - s) • y ∈ S := fun x hx =>
    hS hx hy hs.le (by linarith) (by ring)
  have h0 : ∀ x, 0 ≤ S.indicator G x := fun x => indicator_nonneg hG0 x
  have h1 : ∫ x, S.indicator G (s • x + (1 - s) • y) ∂μ =
      (s ^ finrank ℝ X)⁻¹ * ∫ x in S, G x ∂μ := by
    rw [Measure.integral_comp_smul_of_nonneg μ (fun x => S.indicator G (x + (1 - s) • y)) s
      (hR := hs.le), integral_add_right_eq_self (S.indicator G),
      integral_indicator hc.measurableSet, smul_eq_mul]
  rw [← h1, ← integral_indicator hc.measurableSet]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => ?_)
    ((hi.comp_add_right ((1 - s) • y)).comp_smul hs.ne') (Filter.Eventually.of_forall fun x => ?_)
  · exact indicator_nonneg (fun x hx => hG0 _ (hmem x hx)) x
  · by_cases hx : x ∈ S
    · simp only [indicator_of_mem hx, indicator_of_mem (hmem x hx), le_refl]
    · simp only [indicator_of_notMem hx]
      exact h0 _

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Twice the variance is the mean square of the differences.** -/
theorem integral_integral_norm_sub_sq {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {u : α → H} (hu : MemLp u 2 ν) :
    ∫ y, ∫ x, ‖u x - u y‖ ^ 2 ∂ν ∂ν = 2 * ν.real univ * ∫ x, ‖u x - ⨍ y, u y ∂ν‖ ^ 2 ∂ν := by
  set m := ⨍ y, u y ∂ν
  have hw : MemLp (fun x => u x - m) 2 ν := hu.sub (memLp_const m)
  have h1 : Integrable (fun x => u x - m) ν := hw.integrable (by norm_num)
  have h2 : Integrable (fun x => ‖u x - m‖ ^ 2) ν := hw.integrable_norm_pow (by norm_num)
  have h3 : ∫ x, (u x - m) ∂ν = 0 := integral_sub_average ν u
  have h4 : ∀ y, ∫ x, ‖u x - u y‖ ^ 2 ∂ν =
      ∫ x, ‖u x - m‖ ^ 2 ∂ν + ν.real univ * ‖u y - m‖ ^ 2 := fun y => by
    have h5 : ∀ x, ‖u x - u y‖ ^ 2 =
        ‖u x - m‖ ^ 2 - 2 * inner ℝ (u y - m) (u x - m) + ‖u y - m‖ ^ 2 := fun x => by
      rw [show u x - u y = (u x - m) - (u y - m) by abel, norm_sub_sq_real, real_inner_comm]
    have h6 : Integrable (fun x => 2 * inner ℝ (u y - m) (u x - m)) ν :=
      (h1.const_inner _).const_mul 2
    have h7 : Integrable (fun x => ‖u x - m‖ ^ 2 - 2 * inner ℝ (u y - m) (u x - m)) ν := h2.sub h6
    simp only [h5]
    rw [integral_add h7 (integrable_const _), integral_sub h2 h6, integral_const_mul,
      integral_inner h1, h3, inner_zero_right, integral_const, smul_eq_mul]
    ring
  simp only [h4]
  rw [integral_add (integrable_const _) (h2.const_mul _), integral_const, integral_const_mul,
    smul_eq_mul]
  ring

/-- The constant of Poincaré's inequality in dimension `d`. -/
noncomputable def poincareConstant (d : ℕ) : ℝ := ∫ t in (0 : ℝ)..1 / 2, ((1 - t) ^ d)⁻¹

theorem poincareConstant_nonneg (d : ℕ) : 0 ≤ poincareConstant d :=
  intervalIntegral.integral_nonneg (by norm_num) fun _ ht =>
    inv_nonneg.2 (pow_nonneg (by linarith [ht.2]) _)

theorem poincareConstant_eq (m : ℕ) :
    poincareConstant (m + 2) = (2 ^ (m + 1) - 1) / (m + 1) := by
  have h1 : ∀ t ∈ uIcc (0 : ℝ) (1 / 2),
      HasDerivAt (fun t : ℝ => ((1 - t) ^ (m + 1))⁻¹ / (m + 1)) ((1 - t) ^ (m + 2))⁻¹ t :=
    fun t ht => by
      rw [uIcc_of_le (by norm_num)] at ht
      have h2 : (1 - t) ≠ 0 := by linarith [ht.2]
      have h3 : (m + 1 : ℝ) ≠ 0 := by positivity
      refine (((((hasDerivAt_id t).const_sub 1).pow (m + 1)).inv
        (pow_ne_zero _ h2)).div_const (m + 1 : ℝ)).congr_deriv ?_
      simp only [Nat.add_sub_cancel, id, Pi.pow_apply]
      push_cast
      field_simp
      ring
  have h4 : ContinuousOn (fun t : ℝ => ((1 - t) ^ (m + 2))⁻¹) (uIcc 0 (1 / 2)) := by
    refine ContinuousOn.inv₀ (by fun_prop) fun t ht => ?_
    rw [uIcc_of_le (by norm_num)] at ht
    exact pow_ne_zero _ (by linarith [ht.2])
  rw [poincareConstant, intervalIntegral.integral_eq_sub_of_hasDerivAt h1 h4.intervalIntegrable]
  rw [show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, inv_pow, inv_inv]
  simp
  ring

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
/-- The square of an average along a segment. -/
theorem norm_sub_sq_le_integral_segment (hS : Convex ℝ S) {u : X → H} {u' : X → X →L[ℝ] H}
    (hu : ∀ x ∈ S, HasFDerivWithinAt u (u' x) S x) (hu' : ContinuousOn u' S) {h : ℝ} {x y : X}
    (hx : x ∈ S) (hy : y ∈ S) (hh : ‖x - y‖ ≤ h) :
    ‖u x - u y‖ ^ 2 ≤ h ^ 2 * ∫ t in (0 : ℝ)..1, ‖u' (t • x + (1 - t) • y)‖ ^ 2 := by
  have hmem : MapsTo (fun t : ℝ => t • x + (1 - t) • y) (Icc 0 1) S := fun t ht =>
    hS hx hy ht.1 (by linarith [ht.2]) (by ring)
  have hc : ContinuousOn (fun t : ℝ => u' (t • x + (1 - t) • y)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact hu'.comp (by fun_prop) hmem
  have h1 : ∫ t in (0 : ℝ)..1, u' (t • x + (1 - t) • y) (x - y) = u x - u y := by
    have h2 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t : ℝ => u (t • x + (1 - t) • y))
        (u' (t • x + (1 - t) • y) (x - y)) (Icc 0 1) t := fun t ht => by
      have h3 : HasDerivWithinAt (fun t : ℝ => t • x + (1 - t) • y) (x - y) (Icc 0 1) t := by
        have h4 := ((hasDerivAt_id t).smul_const x).add
          (((hasDerivAt_id t).const_sub 1).smul_const y)
        refine (h4.congr_deriv ?_).hasDerivWithinAt
        simp [sub_eq_add_neg]
      exact (hu _ (hmem ht)).comp_hasDerivWithinAt t h3 hmem
    have h5 := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le zero_le_one
      (fun t ht => (h2 t ht).continuousWithinAt)
      (fun t ht => (h2 t (Ioo_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGT_of_mem ⟨ht.1.le, ht.2⟩))
      (hc.clm_apply continuousOn_const).intervalIntegrable
    simpa using h5
  have h6 : ‖u x - u y‖ ≤ h * ∫ t in (0 : ℝ)..1, ‖u' (t • x + (1 - t) • y)‖ := by
    rw [← h1, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Filter.Eventually.of_forall fun t _ => ?_) (hc.norm.const_smul h).intervalIntegrable
    rw [mul_comm]
    exact ((u' _).le_opNorm _).trans (by gcongr)
  have h7 : (∫ t in (0 : ℝ)..1, ‖u' (t • x + (1 - t) • y)‖) ^ 2 ≤
      ∫ t in (0 : ℝ)..1, ‖u' (t • x + (1 - t) • y)‖ ^ 2 := by
    have : IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by simp⟩
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    exact (even_two.convexOn_pow (𝕜 := ℝ)).map_integral_le (continuous_pow 2).continuousOn
      isClosed_univ (Filter.Eventually.of_forall fun _ => mem_univ _)
      hc.norm.intervalIntegrable.1 (hc.norm.pow 2).intervalIntegrable.1
  calc ‖u x - u y‖ ^ 2 ≤ (h * ∫ t in (0 : ℝ)..1, ‖u' (t • x + (1 - t) • y)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h6 2
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left h7 (sq_nonneg h)

/-- The mean of `G` along the segments between the points of a convex set. -/
theorem integral_integral_segment_le (hS : Convex ℝ S) (hc : IsCompact S) {G : X → ℝ}
    (hG : ContinuousOn G S) (hG0 : ∀ x ∈ S, 0 ≤ G x) :
    ∫ p in S ×ˢ S, (∫ t in (0 : ℝ)..1, G (t • p.1 + (1 - t) • p.2)) ∂(μ.prod μ) ≤
      2 * poincareConstant (finrank ℝ X) * (μ.real S * ∫ x in S, G x ∂μ) := by
  set d := finrank ℝ X
  set M := μ.real S * ∫ x in S, G x ∂μ
  have hM : 0 ≤ M := mul_nonneg measureReal_nonneg (setIntegral_nonneg hc.measurableSet hG0)
  have hfin : IsFiniteMeasure (μ.restrict S) := ⟨by simpa using hc.measure_lt_top⟩
  set F : X × X → ℝ → ℝ := fun p t => G (t • p.1 + (1 - t) • p.2)
  have hF : ContinuousOn (Function.uncurry F) ((S ×ˢ S) ×ˢ Icc (0 : ℝ) 1) :=
    hG.comp (by fun_prop) fun q hq =>
      hS hq.1.1 hq.1.2 hq.2.1 (by linarith [hq.2.2]) (by ring)
  have hFi : Integrable (Function.uncurry F)
      (((μ.prod μ).restrict (S ×ˢ S)).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict]
    exact (hF.integrableOn_compact ((hc.prod hc).prod isCompact_Icc)).mono_set
      (prod_mono_right Ioc_subset_Icc_self)
  -- the integral for a given `t`
  have hA : ∀ t ∈ Icc (0 : ℝ) 1, IntegrableOn (fun p => F p t) (S ×ˢ S) (μ.prod μ) := fun t ht =>
    (hF.comp (f := fun p : X × X => (p, t)) (by fun_prop)
      fun p hp => ⟨hp, ht⟩).integrableOn_compact (hc.prod hc)
  have h1 : ∀ t ∈ Ioc (0 : ℝ) 1, ∫ p in S ×ˢ S, F p t ∂(μ.prod μ) ≤ (t ^ d)⁻¹ * M := fun t ht => by
    rw [← Measure.prod_restrict, integral_prod_symm _ (by
      rw [Measure.prod_restrict]; exact hA t (Ioc_subset_Icc_self ht))]
    have h2 : ∀ y ∈ S, ∫ x in S, F (x, y) t ∂μ ≤ (t ^ d)⁻¹ * ∫ x in S, G x ∂μ := fun y hy =>
      setIntegral_comp_homothety_le hS hc hG hG0 hy ht.1 ht.2
    have h3 : ∫ _ in S, (t ^ d)⁻¹ * ∫ x in S, G x ∂μ ∂μ = (t ^ d)⁻¹ * M := by
      rw [setIntegral_const, smul_eq_mul]
      ring
    rw [← h3]
    refine integral_mono_of_nonneg ?_ (integrable_const _) ?_
    · filter_upwards [ae_restrict_mem hc.measurableSet] with y hy
      exact setIntegral_nonneg hc.measurableSet fun x hx =>
        hG0 _ (hS hx hy ht.1.le (by linarith [ht.2]) (by ring))
    · filter_upwards [ae_restrict_mem hc.measurableSet] with y hy using h2 y hy
  have h2 : ∀ t ∈ Ico (0 : ℝ) 1, ∫ p in S ×ˢ S, F p t ∂(μ.prod μ) ≤ ((1 - t) ^ d)⁻¹ * M :=
    fun t ht => by
      refine le_of_eq_of_le ?_ (h1 (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      rw [← Measure.prod_restrict, ← integral_prod_swap]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      simp only [F, Prod.fst_swap, Prod.snd_swap, sub_sub_cancel]
      rw [add_comm]
  have h3 : IntervalIntegrable (fun t => ∫ p in S ×ˢ S, F p t ∂(μ.prod μ)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact hFi.integral_prod_right
  have hk : IntervalIntegrable (fun t : ℝ => ((1 - t) ^ d)⁻¹) volume 0 (1 / 2) := by
    refine ContinuousOn.intervalIntegrable (ContinuousOn.inv₀ (by fun_prop) fun t ht => ?_)
    rw [uIcc_of_le (by norm_num)] at ht
    exact pow_ne_zero _ (by linarith [ht.2])
  have hk' : IntervalIntegrable (fun t : ℝ => (t ^ d)⁻¹) volume (1 / 2) 1 := by
    refine ContinuousOn.intervalIntegrable (ContinuousOn.inv₀ (by fun_prop) fun t ht => ?_)
    rw [uIcc_of_le (by norm_num)] at ht
    exact pow_ne_zero _ (by linarith [ht.1])
  have h4 : ∫ t in (1 / 2 : ℝ)..1, (t ^ d)⁻¹ = poincareConstant d := by
    have h5 := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1 / 2)
      (fun t : ℝ => (t ^ d)⁻¹) 1
    rw [poincareConstant, h5]
    norm_num
  have h5 : uIcc (0 : ℝ) (1 / 2) ⊆ uIcc 0 1 := by
    rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]
    exact Icc_subset_Icc_right (by norm_num)
  have h6 : uIcc (1 / 2 : ℝ) 1 ⊆ uIcc 0 1 := by
    rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]
    exact Icc_subset_Icc_left (by norm_num)
  calc _ = ∫ t in (0 : ℝ)..1, ∫ p in S ×ˢ S, F p t ∂(μ.prod μ) := by
        simp only [intervalIntegral.integral_of_le zero_le_one]
        exact integral_integral_swap hFi
    _ = (∫ t in (0 : ℝ)..1 / 2, ∫ p in S ×ˢ S, F p t ∂(μ.prod μ)) +
        ∫ t in (1 / 2 : ℝ)..1, ∫ p in S ×ˢ S, F p t ∂(μ.prod μ) :=
      (intervalIntegral.integral_add_adjacent_intervals (h3.mono_set h5) (h3.mono_set h6)).symm
    _ ≤ (∫ t in (0 : ℝ)..1 / 2, ((1 - t) ^ d)⁻¹ * M) + ∫ t in (1 / 2 : ℝ)..1, (t ^ d)⁻¹ * M :=
      add_le_add
        (intervalIntegral.integral_mono_on (by norm_num) (h3.mono_set h5) (hk.mul_const M)
          fun t ht => h2 t ⟨ht.1, by linarith [ht.2]⟩)
        (intervalIntegral.integral_mono_on (by norm_num) (h3.mono_set h6) (hk'.mul_const M)
          fun t ht => h1 t ⟨by linarith [ht.1], ht.2⟩)
    _ = 2 * poincareConstant d * M := by
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const, h4,
        poincareConstant]
      ring

/-- **Poincaré's inequality on a convex set** of diameter at most `h`. -/
theorem poincare_convex (hS : Convex ℝ S) (hc : IsCompact S) {u : X → H} {u' : X → X →L[ℝ] H}
    (hu : ∀ x ∈ S, HasFDerivWithinAt u (u' x) S x) (hu' : ContinuousOn u' S) {h : ℝ}
    (hh : ∀ x ∈ S, ∀ y ∈ S, ‖x - y‖ ≤ h) :
    ∫ x in S, ‖u x - ⨍ y in S, u y ∂μ‖ ^ 2 ∂μ ≤
      poincareConstant (finrank ℝ X) * h ^ 2 * ∫ x in S, ‖u' x‖ ^ 2 ∂μ := by
  have huc : ContinuousOn u S := fun x hx => (hu x hx).continuousWithinAt
  have hG : ContinuousOn (fun x => ‖u' x‖ ^ 2) S := hu'.norm.pow 2
  rcases eq_or_ne (μ S) 0 with h0 | h0
  · simp [Measure.restrict_eq_zero.2 h0]
  have hfin : IsFiniteMeasure (μ.restrict S) := ⟨by simpa using hc.measure_lt_top⟩
  have hpos : 0 < μ.real S := ENNReal.toReal_pos h0 hc.measure_lt_top.ne
  have hL : MemLp u 2 (μ.restrict S) := by
    obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn huc
    exact MemLp.of_bound (huc.aestronglyMeasurable hc.measurableSet) C
      ((ae_restrict_iff' hc.measurableSet).2 (Filter.Eventually.of_forall hC))
  have h1 := integral_integral_norm_sub_sq hL
  have hD : ContinuousOn (fun p : X × X => ‖u p.1 - u p.2‖ ^ 2) (S ×ˢ S) :=
    ((huc.comp continuousOn_fst fun _ hp => (mem_prod.1 hp).1).sub
      (huc.comp continuousOn_snd fun _ hp => (mem_prod.1 hp).2)).norm.pow 2
  have h2 : ∫ y in S, ∫ x in S, ‖u x - u y‖ ^ 2 ∂μ ∂μ =
      ∫ p in S ×ˢ S, ‖u p.1 - u p.2‖ ^ 2 ∂(μ.prod μ) := by
    rw [← Measure.prod_restrict, integral_prod_symm _ (by
      rw [Measure.prod_restrict]; exact hD.integrableOn_compact (hc.prod hc))]
  have h3 : ∫ p in S ×ˢ S, ‖u p.1 - u p.2‖ ^ 2 ∂(μ.prod μ) ≤ h ^ 2 *
      ∫ p in S ×ˢ S, (∫ t in (0 : ℝ)..1, ‖u' (t • p.1 + (1 - t) • p.2)‖ ^ 2) ∂(μ.prod μ) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hD.integrableOn_compact (hc.prod hc)) ?_
      (hc.measurableSet.prod hc.measurableSet) fun p hp =>
        norm_sub_sq_le_integral_segment hS hu hu' hp.1 hp.2 (hh _ hp.1 _ hp.2)
    refine Integrable.const_mul ?_ _
    have hF : ContinuousOn (Function.uncurry fun (p : X × X) (t : ℝ) =>
        ‖u' (t • p.1 + (1 - t) • p.2)‖ ^ 2) ((S ×ˢ S) ×ˢ Icc (0 : ℝ) 1) :=
      hG.comp (by fun_prop) fun q hq =>
        hS hq.1.1 hq.1.2 hq.2.1 (by linarith [hq.2.2]) (by ring)
    simp only [intervalIntegral.integral_of_le zero_le_one]
    refine Integrable.integral_prod_left (f := Function.uncurry fun (p : X × X) (t : ℝ) =>
        ‖u' (t • p.1 + (1 - t) • p.2)‖ ^ 2) ?_
    rw [Measure.prod_restrict]
    exact (hF.integrableOn_compact ((hc.prod hc).prod isCompact_Icc)).mono_set
      (prod_mono_right Ioc_subset_Icc_self)
  have h4 := h3.trans (mul_le_mul_of_nonneg_left
    (integral_integral_segment_le (μ := μ) hS hc hG fun x _ => sq_nonneg _) (sq_nonneg h))
  rw [← h2, h1, measureReal_restrict_apply_univ] at h4
  refine le_of_mul_le_mul_left ?_ (mul_pos two_pos hpos)
  refine h4.trans_eq ?_
  ring

/-- **Poincaré's inequality on a simplex**, for the averages. The dimension is `n`, and `h` bounds
the lengths of the edges. -/
theorem poincare_simplex {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ}
    (b : AffineBasis (Fin (n + 1)) ℝ X) {u : X → H} {u' : X → X →L[ℝ] H}
    (hu : ∀ x ∈ convexHull ℝ (range b), HasFDerivWithinAt u (u' x) (convexHull ℝ (range b)) x)
    (hu' : ContinuousOn u' (convexHull ℝ (range b))) {h : ℝ} (hh : ∀ i j, ‖b i - b j‖ ≤ h) :
    simplexAverage b (fun x => ‖u x - simplexAverage b u‖ ^ 2) ≤
      poincareConstant n * h ^ 2 * simplexAverage b fun x => ‖u' x‖ ^ 2 := by
  have := b.finiteDimensional
  borelize X
  have hd : finrank ℝ X = n := by
    have h1 := b.card_eq_finrank_add_one
    rw [Fintype.card_fin] at h1
    lia
  have hc : IsCompact (convexHull ℝ (range b)) := (finite_range b).isCompact_convexHull (𝕜 := ℝ)
  have hpos : 0 < (Measure.addHaar : Measure X).real (convexHull ℝ (range b)) := by
    refine ENNReal.toReal_pos (Measure.measure_pos_of_nonempty_interior _ ?_).ne'
      hc.measure_lt_top.ne
    exact ⟨_, b.centroid_mem_interior_convexHull⟩
  have h1 := poincare_convex (μ := Measure.addHaar) (convex_convexHull ℝ (range b)) hc hu hu'
    fun x hx y hy => norm_sub_le_of_mem_convexHull hh hx hy
  rw [setAverage_eq, setIntegral_convexHull_eq b _ u, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul,
    setIntegral_convexHull_eq, setIntegral_convexHull_eq, hd, smul_eq_mul, smul_eq_mul,
    mul_left_comm] at h1
  exact le_of_mul_le_mul_left h1 hpos

end NumericalAnalysis
