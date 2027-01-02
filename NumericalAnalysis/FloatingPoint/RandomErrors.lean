/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FloatingPoint.Summation

/-!
# Random rounding errors

With rounding errors that have zero mean given the past, as in stochastic rounding, the squares of
the errors are added in the mean, and not the errors: after `n` operations the typical error is
`√n * u` and not `n * u`.

## Main definitions

* `history U hU`: what is known after the first `k` of the random numbers `U 0, U 1, …`.
* `IsRandomRounding μ ℱ δ c v`: the relative errors `δ k` are bounded by `c k` and, given the past,
  they have zero mean and standard deviation at most `v k`.

## Main results

* `isRandomRounding_of_iIndepFun`: independent errors with zero mean are random rounding errors.
* `integral_norm_sub_sq_le`: mean square error of a one-step scheme in a Hilbert space.
* `IsRandomRounding.integral_floatDot`: mean and variance of a computed sum of products.
* `IsRandomRounding.measure_floatDot_ge_le`: probability of a large error, from the variance.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset

namespace NumericalAnalysis

variable {Ω H : Type*} {m m0 : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Errors with zero mean, given the past, are orthogonal to what depends on the past.** -/
theorem integral_norm_add_sq [IsFiniteMeasure μ] (hm : m ≤ m0) {Y η : Ω → H}
    (hY : StronglyMeasurable[m] Y) (hY2 : MemLp Y 2 μ) (hη : MemLp η 2 μ)
    (h0 : μ[η | m] =ᵐ[μ] 0) :
    ∫ ω, ‖Y ω + η ω‖ ^ 2 ∂μ = ∫ ω, ‖Y ω‖ ^ 2 ∂μ + ∫ ω, ‖η ω‖ ^ 2 ∂μ := by
  have h1 : Integrable (fun ω => innerSL ℝ (Y ω) (η ω)) μ :=
    (hY2.norm.integrable_mul hη.norm).mono' (hY2.aestronglyMeasurable.inner hη.aestronglyMeasurable)
      (.of_forall fun ω => norm_inner_le_norm _ _)
  have h2 : Integrable (fun ω => ‖Y ω‖ ^ 2) μ := hY2.integrable_norm_pow two_ne_zero
  have h3 : Integrable (fun ω => ‖η ω‖ ^ 2) μ := hη.integrable_norm_pow two_ne_zero
  have h4 : ∫ ω, innerSL ℝ (Y ω) (η ω) ∂μ = 0 := by
    rw [← integral_condExp hm]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hY h1
      (hη.integrable one_le_two), h0] with ω h5 h6
    rw [h5, h6]
    simp
  calc _ = ∫ ω, (‖Y ω‖ ^ 2 + 2 * innerSL ℝ (Y ω) (η ω) + ‖η ω‖ ^ 2) ∂μ := by
        simp only [norm_add_sq_real, innerSL_apply_apply]
    _ = _ := by
        rw [integral_add (f := fun ω => ‖Y ω‖ ^ 2 + 2 * innerSL ℝ (Y ω) (η ω))
          (h2.add (h1.const_mul 2)) h3, integral_add h2 (h1.const_mul 2), integral_const_mul, h4]
        ring

/-- **Random errors in a one-step scheme** with Lipschitz constant `ρ`: the squares of the errors
are added, and not the errors. -/
theorem integral_norm_sub_sq_le [IsFiniteMeasure μ] (ℱ : Filtration ℕ m0) {Ψ : ℕ → H → H} {ρ : ℝ}
    (hΨ : ∀ k x y, ‖Ψ k x - Ψ k y‖ ≤ ρ * ‖x - y‖) {y : ℕ → H} (hy : ∀ k, y (k + 1) = Ψ k (y k))
    {Y η : ℕ → Ω → H} (hY : ∀ k ω, Y (k + 1) ω = Ψ k (Y k ω) + η k ω)
    (hY0 : StronglyMeasurable[ℱ 0] (Y 0)) (hY2 : MemLp (Y 0) 2 μ)
    (hη : ∀ k, StronglyMeasurable[ℱ (k + 1)] (η k)) (hη2 : ∀ k, MemLp (η k) 2 μ)
    (h0 : ∀ k, μ[η k | ℱ k] =ᵐ[μ] 0) (n : ℕ) :
    ∫ ω, ‖Y n ω - y n‖ ^ 2 ∂μ ≤ (ρ ^ 2) ^ n * ∫ ω, ‖Y 0 ω - y 0‖ ^ 2 ∂μ +
      ∑ k ∈ range n, (ρ ^ 2) ^ (n - 1 - k) * ∫ ω, ‖η k ω‖ ^ 2 ∂μ := by
  have hc : ∀ k, Continuous (Ψ k) := fun k =>
    (LipschitzWith.of_dist_le' fun x y => by simpa [dist_eq_norm] using hΨ k x y).continuous
  have h1 : ∀ k, StronglyMeasurable[ℱ k] (Y k) → MemLp (fun ω => Y k ω - y k) 2 μ →
      StronglyMeasurable[ℱ k] (fun ω => Ψ k (Y k ω) - Ψ k (y k)) ∧
        MemLp (fun ω => Ψ k (Y k ω) - Ψ k (y k)) 2 μ := fun k h2 h3 => by
    have h4 := ((hc k).comp_stronglyMeasurable h2).sub (stronglyMeasurable_const (b := Ψ k (y k)))
    exact ⟨h4, h3.of_le_mul (h4.mono (ℱ.le k)).aestronglyMeasurable (.of_forall fun ω => hΨ k _ _)⟩
  have h2 : ∀ k, StronglyMeasurable[ℱ k] (Y k) ∧ MemLp (fun ω => Y k ω - y k) 2 μ := fun k => by
    induction k with
    | zero => exact ⟨hY0, hY2.sub (memLp_const _)⟩
    | succ k ih =>
      have h3 := ((((hc k).comp_stronglyMeasurable ih.1).mono (ℱ.mono k.le_succ)).add (hη k))
      rw [show Y (k + 1) = fun ω => Ψ k (Y k ω) + η k ω from funext (hY k)]
      refine ⟨h3, ?_⟩
      simp only [hy, add_sub_right_comm]
      exact (h1 k ih.1 ih.2).2.add (hη2 k)
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h3, h4⟩ := h1 n (h2 n).1 (h2 n).2
    have h5 : ∫ ω, ‖Y (n + 1) ω - y (n + 1)‖ ^ 2 ∂μ =
        ∫ ω, ‖Ψ n (Y n ω) - Ψ n (y n)‖ ^ 2 ∂μ + ∫ ω, ‖η n ω‖ ^ 2 ∂μ := by
      rw [← integral_norm_add_sq (ℱ.le n) h3 h4 (hη2 n) (h0 n)]
      refine integral_congr_ae (.of_forall fun ω => ?_)
      simp only [hY, hy]
      congr 2
      abel
    have h6 : ∫ ω, ‖Ψ n (Y n ω) - Ψ n (y n)‖ ^ 2 ∂μ ≤ ρ ^ 2 * ∫ ω, ‖Y n ω - y n‖ ^ 2 ∂μ := by
      rw [← integral_const_mul]
      refine integral_mono (h4.integrable_norm_pow two_ne_zero)
        (((h2 n).2.integrable_norm_pow two_ne_zero).const_mul _) fun ω => ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hΨ n _ _) 2
    rw [h5, sum_range_succ]
    have h7 : ∑ k ∈ range n, (ρ ^ 2) ^ (n + 1 - 1 - k) * ∫ ω, ‖η k ω‖ ^ 2 ∂μ =
        ρ ^ 2 * ∑ k ∈ range n, (ρ ^ 2) ^ (n - 1 - k) * ∫ ω, ‖η k ω‖ ^ 2 ∂μ := by
      rw [mul_sum]
      refine sum_congr rfl fun k hk => ?_
      rw [show n + 1 - 1 - k = (n - 1 - k) + 1 by have := mem_range.mp hk; omega, pow_succ]
      ring
    rw [h7, show n + 1 - 1 - n = 0 by omega, pow_zero, one_mul, pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left ih (sq_nonneg ρ)]

/-! ### Random relative errors -/

section History

variable {E : Type*} [MeasurableSpace E] {U : ℕ → Ω → E}

/-- **What is known after the first `k` random numbers** `U 0, …, U (k - 1)`. -/
def history (U : ℕ → Ω → E) (hU : ∀ k, Measurable (U k)) : Filtration ℕ m0 where
  seq k := ⨆ j ∈ Set.Iio k, MeasurableSpace.comap (U j) inferInstance
  mono' _ _ h := biSup_mono fun _ hj => lt_of_lt_of_le hj h
  le' _ := iSup₂_le fun j _ => (hU j).comap_le

theorem measurable_history (hU : ∀ k, Measurable (U k)) {j k : ℕ} (h : j < k) :
    Measurable[history U hU k] (U j) :=
  Measurable.of_comap_le (le_iSup₂_of_le j (Set.mem_Iio.mpr h) le_rfl)

/-- The next number does not depend on what is known. -/
theorem indep_history (hU : ∀ k, Measurable (U k)) (h : iIndepFun U μ) (k : ℕ) :
    Indep (history U hU k) (MeasurableSpace.comap (U k) inferInstance) μ := by
  have h1 := indep_iSup_of_disjoint (fun j => (hU j).comap_le) h
    (S := Set.Iio k) (T := {k}) (by simp)
  rwa [_root_.iSup_singleton] at h1

end History

/-- **Random relative errors**, known one after the other: `δ k` is at most `c k` and, given what
happened before, it has zero mean and variance at most `v k ^ 2`. They need not be independent. -/
structure IsRandomRounding (μ : Measure Ω) (ℱ : Filtration ℕ m0) (δ : ℕ → Ω → ℝ) (c v : ℕ → ℝ) :
    Prop where
  stronglyMeasurable : ∀ k, StronglyMeasurable[ℱ (k + 1)] (δ k)
  bound : ∀ k, ∀ᵐ ω ∂μ, |δ k ω| ≤ c k
  condExp_eq_zero : ∀ k, μ[δ k | ℱ k] =ᵐ[μ] 0
  condExp_sq_le : ∀ k, μ[fun ω => δ k ω ^ 2 | ℱ k] ≤ᵐ[μ] fun _ => v k ^ 2

variable {ℱ : Filtration ℕ m0} {δ : ℕ → Ω → ℝ} {c v : ℕ → ℝ}

/-- If the errors are bounded by `u`, so is their standard deviation. -/
theorem isRandomRounding_of_abs_le [IsFiniteMeasure μ] {u : ℝ}
    (h1 : ∀ k, StronglyMeasurable[ℱ (k + 1)] (δ k)) (h2 : ∀ k, ∀ᵐ ω ∂μ, |δ k ω| ≤ u)
    (h3 : ∀ k, μ[δ k | ℱ k] =ᵐ[μ] 0) : IsRandomRounding μ ℱ δ (fun _ => u) (fun _ => u) := by
  refine ⟨h1, h2, h3, fun k => ?_⟩
  have h4 := (h1 k).mono (ℱ.le (k + 1))
  have h5 : Integrable (fun ω => δ k ω ^ 2) μ :=
    (MemLp.of_bound h4.aestronglyMeasurable u (by simpa using h2 k) (p := 2)).integrable_sq
  refine (condExp_mono h5 (integrable_const (u ^ 2)) ?_).trans_eq
    (.of_eq (condExp_const (ℱ.le k) _))
  filter_upwards [h2 k] with ω h6
  exact sq_le_sq' (abs_le.mp h6).1 (abs_le.mp h6).2

/-- **Independent errors with zero mean** are random rounding errors. -/
theorem isRandomRounding_of_iIndepFun [IsProbabilityMeasure μ] {u : ℝ}
    (hδ : ∀ k, Measurable (δ k)) (h1 : ∀ k, ∀ᵐ ω ∂μ, |δ k ω| ≤ u) (h2 : iIndepFun δ μ)
    (h0 : ∀ k, ∫ ω, δ k ω ∂μ = 0) :
    IsRandomRounding μ (history δ hδ) δ (fun _ => u) (fun _ => u) := by
  refine isRandomRounding_of_abs_le
    (fun k => (measurable_history hδ k.lt_succ_self).stronglyMeasurable) h1 fun k => ?_
  refine (condExp_indep_eq (hδ k).comap_le ((history δ hδ).le k)
    (comap_measurable (δ k)).stronglyMeasurable (indep_history hδ h2 k).symm).trans
    (.of_forall fun ω => h0 k)

/-- The rounding error `W * δ k`, where `W` depends on the past, has zero mean given the past. -/
theorem IsRandomRounding.condExp_mul_eq_zero [IsFiniteMeasure μ] (h : IsRandomRounding μ ℱ δ c v)
    (k : ℕ) {W : Ω → ℝ} (hW : StronglyMeasurable[ℱ k] W) (hW2 : MemLp W 2 μ) :
    MemLp (fun ω => W ω * δ k ω) 2 μ ∧ μ[fun ω => W ω * δ k ω | ℱ k] =ᵐ[μ] 0 := by
  have hδ := ((h.stronglyMeasurable k).mono (ℱ.le (k + 1))).aestronglyMeasurable (μ := μ)
  have h1 : MemLp (fun ω => W ω * δ k ω) 2 μ := by
    refine hW2.of_le_mul (c := c k) (hW2.aestronglyMeasurable.mul hδ) ?_
    filter_upwards [h.bound k] with ω h2
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
  refine ⟨h1, ?_⟩
  have h3 : Integrable (δ k) μ :=
    (MemLp.of_bound hδ (c k) (by simpa using h.bound k) (p := 1)).integrable le_rfl
  filter_upwards [condExp_mul_of_stronglyMeasurable_left hW (h1.integrable one_le_two) h3,
    h.condExp_eq_zero k] with ω h4 h5
  have h6 : μ[fun ω => W ω * δ k ω | ℱ k] ω = W ω * μ[δ k | ℱ k] ω := h4
  rw [h6, h5]
  simp

/-- One more operation, with the rounding error `W * δ k`: the mean does not change, and the mean
square error increases by at most `v k ^ 2` times the mean of `W ^ 2`. -/
theorem IsRandomRounding.add_mul [IsFiniteMeasure μ] (h : IsRandomRounding μ ℱ δ c v) (k : ℕ)
    {Z W : Ω → ℝ} (hZ : StronglyMeasurable[ℱ k] Z) (hZ2 : MemLp Z 2 μ)
    (hW : StronglyMeasurable[ℱ k] W) (hW2 : MemLp W 2 μ) (z : ℝ) :
    StronglyMeasurable[ℱ (k + 1)] (fun ω => Z ω + W ω * δ k ω) ∧
      MemLp (fun ω => Z ω + W ω * δ k ω) 2 μ ∧
      ∫ ω, (Z ω + W ω * δ k ω) ∂μ = ∫ ω, Z ω ∂μ ∧
      ∫ ω, (Z ω + W ω * δ k ω - z) ^ 2 ∂μ ≤
        ∫ ω, (Z ω - z) ^ 2 ∂μ + v k ^ 2 * ∫ ω, W ω ^ 2 ∂μ := by
  have hk := ℱ.le k
  have hδ := h.stronglyMeasurable k
  obtain ⟨h1, h2⟩ := h.condExp_mul_eq_zero k hW hW2
  refine ⟨(hZ.mono (ℱ.mono k.le_succ)).add ((hW.mono (ℱ.mono k.le_succ)).mul hδ), hZ2.add h1,
    ?_, ?_⟩
  · rw [integral_add (hZ2.integrable one_le_two) (h1.integrable one_le_two),
      ← integral_condExp hk (f := fun ω => W ω * δ k ω), integral_eq_zero_of_ae h2, add_zero]
  · have h3 := integral_norm_add_sq hk (hZ.sub (stronglyMeasurable_const (b := z)))
      (hZ2.sub (memLp_const z)) h1 h2
    simp only [Real.norm_eq_abs, sq_abs, Pi.sub_apply, sub_add_eq_add_sub] at h3
    rw [h3]
    have h4 : Integrable (fun ω => W ω ^ 2 * δ k ω ^ 2) μ := by
      simpa only [mul_pow] using h1.integrable_sq
    have h5 : Integrable (fun ω => δ k ω ^ 2) μ :=
      (MemLp.of_bound (hδ.mono (ℱ.le (k + 1))).aestronglyMeasurable (c k)
        (by simpa using h.bound k) (p := 2)).integrable_sq
    have h6 : μ[fun ω => W ω ^ 2 * δ k ω ^ 2 | ℱ k] ≤ᵐ[μ] fun ω => v k ^ 2 * W ω ^ 2 := by
      filter_upwards [condExp_mul_of_stronglyMeasurable_left (hW.pow 2) h4 h5,
        h.condExp_sq_le k] with ω h7 h8
      have h9 : μ[fun ω => W ω ^ 2 * δ k ω ^ 2 | ℱ k] ω =
        W ω ^ 2 * μ[fun ω => δ k ω ^ 2 | ℱ k] ω := h7
      rw [h9, mul_comm]
      exact mul_le_mul_of_nonneg_right h8 (sq_nonneg _)
    simp only [mul_pow]
    rw [← integral_condExp hk (f := fun ω => W ω ^ 2 * δ k ω ^ 2), ← integral_const_mul]
    exact add_le_add le_rfl
      (integral_mono_ae integrable_condExp (hW2.integrable_sq.const_mul _) h6)

/-- **Mean and variance of a computed sum of products**, when the relative errors of the products
have standard deviation at most `w` and the ones of the sums at most `u`: the bound is the one of
`abs_floatDot_sub_le` with the squares in place of the numbers. -/
theorem IsRandomRounding.integral_floatDot [IsProbabilityMeasure μ] (h : IsRandomRounding μ ℱ δ c v)
    {u w : ℝ} (hw : ∀ k, |v (2 * k)| ≤ w) (hu : ∀ k, |v (2 * k + 1)| ≤ u) (s₀ : ℝ) (x y : ℕ → ℝ)
    (n : ℕ) :
    let S := fun ω => floatDot s₀ x y (fun k => δ (2 * k) ω) (fun k => δ (2 * k + 1) ω) n
    let s := s₀ + ∑ i ∈ range n, x i * y i
    StronglyMeasurable[ℱ (2 * n)] S ∧ MemLp S 2 μ ∧ ∫ ω, S ω ∂μ = s ∧
      ∫ ω, (S ω - s) ^ 2 ∂μ ≤
        ((1 + w ^ 2) * (1 + u ^ 2) ^ n - 1) * (|s₀| + ∑ i ∈ range n, |x i * y i|) ^ 2 := by
  intro S s
  have hw2 : ∀ k, v (2 * k) ^ 2 ≤ w ^ 2 := fun k =>
    sq_le_sq' (by linarith [(abs_le.mp (hw k)).1]) (abs_le.mp (hw k)).2
  have hu2 : ∀ k, v (2 * k + 1) ^ 2 ≤ u ^ 2 := fun k =>
    sq_le_sq' (by linarith [(abs_le.mp (hu k)).1]) (abs_le.mp (hu k)).2
  subst S s
  induction n with
  | zero =>
    refine ⟨stronglyMeasurable_const, memLp_const _, by simp [floatDot], ?_⟩
    simp only [floatDot, range_zero, sum_empty, add_zero, sub_self]
    norm_num
    positivity
  | succ n ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    set S := fun ω => floatDot s₀ x y (fun k => δ (2 * k) ω)
      (fun k => δ (2 * k + 1) ω) n with hS
    set s := s₀ + ∑ i ∈ range n, x i * y i with hs
    set q := x n * y n
    set σ := |s₀| + ∑ i ∈ range n, |x i * y i| with hσ
    have hσ0 : 0 ≤ σ := by positivity
    -- the product, rounded and added to the sum
    obtain ⟨h5, h6, h7, h8⟩ := h.add_mul (2 * n) (Z := fun ω => S ω + q) (W := fun _ => q)
      (h1.add stronglyMeasurable_const) (h2.add (memLp_const q)) stronglyMeasurable_const
      (memLp_const q) (s + q)
    set P := fun ω => S ω + q + q * δ (2 * n) ω with hP
    have h9 : ∫ ω, P ω ∂μ = s + q := by
      rw [h7, integral_add (h2.integrable one_le_two) (integrable_const q), h3]
      simp
    -- the rounding of the new sum
    obtain ⟨h10, h11, h12, h13⟩ := h.add_mul (2 * n + 1) h5 h6 h5 h6 (s + q)
    have h14 : ∀ ω, floatDot s₀ x y (fun k => δ (2 * k) ω)
        (fun k => δ (2 * k + 1) ω) (n + 1) = P ω + P ω * δ (2 * n + 1) ω := fun ω => by
      simp only [floatDot, hP, hS, q]
      ring
    simp only [h14, sum_range_succ, ← add_assoc]
    rw [← hs, ← hσ]
    refine ⟨h10, h11, h12.trans h9, h13.trans ?_⟩
    -- the mean of the square is the square of the mean plus the variance
    have h15 : ∫ ω, P ω ^ 2 ∂μ = ∫ ω, (P ω - (s + q)) ^ 2 ∂μ + (s + q) ^ 2 := by
      have h16 : Integrable (fun ω => 2 * (s + q) * P ω) μ := (h6.integrable one_le_two).const_mul _
      have h17 : ∫ ω, (P ω - (s + q)) ^ 2 ∂μ =
          ∫ ω, (P ω ^ 2 - 2 * (s + q) * P ω + (s + q) ^ 2) ∂μ := by
        congr with ω
        ring
      rw [h17, integral_add (f := fun ω => P ω ^ 2 - 2 * (s + q) * P ω)
        (h6.integrable_sq.sub h16) (integrable_const _), integral_sub h6.integrable_sq h16,
        integral_const_mul, h9]
      simp
      ring
    rw [h15]
    have h16 : ∫ ω, (P ω - (s + q)) ^ 2 ∂μ ≤
        ((1 + w ^ 2) * (1 + u ^ 2) ^ n - 1) * σ ^ 2 + w ^ 2 * q ^ 2 := by
      refine h8.trans (add_le_add ?_ ?_)
      · simpa only [add_sub_add_right_eq_sub] using h4
      · simpa using mul_le_mul_of_nonneg_right (hw2 n) (sq_nonneg q)
    have h17 : 0 ≤ ∫ ω, (P ω - (s + q)) ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
    have h18 : (s + q) ^ 2 ≤ (σ + |q|) ^ 2 := by
      have h19 : |s| ≤ σ := (abs_add_le _ _).trans (add_le_add le_rfl (abs_sum_le_sum_abs _ _))
      rw [← sq_abs (s + q)]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_add_le _ _).trans (add_le_add h19 le_rfl)) 2
    have h19 : 1 ≤ (1 + u ^ 2) ^ n := one_le_pow₀ (by nlinarith [sq_nonneg u])
    have h20 : w ^ 2 ≤ (1 + w ^ 2) * (1 + u ^ 2) ^ n - 1 := by nlinarith [sq_nonneg w]
    have h21 : σ ^ 2 + q ^ 2 ≤ (σ + |q|) ^ 2 := by
      nlinarith [sq_abs q, mul_nonneg hσ0 (abs_nonneg q)]
    have h22 : ((1 + w ^ 2) * (1 + u ^ 2) ^ n - 1) * σ ^ 2 + w ^ 2 * q ^ 2 ≤
        ((1 + w ^ 2) * (1 + u ^ 2) ^ n - 1) * (σ + |q|) ^ 2 := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h21 ((sq_nonneg w).trans h20))
      rw [mul_add]
      gcongr
    calc _ ≤ ∫ ω, (P ω - (s + q)) ^ 2 ∂μ +
          u ^ 2 * (∫ ω, (P ω - (s + q)) ^ 2 ∂μ + (s + q) ^ 2) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right (hu2 n) (by positivity))
      _ = (1 + u ^ 2) * ∫ ω, (P ω - (s + q)) ^ 2 ∂μ + u ^ 2 * (s + q) ^ 2 := by ring
      _ ≤ (1 + u ^ 2) * (((1 + w ^ 2) * (1 + u ^ 2) ^ n - 1) * (σ + |q|) ^ 2) +
          u ^ 2 * (σ + |q|) ^ 2 := by
          gcongr
          exact h16.trans h22
      _ = _ := by ring

/-- **Probability of a large error** (Chebyshev): with `a` equal to `t` times the bound of the
standard deviation, the probability is at most `1 / t ^ 2`. -/
theorem IsRandomRounding.measure_floatDot_ge_le [IsProbabilityMeasure μ]
    (h : IsRandomRounding μ ℱ δ c v) {u w : ℝ} (hw : ∀ k, |v (2 * k)| ≤ w)
    (hu : ∀ k, |v (2 * k + 1)| ≤ u) (s₀ : ℝ) (x y : ℕ → ℝ) (n : ℕ) {a : ℝ} (ha : 0 < a) :
    μ.real {ω | a ≤ |floatDot s₀ x y (fun k => δ (2 * k) ω) (fun k => δ (2 * k + 1) ω) n -
      (s₀ + ∑ i ∈ range n, x i * y i)|} ≤
      ((1 + w ^ 2) * (1 + u ^ 2) ^ n - 1) * (|s₀| + ∑ i ∈ range n, |x i * y i|) ^ 2 / a ^ 2 := by
  obtain ⟨-, h1, -, h2⟩ := h.integral_floatDot hw hu s₀ x y n
  rw [le_div_iff₀ (by positivity), mul_comm]
  refine le_trans ?_ h2
  refine le_trans (le_of_eq ?_) (mul_meas_ge_le_integral_of_nonneg
    (.of_forall fun ω => sq_nonneg _) (h1.sub (memLp_const _)).integrable_sq (a ^ 2))
  congr with ω
  simp [sq_le_sq, abs_of_pos ha]

end NumericalAnalysis
