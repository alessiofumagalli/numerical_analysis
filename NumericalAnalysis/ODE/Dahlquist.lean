/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.ODE.Multistep

/-!
# Theorem of Dahlquist

A linear multistep method is convergent if and only if it is consistent and zero-stable.

## Main results

* `multistep_uniform_convergence`: a consistent and zero-stable method converges uniformly in an
  interval, if the derivative of the solution is only continuous.
* `isConvergentMultistep_iff`: the two conditions are also necessary, already for the equations
  `y' = 0` and `y' = 1`.
-/

@[expose] public section

open Filter Finset Polynomial Set
open scoped Topology

namespace NumericalAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q : ℝ[X]}

/-- **Convergence of a consistent and zero-stable method**, without an order: `ε` is arbitrary, and
`δ` bounds the step size and the errors of the starting values. -/
theorem multistep_uniform_convergence {S : ℝ} (hS : IsZeroStableWith p S) (hp : p.Monic)
    (hk : p.natDegree ≠ 0) (hpq : HasMultistepOrder p q 1) {f : ℝ → E → E} {y : ℝ → E}
    {t₀ T Λ : ℝ} (hT : 0 ≤ T) (hΛ : 0 ≤ Λ) (hf : ∀ t v w, ‖f t v - f t w‖ ≤ Λ * ‖v - w‖)
    (hc : ContinuousOn (fun t => f t (y t)) (Icc t₀ (t₀ + T)))
    (hy : ∀ t ∈ Icc t₀ (t₀ + T), HasDerivWithinAt y (f t (y t)) (Icc t₀ (t₀ + T)) t)
    {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ (h : ℝ) (N : ℕ) (u : ℕ → E), 0 < h → h < δ → N * h ≤ T →
      (∀ n, n + p.natDegree ≤ N → multistepDefect p q h (fun n => f (t₀ + n * h)) u n = 0) →
        (∀ j < p.natDegree, ‖y (t₀ + j * h) - u j‖ ≤ δ) → ∀ n ≤ N, ‖y (t₀ + n * h) - u n‖ ≤ ε := by
  set k := p.natDegree with hkdef
  set A := ∑ i ∈ range (k + 1), (|p.coeff i| * i + |q.coeff i|) with hA
  set B := ∑ i ∈ range (k + 1), |q.coeff i| with hB
  have hS1 : 1 ≤ S := hS.one_le hp hk
  have hA0 : 0 ≤ A := sum_nonneg fun _ _ => by positivity
  have hB0 : 0 ≤ B := sum_nonneg fun _ _ => abs_nonneg _
  set K := S * Real.exp (2 * T * (Λ * S * B)) with hK
  have hK0 : 0 < K := by positivity
  -- variation of the derivative
  set η := ε / (4 * K * (T * A + 1)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨ω, hω, hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hc) η hη0
  set c := Λ * S * |q.coeff k| with hc'
  have hc0 : 0 ≤ c := by positivity
  refine ⟨min (ε / (2 * K)) (min (1 / (2 * (c + 1))) (ω / (k + 1))), by positivity,
    fun h N u hh hδ hN hu h0 n hn => ?_⟩
  obtain ⟨h1, h2, h3⟩ : h < ε / (2 * K) ∧ h < 1 / (2 * (c + 1)) ∧ h < ω / (k + 1) := by
    simpa [lt_min_iff] using hδ
  have hstart : ∀ j < k, ‖y (t₀ + j * h) - u j‖ ≤ ε / (2 * K) := fun j hj =>
    (h0 j hj).trans (min_le_left _ _)
  set κ := 1 - h * Λ * S * |q.coeff k| with hκ
  have hκ2 : 1 / 2 ≤ κ := by
    have h4 : h * (2 * (c + 1)) < 1 := (lt_div_iff₀ (by positivity)).mp h2
    have h5 : h * Λ * S * |q.coeff k| = h * c := by rw [hc']; ring
    rw [hκ, h5]
    nlinarith
  have hκ0 : 0 < κ := by linarith
  have hkh : (k : ℝ) * h < ω := by
    have h4 : h * (k + 1) < ω := (lt_div_iff₀ (by positivity)).mp h3
    nlinarith
  -- the defect of the solution
  have hdef : ∀ m < N + 1 - k,
      ‖multistepDefect p q h (fun n => f (t₀ + n * h)) (fun n => y (t₀ + n * h)) m‖ ≤
        h * (η * A) := by
    intro m hm
    have hmk : m + k ≤ N := by omega
    have hsub : Icc (t₀ + m * h) (t₀ + m * h + k * h) ⊆ Icc t₀ (t₀ + T) := by
      refine Icc_subset_Icc (le_add_of_nonneg_right (by positivity)) ?_
      have h4 : ((m + k : ℕ) : ℝ) * h ≤ N * h := by gcongr
      push_cast at h4
      linarith
    have hl : t₀ + m * h ∈ Icc (t₀ + m * h) (t₀ + m * h + k * h) :=
      ⟨le_rfl, le_add_of_nonneg_right (by positivity)⟩
    have h4 := hpq.norm_sub_le_of_modulus (y := y) (y' := fun t => f t (y t)) hh.le
      (fun s hs => (hy s (hsub hs)).mono hsub) (η := η) fun s hs => by
        rw [← dist_eq_norm]
        refine (hmod s (hsub hs) _ (hsub hl) ?_).le
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
        linarith [hs.2]
    have h5 : ∀ i : ℕ, t₀ + (m + i : ℕ) * h = t₀ + m * h + i * h := fun i => by push_cast; ring
    simp only [multistepDefect, h5]
    exact h4.trans_eq (by ring)
  rcases lt_or_ge n k with hnk | hnk
  · refine (hstart n hnk).trans ?_
    rw [div_le_iff₀ (by positivity)]
    have h4 : 1 ≤ K := by
      rw [hK]
      exact one_le_mul_of_one_le_of_one_le hS1 (Real.one_le_exp (by positivity))
    nlinarith
  · have h4 := hS.norm_sub_le hp hk (v := fun n => y (t₀ + n * h)) (N := N + 1 - k) hh.le hΛ
      (by positivity : 0 ≤ η * A) (fun n => hf _) hκ hκ0 (fun m hm => hu m (by omega)) hdef hstart
      le_rfl n (by omega)
    have hs : ((N + 1 - k : ℕ) : ℝ) * h ≤ T := by
      have h5 : ((N + 1 - k : ℕ) : ℝ) ≤ N := by exact_mod_cast (by omega : N + 1 - k ≤ N)
      exact (mul_le_mul_of_nonneg_right h5 hh.le).trans hN
    have hinv : ∀ {a : ℝ}, 0 ≤ a → a / κ ≤ 2 * a := fun {a} ha => by
      rw [div_le_iff₀ hκ0]
      nlinarith
    have h6 : ((N + 1 - k : ℕ) : ℝ) * h * (η * A) / κ ≤ 2 * (T * (η * A)) :=
      (hinv (by positivity)).trans (by gcongr)
    have h7 : ((N + 1 - k : ℕ) : ℝ) * h * (Λ * S * B / κ) ≤ 2 * T * (Λ * S * B) :=
      (mul_le_mul hs (hinv (by positivity)) (by positivity) hT).trans_eq (by ring)
    have h8 : K * (2 * (T * (η * A))) ≤ ε / 2 := by
      have h9 : K * (2 * (T * (η * A))) = ε / 2 * (T * A / (T * A + 1)) := by
        rw [hη]
        field_simp
        ring
      rw [h9]
      exact mul_le_of_le_one_right (by positivity)
        (div_le_one_of_le₀ (by linarith) (by positivity))
    calc ‖y (t₀ + n * h) - u n‖ ≤ S * (ε / (2 * K) + 2 * (T * (η * A))) *
          Real.exp (2 * T * (Λ * S * B)) := h4.trans (by gcongr)
      _ = ε / 2 + K * (2 * (T * (η * A))) := by
        rw [hK]
        field_simp
      _ ≤ ε := by linarith

/-- **Convergence of a multistep method** for the scalar equations `y' = f t y` in `[0, 1]`, with
`N` steps of size `1 / N`: if the starting values tend to `y 0`, the last value tends to `y 1`. -/
def IsConvergentMultistep (p q : ℝ[X]) : Prop :=
  ∀ (f : ℝ → ℝ → ℝ) (y : ℝ → ℝ) (Λ : ℝ), (∀ t v w, |f t v - f t w| ≤ Λ * |v - w|) →
    ContinuousOn (fun t => f t (y t)) (Icc 0 1) →
    (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt y (f t (y t)) (Icc 0 1) t) → ∀ u : ℕ → ℕ → ℝ,
      (∀ N n, n + p.natDegree ≤ N →
        multistepDefect p q (1 / N) (fun m => f (m * (1 / N))) (u N) n = 0) →
      (∀ j < p.natDegree, Tendsto (fun N => u N j) atTop (𝓝 (y 0))) →
        Tendsto (fun N => u N N) atTop (𝓝 (y 1))

/-- The equation `y' = 0` needs bounded solutions of the homogeneous difference equation. -/
theorem IsConvergentMultistep.exists_bound (h : IsConvergentMultistep p q) {w : ℕ → ℝ}
    (hw : ∀ n, ∑ i ∈ range (p.natDegree + 1), p.coeff i * w (n + i) = 0) :
    ∃ C, ∀ n, |w n| ≤ C := by
  by_contra! hC
  -- the solution divided by its largest value up to `N`
  let c : ℕ → ℝ := partialSups fun n => |w n|
  have hwc : ∀ n, |w n| ≤ c n := fun n => le_partialSups (fun n => |w n|) n
  have hmono : Monotone c := (partialSups fun n => |w n|).monotone
  have hc : Tendsto c atTop atTop := tendsto_atTop_atTop_of_monotone hmono fun b => by
    obtain ⟨n, hn⟩ := hC b
    exact ⟨n, hn.le.trans (hwc n)⟩
  have h1 := h (fun _ _ => 0) (fun _ => 0) 0 (by simp) continuousOn_const
    (fun t _ => hasDerivWithinAt_const t _ _) (fun N n => w n / c N) (fun N n _ => by
      have h2 : ∑ i ∈ range (p.natDegree + 1), p.coeff i * (w (n + i) / c N) = 0 := by
        rw [← zero_div (c N), ← hw n, sum_div]
        exact sum_congr rfl fun i _ => by ring
      simpa [multistepDefect] using h2)
    fun j _ => hc.const_div_atTop (w j)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (((tendsto_order.mp h1.abs).2 (1 / 2) (by norm_num)).and (hc.eventually_gt_atTop 0))
  have h2 : ∀ n, c (N₀ + n) ≤ c N₀ := fun n => by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      obtain ⟨h3, h4⟩ := hN₀ (N₀ + (n + 1)) (by omega)
      rw [abs_div, abs_of_pos h4, div_lt_iff₀ h4] at h3
      have h5 : c (N₀ + (n + 1)) = max (c (N₀ + n)) |w (N₀ + (n + 1))| :=
        partialSups_add_one (fun n => |w n|) (N₀ + n)
      rcases max_choice (c (N₀ + n)) |w (N₀ + (n + 1))| with h6 | h6
      · rw [h5, h6]
        exact ih
      · rw [← h5] at h6
        linarith
  obtain ⟨n, hn⟩ := hC (c N₀)
  rcases le_total n N₀ with h3 | h3
  · exact hn.not_ge ((hwc n).trans (hmono h3))
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h3
    exact hn.not_ge ((hwc _).trans (h2 m))

/-- **Theorem of Dahlquist**: a multistep method is convergent if and only if it is zero-stable and
consistent. -/
theorem isConvergentMultistep_iff (hp : p.Monic) (hk : p.natDegree ≠ 0) :
    IsConvergentMultistep p q ↔
      IsZeroStable (p.map (algebraMap ℝ ℂ)) ∧ HasMultistepOrder p q 1 := by
  rw [isZeroStable_map_iff hp]
  constructor
  · intro h
    have hbd : ∃ S, IsZeroStableWith p S :=
      (exists_isZeroStableWith_iff hp).mpr fun w hw => h.exists_bound hw
    -- `y = 1`
    have h0 : ∑ i ∈ range (p.natDegree + 1), p.coeff i = 0 := by
      obtain ⟨w, hw, hw0⟩ := exists_homogeneous hp fun _ => 1
      have h1 : Tendsto w atTop (𝓝 1) := h (fun _ _ => 0) (fun _ => 1) 0 (by simp)
        continuousOn_const (fun t _ => hasDerivWithinAt_const t _ _) (fun _ => w)
        (fun N n _ => by simpa [multistepDefect] using hw n)
        fun j hj => by simp [hw0 j hj]
      have h2 : Tendsto (fun n => ∑ i ∈ range (p.natDegree + 1), p.coeff i * w (n + i)) atTop
          (𝓝 (∑ i ∈ range (p.natDegree + 1), p.coeff i * 1)) :=
        tendsto_finsetSum _ fun i _ => (h1.comp (tendsto_add_atTop_nat i)).const_mul _
      simp only [hw, mul_one] at h2
      exact tendsto_nhds_unique h2 tendsto_const_nhds |>.symm ▸ rfl
    set a := ∑ i ∈ range (p.natDegree + 1), p.coeff i * (i : ℝ) with ha
    set b := ∑ i ∈ range (p.natDegree + 1), q.coeff i with hb
    have hlin : ∀ n : ℕ, ∑ i ∈ range (p.natDegree + 1), p.coeff i * ((n + i : ℕ) : ℝ) = a :=
      fun n => by
        have h1 : ∀ i : ℕ, p.coeff i * ((n + i : ℕ) : ℝ) = n * p.coeff i + p.coeff i * i :=
          fun i => by push_cast; ring
        simp only [h1, sum_add_distrib, ← mul_sum, h0, mul_zero, zero_add, ha]
    have ha0 : a ≠ 0 := fun h1 => by
      obtain ⟨C, hC⟩ := h.exists_bound (w := fun n => n) fun n => by rw [hlin, h1]
      obtain ⟨n, hn⟩ := exists_nat_gt C
      exact hn.not_ge ((le_abs_self _).trans (hC n))
    -- `y = t`
    have h1 := h (fun _ _ => 1) id 0 (by simp) continuousOn_const
      (fun t _ => (hasDerivAt_id t).hasDerivWithinAt) (fun N n => n * (1 / N) * (b / a))
      (fun N n _ => by
        have h2 : ∑ i ∈ range (p.natDegree + 1),
            p.coeff i * (((n + i : ℕ) : ℝ) * (1 / N) * (b / a)) = 1 / N * b := by
          calc _ = (∑ i ∈ range (p.natDegree + 1), p.coeff i * ((n + i : ℕ) : ℝ)) *
                (1 / N * (b / a)) := by
                rw [sum_mul]
                exact sum_congr rfl fun i _ => by ring
            _ = _ := by
                rw [hlin]
                field_simp
        simp only [multistepDefect, smul_eq_mul, mul_one, ← hb]
        rw [h2, sub_self])
      fun j _ => by
        have h2 := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (j : ℝ)
        simpa using h2.mul_const (b / a)
    have h2 : Tendsto (fun N : ℕ => (N : ℝ) * (1 / N) * (b / a)) atTop (𝓝 (b / a)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with N hN
      have h3 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
      field_simp
    have h3 : b / a = 1 := tendsto_nhds_unique h2 h1
    refine ⟨hbd, fun m hm => ?_⟩
    interval_cases m
    · simpa using h0
    · simpa using ((div_eq_one_iff_eq ha0).mp h3).symm
  · rintro ⟨⟨S, hS⟩, hpq⟩ f y Λ hf hc hy u hu h0
    have hΛ : 0 ≤ Λ := by simpa using (abs_nonneg _).trans (hf 0 1 0)
    have hy0 : ContinuousWithinAt y (Icc 0 1) 0 :=
      (hy 0 (left_mem_Icc.mpr zero_le_one)).continuousWithinAt
    refine Metric.tendsto_atTop'.mpr fun ε hε => ?_
    obtain ⟨δ, hδ, hconv⟩ := multistep_uniform_convergence hS hp hk hpq (t₀ := 0) zero_le_one hΛ
      hf (by simpa using hc) (by simpa using hy) (half_pos hε)
    -- the starting values of the solution tend to `y 0`
    have hstart : ∀ j < p.natDegree,
        ∀ᶠ N : ℕ in atTop, |y (0 + j * (1 / N)) - u N j| ≤ δ := fun j hj => by
      have h1 : Tendsto (fun N : ℕ => (0 : ℝ) + j * (1 / N)) atTop (𝓝[Icc 0 1] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨by
          simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (j : ℝ), ?_⟩
        filter_upwards [eventually_ge_atTop (j + 1)] with N hN
        have h2 : (0 : ℝ) < N := by exact_mod_cast (Nat.succ_pos j).trans_le hN
        have h3 : (j : ℝ) ≤ N := by exact_mod_cast (Nat.le_succ j).trans hN
        rw [zero_add, mul_one_div]
        exact ⟨by positivity, (div_le_one h2).mpr h3⟩
      have h2 : Tendsto (fun N : ℕ => y (0 + j * (1 / N)) - u N j) atTop (𝓝 (y 0 - y 0)) :=
        (hy0.tendsto.comp h1).sub (h0 j hj)
      rw [sub_self] at h2
      filter_upwards [(Metric.tendsto_nhds.mp h2) δ hδ] with N hN
      simpa using hN.le
    have hall : ∀ᶠ N : ℕ in atTop, ∀ j < p.natDegree, |y (0 + j * (1 / N)) - u N j| ≤ δ := by
      have h1 := (Finset.eventually_all (range p.natDegree)).mpr
        fun j hj => hstart j (mem_range.mp hj)
      filter_upwards [h1] with N hN j hj using hN j (mem_range.mpr hj)
    have hsmall : ∀ᶠ N : ℕ in atTop, (1 : ℝ) / N < δ :=
      (tendsto_order.mp tendsto_one_div_atTop_nhds_zero_nat).2 δ hδ
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hall.and (hsmall.and (eventually_gt_atTop 0)))
    refine ⟨N₀, fun N hN => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hN₀ N hN.le
    have h4 : (0 : ℝ) < N := by exact_mod_cast h3
    have h5 := hconv (1 / N) N (u N) (by positivity) h2 (by field_simp; exact le_rfl)
      (fun n hn => by simpa using hu N n hn) h1 N le_rfl
    rw [zero_add, mul_one_div_cancel h4.ne', ← dist_eq_norm, dist_comm] at h5
    linarith

end NumericalAnalysis
