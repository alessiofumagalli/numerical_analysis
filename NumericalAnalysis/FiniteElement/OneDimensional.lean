/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import Mathlib

/-!
# Piecewise linear finite elements in one dimension

`- u'' = f` on `[x 0, x N]`, mesh `x 0 < x 1 < ... < x N`. A piecewise linear function is given by
its nodal values `V`, with slope `slope₁ x V i` on `[x i, x (i + 1)]`.

## Main results

* `IsP1Solution.eq_nodal`: the finite element solution is exact at the nodes.
* `IsP1Solution.energy_error_le`: the energy error is at most `h² / 2 ∫ f²` (squared norms).
* `IsP1Solution.l2_error_le`: the `L²` error is at most `h⁴ / 4 ∫ f²` (squared norms).
-/

@[expose] public section

open Finset MeasureTheory
open scoped Interval

namespace NumericalAnalysis

/-- Cauchy-Schwarz with a constant. -/
theorem sq_integral_le {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hg : ContinuousOn g (Set.Icc a b)) :
    (∫ t in a..b, g t) ^ 2 ≤ (b - a) * ∫ t in a..b, g t ^ 2 := by
  rcases hab.eq_or_lt with rfl | hab'
  · simp
  have hd : 0 < b - a := sub_pos.mpr hab'
  rw [← Set.uIcc_of_le hab] at hg
  have hi := hg.intervalIntegrable (μ := volume)
  have hi2 : IntervalIntegrable (fun t => g t ^ 2) volume a b := (hg.pow 2).intervalIntegrable
  set I := ∫ t in a..b, g t
  have h1 : 0 ≤ ∫ t in a..b, (g t - I / (b - a)) ^ 2 :=
    intervalIntegral.integral_nonneg hab fun t _ => sq_nonneg _
  have h2 : ∫ t in a..b, (g t - I / (b - a)) ^ 2 =
      (∫ t in a..b, g t ^ 2) - 2 * (I / (b - a)) * I + (b - a) * (I / (b - a)) ^ 2 := by
    have h3 : ∀ t, (g t - I / (b - a)) ^ 2 =
        g t ^ 2 - 2 * (I / (b - a)) * g t + (I / (b - a)) ^ 2 := fun t => by ring
    simp only [h3]
    rw [intervalIntegral.integral_add (hi2.sub (hi.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_sub hi2 (hi.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul]
  rw [h2] at h1
  have h4 : 2 * (I / (b - a)) * I - (b - a) * (I / (b - a)) ^ 2 = I ^ 2 / (b - a) := by
    field_simp
    ring
  have h5 : I ^ 2 / (b - a) ≤ ∫ t in a..b, g t ^ 2 := by linarith
  rw [div_le_iff₀ hd] at h5
  linarith

/-- On one element, a function that vanishes at the endpoints: `∫ w'² ≤ h² / 2 ∫ w''²`. -/
theorem integral_deriv_sq_le {w w' g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hw : ∀ t ∈ Set.Icc a b, HasDerivAt w (w' t) t)
    (hw' : ∀ t ∈ Set.Icc a b, HasDerivAt w' (g t) t) (hg : ContinuousOn g (Set.Icc a b))
    (ha : w a = 0) (hb : w b = 0) :
    ∫ t in a..b, w' t ^ 2 ≤ (b - a) ^ 2 / 2 * ∫ t in a..b, g t ^ 2 := by
  obtain ⟨ξ, hξ, hξ0⟩ := exists_hasDerivAt_eq_zero hab
    (fun t ht => (hw t ht).continuousAt.continuousWithinAt) (ha.trans hb.symm)
    (fun t ht => hw t (Set.Ioo_subset_Icc_self ht))
  have hξ' := Set.Ioo_subset_Icc_self hξ
  set I := ∫ t in a..b, g t ^ 2
  have hgi : IntervalIntegrable (fun t => g t ^ 2) volume a b := by
    rw [← Set.uIcc_of_le hab.le] at hg
    exact (hg.pow 2).intervalIntegrable
  have hI : 0 ≤ I := intervalIntegral.integral_nonneg hab.le fun t _ => sq_nonneg _
  -- from the point where `w'` vanishes
  have key : ∀ c ∈ Set.Icc a b, ∀ d ∈ Set.Icc a b, c ≤ d → (w' d - w' c) ^ 2 ≤ (d - c) * I := by
    intro c hc d hd hcd
    have hsub : Set.Icc c d ⊆ Set.Icc a b := Set.Icc_subset_Icc hc.1 hd.2
    have h1 : ∫ t in c..d, g t = w' d - w' c :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => hw' t (hsub (by rwa [Set.uIcc_of_le hcd] at ht)))
        ((hg.mono (by rw [Set.uIcc_of_le hcd]; exact hsub)).intervalIntegrable)
    rw [← h1]
    refine (sq_integral_le hcd (hg.mono hsub)).trans
      (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hcd))
    exact intervalIntegral.integral_mono_interval hc.1 hcd hd.2
      (Filter.Eventually.of_forall fun t => sq_nonneg (g t)) hgi
  have hbound : ∀ t ∈ Set.Icc a b, w' t ^ 2 ≤ |t - ξ| * I := fun t ht => by
    rcases le_total ξ t with h | h
    · have := key ξ hξ' t ht h
      rwa [hξ0, sub_zero, ← abs_of_nonneg (sub_nonneg.mpr h)] at this
    · have := key t ht ξ hξ' h
      rwa [hξ0, zero_sub, neg_sq, ← abs_of_nonneg (sub_nonneg.mpr h), abs_sub_comm] at this
  have hw'c : ContinuousOn (fun t => w' t ^ 2) [[a, b]] := by
    rw [Set.uIcc_of_le hab.le]
    exact fun t ht => ((hw' t ht).continuousAt.pow 2).continuousWithinAt
  have habs : Continuous fun t : ℝ => |t - ξ| := by fun_prop
  have hint : ∫ t in a..b, |t - ξ| = ((ξ - a) ^ 2 + (b - ξ) ^ 2) / 2 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := ξ) (habs.intervalIntegrable _ _)
      (habs.intervalIntegrable _ _)]
    have h1 : ∫ t in a..ξ, |t - ξ| = ∫ t in a..ξ, (ξ - t) :=
      intervalIntegral.integral_congr fun t ht => by
        rw [Set.uIcc_of_le hξ.1.le] at ht
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.2)]
    have h2 : ∫ t in ξ..b, |t - ξ| = ∫ t in ξ..b, (t - ξ) :=
      intervalIntegral.integral_congr fun t ht => by
        rw [Set.uIcc_of_le hξ.2.le] at ht
        exact abs_of_nonneg (sub_nonneg.mpr ht.1)
    rw [h1, h2]
    simp only [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (continuous_id'.intervalIntegrable _ _), intervalIntegral.integral_sub
      (continuous_id'.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
      integral_id, intervalIntegral.integral_const, smul_eq_mul]
    ring
  calc _ ≤ ∫ t in a..b, |t - ξ| * I :=
        intervalIntegral.integral_mono_on hab.le hw'c.intervalIntegrable
          ((habs.mul continuous_const).intervalIntegrable _ _) hbound
    _ = ((ξ - a) ^ 2 + (b - ξ) ^ 2) / 2 * I := by rw [intervalIntegral.integral_mul_const, hint]
    _ ≤ _ := by
        gcongr
        nlinarith [mul_nonneg (sub_nonneg.mpr hξ.1.le) (sub_nonneg.mpr hξ.2.le)]

/-- On one element, a function that vanishes at the left endpoint: `∫ w² ≤ h² / 2 ∫ w'²`. -/
theorem integral_sq_le_integral_deriv_sq {w w' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hw : ∀ t ∈ Set.Icc a b, HasDerivAt w (w' t) t) (hw' : ContinuousOn w' (Set.Icc a b))
    (ha : w a = 0) : ∫ t in a..b, w t ^ 2 ≤ (b - a) ^ 2 / 2 * ∫ t in a..b, w' t ^ 2 := by
  set I := ∫ t in a..b, w' t ^ 2
  have hi : IntervalIntegrable (fun t => w' t ^ 2) volume a b := by
    rw [← Set.uIcc_of_le hab] at hw'
    exact (hw'.pow 2).intervalIntegrable
  have h1 : ∀ t ∈ Set.Icc a b, w t ^ 2 ≤ (t - a) * I := fun t ht => by
    have hsub : Set.Icc a t ⊆ Set.Icc a b := Set.Icc_subset_Icc_right ht.2
    have h2 : ∫ r in a..t, w' r = w t := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r hr => hw r (hsub (by rwa [Set.uIcc_of_le ht.1] at hr)))
        ((hw'.mono (by rw [Set.uIcc_of_le ht.1]; exact hsub)).intervalIntegrable), ha, sub_zero]
    rw [← h2]
    exact (sq_integral_le ht.1 (hw'.mono hsub)).trans (mul_le_mul_of_nonneg_left
      (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (Filter.Eventually.of_forall fun t => sq_nonneg (w' t)) hi) (sub_nonneg.mpr ht.1))
  have hwc : ContinuousOn (fun t => w t ^ 2) [[a, b]] := by
    rw [Set.uIcc_of_le hab]
    exact fun t ht => ((hw t ht).continuousAt.pow 2).continuousWithinAt
  have hc : Continuous fun t : ℝ => (t - a) * I := by fun_prop
  refine (intervalIntegral.integral_mono_on hab hwc.intervalIntegrable
    (hc.intervalIntegrable _ _) h1).trans (le_of_eq ?_)
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub
    (continuous_id'.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- Slope on the element `i` of the piecewise linear function with nodal values `V`. -/
noncomputable def slope₁ (x V : ℕ → ℝ) (i : ℕ) : ℝ := (V (i + 1) - V i) / (x (i + 1) - x i)

/-- `U` are the nodal values of the finite element solution of `- u'' = f` with boundary values
`α` and `β`: `∫ uₕ' vₕ' = ∫ f vₕ` for all the piecewise linear `vₕ` that vanish at the boundary. -/
structure IsP1Solution (x : ℕ → ℝ) (N : ℕ) (f : ℝ → ℝ) (α β : ℝ) (U : ℕ → ℝ) : Prop where
  left : U 0 = α
  right : U N = β
  galerkin (V : ℕ → ℝ) (h0 : V 0 = 0) (hN : V N = 0) :
    ∑ i ∈ range N, (x (i + 1) - x i) * (slope₁ x U i * slope₁ x V i) =
      ∑ i ∈ range N, ∫ t in x i..x (i + 1), f t * (V i + slope₁ x V i * (t - x i))

variable {x : ℕ → ℝ} {N : ℕ} {f u u' : ℝ → ℝ} {U : ℕ → ℝ}

/-- The exact solution satisfies the discrete equations, with its nodal values. -/
theorem sum_slope_mul_slope_eq (hx : StrictMono x)
    (hu : ∀ t ∈ Set.Icc (x 0) (x N), HasDerivAt u (u' t) t)
    (hu' : ∀ t ∈ Set.Icc (x 0) (x N), HasDerivAt u' (-f t) t)
    (hf : ContinuousOn f (Set.Icc (x 0) (x N))) {V : ℕ → ℝ} (h0 : V 0 = 0) (hN : V N = 0) :
    ∑ i ∈ range N, (x (i + 1) - x i) * (slope₁ x (fun i => u (x i)) i * slope₁ x V i) =
      ∑ i ∈ range N, ∫ t in x i..x (i + 1), f t * (V i + slope₁ x V i * (t - x i)) := by
  have h1 : ∀ i ∈ range N, ∫ t in x i..x (i + 1), f t * (V i + slope₁ x V i * (t - x i)) =
      (x (i + 1) - x i) * (slope₁ x (fun i => u (x i)) i * slope₁ x V i) -
        (u' (x (i + 1)) * V (i + 1) - u' (x i) * V i) := fun i hi => by
    have hi' : x i < x (i + 1) := hx i.lt_succ_self
    have hd : x (i + 1) - x i ≠ 0 := (sub_pos.mpr hi').ne'
    have hsub : [[x i, x (i + 1)]] ⊆ Set.Icc (x 0) (x N) := by
      rw [Set.uIcc_of_le hi'.le]
      exact Set.Icc_subset_Icc (hx.monotone i.zero_le) (hx.monotone (mem_range.mp hi))
    have hfi := (hf.mono hsub).intervalIntegrable (μ := volume)
    have hu'c : ContinuousOn u' [[x i, x (i + 1)]] := fun t ht =>
      (hu' t (hsub ht)).continuousAt.continuousWithinAt
    have hv : ∀ t ∈ [[x i, x (i + 1)]],
        HasDerivAt (fun t => V i + slope₁ x V i * (t - x i)) (slope₁ x V i) t := fun t _ => by
      simpa using (((hasDerivAt_id t).sub_const (x i)).const_mul (slope₁ x V i)).const_add (V i)
    have h2 := intervalIntegral.integral_deriv_mul_eq_sub (fun t ht => hu' t (hsub ht)) hv
      hfi.neg intervalIntegrable_const
    have h3 : ∫ t in x i..x (i + 1), u' t = u (x (i + 1)) - u (x i) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hu t (hsub ht))
        hu'c.intervalIntegrable
    have h4 : V i + slope₁ x V i * (x (i + 1) - x i) = V (i + 1) := by
      rw [slope₁, div_mul_cancel₀ _ hd]; ring
    have h5 : (x (i + 1) - x i) * (slope₁ x (fun i => u (x i)) i * slope₁ x V i) =
        (u (x (i + 1)) - u (x i)) * slope₁ x V i := by
      simp only [slope₁]; field_simp
    have h6 : ∀ t, -f t * (V i + slope₁ x V i * (t - x i)) + u' t * slope₁ x V i =
        u' t * slope₁ x V i - f t * (V i + slope₁ x V i * (t - x i)) := fun t => by ring
    have hfv : IntervalIntegrable (fun t => f t * (V i + slope₁ x V i * (t - x i))) volume
        (x i) (x (i + 1)) := hfi.mul_continuousOn (by fun_prop)
    simp only [h6] at h2
    rw [intervalIntegral.integral_sub (hu'c.intervalIntegrable.mul_const _) hfv,
      intervalIntegral.integral_mul_const, h3, h4, sub_self, mul_zero, add_zero] at h2
    rw [h5]
    linarith
  rw [sum_congr rfl h1, sum_sub_distrib, sum_range_sub (fun i => u' (x i) * V i), h0, hN]
  ring

/-- **The finite element solution is exact at the nodes.** -/
theorem IsP1Solution.eq_nodal (hx : StrictMono x)
    (hu : ∀ t ∈ Set.Icc (x 0) (x N), HasDerivAt u (u' t) t)
    (hu' : ∀ t ∈ Set.Icc (x 0) (x N), HasDerivAt u' (-f t) t)
    (hf : ContinuousOn f (Set.Icc (x 0) (x N))) (h : IsP1Solution x N f (u (x 0)) (u (x N)) U) :
    ∀ i ≤ N, U i = u (x i) := by
  let V : ℕ → ℝ := fun i => U i - u (x i)
  have h0 : V 0 = 0 := sub_eq_zero.mpr h.left
  have hN : V N = 0 := sub_eq_zero.mpr h.right
  have h1 := (h.galerkin V h0 hN).trans (sum_slope_mul_slope_eq hx hu hu' hf h0 hN).symm
  have hpos : ∀ i, 0 < x (i + 1) - x i := fun i => sub_pos.mpr (hx i.lt_succ_self)
  have h2 : ∑ i ∈ range N, (x (i + 1) - x i) * slope₁ x V i ^ 2 = 0 := by
    rw [← sub_eq_zero, ← sum_sub_distrib] at h1
    rw [← h1]
    refine sum_congr rfl fun i _ => ?_
    have : slope₁ x V i = slope₁ x U i - slope₁ x (fun i => u (x i)) i := by
      simp only [slope₁, V]; ring
    rw [← mul_sub, ← sub_mul, ← this]
    ring
  rw [sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hpos i).le (sq_nonneg _)] at h2
  have h3 : ∀ i ≤ N, V i = 0 := fun i => by
    induction i with
    | zero => exact fun _ => h0
    | succ i ih =>
      intro hi
      have h4 := h2 i (mem_range.mpr hi)
      rw [mul_eq_zero, or_iff_right (hpos i).ne', sq_eq_zero_iff, slope₁, div_eq_zero_iff,
        or_iff_left (hpos i).ne', ih (by omega), sub_zero] at h4
      exact h4
  exact fun i hi => sub_eq_zero.mp (h3 i hi)

/-- **Energy error of piecewise linear finite elements**: `|u - uₕ|₁² ≤ h² / 2 ‖f‖²`, where `h` is
the largest element. -/
theorem IsP1Solution.energy_error_le (hx : StrictMono x)
    (hu : ∀ t ∈ Set.Icc (x 0) (x N), HasDerivAt u (u' t) t)
    (hu' : ∀ t ∈ Set.Icc (x 0) (x N), HasDerivAt u' (-f t) t)
    (hf : ContinuousOn f (Set.Icc (x 0) (x N))) (h : IsP1Solution x N f (u (x 0)) (u (x N)) U)
    {η : ℝ} (hη : ∀ i < N, x (i + 1) - x i ≤ η) :
    ∑ i ∈ range N, ∫ t in x i..x (i + 1), (u' t - slope₁ x U i) ^ 2 ≤
      η ^ 2 / 2 * ∫ t in x 0..x N, f t ^ 2 := by
  have hnod := h.eq_nodal hx hu hu' hf
  have hsub : ∀ i < N, Set.Icc (x i) (x (i + 1)) ⊆ Set.Icc (x 0) (x N) := fun i hi =>
    Set.Icc_subset_Icc (hx.monotone i.zero_le) (hx.monotone hi)
  rw [← intervalIntegral.sum_integral_adjacent_intervals fun i hi => by
    refine ((hf.mono ?_).pow 2).intervalIntegrable
    rw [Set.uIcc_of_le (hx i.lt_succ_self).le]
    exact hsub i hi, mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hi := mem_range.mp hi
  have hlt : x i < x (i + 1) := hx i.lt_succ_self
  have hd : x (i + 1) - x i ≠ 0 := (sub_pos.mpr hlt).ne'
  have h1 := integral_deriv_sq_le (w := fun t => u t - (U i + slope₁ x U i * (t - x i)))
    (w' := fun t => u' t - slope₁ x U i) (g := fun t => -f t) hlt
    (fun t ht => (hu t (hsub i hi ht)).sub (by
      simpa using (((hasDerivAt_id t).sub_const (x i)).const_mul (slope₁ x U i)).const_add (U i)))
    (fun t ht => (hu' t (hsub i hi ht)).sub_const _) (hf.mono (hsub i hi)).neg
    (by simp [hnod i hi.le])
    (by
      rw [slope₁, div_mul_cancel₀ _ hd, hnod (i + 1) hi]
      ring)
  simp only [neg_sq] at h1
  refine h1.trans ?_
  have h2 : 0 ≤ ∫ t in x i..x (i + 1), f t ^ 2 :=
    intervalIntegral.integral_nonneg hlt.le fun t _ => sq_nonneg _
  have h3 := hη i hi
  have h4 := (sub_pos.mpr hlt).le
  gcongr

/-- **`L²` error of piecewise linear finite elements**: `‖u - uₕ‖² ≤ h⁴ / 4 ‖f‖²`. -/
theorem IsP1Solution.l2_error_le (hx : StrictMono x)
    (hu : ∀ t ∈ Set.Icc (x 0) (x N), HasDerivAt u (u' t) t)
    (hu' : ∀ t ∈ Set.Icc (x 0) (x N), HasDerivAt u' (-f t) t)
    (hf : ContinuousOn f (Set.Icc (x 0) (x N))) (h : IsP1Solution x N f (u (x 0)) (u (x N)) U)
    {η : ℝ} (hη : ∀ i < N, x (i + 1) - x i ≤ η) :
    ∑ i ∈ range N, ∫ t in x i..x (i + 1), (u t - (U i + slope₁ x U i * (t - x i))) ^ 2 ≤
      η ^ 4 / 4 * ∫ t in x 0..x N, f t ^ 2 := by
  have hnod := h.eq_nodal hx hu hu' hf
  have h1 := mul_le_mul_of_nonneg_left (h.energy_error_le hx hu hu' hf hη)
    (by positivity : 0 ≤ η ^ 2 / 2)
  refine le_trans ?_ (h1.trans (le_of_eq (by ring)))
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hi := mem_range.mp hi
  have hlt : x i < x (i + 1) := hx i.lt_succ_self
  have hsub : Set.Icc (x i) (x (i + 1)) ⊆ Set.Icc (x 0) (x N) :=
    Set.Icc_subset_Icc (hx.monotone i.zero_le) (hx.monotone hi)
  refine (integral_sq_le_integral_deriv_sq hlt.le
    (w := fun t => u t - (U i + slope₁ x U i * (t - x i))) (w' := fun t => u' t - slope₁ x U i)
    (fun t ht => (hu t (hsub ht)).sub (by
      simpa using (((hasDerivAt_id t).sub_const (x i)).const_mul (slope₁ x U i)).const_add (U i)))
    (fun t ht => ((hu' t (hsub ht)).continuousAt.sub continuousAt_const).continuousWithinAt)
    (by simp [hnod i hi.le])).trans ?_
  have h2 : 0 ≤ ∫ t in x i..x (i + 1), (u' t - slope₁ x U i) ^ 2 :=
    intervalIntegral.integral_nonneg hlt.le fun t _ => sq_nonneg _
  have h3 := hη i hi
  have h4 := (sub_pos.mpr hlt).le
  gcongr

end NumericalAnalysis
