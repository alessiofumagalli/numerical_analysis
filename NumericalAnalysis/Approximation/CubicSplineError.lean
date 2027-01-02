/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Approximation.CubicSpline
public import NumericalAnalysis.Approximation.Hermite
public import NumericalAnalysis.Approximation.LinearInterpolation

/-!
# Errors of the interpolation with cubic splines

The spline `s` interpolates `f` at the nodes, and at each endpoint it has the first or the second
derivative of `f`. The steps are at most `h`, and the fourth derivative of `f` is at most `M`.

## Main results

Theorem of Hall and Meyer, with the constants of the original article:

* `IsSpline.abs_sub_le`: `|f - s| ≤ 5 / 384 M h ^ 4`.
* `IsSpline.abs_deriv_sub_le`: `|f' - s'| ≤ M / 24 h ^ 3`.
* `IsSpline.abs_iteratedDeriv_two_sub_le`: `|f'' - s''| ≤ 3 / 8 M h ^ 2`.
* `IsSpline.abs_iteratedDeriv_three_sub_le`: `|f''' - s'''| ≤ M / 2 (hᵢ + h ^ 2 / hᵢ)` inside an
  interval of length `hᵢ`.

The proof is direct: at a maximum of `|f' - s'|` the second derivative of the error is zero, and
Taylor's formula at that point gives the bound.
-/

@[expose] public section

open Polynomial Set

namespace NumericalAnalysis

/-! ### Two Taylor formulas with four derivatives -/

theorem abs_le_of_hasDerivAt_of_le_pow {φ φ' : ℝ → ℝ} {C l : ℝ} (m : ℕ) (h0 : φ 0 = 0)
    (hφ : ∀ t ∈ Icc 0 l, HasDerivAt φ (φ' t) t) (hb : ∀ t ∈ Icc 0 l, |φ' t| ≤ C * t ^ m) :
    ∀ t ∈ Icc 0 l, |φ t| ≤ C / (m + 1) * t ^ (m + 1) := by
  refine fun t ht => image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := φ) (f' := φ')
    (B := fun t => C / (m + 1) * t ^ (m + 1)) (B' := fun t => C * t ^ m)
    (fun t ht => (hφ t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hφ t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (by simp [h0]) (fun t => ?_)
    (fun t ht => hb t (Ico_subset_Icc_self ht)) ht
  have h1 := (hasDerivAt_pow (m + 1) t).const_mul (C / (m + 1))
  have h2 : (m : ℝ) + 1 ≠ 0 := by positivity
  convert h1 using 1
  push_cast
  field_simp

variable {u : ℝ → ℝ} {a b M : ℝ}

theorem abs_derivResidual_left_le (hu : ContDiff ℝ 4 u) (hab : a ≤ b)
    (hM : ∀ t ∈ Icc a b, |iteratedDeriv 4 u t| ≤ M) :
    |(b - a) * (2 * iteratedDeriv 1 u a + iteratedDeriv 1 u b) - 3 * (u b - u a) +
      (b - a) ^ 2 / 2 * iteratedDeriv 2 u a| ≤ M / 24 * (b - a) ^ 4 := by
  have hU : ∀ j < 4, ∀ t, HasDerivAt (fun t => iteratedDeriv j u (a + t))
      (iteratedDeriv (j + 1) u (a + t)) t := fun j hj t =>
    (hasDerivAt_iteratedDeriv (k := 4) hu hj (a + t)).comp_const_add a t
  have h3 := abs_le_of_hasDerivAt_of_le_pow (l := b - a) (C := M) 1
    (φ := fun t => t * iteratedDeriv 3 u (a + t) -
      (iteratedDeriv 2 u (a + t) - iteratedDeriv 2 u a))
    (φ' := fun t => t * iteratedDeriv 4 u (a + t)) (by simp)
    (fun t _ => by
      convert ((hasDerivAt_id' t).mul (hU 3 (by norm_num) t)).sub
        ((hU 2 (by norm_num) t).sub_const _) using 1
      ring)
    fun t ht => by
      rw [abs_mul, abs_of_nonneg ht.1, pow_one, mul_comm]
      exact mul_le_mul_of_nonneg_right (hM _ ⟨by linarith [ht.1], by linarith [ht.2]⟩) ht.1
  have h2 := abs_le_of_hasDerivAt_of_le_pow (l := b - a) 2
    (φ := fun t => t * (iteratedDeriv 2 u (a + t) + iteratedDeriv 2 u a) -
      2 * (iteratedDeriv 1 u (a + t) - iteratedDeriv 1 u a)) (by simp)
    (fun t _ => by
      convert ((hasDerivAt_id' t).mul ((hU 2 (by norm_num) t).add_const _)).sub
        (((hU 1 (by norm_num) t).sub_const _).const_mul 2) using 1
      ring) h3
  have h1 := abs_le_of_hasDerivAt_of_le_pow (l := b - a) 3
    (φ := fun t => t * (2 * iteratedDeriv 1 u a + iteratedDeriv 1 u (a + t)) -
      3 * (u (a + t) - u a) + t ^ 2 / 2 * iteratedDeriv 2 u a) (by simp)
    (fun t _ => by
      have h0 := hU 0 (by norm_num) t
      simp only [iteratedDeriv_zero] at h0
      convert (((hasDerivAt_id' t).mul ((hU 1 (by norm_num) t).const_add _)).sub
        ((h0.sub_const _).const_mul 3)).add
          (((hasDerivAt_pow 2 t).div_const 2).mul_const (iteratedDeriv 2 u a)) using 1
      push_cast
      ring) h2 (b - a) ⟨sub_nonneg.mpr hab, le_rfl⟩
  rw [add_sub_cancel] at h1
  refine h1.trans (le_of_eq ?_)
  push_cast
  ring

theorem abs_momentResidual_left_le (hu : ContDiff ℝ 4 u) (hab : a ≤ b)
    (hM : ∀ t ∈ Icc a b, |iteratedDeriv 4 u t| ≤ M) :
    |u b - u a - (b - a) * iteratedDeriv 1 u a -
      (b - a) ^ 2 / 6 * (2 * iteratedDeriv 2 u a + iteratedDeriv 2 u b)| ≤
        M / 24 * (b - a) ^ 4 := by
  have hU : ∀ j < 4, ∀ t, HasDerivAt (fun t => iteratedDeriv j u (a + t))
      (iteratedDeriv (j + 1) u (a + t)) t := fun j hj t =>
    (hasDerivAt_iteratedDeriv (k := 4) hu hj (a + t)).comp_const_add a t
  have hM' : ∀ t ∈ Icc 0 (b - a), |iteratedDeriv 4 u (a + t)| ≤ M := fun t ht =>
    hM _ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h3 := abs_le_of_hasDerivAt_of_le_pow (l := b - a) (C := M) 1
    (φ := fun t => iteratedDeriv 2 u (a + t) - iteratedDeriv 2 u a -
      t * iteratedDeriv 3 u (a + t))
    (φ' := fun t => -(t * iteratedDeriv 4 u (a + t))) (by simp)
    (fun t _ => by
      convert ((hU 2 (by norm_num) t).sub_const _).sub
        ((hasDerivAt_id' t).mul (hU 3 (by norm_num) t)) using 1
      ring)
    fun t ht => by
      rw [abs_neg, abs_mul, abs_of_nonneg ht.1, pow_one, mul_comm]
      exact mul_le_mul_of_nonneg_right (hM' t ht) ht.1
  have h2 := abs_le_of_hasDerivAt_of_le_pow (l := b - a) (C := M / 2) 2
    (φ := fun t => iteratedDeriv 1 u (a + t) - iteratedDeriv 1 u a -
      t / 3 * (2 * iteratedDeriv 2 u a + iteratedDeriv 2 u (a + t)) -
        t ^ 2 / 6 * iteratedDeriv 3 u (a + t))
    (φ' := fun t => 2 / 3 * (iteratedDeriv 2 u (a + t) - iteratedDeriv 2 u a -
      t * iteratedDeriv 3 u (a + t)) - t ^ 2 / 6 * iteratedDeriv 4 u (a + t)) (by simp)
    (fun t _ => by
      convert ((((hU 1 (by norm_num) t).sub_const _).sub (((hasDerivAt_id' t).div_const 3).mul
        ((hU 2 (by norm_num) t).const_add _)))).sub
          (((hasDerivAt_pow 2 t).div_const 6).mul (hU 3 (by norm_num) t)) using 1
      push_cast
      ring)
    fun t ht => by
      have e1 := abs_le.mp (h3 t ht)
      have e2 := abs_le.mp (hM' t ht)
      have e3 : 0 ≤ t ^ 2 / 6 := by positivity
      have e4 := mul_le_mul_of_nonneg_left e2.1 e3
      have e5 := mul_le_mul_of_nonneg_left e2.2 e3
      norm_num at e1
      exact abs_le.mpr ⟨by linarith [e1.1, e1.2], by linarith [e1.1, e1.2]⟩
  have h1 := abs_le_of_hasDerivAt_of_le_pow (l := b - a) 3
    (φ := fun t => u (a + t) - u a - t * iteratedDeriv 1 u a -
      t ^ 2 / 6 * (2 * iteratedDeriv 2 u a + iteratedDeriv 2 u (a + t))) (by simp)
    (fun t _ => by
      have h0 := hU 0 (by norm_num) t
      simp only [iteratedDeriv_zero] at h0
      convert ((h0.sub_const _).sub ((hasDerivAt_id' t).mul_const (iteratedDeriv 1 u a))).sub
        (((hasDerivAt_pow 2 t).div_const 6).mul ((hU 2 (by norm_num) t).const_add _)) using 1
      push_cast
      ring) h2 (b - a) ⟨sub_nonneg.mpr hab, le_rfl⟩
  rw [add_sub_cancel] at h1
  refine h1.trans (le_of_eq ?_)
  push_cast
  ring

/-- The bound of the fourth derivative for the reflected function. -/
theorem abs_iteratedDeriv_four_comp_neg_le (hM : ∀ t ∈ Icc a b, |iteratedDeriv 4 u t| ≤ M) :
    ∀ t ∈ Icc (-b) (-a), |iteratedDeriv 4 (fun t => u (-t)) t| ≤ M := fun t ht => by
  rw [iteratedDeriv_comp_neg]
  simpa using hM (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩

theorem abs_derivResidual_right_le (hu : ContDiff ℝ 4 u) (hab : a ≤ b)
    (hM : ∀ t ∈ Icc a b, |iteratedDeriv 4 u t| ≤ M) :
    |(b - a) * (iteratedDeriv 1 u a + 2 * iteratedDeriv 1 u b) - 3 * (u b - u a) -
      (b - a) ^ 2 / 2 * iteratedDeriv 2 u b| ≤ M / 24 * (b - a) ^ 4 := by
  have h := abs_derivResidual_left_le (hu.comp contDiff_neg) (neg_le_neg hab)
    (abs_iteratedDeriv_four_comp_neg_le hM)
  simp only [Function.comp_def, iteratedDeriv_comp_neg, neg_neg] at h
  rw [← abs_neg]
  convert h using 2
  · simp only [smul_eq_mul]
    ring
  · ring

theorem abs_momentResidual_right_le (hu : ContDiff ℝ 4 u) (hab : a ≤ b)
    (hM : ∀ t ∈ Icc a b, |iteratedDeriv 4 u t| ≤ M) :
    |u b - u a - (b - a) * iteratedDeriv 1 u b +
      (b - a) ^ 2 / 6 * (iteratedDeriv 2 u a + 2 * iteratedDeriv 2 u b)| ≤
        M / 24 * (b - a) ^ 4 := by
  have h := abs_momentResidual_left_le (hu.comp contDiff_neg) (neg_le_neg hab)
    (abs_iteratedDeriv_four_comp_neg_le hM)
  simp only [Function.comp_def, iteratedDeriv_comp_neg, neg_neg] at h
  rw [← abs_neg]
  convert h using 2
  · simp only [smul_eq_mul]
    ring
  · ring

/-- Two rows of a matrix with dominant diagonal. -/
theorem add_mul_abs_le_of_dominant {α β D D₁ D₂ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (h₁ : |D₁| ≤ |D|)
    (h₂ : |D₂| ≤ |D|) : (α + β) * |D| ≤ |α * (2 * D + D₁) + β * (2 * D + D₂)| := by
  obtain ⟨h1, h2⟩ := abs_le.mp h₁
  obtain ⟨h3, h4⟩ := abs_le.mp h₂
  have e1 := mul_le_mul_of_nonneg_left h1 hα
  have e2 := mul_le_mul_of_nonneg_left h2 hα
  have e3 := mul_le_mul_of_nonneg_left h3 hβ
  have e4 := mul_le_mul_of_nonneg_left h4 hβ
  rcases abs_cases D with ⟨h, -⟩ | ⟨h, -⟩
  · rw [h] at e1 e2 e3 e4 ⊢
    exact le_trans (by linarith) (le_abs_self _)
  · rw [h] at e1 e2 e3 e4 ⊢
    exact le_trans (by linarith) (neg_le_abs _)

/-! ### The errors -/

variable {x : ℕ → ℝ} {n : ℕ} {s f : ℝ → ℝ} {h : ℝ}

/-- Between two nodes the error is a function of class `C ^ 4` with the fourth derivative of `f`. -/
theorem IsSpline.exists_error (hs : IsSpline 2 (interiorKnots x n) s)
    (hx : ∀ i < n, x i < x (i + 1)) (hf : ContDiff ℝ 4 f) {i : ℕ} (hi : i < n) :
    ∃ u : ℝ → ℝ, ContDiff ℝ 4 u ∧ iteratedDeriv 4 u = iteratedDeriv 4 f ∧
      (∀ j ≤ 2, ∀ t ∈ Icc (x i) (x (i + 1)),
        iteratedDeriv j u t = iteratedDeriv j f t - iteratedDeriv j s t) ∧
      ∀ t ∈ Ioo (x i) (x (i + 1)),
        iteratedDeriv 3 u t = iteratedDeriv 3 f t - iteratedDeriv 3 s t := by
  obtain ⟨p, hp, h⟩ := hs.exists_piece hx hi
  have hpc : ∀ j : ℕ, ContDiff ℝ j fun t => p.eval t := fun j => by
    simpa using Polynomial.contDiff_aeval (𝕜 := ℝ) p j
  have hD : ∀ j ≤ 4, ∀ t, iteratedDeriv j (fun t => f t - p.eval t) t =
      iteratedDeriv j f t - (derivative^[j] p).eval t := fun j hj t => by
    rw [iteratedDeriv_fun_sub (hf.contDiffAt.of_le (by exact_mod_cast hj)) (hpc j).contDiffAt,
      iteratedDeriv_eval]
  refine ⟨fun t => f t - p.eval t, hf.sub (hpc 4), funext fun t => ?_, fun j hj t ht => ?_,
    fun t ht => ?_⟩
  · rw [hD 4 le_rfl, iterate_derivative_eq_zero (by omega), eval_zero, sub_zero]
  · rw [hD j (by omega), h j hj t ht]
  · have h1 : s =ᶠ[nhds t] fun t => p.eval t := by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with r hr
      simpa using h 0 (by norm_num) r hr
    rw [hD 3 (by norm_num), h1.iteratedDeriv_eq, iteratedDeriv_eval]

/-- **Error of the derivative**, with the constant `1 / 24`. -/
theorem IsSpline.abs_deriv_sub_le (hs : IsSpline 2 (interiorKnots x n) s)
    (hx : ∀ i < n, x i < x (i + 1)) (hn : 0 < n) (hh : ∀ i < n, x (i + 1) - x i ≤ h)
    (hf : ContDiff ℝ 4 f) (hM : ∀ t ∈ Icc (x 0) (x n), |iteratedDeriv 4 f t| ≤ M)
    (h0 : ∀ i ≤ n, s (x i) = f (x i))
    (ha : iteratedDeriv 1 s (x 0) = iteratedDeriv 1 f (x 0) ∨
      iteratedDeriv 2 s (x 0) = iteratedDeriv 2 f (x 0))
    (hb : iteratedDeriv 1 s (x n) = iteratedDeriv 1 f (x n) ∨
      iteratedDeriv 2 s (x n) = iteratedDeriv 2 f (x n)) :
    ∀ t ∈ Icc (x 0) (x n), |iteratedDeriv 1 f t - iteratedDeriv 1 s t| ≤ M / 24 * h ^ 3 := by
  have hab : x 0 ≤ x n := nodes_le hx (Nat.zero_le n) le_rfl
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM _ (left_mem_Icc.mpr hab))
  let e : ℝ → ℝ := fun t => iteratedDeriv 1 f t - iteratedDeriv 1 s t
  have he : ∀ t, HasDerivAt e (iteratedDeriv 2 f t - iteratedDeriv 2 s t) t := fun t =>
    (hasDerivAt_iteratedDeriv (k := 4) hf (by norm_num) t).sub
      (hasDerivAt_iteratedDeriv hs.contDiff one_lt_two t)
  have hec : Continuous e := continuous_iff_continuousAt.mpr fun t => (he t).continuousAt
  obtain ⟨c, hc, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨_, left_mem_Icc.mpr hab⟩
    (hec.abs.continuousOn (s := Icc (x 0) (x n)))
  suffices hmain : |e c| ≤ M / 24 * h ^ 3 from fun t ht => (hmax ht).trans hmain
  -- at a maximum the first or the second derivative of the error is zero
  have hzero : e c = 0 ∨ iteratedDeriv 2 f c - iteratedDeriv 2 s c = 0 := by
    rcases hc.1.eq_or_lt with h1 | h1
    · rw [← h1]
      exact ha.imp (fun h => sub_eq_zero.mpr h.symm) fun h => sub_eq_zero.mpr h.symm
    rcases hc.2.eq_or_lt with h2 | h2
    · rw [h2]
      exact hb.imp (fun h => sub_eq_zero.mpr h.symm) fun h => sub_eq_zero.mpr h.symm
    have h3 : IsLocalMax (fun t => e t ^ 2) c := by
      filter_upwards [Icc_mem_nhds h1 h2] with r hr
      exact sq_le_sq.mpr (hmax hr)
    have h4 := h3.hasDerivAt_eq_zero ((he c).pow 2)
    simpa using h4
  obtain ⟨i, hi, hci⟩ := exists_mem_Icc_nodes hn hc
  have hH : 0 < x (i + 1) - x i := sub_pos.mpr (hx i hi)
  have hh0 : 0 ≤ h := hH.le.trans (hh i hi)
  rcases hzero with h1 | h1
  · rw [h1, abs_zero]
    positivity
  obtain ⟨u, hu, hu4, hu2, -⟩ := hs.exists_error hx hf hi
  have hsub : Icc (x i) (x (i + 1)) ⊆ Icc (x 0) (x n) :=
    Icc_subset_Icc (nodes_le hx (Nat.zero_le i) hi.le) (nodes_le hx hi le_rfl)
  have hl := left_mem_Icc.mpr (hx i hi).le
  have hr := right_mem_Icc.mpr (hx i hi).le
  have hu0 : ∀ j ≤ n, x j ∈ Icc (x i) (x (i + 1)) → u (x j) = 0 := fun j hj hji => by
    have h2 := hu2 0 (by norm_num) _ hji
    simp only [iteratedDeriv_zero] at h2
    rw [h2, h0 j hj, sub_self]
  have r1 := abs_derivResidual_left_le hu hci.2 (M := M) fun t ht => by
    rw [hu4]
    exact hM t (hsub ⟨hci.1.trans ht.1, ht.2⟩)
  have r2 := abs_derivResidual_right_le hu hci.1 (M := M) fun t ht => by
    rw [hu4]
    exact hM t (hsub ⟨ht.1, ht.2.trans hci.2⟩)
  rw [hu0 _ hi hr, hu2 2 le_rfl c hci, h1] at r1
  rw [hu0 _ hi.le hl, hu2 2 le_rfl c hci, h1] at r2
  have hp := sub_nonneg.mpr hci.2
  have hq := sub_nonneg.mpr hci.1
  have hdom := add_mul_abs_le_of_dominant hp hq (D := iteratedDeriv 1 u c)
    (D₁ := iteratedDeriv 1 u (x (i + 1))) (D₂ := iteratedDeriv 1 u (x i))
    (by
      rw [hu2 1 (by norm_num) c hci, hu2 1 (by norm_num) _ hr]
      exact hmax (hsub hr))
    (by
      rw [hu2 1 (by norm_num) c hci, hu2 1 (by norm_num) _ hl]
      exact hmax (hsub hl))
  have hsum : |(x (i + 1) - c) * (2 * iteratedDeriv 1 u c + iteratedDeriv 1 u (x (i + 1))) +
      (c - x i) * (2 * iteratedDeriv 1 u c + iteratedDeriv 1 u (x i))| ≤
        M / 24 * ((x (i + 1) - c) ^ 4 + (c - x i) ^ 4) := by
    have h2 := abs_add_le _ _ |>.trans (add_le_add r1 r2)
    refine le_trans (le_of_eq (congrArg _ ?_)) (h2.trans (le_of_eq ?_)) <;> ring
  have hpow : (x (i + 1) - c) ^ 4 + (c - x i) ^ 4 ≤ (x (i + 1) - x i) * h ^ 3 := by
    calc _ ≤ ((x (i + 1) - c) + (c - x i)) ^ 4 := pow_add_pow_le hp hq (by norm_num)
      _ = (x (i + 1) - x i) * (x (i + 1) - x i) ^ 3 := by ring
      _ ≤ _ := by
        have := hh i hi
        gcongr
  have hfin : (x (i + 1) - x i) * |iteratedDeriv 1 u c| ≤
      (x (i + 1) - x i) * (M / 24 * h ^ 3) := by
    calc _ = (x (i + 1) - c + (c - x i)) * |iteratedDeriv 1 u c| := by ring
      _ ≤ M / 24 * ((x (i + 1) - c) ^ 4 + (c - x i) ^ 4) := hdom.trans hsum
      _ ≤ M / 24 * ((x (i + 1) - x i) * h ^ 3) := by gcongr
      _ = _ := by ring
  have h2 := le_of_mul_le_mul_left hfin hH
  rwa [hu2 1 (by norm_num) c hci] at h2

/-- **Error of the spline**, with the constant `5 / 384`: the error `1 / 384` of the Hermite
interpolation, and the effect of the errors of the derivatives at the nodes. -/
theorem IsSpline.abs_sub_le (hs : IsSpline 2 (interiorKnots x n) s)
    (hx : ∀ i < n, x i < x (i + 1)) (hn : 0 < n) (hh : ∀ i < n, x (i + 1) - x i ≤ h)
    (hf : ContDiff ℝ 4 f) (hM : ∀ t ∈ Icc (x 0) (x n), |iteratedDeriv 4 f t| ≤ M)
    (h0 : ∀ i ≤ n, s (x i) = f (x i))
    (ha : iteratedDeriv 1 s (x 0) = iteratedDeriv 1 f (x 0) ∨
      iteratedDeriv 2 s (x 0) = iteratedDeriv 2 f (x 0))
    (hb : iteratedDeriv 1 s (x n) = iteratedDeriv 1 f (x n) ∨
      iteratedDeriv 2 s (x n) = iteratedDeriv 2 f (x n)) :
    ∀ t ∈ Icc (x 0) (x n), |f t - s t| ≤ 5 / 384 * M * h ^ 4 := by
  intro t ht
  have hab : x 0 ≤ x n := nodes_le hx (Nat.zero_le n) le_rfl
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM _ (left_mem_Icc.mpr hab))
  have hder := hs.abs_deriv_sub_le hx hn hh hf hM h0 ha hb
  obtain ⟨i, hi, hti⟩ := exists_mem_Icc_nodes hn ht
  have hH : 0 < x (i + 1) - x i := sub_pos.mpr (hx i hi)
  have hh0 : 0 ≤ h := hH.le.trans (hh i hi)
  obtain ⟨u, hu, hu4, hu2, -⟩ := hs.exists_error hx hf hi
  have hsub : Icc (x i) (x (i + 1)) ⊆ Icc (x 0) (x n) :=
    Icc_subset_Icc (nodes_le hx (Nat.zero_le i) hi.le) (nodes_le hx hi le_rfl)
  have hl := left_mem_Icc.mpr (hx i hi).le
  have hr := right_mem_Icc.mpr (hx i hi).le
  have hu0 : ∀ r ∈ Icc (x i) (x (i + 1)), u r = f r - s r := fun r hr => by
    simpa using hu2 0 (by norm_num) r hr
  obtain ⟨hp, hpa, hpb, hpa', hpb'⟩ :=
    hermiteCubic_spec (hx i hi).ne 0 0 (deriv u (x i)) (deriv u (x (i + 1)))
  have h1 := abs_sub_hermite_le hu hp (by rw [hpa, hu0 _ hl, h0 i hi.le, sub_self])
    (by rw [hpb, hu0 _ hr, h0 (i + 1) hi, sub_self]) hpa' hpb' (M := M)
    (fun r hr => by
      rw [hu4]
      exact hM r (hsub hr)) hti
  have hda : |deriv u (x i)| ≤ M / 24 * h ^ 3 := by
    rw [← iteratedDeriv_one, hu2 1 (by norm_num) _ hl]
    exact hder _ (hsub hl)
  have hdb : |deriv u (x (i + 1))| ≤ M / 24 * h ^ 3 := by
    rw [← iteratedDeriv_one, hu2 1 (by norm_num) _ hr]
    exact hder _ (hsub hr)
  have h2 : (hermiteCubic (x i) (x (i + 1)) 0 0 (deriv u (x i)) (deriv u (x (i + 1)))).eval t =
      (t - x i) * (x (i + 1) - t) / (x (i + 1) - x i) ^ 2 *
        ((x (i + 1) - t) * deriv u (x i) - (t - x i) * deriv u (x (i + 1))) := by
    simp only [hermiteCubic, eval_add, eval_mul, eval_C, eval_sub, eval_X, eval_pow]
    field_simp
    ring
  have hp := sub_nonneg.mpr hti.2
  have hq := sub_nonneg.mpr hti.1
  have h3 : |(hermiteCubic (x i) (x (i + 1)) 0 0 (deriv u (x i)) (deriv u (x (i + 1)))).eval t| ≤
      (x (i + 1) - x i) / 4 * (M / 24 * h ^ 3) := by
    have h4 : |(x (i + 1) - t) * deriv u (x i) - (t - x i) * deriv u (x (i + 1))| ≤
        (x (i + 1) - x i) * (M / 24 * h ^ 3) := by
      refine (_root_.abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hp, abs_of_nonneg hq]
      calc _ ≤ (x (i + 1) - t) * (M / 24 * h ^ 3) + (t - x i) * (M / 24 * h ^ 3) := by gcongr
        _ = _ := by ring
    have h5 : (t - x i) * (x (i + 1) - t) ≤ (x (i + 1) - x i) ^ 2 / 4 := by
      nlinarith [sq_nonneg ((t - x i) - (x (i + 1) - t))]
    rw [h2, abs_mul, abs_of_nonneg (by positivity)]
    calc _ ≤ (x (i + 1) - x i) ^ 2 / 4 / (x (i + 1) - x i) ^ 2 *
          ((x (i + 1) - x i) * (M / 24 * h ^ 3)) := by gcongr
      _ = _ := by
        field_simp
  rw [← hu0 t hti]
  have hH4 : (x (i + 1) - x i) ^ 4 ≤ h ^ 4 := pow_le_pow_left₀ hH.le (hh i hi) 4
  calc |u t| ≤ M / 384 * (x (i + 1) - x i) ^ 4 + (x (i + 1) - x i) / 4 * (M / 24 * h ^ 3) := by
        have h6 := abs_add_le (u t - (hermiteCubic (x i) (x (i + 1)) 0 0 (deriv u (x i))
          (deriv u (x (i + 1)))).eval t) ((hermiteCubic (x i) (x (i + 1)) 0 0 (deriv u (x i))
            (deriv u (x (i + 1)))).eval t)
        rw [sub_add_cancel] at h6
        exact h6.trans (add_le_add h1 h3)
    _ ≤ M / 384 * h ^ 4 + h / 4 * (M / 24 * h ^ 3) := by
        have := hh i hi
        gcongr
    _ = _ := by ring

/-- The error of the second derivative at the nodes, with the constant `1 / 4`. -/
theorem IsSpline.abs_iteratedDeriv_two_sub_node_le (hs : IsSpline 2 (interiorKnots x n) s)
    (hx : ∀ i < n, x i < x (i + 1)) (hn : 0 < n) (hh : ∀ i < n, x (i + 1) - x i ≤ h)
    (hf : ContDiff ℝ 4 f) (hM : ∀ t ∈ Icc (x 0) (x n), |iteratedDeriv 4 f t| ≤ M)
    (h0 : ∀ i ≤ n, s (x i) = f (x i))
    (ha : iteratedDeriv 1 s (x 0) = iteratedDeriv 1 f (x 0) ∨
      iteratedDeriv 2 s (x 0) = iteratedDeriv 2 f (x 0))
    (hb : iteratedDeriv 1 s (x n) = iteratedDeriv 1 f (x n) ∨
      iteratedDeriv 2 s (x n) = iteratedDeriv 2 f (x n)) :
    ∀ i ≤ n, |iteratedDeriv 2 f (x i) - iteratedDeriv 2 s (x i)| ≤ M / 4 * h ^ 2 := by
  have hab : x 0 ≤ x n := nodes_le hx (Nat.zero_le n) le_rfl
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM _ (left_mem_Icc.mpr hab))
  let d : ℕ → ℝ := fun i => iteratedDeriv 1 f (x i) - iteratedDeriv 1 s (x i)
  let E : ℕ → ℝ := fun i => iteratedDeriv 2 f (x i) - iteratedDeriv 2 s (x i)
  -- the two residuals on the interval `i`, divided by its length
  have hres : ∀ i < n,
      |(x (i + 1) - x i) * (2 * E i + E (i + 1)) + 6 * d i| ≤ M / 4 * (x (i + 1) - x i) ^ 3 ∧
      |(x (i + 1) - x i) * (2 * E (i + 1) + E i) - 6 * d (i + 1)| ≤
        M / 4 * (x (i + 1) - x i) ^ 3 := by
    intro i hi
    have hH : 0 < x (i + 1) - x i := sub_pos.mpr (hx i hi)
    obtain ⟨u, hu, hu4, hu2, -⟩ := hs.exists_error hx hf hi
    have hsub : Icc (x i) (x (i + 1)) ⊆ Icc (x 0) (x n) :=
      Icc_subset_Icc (nodes_le hx (Nat.zero_le i) hi.le) (nodes_le hx hi le_rfl)
    have hl := left_mem_Icc.mpr (hx i hi).le
    have hr := right_mem_Icc.mpr (hx i hi).le
    have hua : u (x i) = 0 := by
      have h1 := hu2 0 (by norm_num) _ hl
      simp only [iteratedDeriv_zero] at h1
      rw [h1, h0 i hi.le, sub_self]
    have hub : u (x (i + 1)) = 0 := by
      have h1 := hu2 0 (by norm_num) _ hr
      simp only [iteratedDeriv_zero] at h1
      rw [h1, h0 (i + 1) hi, sub_self]
    have hM' : ∀ t ∈ Icc (x i) (x (i + 1)), |iteratedDeriv 4 u t| ≤ M := fun t ht => by
      rw [hu4]
      exact hM t (hsub ht)
    have r1 := abs_momentResidual_left_le hu (hx i hi).le hM'
    have r2 := abs_momentResidual_right_le hu (hx i hi).le hM'
    rw [hua, hub, hu2 1 (by norm_num) _ hl, hu2 2 le_rfl _ hl, hu2 2 le_rfl _ hr] at r1
    rw [hua, hub, hu2 1 (by norm_num) _ hr, hu2 2 le_rfl _ hl, hu2 2 le_rfl _ hr] at r2
    constructor
    · refine le_of_mul_le_mul_left ?_ (by positivity : 0 < (x (i + 1) - x i) / 6)
      rw [← abs_of_pos (by positivity : 0 < (x (i + 1) - x i) / 6), ← abs_mul,
        abs_of_pos (by positivity : 0 < (x (i + 1) - x i) / 6), ← abs_neg]
      refine le_trans (le_of_eq (congrArg _ ?_)) (r1.trans (le_of_eq ?_))
      · simp only [E, d]
        ring
      · ring
    · refine le_of_mul_le_mul_left ?_ (by positivity : 0 < (x (i + 1) - x i) / 6)
      rw [← abs_of_pos (by positivity : 0 < (x (i + 1) - x i) / 6), ← abs_mul,
        abs_of_pos (by positivity : 0 < (x (i + 1) - x i) / 6)]
      refine le_trans (le_of_eq (congrArg _ ?_)) (r2.trans (le_of_eq ?_))
      · simp only [E, d]
        ring
      · ring
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image (Finset.range (n + 1)) (fun i => |E i|) (by simp)
  have hmax' : ∀ i ≤ n, |E i| ≤ |E k| := fun i hi =>
    hmax i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hh0 : 0 ≤ h := (sub_pos.mpr (hx 0 hn)).le.trans (hh 0 hn)
  have hcube : ∀ i < n, (x (i + 1) - x i) ^ 3 ≤ (x (i + 1) - x i) * h ^ 2 := fun i hi => by
    have h1 : 0 ≤ x (i + 1) - x i := (sub_pos.mpr (hx i hi)).le
    have h2 := hh i hi
    calc _ = (x (i + 1) - x i) * (x (i + 1) - x i) ^ 2 := by ring
      _ ≤ _ := by gcongr
  suffices hmain : |E k| ≤ M / 4 * h ^ 2 from fun i hi => (hmax' i hi).trans hmain
  -- one equation is enough when the first derivative of the error is zero
  have hleft : ∀ (_ : k < n), d k = 0 → |E k| ≤ M / 4 * h ^ 2 := fun hk' hd => by
    have hH : 0 < x (k + 1) - x k := sub_pos.mpr (hx k hk')
    have h1 := (hres k hk').1
    have h2 := add_mul_abs_le_of_dominant hH.le le_rfl (hmax' (k + 1) hk') (hmax' k hkn)
    rw [hd, mul_zero, add_zero] at h1
    rw [add_zero, zero_mul, add_zero] at h2
    refine le_of_mul_le_mul_left (h2.trans (h1.trans ?_)) hH
    calc _ ≤ M / 4 * ((x (k + 1) - x k) * h ^ 2) := by
          have := hcube k hk'
          gcongr
      _ = _ := by ring
  have hright : ∀ m, k = m + 1 → d k = 0 → |E k| ≤ M / 4 * h ^ 2 := fun m hm hd => by
    subst hm
    have hH : 0 < x (m + 1) - x m := sub_pos.mpr (hx m hkn)
    have h1 := (hres m hkn).2
    have h2 := add_mul_abs_le_of_dominant hH.le le_rfl (hmax' m (by omega)) (hmax' (m + 1) hkn)
    rw [hd, mul_zero, sub_zero] at h1
    rw [add_zero, zero_mul, add_zero] at h2
    refine le_of_mul_le_mul_left (h2.trans (h1.trans ?_)) hH
    calc _ ≤ M / 4 * ((x (m + 1) - x m) * h ^ 2) := by
          have := hcube m hkn
          gcongr
      _ = _ := by ring
  have hzero : E k = 0 → |E k| ≤ M / 4 * h ^ 2 := fun h1 => by
    rw [h1, abs_zero]
    positivity
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · exact ha.elim (fun h1 => hleft hn (sub_eq_zero.mpr h1.symm))
      fun h1 => hzero (sub_eq_zero.mpr h1.symm)
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rcases hkn.eq_or_lt with h1 | h1
  · refine hb.elim (fun h2 => hright m rfl ?_) fun h2 => hzero ?_
    · rw [← h1] at h2
      exact sub_eq_zero.mpr h2.symm
    · rw [← h1] at h2
      exact sub_eq_zero.mpr h2.symm
  · have hH : 0 < x (m + 1 + 1) - x (m + 1) := sub_pos.mpr (hx (m + 1) h1)
    have hH' : 0 < x (m + 1) - x m := sub_pos.mpr (hx m hkn)
    have h2 := abs_add_le _ _ |>.trans (add_le_add (hres (m + 1) h1).1 (hres m hkn).2)
    have h3 := add_mul_abs_le_of_dominant hH.le hH'.le (hmax' (m + 1 + 1) h1) (hmax' m (by omega))
    refine le_of_mul_le_mul_left (h3.trans (le_trans (le_of_eq (congrArg _ ?_)) (h2.trans ?_)))
      (add_pos hH hH')
    · ring
    · calc _ ≤ M / 4 * ((x (m + 1 + 1) - x (m + 1)) * h ^ 2) +
            M / 4 * ((x (m + 1) - x m) * h ^ 2) := by
            have := hcube m hkn
            have := hcube (m + 1) h1
            gcongr
        _ = _ := by ring

/-- **Error of the second derivative**, with the constant `3 / 8`: the error `1 / 8` of the linear
interpolation, and `1 / 4` at the nodes. -/
theorem IsSpline.abs_iteratedDeriv_two_sub_le (hs : IsSpline 2 (interiorKnots x n) s)
    (hx : ∀ i < n, x i < x (i + 1)) (hn : 0 < n) (hh : ∀ i < n, x (i + 1) - x i ≤ h)
    (hf : ContDiff ℝ 4 f) (hM : ∀ t ∈ Icc (x 0) (x n), |iteratedDeriv 4 f t| ≤ M)
    (h0 : ∀ i ≤ n, s (x i) = f (x i))
    (ha : iteratedDeriv 1 s (x 0) = iteratedDeriv 1 f (x 0) ∨
      iteratedDeriv 2 s (x 0) = iteratedDeriv 2 f (x 0))
    (hb : iteratedDeriv 1 s (x n) = iteratedDeriv 1 f (x n) ∨
      iteratedDeriv 2 s (x n) = iteratedDeriv 2 f (x n)) :
    ∀ t ∈ Icc (x 0) (x n), |iteratedDeriv 2 f t - iteratedDeriv 2 s t| ≤ 3 / 8 * M * h ^ 2 := by
  intro t ht
  have hab : x 0 ≤ x n := nodes_le hx (Nat.zero_le n) le_rfl
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM _ (left_mem_Icc.mpr hab))
  have hnode := hs.abs_iteratedDeriv_two_sub_node_le hx hn hh hf hM h0 ha hb
  obtain ⟨i, hi, hti⟩ := exists_mem_Icc_nodes hn ht
  have hH : 0 < x (i + 1) - x i := sub_pos.mpr (hx i hi)
  obtain ⟨u, hu, hu4, hu2, -⟩ := hs.exists_error hx hf hi
  have hsub : Icc (x i) (x (i + 1)) ⊆ Icc (x 0) (x n) :=
    Icc_subset_Icc (nodes_le hx (Nat.zero_le i) hi.le) (nodes_le hx hi le_rfl)
  have hl := left_mem_Icc.mpr (hx i hi).le
  have hr := right_mem_Icc.mpr (hx i hi).le
  have hlip : ∀ p ∈ Icc (x i) (x (i + 1)), ∀ r ∈ Icc (x i) (x (i + 1)),
      ‖iteratedDeriv 3 u r - iteratedDeriv 3 u p‖ ≤ M * |r - p| := fun p hp r hr =>
    (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun q _ => (hasDerivAt_iteratedDeriv (k := 4) hu (by norm_num) q).hasDerivWithinAt)
      (fun q hq => by
        rw [hu4]
        exact hM q (hsub hq)) hp hr
  set ν := (t - x i) / (x (i + 1) - x i) with hν
  have hν0 : 0 ≤ ν := div_nonneg (sub_nonneg.mpr hti.1) hH.le
  have hν1 : ν ≤ 1 := (div_le_one hH).mpr (by linarith [hti.2])
  have hνt : (1 - ν) * x i + ν * x (i + 1) = t := by
    rw [hν]
    field_simp
    ring
  have h1 := norm_sub_lineInterp_le_div_eight (hx i hi).le hM0
    (fun q _ => hasDerivAt_iteratedDeriv (k := 4) (j := 2) hu (by norm_num) q) hlip ⟨hν0, hν1⟩
  rw [hνt, Real.norm_eq_abs, smul_eq_mul, smul_eq_mul] at h1
  have h2 : |(1 - ν) * iteratedDeriv 2 u (x i) + ν * iteratedDeriv 2 u (x (i + 1))| ≤
      M / 4 * h ^ 2 := by
    have e1 : |iteratedDeriv 2 u (x i)| ≤ M / 4 * h ^ 2 := by
      rw [hu2 2 le_rfl _ hl]
      exact hnode i hi.le
    have e2 : |iteratedDeriv 2 u (x (i + 1))| ≤ M / 4 * h ^ 2 := by
      rw [hu2 2 le_rfl _ hr]
      exact hnode (i + 1) hi
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hν0, abs_of_nonneg (sub_nonneg.mpr hν1)]
    calc _ ≤ (1 - ν) * (M / 4 * h ^ 2) + ν * (M / 4 * h ^ 2) := by
          have := sub_nonneg.mpr hν1
          gcongr
      _ = _ := by ring
  rw [← hu2 2 le_rfl t hti]
  have h3 := abs_add_le (iteratedDeriv 2 u t - ((1 - ν) * iteratedDeriv 2 u (x i) +
    ν * iteratedDeriv 2 u (x (i + 1)))) ((1 - ν) * iteratedDeriv 2 u (x i) +
      ν * iteratedDeriv 2 u (x (i + 1)))
  rw [sub_add_cancel] at h3
  have h4 : (x (i + 1) - x i) ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ hH.le (hh i hi) 2
  calc _ ≤ M / 8 * (x (i + 1) - x i) ^ 2 + M / 4 * h ^ 2 := h3.trans (add_le_add h1 h2)
    _ ≤ M / 8 * h ^ 2 + M / 4 * h ^ 2 := by gcongr
    _ = _ := by ring

/-- **Error of the third derivative**, which is constant between two nodes. If `hᵢ` is at least
`h / β`, the bound is at most `(β + β⁻¹) / 2 * M h`. -/
theorem IsSpline.abs_iteratedDeriv_three_sub_le (hs : IsSpline 2 (interiorKnots x n) s)
    (hx : ∀ i < n, x i < x (i + 1)) (hn : 0 < n) (hh : ∀ i < n, x (i + 1) - x i ≤ h)
    (hf : ContDiff ℝ 4 f) (hM : ∀ t ∈ Icc (x 0) (x n), |iteratedDeriv 4 f t| ≤ M)
    (h0 : ∀ i ≤ n, s (x i) = f (x i))
    (ha : iteratedDeriv 1 s (x 0) = iteratedDeriv 1 f (x 0) ∨
      iteratedDeriv 2 s (x 0) = iteratedDeriv 2 f (x 0))
    (hb : iteratedDeriv 1 s (x n) = iteratedDeriv 1 f (x n) ∨
      iteratedDeriv 2 s (x n) = iteratedDeriv 2 f (x n)) {i : ℕ} (hi : i < n) {t : ℝ}
    (ht : t ∈ Ioo (x i) (x (i + 1))) :
    |iteratedDeriv 3 f t - iteratedDeriv 3 s t| ≤
      M / 2 * (x (i + 1) - x i + h ^ 2 / (x (i + 1) - x i)) := by
  have hnode := hs.abs_iteratedDeriv_two_sub_node_le hx hn hh hf hM h0 ha hb
  have hab : x 0 ≤ x n := nodes_le hx (Nat.zero_le n) le_rfl
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM _ (left_mem_Icc.mpr hab))
  have hH : 0 < x (i + 1) - x i := sub_pos.mpr (hx i hi)
  obtain ⟨u, hu, hu4, hu2, hu3⟩ := hs.exists_error hx hf hi
  have hsub : Icc (x i) (x (i + 1)) ⊆ Icc (x 0) (x n) :=
    Icc_subset_Icc (nodes_le hx (Nat.zero_le i) hi.le) (nodes_le hx hi le_rfl)
  have hl := left_mem_Icc.mpr (hx i hi).le
  have hr := right_mem_Icc.mpr (hx i hi).le
  have hti := Ioo_subset_Icc_self ht
  have hlip : ∀ p ∈ Icc (x i) (x (i + 1)), ∀ r ∈ Icc (x i) (x (i + 1)),
      ‖iteratedDeriv 3 u r - iteratedDeriv 3 u p‖ ≤ M * |r - p| := fun p hp r hr =>
    (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun q _ => (hasDerivAt_iteratedDeriv (k := 4) hu (by norm_num) q).hasDerivWithinAt)
      (fun q hq => by
        rw [hu4]
        exact hM q (hsub hq)) hp hr
  have hd : ∀ q ∈ Icc (x i) (x (i + 1)),
      HasDerivAt (iteratedDeriv 2 u) (iteratedDeriv 3 u q) q := fun q _ =>
    hasDerivAt_iteratedDeriv (k := 4) hu (by norm_num) q
  have r1 := norm_sub_sub_smul_deriv_le_of_mem hd hlip hti hr
  have r2 := norm_sub_sub_smul_deriv_le_of_mem hd hlip hti hl
  rw [Real.norm_eq_abs, smul_eq_mul] at r1 r2
  have e1 := hnode i hi.le
  have e2 := hnode (i + 1) hi
  rw [← hu2 2 le_rfl _ hl] at e1
  rw [← hu2 2 le_rfl _ hr] at e2
  rw [← hu3 t ht]
  refine le_of_mul_le_mul_left ?_ hH
  have h1 : (x (i + 1) - x i) * (M / 2 * (x (i + 1) - x i + h ^ 2 / (x (i + 1) - x i))) =
      M / 2 * (x (i + 1) - x i) ^ 2 + M / 2 * h ^ 2 := by
    field_simp
  have h2 : M / 2 * (x (i + 1) - t) ^ 2 + M / 2 * (x i - t) ^ 2 ≤
      M / 2 * (x (i + 1) - x i) ^ 2 := by
    rw [← mul_add]
    have := mul_nonneg (sub_nonneg.mpr hti.1) (sub_nonneg.mpr hti.2)
    gcongr
    nlinarith
  rw [h1, ← abs_of_pos hH, ← abs_mul, abs_of_pos hH]
  have a1 := abs_le.mp r1
  have a2 := abs_le.mp r2
  have a3 := abs_le.mp e1
  have a4 := abs_le.mp e2
  exact abs_le.mpr ⟨by linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2],
    by linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]⟩

end NumericalAnalysis
