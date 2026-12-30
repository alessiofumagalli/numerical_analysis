/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Approximation.LagrangeError

/-!
# Cubic Hermite interpolation

## Main results

* `exists_sub_hermite_eq`: error `f⁗(ξ) / 4! (x - a)² (x - b)²` of the cubic polynomial with the
  values and the derivatives of `f` at `a` and `b`.
* `abs_sub_hermite_le`: error at most `M / 384 (b - a) ^ 4`.
-/

@[expose] public section

open Polynomial

namespace NumericalAnalysis

/-- The cubic polynomial with values `y₀`, `y₁` and derivatives `d₀`, `d₁` at `a` and `b`. -/
noncomputable def hermiteCubic (a b y₀ y₁ d₀ d₁ : ℝ) : ℝ[X] :=
  C y₀ + C d₀ * (X - C a) + (X - C a) ^ 2 *
    (C ((3 * (y₁ - y₀) / (b - a) - 2 * d₀ - d₁) / (b - a)) +
      C ((d₀ + d₁ - 2 * (y₁ - y₀) / (b - a)) / (b - a) ^ 2) * (X - C a))

/-- The interpolation conditions. -/
theorem hermiteCubic_spec {a b : ℝ} (hab : a ≠ b) (y₀ y₁ d₀ d₁ : ℝ) :
    let p := hermiteCubic a b y₀ y₁ d₀ d₁
    p.natDegree ≤ 3 ∧ p.eval a = y₀ ∧ p.eval b = y₁ ∧ (derivative p).eval a = d₀ ∧
      (derivative p).eval b = d₁ := by
  have h : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  refine ⟨by unfold hermiteCubic; compute_degree, ?_, ?_, ?_, ?_⟩
  · simp [hermiteCubic]
  · simp only [hermiteCubic, eval_add, eval_mul, eval_C, eval_sub, eval_X, eval_pow]
    field_simp
    ring
  · simp [hermiteCubic, derivative_pow]
  · simp only [hermiteCubic, derivative_add, derivative_mul, derivative_C, derivative_sub,
      derivative_X, derivative_pow, eval_add, eval_mul, eval_C, eval_sub, eval_X, eval_pow,
      eval_zero, eval_one]
    push_cast
    field_simp
    ring

/-- Error of the cubic Hermite interpolation in the form of Lagrange. -/
theorem exists_sub_hermite_eq {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) {a b x : ℝ} {p : ℝ[X]}
    (hp : p.natDegree ≤ 3) (ha : p.eval a = f a) (hb : p.eval b = f b)
    (ha' : (derivative p).eval a = deriv f a) (hb' : (derivative p).eval b = deriv f b)
    (hx : x ∈ Set.Icc a b) :
    ∃ ξ ∈ Set.Icc a b,
      f x - p.eval x = iteratedDeriv 4 f ξ / 24 * ((x - a) ^ 2 * (x - b) ^ 2) := by
  rcases hx.1.eq_or_lt with rfl | hax
  · exact ⟨a, hx, by rw [ha]; ring⟩
  rcases hx.2.eq_or_lt with rfl | hxb
  · exact ⟨x, hx, by rw [hb]; ring⟩
  let ω : ℝ[X] := (X - C a) ^ 2 * (X - C b) ^ 2
  have hωx : (x - a) ^ 2 * (x - b) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (sub_pos.mpr hax).ne') (pow_ne_zero _ (sub_neg.mpr hxb).ne)
  -- `g` has simple zeros at `x` and double zeros at `a` and `b`
  let k := (f x - p.eval x) / ((x - a) ^ 2 * (x - b) ^ 2)
  let q : ℝ[X] := p + C k * ω
  let g : ℝ → ℝ := fun t => f t - q.eval t
  have hq : ContDiff ℝ 4 fun t => q.eval t := by
    simpa using Polynomial.contDiff_aeval (𝕜 := ℝ) q 4
  have hg : ContDiff ℝ 4 g := hf.sub hq
  have hga : g a = 0 := by simp [g, q, ω, ha]
  have hgb : g b = 0 := by simp [g, q, ω, hb]
  have hgx : g x = 0 := by
    have : k * ((x - a) ^ 2 * (x - b) ^ 2) = f x - p.eval x := div_mul_cancel₀ _ hωx
    simp only [g, q, ω, eval_add, eval_mul, eval_C, eval_pow, eval_sub, eval_X]
    linarith
  have hdg : ∀ t, deriv g t = deriv f t - (derivative q).eval t := fun t => by
    have := ((hf.differentiable (by norm_num) t).hasDerivAt.sub (q.hasDerivAt t)).deriv
    exact this
  have hga' : deriv g a = 0 := by
    rw [hdg, ← ha']; simp [q, ω, derivative_pow]
  have hgb' : deriv g b = 0 := by
    rw [hdg, ← hb']; simp [q, ω, derivative_pow]
  obtain ⟨c, hc, hc0⟩ := exists_deriv_eq_zero hax hg.continuous.continuousOn (hga.trans hgx.symm)
  obtain ⟨d, hd, hd0⟩ := exists_deriv_eq_zero hxb hg.continuous.continuousOn (hgx.trans hgb.symm)
  -- hence its derivative has four zeros
  have hz : StrictMono ![a, c, d, b] := by
    refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
    fin_cases i
    · exact hc.1
    · exact hc.2.trans hd.1
    · exact hd.2
  obtain ⟨ξ, hξ, hξ0⟩ := exists_iteratedDeriv_eq_zero 3 (g := deriv g)
    ((contDiff_succ_iff_deriv (n := 3).mp (by exact_mod_cast hg)).2.2) hz (fun i => by
      fin_cases i
      · exact hga'
      · exact hc0
      · exact hd0
      · exact hgb')
  refine ⟨ξ, hξ, ?_⟩
  rw [← iteratedDeriv_succ'] at hξ0
  have hωm : ω.Monic := ((monic_X_sub_C a).pow 2).mul ((monic_X_sub_C b).pow 2)
  have hωn : ω.natDegree = 4 := by
    rw [((monic_X_sub_C a).pow 2).natDegree_mul ((monic_X_sub_C b).pow 2)]
    simp
  have hωd : derivative^[4] ω = C 24 := by
    ext m
    rw [coeff_iterate_derivative, coeff_C]
    split_ifs with hm
    · rw [hm, zero_add, ← hωn, hωm.coeff_natDegree, hωn]
      norm_num [Nat.descFactorial]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), smul_zero]
  have hqd : iteratedDeriv 4 (fun t => q.eval t) ξ = k * 24 := by
    rw [iteratedDeriv_eval]
    simp only [q, iterate_map_add, iterate_derivative_C_mul, hωd,
      iterate_derivative_eq_zero (hp.trans_lt (by norm_num : 3 < 4))]
    simp
  have h3 : iteratedDeriv 4 f ξ - k * 24 = 0 := by
    rw [← hqd, ← iteratedDeriv_fun_sub hf.contDiffAt hq.contDiffAt]
    exact hξ0
  rw [sub_eq_zero.mp h3, mul_div_cancel_right₀ _ (by norm_num), div_mul_cancel₀ _ hωx]

/-- Cubic Hermite interpolation: error at most `M / 384 (b - a) ^ 4`. -/
theorem abs_sub_hermite_le {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) {a b x M : ℝ} {p : ℝ[X]}
    (hp : p.natDegree ≤ 3) (ha : p.eval a = f a) (hb : p.eval b = f b)
    (ha' : (derivative p).eval a = deriv f a) (hb' : (derivative p).eval b = deriv f b)
    (hM : ∀ t ∈ Set.Icc a b, |iteratedDeriv 4 f t| ≤ M) (hx : x ∈ Set.Icc a b) :
    |f x - p.eval x| ≤ M / 384 * (b - a) ^ 4 := by
  obtain ⟨ξ, hξ, h⟩ := exists_sub_hermite_eq hf hp ha hb ha' hb' hx
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM ξ hξ)
  have h1 : 0 ≤ (x - a) * (b - x) := mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)
  have h2 : (x - a) * (b - x) ≤ (b - a) ^ 2 / 4 := by nlinarith [sq_nonneg (2 * x - a - b)]
  have h3 : (x - a) ^ 2 * (x - b) ^ 2 = ((x - a) * (b - x)) ^ 2 := by ring
  rw [h, h3, abs_mul, abs_div, abs_of_nonneg (sq_nonneg ((x - a) * (b - x)))]
  calc _ ≤ M / |24| * ((b - a) ^ 2 / 4) ^ 2 := by gcongr; exact hM ξ hξ
    _ = _ := by norm_num; ring

end NumericalAnalysis
