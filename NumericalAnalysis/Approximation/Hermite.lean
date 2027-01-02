/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Approximation.HermiteInterpolation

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
  have hab : a ≠ b := (hax.trans hxb).ne
  have h : IsHermiteInterpolant {a, a, b, b} (fun y j => iteratedDeriv j f y) p := by
    refine ⟨(degree_le_of_natDegree_le hp).trans_lt (by simp; norm_num), fun y j hj => ?_⟩
    by_cases hya : y = a
    · subst hya
      have hj2 : j < 2 := by simpa [Multiset.count_cons, Multiset.count_singleton, hab] using hj
      interval_cases j
      · simpa using ha
      · simpa using ha'
    · by_cases hyb : y = b
      · subst hyb
        have hj2 : j < 2 := by simpa [Multiset.count_cons, hya] using hj
        interval_cases j
        · simpa using hb
        · simpa using hb'
      · simp [hya, hyb] at hj
  have hI : a ≤ b := hx.1.trans hx.2
  obtain ⟨ξ, hξ, h1⟩ := h.exists_sub_eq hf (a := a) (b := b) (by simp [hI]) hx
  have h4 : (Multiset.map (fun y => x - y) {a, a, b, b}).prod = (x - a) ^ 2 * (x - b) ^ 2 := by
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.prod_cons, Multiset.prod_singleton]
    ring
  rw [h4] at h1
  exact ⟨ξ, hξ, by norm_num [h1, Nat.factorial]⟩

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
