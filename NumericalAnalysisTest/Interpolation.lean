/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Analysis.RichardsonExtrapolation
public import NumericalAnalysis.Analysis.Taylor
public import NumericalAnalysis.Approximation.Hermite
public import NumericalAnalysis.Approximation.LebesgueConstant
public import NumericalAnalysis.Approximation.LinearInterpolation

/-!
# Interpolation with numbers

The functions for which the constants `1 / 8` and `1 / 384` are attained, Taylor polynomials and the
extrapolation of Richardson.
-/

@[expose] public section

open Polynomial Set

namespace NumericalAnalysis.Test

/-! ### Linear interpolation -/

/-- **The constant `1 / 8` is attained** by `x ^ 2` at the middle point. -/
theorem lineInterp_sq : ‖((1 - 1 / 2) * 0 + 1 / 2 * 1 : ℝ) ^ 2 -
      ((1 - 1 / 2 : ℝ) • (0 : ℝ) ^ 2 + (1 / 2 : ℝ) • (1 : ℝ) ^ 2)‖ = 2 / 8 * (1 - 0) ^ 2 ∧
    ∀ ν ∈ Icc (0 : ℝ) 1, ‖((1 - ν) * 0 + ν * 1 : ℝ) ^ 2 -
      ((1 - ν) • (0 : ℝ) ^ 2 + ν • (1 : ℝ) ^ 2)‖ ≤ 2 / 8 * (1 - 0) ^ 2 := by
  refine ⟨by norm_num [abs_of_neg], fun ν hν => ?_⟩
  refine norm_sub_lineInterp_le_div_eight (g := fun x : ℝ => x ^ 2) (g' := fun x => 2 * x)
    zero_le_one zero_le_two (fun s _ => by simpa using hasDerivAt_pow 2 s) (fun s _ r _ => ?_) hν
  rw [← mul_sub, norm_mul, Real.norm_ofNat, Real.norm_eq_abs]

/-- The error of the chord of the sine is at most `h ^ 2 / 8`. -/
theorem lineInterp_sin {a b ν : ℝ} (hab : a ≤ b) (hν : ν ∈ Icc (0 : ℝ) 1) :
    ‖Real.sin ((1 - ν) * a + ν * b) - ((1 - ν) • Real.sin a + ν • Real.sin b)‖ ≤
      1 / 8 * (b - a) ^ 2 := by
  refine norm_sub_lineInterp_le_div_eight hab zero_le_one
    (fun s _ => Real.hasDerivAt_sin s) (fun s _ r _ => ?_) hν
  rw [one_mul, Real.norm_eq_abs]
  exact Real.abs_cos_sub_cos_le r s

/-! ### Hermite interpolation -/

/-- The function of the basis for the value at `1`: `x² (3 - 2 x)`. -/
theorem hermiteCubic_value (x : ℝ) : (hermiteCubic 0 1 0 1 0 0).eval x = x ^ 2 * (3 - 2 * x) := by
  simp only [hermiteCubic, eval_add, eval_mul, eval_sub, eval_pow, eval_C, eval_X]
  ring

/-- The function of the basis for the derivative at `1`: `x² (x - 1)`. -/
theorem hermiteCubic_deriv (x : ℝ) : (hermiteCubic 0 1 0 0 0 1).eval x = x ^ 2 * (x - 1) := by
  simp only [hermiteCubic, eval_add, eval_mul, eval_sub, eval_pow, eval_C, eval_X]
  ring

/-- The cubic with the values of `x ^ 4` and of its derivative on `[0, 1]` is `2 x ^ 3 - x ^ 2`. -/
theorem hermiteCubic_pow_four (x : ℝ) :
    (hermiteCubic 0 1 0 1 0 4).eval x = 2 * x ^ 3 - x ^ 2 := by
  simp [hermiteCubic]
  ring

theorem iteratedDeriv_pow_four (t : ℝ) : iteratedDeriv 4 (fun x : ℝ => x ^ 4) t = 24 := by
  have h := congrFun (iteratedDeriv_eval 4 (X ^ 4)) t
  simp only [eval_pow, eval_X] at h
  rw [h]
  simp [Function.iterate_succ]
  norm_num

/-- **The constant `1 / 384` is attained** by `x ^ 4` at the middle point, with the error
`1 / 16`. -/
theorem hermite_pow_four {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |x ^ 4 - (hermiteCubic 0 1 0 1 0 4).eval x| ≤ 24 / 384 * (1 - 0) ^ 4 ∧
      |(1 / 2 : ℝ) ^ 4 - (hermiteCubic 0 1 0 1 0 4).eval (1 / 2)| = 24 / 384 * (1 - 0) ^ 4 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := hermiteCubic_spec zero_ne_one 0 1 0 4
  refine ⟨?_, by rw [hermiteCubic_pow_four]; norm_num [abs_of_pos]⟩
  exact abs_sub_hermite_le (f := fun x : ℝ => x ^ 4) (contDiff_id.pow 4) h0 (by simpa using h1)
    (by simpa using h2) (by simpa using h3) (by rw [h4]; simp) (fun t _ => by
      rw [iteratedDeriv_pow_four, abs_of_pos (by norm_num)]) hx

/-- The error for the sine, with any cubic that has the same values and derivatives. -/
theorem hermite_sin {a b x : ℝ} (hab : a ≠ b) (hx : x ∈ Icc a b) : |Real.sin x -
    (hermiteCubic a b (Real.sin a) (Real.sin b) (Real.cos a) (Real.cos b)).eval x| ≤
      1 / 384 * (b - a) ^ 4 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := hermiteCubic_spec hab (Real.sin a) (Real.sin b) (Real.cos a)
    (Real.cos b)
  exact abs_sub_hermite_le Real.contDiff_sin h0 h1 h2 (by rw [h3, Real.deriv_sin])
    (by rw [h4, Real.deriv_sin]) (fun t _ => Real.abs_iteratedDeriv_sin_le_one 4 t) hx

/-! ### Best approximation -/

/-- The values at the two ends of an interval, and the line between them. -/
noncomputable def lineProj : C(Icc (0 : ℝ) 1, ℝ) →L[ℝ] C(Icc (0 : ℝ) 1, ℝ) :=
  (ContinuousMap.evalCLM ℝ 0).smulRight ⟨fun x => 1 - x, by fun_prop⟩ +
    (ContinuousMap.evalCLM ℝ 1).smulRight ⟨fun x => x, by fun_prop⟩

theorem lineProj_apply (f : C(Icc (0 : ℝ) 1, ℝ)) (x : Icc (0 : ℝ) 1) :
    lineProj f x = f 0 * (1 - x) + f 1 * x := rfl

theorem norm_lineProj_le : ‖lineProj‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
  rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg f)]
  intro x
  rw [lineProj_apply]
  have h0 := f.norm_coe_le_norm 0
  have h1 := f.norm_coe_le_norm 1
  refine (norm_add_le _ _).trans ?_
  obtain ⟨hx0, hx1⟩ := x.property
  rw [norm_mul, norm_mul, Real.norm_of_nonneg hx0, Real.norm_of_nonneg (sub_nonneg.2 hx1)]
  nlinarith [norm_nonneg f]

/-- **The Lebesgue constant of the linear interpolation is one**: the error is at most twice the one
of the best line. -/
theorem lineProj_error (f : C(Icc (0 : ℝ) 1, ℝ)) (α β : ℝ) :
    ‖f - lineProj f‖ ≤ 2 * ‖f - (⟨fun x => α + β * x, by fun_prop⟩ : C(Icc (0 : ℝ) 1, ℝ))‖ := by
  have h := norm_sub_projection_le lineProj (S := LinearMap.eqLocus lineProj.toLinearMap .id)
    (fun q hq => hq) f (q := ⟨fun x => α + β * x, by fun_prop⟩) (by
      refine ContinuousMap.ext fun x => ?_
      change (α + β * 0) * (1 - (x : ℝ)) + (α + β * 1) * x = α + β * x
      ring)
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith [norm_lineProj_le]) (norm_nonneg _))

/-- A projection that is not orthogonal, `(x, y) ↦ (x + y, 0)`, has norm two and the constant is
three. -/
theorem oblique_error (f : ℝ × ℝ) (q : ℝ) :
    let P : ℝ × ℝ →L[ℝ] ℝ × ℝ := (.fst ℝ ℝ ℝ + .snd ℝ ℝ ℝ : ℝ × ℝ →L[ℝ] ℝ).prod 0
    ‖f - P f‖ ≤ (1 + ‖P‖) * ‖f - (q, 0)‖ ∧ ‖P‖ ≤ 2 := by
  intro P
  refine ⟨norm_sub_projection_le P (S := LinearMap.eqLocus P.toLinearMap .id) (fun q hq => hq) f
    (by change (q + 0, (0 : ℝ)) = (q, 0); rw [add_zero]), ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun x => ?_
  change ‖((x.1 + x.2, 0) : ℝ × ℝ)‖ ≤ _
  rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
  linarith [norm_add_le x.1 x.2, norm_fst_le x, norm_snd_le x]

/-! ### Taylor polynomials -/

theorem taylorPoly_zero (f : ℝ × ℝ → ℝ) (a x : ℝ × ℝ) : taylorPoly f 0 a x = f a := by
  simp [taylorPoly]

/-- The polynomial of degree one is the tangent plane. -/
theorem taylorPoly_one (f : ℝ × ℝ → ℝ) (a x : ℝ × ℝ) :
    taylorPoly f 1 a x = f a + fderiv ℝ f a (x - a) := by
  simp [taylorPoly, Finset.sum_range_succ]

/-- **The polynomials of the exponential.** -/
theorem taylorPoly_exp (n : ℕ) (x : ℝ) : taylorPoly Real.exp n 0 x =
    ∑ j ∈ Finset.range (n + 1), x ^ j / (Nat.factorial j : ℝ) := by
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod]
  simp [iteratedDeriv_eq_iterate, div_eq_inv_mul]

/-- The error of the polynomial of degree two of the exponential on `[0, 1]`: at most `e / 6`. -/
theorem abs_exp_sub_taylorPoly_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    |Real.exp x - taylorPoly Real.exp 2 0 x| ≤ Real.exp 1 * x ^ 3 / 6 := by
  have h := abs_sub_taylorPoly_le (f := Real.exp) (n := 2) (a := 0) (x := x) (M := Real.exp 1)
    (fun y _ => Real.contDiff_exp.contDiffAt) fun y hy => ?_
  · rw [sub_zero, Real.norm_of_nonneg h0] at h
    exact h.trans_eq (by norm_num [Nat.factorial])
  · rw [segment_eq_Icc h0] at hy
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, Real.iter_deriv_exp,
      Real.norm_of_nonneg (Real.exp_pos y).le]
    exact Real.exp_le_exp.2 (hy.2.trans h1)

/-! ### Extrapolation of Richardson -/

/-- **From order one to order two**: `A h = 1 + 3 h + h²`, with one half of the step. The error is
`h² / 2` and the bound `3 h² / 2`. -/
theorem richardson_extrapolation (h : ℝ) :
    let A : ℝ → ℝ := fun h => 1 + 3 * h + h ^ 2
    ‖(1 - (1 / 2 : ℝ) ^ 1)⁻¹ • (A (1 / 2 * h) - (1 / 2 : ℝ) ^ 1 • A h) - 1‖ ≤
        1 * ((1 / 2) ^ 2 + (1 / 2) ^ 1) / (1 - (1 / 2) ^ 1) * h ^ 2 ∧
      (1 - (1 / 2 : ℝ) ^ 1)⁻¹ • (A (1 / 2 * h) - (1 / 2 : ℝ) ^ 1 • A h) - 1 = -(h ^ 2 / 2) := by
  intro A
  have h1 (k : ℝ) : ‖A k - 1 - k ^ 1 • (3 : ℝ)‖ ≤ 1 * k ^ 2 := by
    rw [show A k - 1 - k ^ 1 • (3 : ℝ) = k ^ 2 by simp only [A, smul_eq_mul]; ring,
      Real.norm_of_nonneg (sq_nonneg k), one_mul]
  refine ⟨norm_richardson_sub_le (by norm_num) (by norm_num) (h1 h) (h1 _), ?_⟩
  simp only [A, smul_eq_mul]
  ring

/-- **The rule of Simpson is the extrapolation of the rule of the trapezoids** with one and two
intervals. -/
theorem simpson_of_trapezoid (f : ℝ → ℝ) (a b : ℝ) :
    (1 - (1 / 2 : ℝ) ^ 2)⁻¹ • ((b - a) / 4 * (f a + 2 * f ((a + b) / 2) + f b) -
      (1 / 2 : ℝ) ^ 2 • ((b - a) / 2 * (f a + f b))) =
        (b - a) / 6 * (f a + 4 * f ((a + b) / 2) + f b) := by
  simp only [smul_eq_mul]
  ring

/-- An expansion in even powers: the order goes from two to four. -/
theorem richardson_even {T : ℝ → ℝ} {I c C h : ℝ} (h1 : ∀ k, ‖T k - I - k ^ 2 • c‖ ≤ C * k ^ 4) :
    ‖(4 * T (1 / 2 * h) - T h) / 3 - I‖ ≤ 5 / 12 * C * h ^ 4 := by
  have h2 := norm_richardson_sub_le (A := T) (h := h) (by norm_num) (by norm_num) (h1 h)
    (h1 (1 / 2 * h))
  refine (le_of_eq ?_).trans (h2.trans_eq (by ring))
  congr 1
  simp only [smul_eq_mul]
  ring

end NumericalAnalysis.Test
