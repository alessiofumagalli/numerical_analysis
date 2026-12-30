/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Approximation.LagrangeError

/-!
# Interpolatory quadrature

The nodes are the elements of a finite set `s` in `[a, b]`. The rule is exact for polynomials of
degree less than `#s`; with equispaced nodes these are the Newton-Cotes formulas.

## Main results

* `abs_integral_sub_interpolatory_le`: the error is at most `M / (#s)!` times the integral of the
  modulus of the nodal polynomial.
-/

@[expose] public section

open Finset

namespace NumericalAnalysis

/-- **Error of an interpolatory rule**, for instance of Newton-Cotes. `M` bounds the derivative of
order `#s`. -/
theorem abs_integral_sub_interpolatory_le {s : Finset ℝ} {w : ℝ → ℝ} {f : ℝ → ℝ} {a b M : ℝ}
    (hab : a ≤ b) (hf : ContDiff ℝ #s f) (hs : ∀ y ∈ s, y ∈ Set.Icc a b)
    (hw : ∀ p : Polynomial ℝ, p.degree < #s → ∫ t in a..b, p.eval t = ∑ y ∈ s, w y * p.eval y)
    (hM : ∀ t ∈ Set.Icc a b, |iteratedDeriv #s f t| ≤ M) :
    |(∫ t in a..b, f t) - ∑ y ∈ s, w y * f y| ≤
      M / (#s).factorial * ∫ t in a..b, ∏ y ∈ s, |t - y| := by
  have hinj : Set.InjOn (id : ℝ → ℝ) s := Function.injective_id.injOn
  set p := Lagrange.interpolate s id f
  have h1 : ∑ y ∈ s, w y * f y = ∫ t in a..b, p.eval t := by
    rw [hw p (Lagrange.degree_interpolate_lt f hinj)]
    exact sum_congr rfl fun y hy => by
      rw [show p.eval y = f y from Lagrange.eval_interpolate_at_node f hinj hy]
  rw [h1, ← intervalIntegral.integral_sub (hf.continuous.intervalIntegrable _ _)
    (p.continuous.intervalIntegrable _ _), ← intervalIntegral.integral_const_mul,
    ← Real.norm_eq_abs]
  have hc : Continuous fun t : ℝ => M / (#s).factorial * ∏ y ∈ s, |t - y| := by fun_prop
  refine intervalIntegral.norm_integral_le_of_norm_le hab
    (Filter.Eventually.of_forall fun t ht => ?_) (hc.intervalIntegrable _ _)
  exact abs_sub_interpolate_le s hf hs (Set.Ioc_subset_Icc_self ht) hM

end NumericalAnalysis
