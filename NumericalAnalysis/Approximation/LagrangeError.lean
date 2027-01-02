/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Approximation.HermiteInterpolation

/-!
# Lagrange interpolation error

The case of distinct nodes of the Hermite interpolation.
-/

@[expose] public section

open Finset

namespace NumericalAnalysis

/-- Lagrange interpolation is Hermite interpolation with distinct nodes. -/
theorem isHermiteInterpolant_interpolate {K : Type*} [Field K] [DecidableEq K] (s : Finset K)
    (c : K → ℕ → K) :
    IsHermiteInterpolant s.val c (Lagrange.interpolate s id fun y => c y 0) := by
  have hinj : Set.InjOn (id : K → K) s := Function.injective_id.injOn
  refine ⟨Lagrange.degree_interpolate_lt _ hinj, fun y j hj => ?_⟩
  have h1 := Multiset.nodup_iff_count_le_one.mp s.nodup y
  obtain rfl : j = 0 := by omega
  exact Lagrange.eval_interpolate_at_node _ hinj (Multiset.count_pos.mp hj)

/-- Error of the polynomial that interpolates `f` at the nodes `s`, in the form of Lagrange. -/
theorem exists_sub_interpolate_eq (s : Finset ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ #s f) {a b x : ℝ}
    (hs : ∀ y ∈ s, y ∈ Set.Icc a b) (hx : x ∈ Set.Icc a b) :
    ∃ ξ ∈ Set.Icc a b, f x - (Lagrange.interpolate s id f).eval x
      = iteratedDeriv #s f ξ / (#s).factorial * ∏ y ∈ s, (x - y) := by
  have h := isHermiteInterpolant_interpolate s fun y j => iteratedDeriv j f y
  simp only [iteratedDeriv_zero] at h
  exact h.exists_sub_eq hf hs hx

/-- Interpolation error bound, constant `M / (#s)!` times the nodal polynomial. -/
theorem abs_sub_interpolate_le (s : Finset ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ #s f) {a b x M : ℝ}
    (hs : ∀ y ∈ s, y ∈ Set.Icc a b) (hx : x ∈ Set.Icc a b)
    (hM : ∀ t ∈ Set.Icc a b, |iteratedDeriv #s f t| ≤ M) :
    |f x - (Lagrange.interpolate s id f).eval x|
      ≤ M / (#s).factorial * ∏ y ∈ s, |x - y| := by
  obtain ⟨ξ, hξ, h⟩ := exists_sub_interpolate_eq s hf hs hx
  rw [h, abs_mul, abs_div, abs_prod, Nat.abs_cast]
  gcongr
  exact hM ξ hξ

end NumericalAnalysis
