/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Approximation.Hermite
public import NumericalAnalysis.Approximation.LagrangeError

/-!
# Interpolation with repeated nodes, with numbers

Taylor polynomials, tables of divided differences, functions for which the error is the nodal
polynomial, and a field of characteristic two where the interpolant is not unique.
-/

@[expose] public section

open Finset Polynomial

namespace NumericalAnalysis.Test

/-- The data of a function: its derivatives. -/
noncomputable def jet (f : ℝ → ℝ) (y : ℝ) (j : ℕ) : ℝ := iteratedDeriv j f y

theorem jet_eval (q : ℝ[X]) (y : ℝ) (j : ℕ) :
    jet (fun t => q.eval t) y j = (derivative^[j] q).eval y := by
  rw [jet, iteratedDeriv_eval]

/-- A polynomial of degree less than the number of the nodes is its own interpolant. -/
theorem isHermiteInterpolant_self {z : Multiset ℝ} {q : ℝ[X]} (h : q.degree < Multiset.card z) :
    IsHermiteInterpolant z (jet fun t => q.eval t) q :=
  ⟨h, fun y j _ => (jet_eval q y j).symm⟩

/-! ### Interpolants -/

/-- **One node repeated three times gives the polynomial of Taylor**. -/
theorem hermiteInterpolant_exp :
    hermiteInterpolant (Multiset.replicate 3 0) (jet Real.exp) = 1 + X + C (1 / 2) * X ^ 2 := by
  refine (isHermiteInterpolant_hermiteInterpolant _ _).unique ⟨?_, fun y j hj => ?_⟩
  · rw [Multiset.card_replicate]
    compute_degree!
  · rw [Multiset.count_replicate] at hj
    split_ifs at hj with h
    · subst h
      rw [jet, iteratedDeriv_eq_iterate, Real.iter_deriv_exp, Real.exp_zero]
      interval_cases j <;> simp [derivative_pow]
    · omega

/-- The derivative of the exponential in the divided difference with the same node three times. -/
theorem divDiff_exp : divDiff (Multiset.replicate 3 0) (jet Real.exp) = 1 / 2 := by
  rw [divDiff, hermiteInterpolant_exp, Multiset.card_replicate]
  simp [coeff_X, coeff_one]

/-- Two values and a derivative, for any data. -/
theorem hermiteInterpolant_two_one (c : ℝ → ℕ → ℝ) : hermiteInterpolant {0, 0, 1} c =
    C (c 0 0) + C (c 0 1) * X + C (c 1 0 - c 0 0 - c 0 1) * X ^ 2 := by
  refine (isHermiteInterpolant_hermiteInterpolant _ _).unique ⟨?_, fun y j hj => ?_⟩
  · simp only [Multiset.insert_eq_cons, Multiset.card_cons, Multiset.card_singleton]
    compute_degree!
  · by_cases h0 : y = 0
    · subst h0
      have hj2 : j < 2 := by simpa [Multiset.count_singleton] using hj
      interval_cases j <;> simp [derivative_pow]
    · by_cases h1 : y = 1
      · subst h1
        obtain rfl : j = 0 := by simpa [Multiset.count_cons] using hj
        simp
      · simp [h0, h1] at hj

/-- **In characteristic two the interpolant is not unique**: the second derivative of `x ^ 2` is
zero. -/
theorem hermite_char_two :
    IsHermiteInterpolant (Multiset.replicate 3 (0 : ZMod 2)) 0 (X ^ 2) ∧
      IsHermiteInterpolant (Multiset.replicate 3 (0 : ZMod 2)) 0 0 ∧ (X : (ZMod 2)[X]) ^ 2 ≠ 0 := by
  refine ⟨⟨by rw [Multiset.card_replicate, degree_X_pow]; norm_num, fun y j hj => ?_⟩,
    ⟨by simp [bot_lt_iff_ne_bot], by simp⟩, pow_ne_zero 2 X_ne_zero⟩
  rw [Multiset.count_replicate] at hj
  split_ifs at hj with h
  · subst h
    have h2 : (2 : ZMod 2) = 0 := by decide
    interval_cases j
    · simp
    · simp [derivative_pow]
    · simp [derivative_pow, h2]
  · omega

/-- The nodal polynomial `x² (x - 1)` has a double zero, not a triple one. -/
theorem nodal_double_zero :
    (derivative^[1] (({0, 0, 1} : Multiset ℝ).map fun a => X - C a).prod).eval 0 = 0 ∧
      (derivative^[2] (({0, 0, 1} : Multiset ℝ).map fun a => X - C a).prod).eval 0 = -2 := by
  refine ⟨eval_iterate_derivative_eq_zero_of_dvd dvd_rfl (by simp), ?_⟩
  simp
  norm_num

/-! ### Divided differences -/

/-- **The divided difference of `x ^ n` with `n + 1` nodes is one**, also with repeated nodes. -/
theorem divDiff_pow (n : ℕ) {z : Multiset ℝ} (hz : Multiset.card z = n + 1) :
    divDiff z (jet fun t => t ^ n) = 1 := by
  have h := isHermiteInterpolant_self (z := z) (q := X ^ n) (by
    rw [degree_X_pow, hz]
    exact_mod_cast n.lt_succ_self)
  simp only [eval_pow, eval_X] at h
  rw [divDiff, (isHermiteInterpolant_hermiteInterpolant _ _).unique h, hz, Nat.add_sub_cancel,
    coeff_X_pow_self]

/-- The divided difference of the square is the sum of the nodes, as the values say. -/
theorem divDiff_sq {a b : ℝ} (hab : a ≠ b) : divDiff {a, b} (jet fun t => t ^ 2) = a + b := by
  have h : divDiff ({a, b} : Finset ℝ).val (jet fun t => t ^ 2) = a + b := by
    have h1 : ({a, b} : Finset ℝ).erase a = {b} := by
      rw [erase_insert (by simpa using hab)]
    have h2 : ({a, b} : Finset ℝ).erase b = {a} := by
      rw [pair_comm, erase_insert (by simpa using hab.symm)]
    have h3 : a - b ≠ 0 := sub_ne_zero.mpr hab
    have h4 : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
    rw [divDiff_finset, sum_pair hab, h1, h2, prod_singleton, prod_singleton]
    simp only [jet, iteratedDeriv_zero]
    field_simp
    ring
  rwa [insert_val_of_notMem (by simpa using hab)] at h

/-- **Second differences are divided differences** of a function with three equispaced nodes. -/
theorem divDiff_three (c : ℝ → ℕ → ℝ) :
    divDiff ({-1, 0, 1} : Finset ℝ).val c = (c 1 0 - 2 * c 0 0 + c (-1) 0) / 2 := by
  have h1 : (-1 : ℝ) ∉ ({0, 1} : Finset ℝ) := by norm_num
  have h2 : (0 : ℝ) ∉ ({1} : Finset ℝ) := by norm_num
  have h3 : ({-1, 0, 1} : Finset ℝ).erase 0 = {-1, 1} := by
    ext x
    simp only [mem_erase, mem_insert, mem_singleton]
    grind
  have h4 : ({-1, 0, 1} : Finset ℝ).erase 1 = {-1, 0} := by
    ext x
    simp only [mem_erase, mem_insert, mem_singleton]
    grind
  rw [divDiff_finset, sum_insert h1, sum_insert h2, sum_singleton, erase_insert h1, h3, h4,
    prod_pair (by norm_num), prod_pair (by norm_num), prod_pair (by norm_num)]
  norm_num
  ring

/-- The table of the cube with the nodes `0`, `1`, `2`. -/
theorem divDiff_cube : divDiff {0} (jet fun t => t ^ 3) = 0 ∧
    divDiff (1 ::ₘ {0}) (jet fun t => t ^ 3) = 1 ∧
    divDiff (2 ::ₘ 1 ::ₘ {0}) (jet fun t => t ^ 3) = 3 := by
  have h0 : ∀ a : ℝ, divDiff {a} (jet fun t => t ^ 3) = a ^ 3 := fun a => by
    rw [divDiff_singleton, jet, iteratedDeriv_zero]
  have h1 := sub_mul_divDiff_cons_cons 1 (0 : ℝ) 0 (jet fun t => t ^ 3)
  have h2 := sub_mul_divDiff_cons_cons 2 (0 : ℝ) 0 (jet fun t => t ^ 3)
  have h3 := sub_mul_divDiff_cons_cons 2 (1 : ℝ) {0} (jet fun t => t ^ 3)
  simp only [Multiset.cons_zero, h0] at h1 h2
  exact ⟨by simpa using h0 0, by linarith, by linarith⟩

/-- **Newton's form** of the interpolant of the cube. -/
theorem newton_cube : hermiteInterpolant ((Multiset.range 3).map fun n : ℕ => (n : ℝ))
    (jet fun t => t ^ 3) = X + C 3 * (X * (X - 1)) := by
  obtain ⟨h0, h1, h2⟩ := divDiff_cube
  rw [hermiteInterpolant_range]
  simp [sum_range_succ, prod_range_succ, Multiset.range_succ, h0, h1, h2]

/-- With a repeated node the divided difference is the derivative. -/
theorem divDiff_repeated (c : ℝ → ℕ → ℝ) : divDiff {5, 5} c = c 5 1 := by
  have h : hermiteInterpolant {5, 5} c = C (c 5 0) + C (c 5 1) * (X - C 5) := by
    refine (isHermiteInterpolant_hermiteInterpolant _ _).unique ⟨?_, fun y j hj => ?_⟩
    · simp only [Multiset.insert_eq_cons, Multiset.card_cons, Multiset.card_singleton]
      compute_degree!
    · by_cases h0 : y = 5
      · subst h0
        have hj2 : j < 2 := by simpa using hj
        interval_cases j <;> simp
      · simp [h0] at hj
  rw [divDiff, h]
  simp [coeff_X]

/-- Newton's form at a repeated node. -/
theorem newton_repeated (c : ℝ → ℕ → ℝ) :
    hermiteInterpolant ((Multiset.range 2).map fun _ => 5) c =
      C (c 5 0) + C (c 5 1) * (X - C 5) := by
  have h : 5 ::ₘ ({5} : Multiset ℝ) = {5, 5} := rfl
  rw [hermiteInterpolant_range]
  simp only [sum_range_succ, sum_range_zero, prod_range_succ, prod_range_zero,
    Multiset.range_succ, Multiset.range_zero, Multiset.map_cons, Multiset.map_singleton,
    Multiset.map_zero, Multiset.cons_zero, h, divDiff_singleton, divDiff_repeated]
  ring

/-- **Mean value theorem**: the divided difference of the sine is a cosine. -/
theorem divDiff_sin {a b : ℝ} (hab : a ≤ b) :
    ∃ ξ ∈ Set.Icc a b, divDiff {a, b} (jet Real.sin) = Real.cos ξ := by
  obtain ⟨ξ, hξ, h⟩ := exists_divDiff_eq (n := 1) (z := {a, b}) Real.contDiff_sin
    (a := a) (b := b) (by simp [hab]) (by simp)
  exact ⟨ξ, hξ, h.trans (by simp)⟩

/-! ### Rolle's theorem -/

/-- `t (t - 1) ^ 2` has three zeros with the multiplicity, and its second derivative is zero in
`[0, 1]`. -/
theorem rolle_double : ∃ ξ ∈ Set.Icc (0 : ℝ) 1,
    iteratedDeriv 2 (fun t => (X * (X - 1) ^ 2 : ℝ[X]).eval t) ξ = 0 := by
  refine exists_iteratedDeriv_eq_zero
    (by simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_one]; fun_prop) (z := {0, 1, 1})
    (by simp) (by simp) fun y j hj _ => ?_
  rw [iteratedDeriv_eval]
  by_cases h0 : y = 0
  · subst h0
    obtain rfl : j = 0 := by simpa [Multiset.count_cons, Multiset.count_singleton] using hj
    simp
  · by_cases h1 : y = 1
    · subst h1
      have hj2 : j < 2 := by simpa [Multiset.count_cons] using hj
      interval_cases j <;> simp [derivative_pow]
    · simp [h0, h1] at hj

/-- **Without the multiplicity the conclusion is false**: `t (t - 1)` has two zeros and its second
derivative is two. -/
theorem rolle_needs_zeros (ξ : ℝ) :
    iteratedDeriv 2 (fun t => (X * (X - 1) : ℝ[X]).eval t) ξ = 2 := by
  rw [iteratedDeriv_eval]
  simp
  norm_num

/-- Three zeros of the sine and two zeros of the cosine between them. -/
theorem sin_zeros : ∃ t : Finset ℝ, #t = 2 ∧ ∀ c ∈ t, Real.cos c = 0 := by
  have hpi := Real.pi_pos
  obtain ⟨t, ht, -, h⟩ := exists_deriv_zeros Real.continuous_sin (s := {0, Real.pi, 2 * Real.pi})
    (insert_nonempty _ _) (by simp)
  refine ⟨t, ?_, fun c hc => by simpa using (h c hc).1⟩
  rw [card_insert_of_notMem (by simp [hpi.ne]), card_pair (by linarith)] at ht
  omega

/-! ### Error -/

/-- **The error is the nodal polynomial** for the monic polynomial of degree three. -/
theorem hermite_error_cube (x : ℝ) :
    x ^ 3 - (hermiteInterpolant {0, 0, 1} (jet fun t => t ^ 3)).eval x = x ^ 2 * (x - 1) := by
  have h := sub_eval_hermiteInterpolant {0, 0, 1} (jet fun t => t ^ 3) x
  rw [divDiff_pow 3 (by simp), jet, iteratedDeriv_zero] at h
  rw [h]
  simp
  ring

/-- The same interpolant from the explicit formula: it is `x ^ 2`. -/
theorem hermiteInterpolant_cube : hermiteInterpolant {0, 0, 1} (jet fun t => t ^ 3) = X ^ 2 := by
  rw [hermiteInterpolant_two_one]
  simp [jet]

/-- **The error of the polynomial of Taylor of the sine**: five equal nodes. -/
theorem taylor_sin (x : ℝ) : |Real.sin x - (x - x ^ 3 / 6)| ≤ |x| ^ 5 / 120 := by
  have h : IsHermiteInterpolant (Multiset.replicate 5 0) (fun y j => iteratedDeriv j Real.sin y)
      (X - C (1 / 6) * X ^ 3) := by
    refine ⟨?_, fun y j hj => ?_⟩
    · rw [Multiset.card_replicate]
      compute_degree!
    · rw [Multiset.count_replicate] at hj
      split_ifs at hj with h
      · subst h
        interval_cases j <;> simp [iteratedDeriv_succ, derivative_pow]
        norm_num
      · omega
  have h1 := h.abs_sub_le (a := -|x|) (b := |x|) (x := x) (M := 1) Real.contDiff_sin
    (fun y hy => by
      rw [Multiset.eq_of_mem_replicate hy]
      simp) ⟨neg_abs_le x, le_abs_self x⟩ fun t _ => Real.abs_iteratedDeriv_sin_le_one _ t
  simp only [Multiset.card_replicate, Multiset.map_replicate, Multiset.prod_replicate, sub_zero,
    abs_pow] at h1
  norm_num [Nat.factorial] at h1
  convert h1 using 2 <;> ring_nf

/-- **The error of Lagrange for the monic polynomial** with the nodes `0`, `1`: it is
`x (x - 1)`. -/
theorem lagrange_error_sq {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    x ^ 2 - (Lagrange.interpolate {0, 1} id fun t : ℝ => t ^ 2).eval x = x * (x - 1) := by
  have hs : #({0, 1} : Finset ℝ) = 2 := card_pair zero_ne_one
  obtain ⟨ξ, -, h⟩ := exists_sub_interpolate_eq {0, 1} (f := fun t : ℝ => t ^ 2) (by fun_prop)
    (a := 0) (b := 1) (by simp) hx
  rw [h, hs, prod_pair zero_ne_one, sub_zero, ← jet]
  have h1 := jet_eval (X ^ 2) ξ 2
  simp only [eval_pow, eval_X] at h1
  rw [h1]
  simp [derivative_pow]

/-- The error of the line through two points of the sine. -/
theorem lagrange_sin {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |Real.sin x - (Lagrange.interpolate {0, 1} id Real.sin).eval x| ≤ |x| * |x - 1| / 2 := by
  have hs : #({0, 1} : Finset ℝ) = 2 := card_pair zero_ne_one
  have h := abs_sub_interpolate_le {0, 1} (f := Real.sin) Real.contDiff_sin (a := 0) (b := 1)
    (M := 1) (by simp) hx fun t _ => Real.abs_iteratedDeriv_sin_le_one _ t
  rw [hs, prod_pair zero_ne_one, sub_zero] at h
  exact h.trans_eq (by norm_num [Nat.factorial]; ring)

/-- Three nodes: order three. -/
theorem lagrange_exp {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |Real.exp x - (Lagrange.interpolate {-1, 0, 1} id Real.exp).eval x| ≤
      Real.exp 1 / 6 * ∏ y ∈ ({-1, 0, 1} : Finset ℝ), |x - y| := by
  have hs : #({-1, 0, 1} : Finset ℝ) = 3 := by
    rw [card_insert_of_notMem (by norm_num), card_pair zero_ne_one]
  have h := abs_sub_interpolate_le {-1, 0, 1} (f := Real.exp) Real.contDiff_exp (a := -1) (b := 1)
    (M := Real.exp 1) (by simp) hx fun t ht => by
      rw [iteratedDeriv_eq_iterate, Real.iter_deriv_exp, abs_of_pos (Real.exp_pos t)]
      exact Real.exp_le_exp.mpr ht.2
  rw [hs] at h
  norm_num [Nat.factorial] at h ⊢
  exact h

/-- The error with two double nodes for the exponential, from the general formula. -/
theorem hermite_exp {p : ℝ[X]} (h : IsHermiteInterpolant {0, 0, 1, 1} (jet Real.exp) p) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ ξ ∈ Set.Icc (0 : ℝ) 1, Real.exp x - p.eval x = Real.exp ξ / 24 * (x * (x - 1)) ^ 2 := by
  obtain ⟨ξ, hξ, h1⟩ := h.exists_sub_eq Real.contDiff_exp (a := 0) (b := 1) (by simp) hx
  refine ⟨ξ, hξ, h1.trans ?_⟩
  have h2 : (Multiset.map (fun y => x - y) {0, 0, 1, 1}).prod = (x * (x - 1)) ^ 2 := by
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.prod_cons, Multiset.prod_singleton]
    ring
  rw [h2, iteratedDeriv_eq_iterate, Real.iter_deriv_exp]
  norm_num [Nat.factorial]

end NumericalAnalysis.Test
