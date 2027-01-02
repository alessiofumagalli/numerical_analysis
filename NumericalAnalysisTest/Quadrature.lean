/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Quadrature.Gauss
public import NumericalAnalysis.Quadrature.Interpolatory
public import NumericalAnalysis.Quadrature.MidpointTrapezoid
public import NumericalAnalysis.Quadrature.Simpson

/-!
# Quadrature rules with numbers

The functions for which the constants `1 / 24`, `1 / 12` and `1 / 2880` are attained, and the rules
of Gauss with one and two points. The midpoint rule and Simpson's rule again from their symmetry.
-/

@[expose] public section

open Finset Polynomial

namespace NumericalAnalysis.Test

/-! ### Classical rules -/

/-- **The constant of the midpoint rule is attained** by `x ^ 2` on `[0, 1]`. -/
theorem midpoint_sq : ‖(∫ t in (0 : ℝ)..1, t ^ 2) - (1 - 0 : ℝ) • ((0 + 1) / 2 : ℝ) ^ 2‖ =
      2 / 24 * (1 - 0) ^ 3 ∧
    ‖(∫ t in (0 : ℝ)..1, t ^ 2) - (1 - 0 : ℝ) • ((0 + 1) / 2 : ℝ) ^ 2‖ ≤ 2 / 24 * (1 - 0) ^ 3 := by
  refine ⟨by rw [integral_pow]; norm_num [abs_of_pos], ?_⟩
  refine norm_integral_sub_midpoint_le (f := fun t : ℝ => t ^ 2) (f' := fun t => 2 * t) zero_le_one
    (fun t _ => by simpa using hasDerivAt_pow 2 t) fun s _ t _ => ?_
  rw [← mul_sub, norm_mul, Real.norm_ofNat, Real.norm_eq_abs]

/-- **The constant of the rule of the trapezoids is attained** by the same function. -/
theorem trapezoid_sq : ‖(∫ t in (0 : ℝ)..1, t ^ 2) - ((1 - 0) / 2 : ℝ) • ((0 : ℝ) ^ 2 + 1 ^ 2)‖ =
      2 / 12 * (1 - 0) ^ 3 ∧
    ‖(∫ t in (0 : ℝ)..1, t ^ 2) - ((1 - 0) / 2 : ℝ) • ((0 : ℝ) ^ 2 + 1 ^ 2)‖ ≤
      2 / 12 * (1 - 0) ^ 3 := by
  refine ⟨by rw [integral_pow]; norm_num [abs_of_neg], ?_⟩
  refine norm_integral_sub_trapezoid_le (f := fun t : ℝ => t ^ 2) (f' := fun t => 2 * t)
    zero_le_one (fun t _ => by simpa using hasDerivAt_pow 2 t) (by fun_prop) fun s _ t _ => ?_
  rw [← mul_sub, norm_mul, Real.norm_ofNat, Real.norm_eq_abs]

/-- The derivatives of a polynomial `a x ^ 4 + b x ^ 3`. -/
theorem hasDerivAt_quartic (a b t : ℝ) :
    HasDerivAt (fun t => a * t ^ 4 + b * t ^ 3) (4 * a * t ^ 3 + 3 * b * t ^ 2) t ∧
      HasDerivAt (fun t => 4 * a * t ^ 3 + 3 * b * t ^ 2) (12 * a * t ^ 2 + 6 * b * t) t ∧
        HasDerivAt (fun t => 12 * a * t ^ 2 + 6 * b * t) (24 * a * t + 6 * b) t := by
  have h (n : ℕ) (c : ℝ) := (hasDerivAt_pow n t).const_mul c
  refine ⟨((h 4 a).add (h 3 b)).congr_deriv ?_, ((h 3 (4 * a)).add (h 2 (3 * b))).congr_deriv ?_,
    ((h 2 (12 * a)).add ((hasDerivAt_id' t).const_mul (6 * b))).congr_deriv ?_⟩ <;>
    norm_num <;> ring

/-- The composite rule of Simpson for `a x ^ 4 + b x ^ 3`. -/
theorem simpson_quartic (a b : ℝ) {h : ℝ} (hh : 0 ≤ h) (N : ℕ) :
    ‖(∫ t in (0 : ℝ)..(0 + N * h), (a * t ^ 4 + b * t ^ 3)) - ∑ k ∈ range N, (h / 6) •
      (a * (0 + k * h) ^ 4 + b * (0 + k * h) ^ 3 +
        (4 : ℝ) • (a * (0 + (k + 1 / 2) * h) ^ 4 + b * (0 + (k + 1 / 2) * h) ^ 3) +
          (a * (0 + (k + 1 : ℕ) * h) ^ 4 + b * (0 + (k + 1 : ℕ) * h) ^ 3))‖ ≤
      24 * |a| / 2880 * (N * h) * h ^ 4 :=
  norm_integral_sub_composite_simpson_le (f := fun t => a * t ^ 4 + b * t ^ 3) hh
    (fun t _ => (hasDerivAt_quartic a b t).1) (fun t _ => (hasDerivAt_quartic a b t).2.1)
      (fun t _ => (hasDerivAt_quartic a b t).2.2) fun s _ t _ => by
        rw [add_sub_add_right_eq_sub, ← mul_sub, norm_mul, norm_mul, Real.norm_ofNat,
          Real.norm_eq_abs, Real.norm_eq_abs]

/-- **The rule of Simpson is exact for the cubics.** -/
theorem simpson_cubic (b : ℝ) : ∫ t in (0 : ℝ)..1, b * t ^ 3 =
    1 / 6 * (b * 0 ^ 3 + 4 * (b * (1 / 2) ^ 3) + b * 1 ^ 3) := by
  have h := simpson_quartic 0 b zero_le_one 1
  simp only [abs_zero, mul_zero, zero_div, zero_mul, norm_le_zero_iff, sub_eq_zero, zero_add,
    sum_range_one, Nat.cast_one, Nat.cast_zero, smul_eq_mul, mul_one] at h
  exact h

/-- **The constant `1 / 2880` is attained** by `x ^ 4` on `[0, 1]`, where the error is
`1 / 120`. -/
theorem simpson_pow_four : |(∫ t in (0 : ℝ)..1, t ^ 4) -
    1 / 6 * ((0 : ℝ) ^ 4 + 4 * (1 / 2) ^ 4 + 1 ^ 4)| = 24 / 2880 * 1 ^ 5 := by
  rw [integral_pow]
  norm_num [abs_of_neg]

/-! ### Rules of Gauss -/

/-- The integral on `[-1, 1]` of a polynomial. -/
noncomputable def integralL : ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := ∫ t in (-1 : ℝ)..1, p.eval t
  map_add' p q := by
    simp only [eval_add]
    exact intervalIntegral.integral_add (p.continuous.intervalIntegrable _ _)
      (q.continuous.intervalIntegrable _ _)
  map_smul' c p := by
    simp only [eval_smul, smul_eq_mul, RingHom.id_apply]
    exact intervalIntegral.integral_const_mul _ _

theorem integralL_pos (p : ℝ[X]) (hp : p ≠ 0) : 0 < integralL (p * p) :=
  integral_mul_self_pos (by norm_num) hp

theorem integralL_pow (n : ℕ) : integralL (X ^ n) = (1 - (-1) ^ (n + 1)) / (n + 1) := by
  change ∫ t in (-1 : ℝ)..1, (X ^ n : ℝ[X]).eval t = _
  simp only [eval_pow, eval_X]
  rw [integral_pow, one_pow]

theorem natDegree_le_of_degree_lt_succ {p : ℝ[X]} {n : ℕ} (h : p.degree < (n + 1 : ℕ)) :
    p.natDegree ≤ n := by
  by_cases h0 : p = 0
  · simp [h0]
  exact Nat.lt_succ_iff.1 ((natDegree_lt_iff_degree_lt h0).2 h)

/-- **Exactness is checked on the powers.** -/
theorem quadExact_of_pow {ι : Type*} {L : ℝ[X] →ₗ[ℝ] ℝ} {s : Finset ι} {v w : ι → ℝ} {N : ℕ}
    (h : ∀ n < N, L (X ^ n) = ∑ i ∈ s, w i * v i ^ n) : QuadExact L s v w N := fun p hp => by
  by_cases h0 : p = 0
  · simp [h0]
  have h1 := p.as_sum_range_C_mul_X_pow' ((natDegree_lt_iff_degree_lt h0).2 hp)
  have h2 (x : ℝ) : p.eval x = ∑ n ∈ range N, p.coeff n * x ^ n := by
    conv_lhs => rw [h1]
    simp [eval_finsetSum]
  simp only [h2]
  conv_lhs => rw [h1]
  simp only [map_sum, ← smul_eq_C_mul, map_smul, smul_eq_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun n hn => ?_
  rw [h n (mem_range.1 hn), mul_sum]
  exact sum_congr rfl fun i _ => by ring

/-- **The midpoint rule is the rule of Gauss with one point**: exact up to degree one, and not for
degree two. -/
theorem gauss_one : QuadExact integralL univ (![0] : Fin 1 → ℝ) ![2] 2 ∧
    ¬ QuadExact integralL univ (![0] : Fin 1 → ℝ) ![2] 3 := by
  refine ⟨quadExact_of_pow fun n hn => ?_, not_quadExact_of_pos integralL_pos⟩
  rw [integralL_pow]
  interval_cases n <;> norm_num

/-- **The rule of Gauss with two points** `± 1 / √3`: exact up to degree three, not for degree
four. -/
theorem gauss_two : QuadExact integralL univ (![-(√3)⁻¹, (√3)⁻¹] : Fin 2 → ℝ) ![1, 1] 4 ∧
    ¬ QuadExact integralL univ (![-(√3)⁻¹, (√3)⁻¹] : Fin 2 → ℝ) ![1, 1] 5 := by
  refine ⟨quadExact_of_pow fun n hn => ?_, not_quadExact_of_pos integralL_pos⟩
  have h : (√3)⁻¹ ^ 2 = (1 / 3 : ℝ) := by rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [integralL_pow, Fin.sum_univ_two]
  interval_cases n <;> norm_num [h, Odd.neg_pow (by decide : Odd 3)]

/-- The rule of the trapezoids on `[-1, 1]` is exact for the lines. Then its weights are the
integrals of the two functions of the basis of Lagrange. -/
theorem trapezoid_weights (i : Fin 2) :
    integralL (Lagrange.basis univ (![-1, 1] : Fin 2 → ℝ) i) = 1 := by
  have h : QuadExact integralL univ (![-1, 1] : Fin 2 → ℝ) ![1, 1] #(univ : Finset (Fin 2)) :=
    quadExact_of_pow fun n hn => by
      rw [card_univ, Fintype.card_fin] at hn
      rw [integralL_pow, Fin.sum_univ_two]
      interval_cases n <;> norm_num
  have h1 := (quadExact_card_iff (by
    intro i _ j _ h
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num at h)).1 h i (mem_univ i)
  rw [← h1]
  fin_cases i <;> rfl

/-- The weight of the midpoint rule is the integral of the constant one. -/
theorem midpoint_weight : integralL (Lagrange.basis univ (![0] : Fin 1 → ℝ) 0) = 2 :=
  ((quadExact_card_iff (by simp)).1 (gauss_one.1.mono (by simp)) 0 (mem_univ 0)).symm

/-- **The nodes are the zeros of the polynomial of Legendre**: `x ^ 2 - 1 / 3` is orthogonal to the
lines. -/
theorem legendre_two (p : ℝ[X]) (hp : p.degree < (2 : ℕ)) :
    integralL (Lagrange.nodal univ (![-(√3)⁻¹, (√3)⁻¹] : Fin 2 → ℝ) * p) = 0 :=
  (quadExact_add_iff (gauss_two.1.mono (by simp)) 2).1 (by simpa using gauss_two.1) p hp

/-- From the orthogonality of `x` to the constants the midpoint rule gains one degree. -/
theorem legendre_one : QuadExact integralL univ (![0] : Fin 1 → ℝ) ![2]
    (#(univ : Finset (Fin 1)) + 1) := by
  refine (quadExact_add_iff (gauss_one.1.mono (by simp)) 1).2 fun p hp => ?_
  rw [eq_C_of_natDegree_le_zero (natDegree_le_of_degree_lt_succ hp), mul_comm,
    ← smul_eq_C_mul, map_smul]
  have h1 := integralL_pow 1
  norm_num at h1
  simp [Lagrange.nodal, h1]

/-- **The rules exist for any number of points**, the weights are positive and their sum is the
length of the interval. -/
theorem gauss_weights (n : ℕ) (hn : 0 < n) : ∃ x w : Fin n → ℝ, (∀ i, 0 < w i) ∧ ∑ i, w i = 2 ∧
    QuadExact integralL univ x w (2 * n) := by
  obtain ⟨x, w, -, hw, h⟩ := exists_gauss_quadrature integralL_pos n
  refine ⟨x, w, hw, ?_, h⟩
  have h1 := h 1 (by rw [degree_one]; exact_mod_cast (by omega : 0 < 2 * n))
  have h2 := integralL_pow 0
  norm_num at h2
  rw [h2] at h1
  simpa using h1.symm

/-- **With one point there is only the midpoint rule.** -/
theorem gauss_one_unique : ∃ x w : Fin 1 → ℝ, x 0 = 0 ∧ w 0 = 2 ∧
    QuadExact integralL univ x w 2 := by
  obtain ⟨x, w, -, hw, h⟩ := exists_gauss_quadrature integralL_pos 1
  have h0 := h 1 (by rw [degree_one]; norm_num)
  have h1 := h X (by rw [degree_X]; norm_num)
  have h2 := integralL_pow 0
  have h3 := integralL_pow 1
  norm_num at h2 h3
  rw [h2] at h0
  rw [h3] at h1
  simp only [Fin.sum_univ_one, eval_one, mul_one, eval_X] at h0 h1
  exact ⟨x, w, by simpa [← h0] using h1.symm, h0.symm, h⟩

/-- The integral of a square is positive on any interval: here the constant one. -/
theorem integral_one_pos {a b : ℝ} (hab : a < b) : 0 < b - a := by
  simpa using integral_mul_self_pos hab (one_ne_zero (α := ℝ[X]))

/-- **The error of the rule with two points and the best cubic.** -/
theorem gauss_two_error {f : ℝ → ℝ} {E : ℝ} (hf : Continuous f) {p : ℝ[X]}
    (hp : p.degree < (4 : ℕ)) (hE : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |f t - p.eval t| ≤ E) :
    |(∫ t in (-1 : ℝ)..1, f t) - (f (-(√3)⁻¹) + f (√3)⁻¹)| ≤ 4 * E := by
  have h0 : (0 : ℝ) < (√3)⁻¹ := by positivity
  have h1 : (√3)⁻¹ ≤ (1 : ℝ) := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by norm_num))
  have h := abs_integral_sub_quadrature_le (s := univ) (v := ![-(√3)⁻¹, (√3)⁻¹]) (w := ![1, 1])
    (by norm_num : (-1 : ℝ) ≤ 1) (hf.intervalIntegrable _ _)
    (fun i _ => by fin_cases i <;> constructor <;> simp <;> linarith)
    (fun i _ => by fin_cases i <;> norm_num) (by norm_num [Fin.sum_univ_two]) (gauss_two.1 p hp) hE
  rw [Fin.sum_univ_two] at h
  refine (le_of_eq ?_).trans (h.trans_eq (by ring))
  norm_num

/-- The midpoint rule for a function near a constant. -/
theorem gauss_one_error {f : ℝ → ℝ} {c E : ℝ} (hf : Continuous f)
    (hE : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |f t - c| ≤ E) :
    |(∫ t in (-1 : ℝ)..1, f t) - 2 * f 0| ≤ 4 * E := by
  have h := abs_integral_sub_quadrature_le (s := univ) (v := (![0] : Fin 1 → ℝ)) (w := ![2])
    (by norm_num : (-1 : ℝ) ≤ 1) (hf.intervalIntegrable _ _) (fun i _ => by simp)
    (fun i _ => by simp) (by norm_num) (p := C c)
    (gauss_one.1 _ (degree_C_le.trans_lt (by norm_num))) (by simpa using hE)
  rw [Fin.sum_univ_one] at h
  exact h.trans_eq (by ring)

/-! ### Interpolatory rules -/

/-- **The rule of the trapezoids as an interpolatory rule**: again the constant `1 / 12`, from
`1 / 2 ∫ t (1 - t)`. -/
theorem interpolatory_trapezoid {f : ℝ → ℝ} {M : ℝ} (hf : ContDiff ℝ 2 f)
    (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, |iteratedDeriv 2 f t| ≤ M) :
    |(∫ t in (0 : ℝ)..1, f t) - (1 / 2 * f 0 + 1 / 2 * f 1)| ≤ M / 12 := by
  have hs : #({0, 1} : Finset ℝ) = 2 := card_pair zero_ne_one
  have h := abs_integral_sub_interpolatory_le (s := {0, 1}) (w := fun _ => 1 / 2) (f := f) (M := M)
    zero_le_one (by rw [hs]; exact hf) (by simp) (fun p hp => ?_) (by rw [hs]; exact hM)
  · rw [sum_pair zero_ne_one, hs] at h
    refine h.trans_eq ?_
    have h1 : ∫ t in (0 : ℝ)..1, ∏ y ∈ ({0, 1} : Finset ℝ), |t - y| =
        ∫ t in (0 : ℝ)..1, (t - t ^ 2) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le zero_le_one] at ht
      rw [prod_pair zero_ne_one, sub_zero, abs_of_nonneg ht.1, abs_of_nonpos (by linarith [ht.2])]
      ring
    rw [h1, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), integral_pow, integral_id]
    norm_num
    ring
  · rw [hs] at hp
    rw [sum_pair zero_ne_one,
      eq_X_add_C_of_natDegree_le_one (natDegree_le_of_degree_lt_succ hp)]
    simp only [eval_add, eval_mul, eval_C, eval_X]
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const]
    norm_num
    ring

/-- The midpoint rule as an interpolatory rule has only the order one: the orthogonality is not
used. -/
theorem interpolatory_midpoint {f : ℝ → ℝ} {M : ℝ} (hf : ContDiff ℝ 1 f)
    (hM : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |iteratedDeriv 1 f t| ≤ M) :
    |(∫ t in (-1 : ℝ)..1, f t) - 2 * f 0| ≤ M := by
  have h := abs_integral_sub_interpolatory_le (s := {0}) (w := fun _ => 2) (f := f) (M := M)
    (by norm_num : (-1 : ℝ) ≤ 1) (by simpa using hf) (by simp) (fun p hp => ?_) (by simpa using hM)
  · rw [sum_singleton] at h
    refine h.trans_eq ?_
    have h1 : ∫ t in (-1 : ℝ)..1, ∏ y ∈ ({0} : Finset ℝ), |t - y| = 1 := by
      simp only [prod_singleton, sub_zero]
      rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
        (continuous_abs.intervalIntegrable _ _) (continuous_abs.intervalIntegrable _ _),
        intervalIntegral.integral_congr (g := fun t => -t) fun t ht => ?_,
        intervalIntegral.integral_congr (a := 0) (g := fun t => t) fun t ht => ?_]
      · rw [intervalIntegral.integral_neg, integral_id, integral_id]; norm_num
      · rw [Set.uIcc_of_le zero_le_one] at ht
        exact abs_of_nonneg ht.1
      · rw [Set.uIcc_of_le (by norm_num)] at ht
        exact abs_of_nonpos ht.2
    rw [h1]
    simp
  · rw [card_singleton] at hp
    rw [eq_C_of_natDegree_le_zero (natDegree_le_of_degree_lt_succ hp)]
    norm_num

/-! ### Symmetric rules and rules of Gauss -/

/-- **The midpoint rule from its symmetry**: one node, order two and the constant `1 / 24` times
`2 ^ 3`. -/
theorem symmetric_midpoint {f : ℝ → ℝ} {M : ℝ} (hf : ContDiff ℝ 2 f)
    (hM : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |iteratedDeriv 2 f t| ≤ M) :
    |(∫ t in (-1 : ℝ)..1, f t) - 2 * f 0| ≤ M / 24 * 2 ^ 3 := by
  have h := abs_integral_sub_symmetric_le (s := {0}) (w := fun _ => 2) (f := f) (M := M)
    (by norm_num : (-1 : ℝ) ≤ 1) (by simpa using hf) (by simp) (by simp) (by simp)
    (fun p hp => ?_) (by simpa using hM)
  · rw [sum_singleton] at h
    refine h.trans_eq ?_
    have h1 : ∀ t : ℝ, |t - (-1 + 1) / 2| * ∏ y ∈ ({0} : Finset ℝ), |t - y| = t ^ 2 := fun t => by
      rw [prod_singleton, show t - (-1 + 1) / 2 = t by ring, sub_zero, abs_mul_abs_self, sq]
    simp only [h1, integral_pow, card_singleton]
    norm_num [Nat.factorial]
    ring
  · rw [card_singleton] at hp
    rw [eq_C_of_natDegree_le_zero (natDegree_le_of_degree_lt_succ hp)]
    norm_num

/-- The rule of Simpson on `[-1, 1]` is exact for the polynomials of degree two. -/
theorem simpson_exact_two (p : ℝ[X]) (hp : p.degree < (3 : ℕ)) :
    ∫ t in (-1 : ℝ)..1, p.eval t = 1 / 3 * p.eval (-1) + 4 / 3 * p.eval 0 + 1 / 3 * p.eval 1 := by
  have h := quadExact_of_pow (L := integralL) (s := univ) (v := ![-1, 0, 1])
    (w := ![1 / 3, 4 / 3, 1 / 3]) (N := 3) (fun n hn => by
      rw [integralL_pow]
      interval_cases n <;> norm_num [Fin.sum_univ_three]) p hp
  rw [Fin.sum_univ_three] at h
  exact h

/-- **The rule of Simpson from its symmetry**: three nodes, order four and the constant `1 / 90`,
that is `2 ^ 5 / 2880`. -/
theorem symmetric_simpson {f : ℝ → ℝ} {M : ℝ} (hf : ContDiff ℝ 4 f)
    (hM : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |iteratedDeriv 4 f t| ≤ M) :
    |(∫ t in (-1 : ℝ)..1, f t) - (1 / 3 * f (-1) + 4 / 3 * f 0 + 1 / 3 * f 1)| ≤
      M / 2880 * 2 ^ 5 := by
  have h01 : (-1 : ℝ) ∉ ({0, 1} : Finset ℝ) := by norm_num
  have hcard : #({-1, 0, 1} : Finset ℝ) = 3 := by
    rw [card_insert_of_notMem h01, card_pair zero_ne_one]
  have hsum : ∀ g : ℝ → ℝ, ∑ y ∈ ({-1, 0, 1} : Finset ℝ), (if y = 0 then 4 / 3 else 1 / 3) * g y =
      1 / 3 * g (-1) + 4 / 3 * g 0 + 1 / 3 * g 1 := fun g => by
    rw [sum_insert h01, sum_pair zero_ne_one]
    norm_num
    ring
  have h := abs_integral_sub_symmetric_le (s := {-1, 0, 1}) (w := fun y => if y = 0 then 4 / 3 else
    1 / 3) (f := f) (M := M) (by norm_num : (-1 : ℝ) ≤ 1) (by rw [hcard]; exact hf)
    (by simp) (by rw [hcard]; decide) (by simp) (fun p hp => by
      rw [hsum fun y => p.eval y]
      exact simpson_exact_two p (by rwa [hcard] at hp)) (by rw [hcard]; exact hM)
  rw [hsum f, hcard] at h
  refine h.trans_eq ?_
  have h1 : ∫ t in (-1 : ℝ)..1, |t - (-1 + 1) / 2| * ∏ y ∈ ({-1, 0, 1} : Finset ℝ), |t - y| =
      ∫ t in (-1 : ℝ)..1, (t ^ 2 - t ^ 4) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have h2 : |t| * |t| = t ^ 2 := by rw [abs_mul_abs_self, sq]
    simp only [prod_insert h01, prod_pair zero_ne_one, show t - (-1 + 1) / 2 = t by ring, sub_zero]
    rw [abs_of_nonneg (by linarith [ht.1] : 0 ≤ t - -1),
      abs_of_nonpos (by linarith [ht.2] : t - 1 ≤ 0)]
    linear_combination (t + 1) * (1 - t) * h2
  rw [h1, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), integral_pow, integral_pow]
  norm_num [Nat.factorial]
  ring

/-- **With an even number of symmetric nodes there is no more order**: the rule of the trapezoids is
not exact for the square. -/
theorem trapezoid_not_exact :
    ∫ t in (-1 : ℝ)..1, t ^ 2 = 2 / 3 ∧ 1 * (-1 : ℝ) ^ 2 + 1 * 1 ^ 2 = 2 := by
  rw [integral_pow]
  norm_num

/-- **The constant of the rule of Gauss with two nodes** is `1 / 135`. -/
theorem gauss_two_le {f : ℝ → ℝ} {M : ℝ} (hf : ContDiff ℝ 4 f)
    (hM : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |iteratedDeriv 4 f t| ≤ M) :
    |(∫ t in (-1 : ℝ)..1, f t) - (f (-(√3)⁻¹) + f (√3)⁻¹)| ≤ M / 135 := by
  have h3 : (√3)⁻¹ ^ 2 = (1 : ℝ) / 3 := by rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h0 : 0 ≤ (√3)⁻¹ := by positivity
  have h1 : (√3)⁻¹ ≤ 1 := by nlinarith
  have h := abs_integral_sub_gauss_le (μ := MeasureTheory.volume.restrict (Set.Ioc (-1 : ℝ) 1))
    (a := -1) (b := 1) (s := univ) (v := ![-(√3)⁻¹, (√3)⁻¹]) (w := ![1, 1]) (f := f) (M := M)
    (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioc
      fun t ht => Set.Ioc_subset_Icc_self ht) (fun i _ => by
      fin_cases i
      · exact ⟨neg_le_neg h1, (neg_nonpos.mpr h0).trans zero_le_one⟩
      · exact ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans h0, h1⟩) (fun p hp => by
      rw [← intervalIntegral.integral_of_le (by norm_num)]
      exact gauss_two.1 p hp) hf hM
  rw [← intervalIntegral.integral_of_le (by norm_num),
    ← intervalIntegral.integral_of_le (by norm_num), Fin.sum_univ_two] at h
  have h2 : ∫ t in (-1 : ℝ)..1, ∏ i : Fin 2, (t - ![-(√3)⁻¹, (√3)⁻¹] i) ^ 2 = 8 / 45 := by
    have h4 : ∀ t : ℝ, ∏ i : Fin 2, (t - ![-(√3)⁻¹, (√3)⁻¹] i) ^ 2 =
        t ^ 4 - 2 / 3 * t ^ 2 + 1 / 9 := fun t => by
      rw [Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination (-2 * t ^ 2 + (√3)⁻¹ ^ 2 + 1 / 3) * h3
    simp only [h4]
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
      integral_pow, integral_pow, intervalIntegral.integral_const]
    norm_num
  rw [h2] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, card_univ, Fintype.card_fin] at h
  refine h.trans_eq ?_
  norm_num [Nat.factorial]
  ring

/-- **Another measure**: two masses in `-1` and `1` and the rule with one node. It is the bound of a
second difference. -/
theorem gauss_two_masses {f : ℝ → ℝ} {M : ℝ} (hf : ContDiff ℝ 2 f)
    (hM : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |iteratedDeriv 2 f t| ≤ M) :
    |f (-1) + f 1 - 2 * f 0| ≤ M := by
  have hint : ∀ g : ℝ → ℝ, ∫ t, g t ∂(.dirac (-1) + .dirac 1 : MeasureTheory.Measure ℝ) =
      g (-1) + g 1 := fun g => by
    rw [MeasureTheory.integral_add_measure (MeasureTheory.integrable_dirac (by simp))
      (MeasureTheory.integrable_dirac (by simp)), MeasureTheory.integral_dirac,
      MeasureTheory.integral_dirac]
  have h := abs_integral_sub_gauss_le (μ := .dirac (-1) + .dirac 1) (a := -1) (b := 1)
    (s := univ) (v := (![0] : Fin 1 → ℝ)) (w := ![2]) (f := f) (M := M)
    (by simp [MeasureTheory.ae_add_measure_iff, MeasureTheory.ae_dirac_eq]) (fun i _ => by simp)
    (fun p hp => by
      rw [hint fun t => p.eval t,
        eq_X_add_C_of_natDegree_le_one (natDegree_le_of_degree_lt_succ hp)]
      simp
      ring) hf hM
  rw [hint f, hint] at h
  norm_num at h
  exact h

end NumericalAnalysis.Test
