/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Approximation.CubicSplineError
public import NumericalAnalysisTest.Interpolation

/-!
# Splines with numbers

The splines with the nodes `-1, 0, 1`: the natural one with the values `0, 1, 0` and the clamped one
of `x ^ 4`. Splines of the sine with any nodes.
-/

@[expose] public section

open Polynomial Set

namespace NumericalAnalysis.Test

/-! ### Truncated powers and the space of splines -/

theorem truncPow_values : truncPow 3 1 0 = 0 ∧ truncPow 3 1 3 = 8 := by
  norm_num [truncPow]

theorem abs_eq_truncPow (x : ℝ) : |x| = -x + 2 * truncPow 1 0 x := by
  rcases le_total x 0 with h | h
  · rw [truncPow_of_le h, abs_of_nonpos h, mul_zero, add_zero]
  · rw [truncPow_of_ge _ h, abs_of_nonneg h]
    ring

theorem abs_cube_eq_truncPow (x : ℝ) : |x| ^ 3 = -x ^ 3 + 2 * truncPow 3 0 x := by
  rcases le_total x 0 with h | h
  · rw [truncPow_of_le h, abs_of_nonpos h]
    ring
  · rw [truncPow_of_ge _ h, abs_of_nonneg h]
    ring

/-- The modulus is a spline of degree one. -/
theorem isSpline_abs : IsSpline 0 {0} fun x => |x| :=
  isSpline_iff.mpr ⟨-X, by compute_degree, fun _ => 2, fun x => by simp [abs_eq_truncPow x]⟩

/-- It is not a spline of degree two: the derivative jumps. -/
theorem not_isSpline_abs : ¬ IsSpline 1 {0} fun x => |x| := fun h =>
  not_differentiableAt_abs_zero ((h.contDiff.differentiable (by norm_num)) 0)

/-- The truncated power of degree one is not differentiable: `contDiff_truncPow` is sharp. -/
theorem not_contDiff_truncPow : ¬ ContDiff ℝ 1 (truncPow 1 0) := fun h => by
  refine not_differentiableAt_abs_zero ?_
  have h1 : (abs : ℝ → ℝ) = fun x => -x + 2 * truncPow 1 0 x := funext abs_eq_truncPow
  rw [h1]
  exact (differentiable_neg.add ((h.differentiable (by norm_num)).const_mul 2)) 0

theorem isSpline_abs_cube : IsSpline 2 {0} fun x => |x| ^ 3 :=
  isSpline_iff.mpr ⟨-X ^ 3, by compute_degree, fun _ => 2, fun x => by
    simp [abs_cube_eq_truncPow x]⟩

/-- A polynomial of degree four is not a cubic spline without knots. -/
theorem not_isSpline_pow_four : ¬ IsSpline 2 ∅ fun x => x ^ 4 := fun h => by
  obtain ⟨p, hp, h1⟩ := h.exists_eval univ ordConnected_univ (by simp)
  have h2 : p = X ^ 4 := Polynomial.funext fun x => by simp [← h1 x (mem_univ x)]
  rw [h2, natDegree_X_pow] at hp
  omega

/-- The hat function. -/
theorem isSpline_hat : IsSpline 0 {-1, 0, 1} fun x => max (1 - |x|) 0 := by
  refine isSpline_iff.mpr ⟨0, by simp, fun t => if t = 0 then -2 else 1, fun x => ?_⟩
  rw [Finset.sum_insert (by norm_num), Finset.sum_insert (by norm_num), Finset.sum_singleton]
  norm_num [truncPow]
  rcases le_total x 0 with h | h
  · rw [abs_of_nonpos h, max_eq_right h, max_eq_right (by linarith : x - 1 ≤ 0), sub_neg_eq_add,
      add_comm 1 x]
    ring
  · rw [abs_of_nonneg h, max_eq_left h, max_eq_left (by linarith : 0 ≤ x + 1)]
    rcases le_total x 1 with h1 | h1
    · rw [max_eq_left (by linarith : 0 ≤ 1 - x), max_eq_right (by linarith : x - 1 ≤ 0)]
      ring
    · rw [max_eq_right (by linarith : 1 - x ≤ 0), max_eq_left (by linarith : 0 ≤ x - 1)]
      ring

theorem finrank_hat : Module.finrank ℝ (splineSpace 0 {-1, 0, 1}) = 5 := by
  rw [finrank_splineSpace]
  norm_num

/-- Without knots: the polynomials of degree at most three. -/
theorem finrank_splineSpace_empty : Module.finrank ℝ (splineSpace 2 ∅) = 4 := by
  rw [finrank_splineSpace, Finset.card_empty]

theorem splineBasis_values : splineBasis 2 {0} (.inl 3) 2 = 8 ∧
    splineBasis 2 {0} (.inr ⟨0, by simp⟩) 2 = 8 ∧
      splineBasis 2 {0} (.inr ⟨0, by simp⟩) (-1) = 0 := by
  norm_num [splineBasis, truncPow]

/-- Two functions of the basis are equal for `0 ≤ x`, and still they are independent. -/
theorem splineBasis_independent :
    splineBasis 2 {0} (.inl 3) ≠ splineBasis 2 {0} (.inr ⟨0, by simp⟩) := fun h =>
   Sum.inl_ne_inr ((linearIndependent_splineBasis 2 {0}).injective h)

/-! ### The nodes `-1, 0, 1` -/

/-- The nodes `-1, 0, 1, …`. -/
noncomputable def shiftedNodes : ℕ → ℝ := fun i => i - 1

theorem shiftedNodes_lt (n : ℕ) : ∀ i < n, shiftedNodes i < shiftedNodes (i + 1) := fun i _ => by
  simp [shiftedNodes]

theorem shiftedNodes_values : shiftedNodes 0 = -1 ∧ shiftedNodes 1 = 0 ∧ shiftedNodes 2 = 1 := by
  norm_num [shiftedNodes]

theorem interiorKnots_shifted : interiorKnots shiftedNodes 2 = {0} := by
  have h : Finset.Ioo 0 2 = {1} := rfl
  rw [interiorKnots, h, Finset.image_singleton, shiftedNodes_values.2.1]

theorem card_interiorKnots_shifted : (interiorKnots shiftedNodes 10).card = 9 :=
  card_interiorKnots (shiftedNodes_lt 10)

/-- Equal nodes give one knot: the order of the nodes is needed. -/
theorem card_interiorKnots_const : (interiorKnots (fun _ => 0) 10).card = 1 := by
  rw [interiorKnots, Finset.image_const ⟨1, by simp⟩, Finset.card_singleton]

/-- A cubic spline with the knot `0`. -/
noncomputable def oneKnot (p : ℝ[X]) (c : ℝ) : ℝ → ℝ := fun x => p.eval x + c * truncPow 3 0 x

theorem isSpline_oneKnot {p : ℝ[X]} (hp : p.natDegree ≤ 3) (c : ℝ) :
    IsSpline 2 (interiorKnots shiftedNodes 2) (oneKnot p c) := by
  rw [interiorKnots_shifted]
  exact isSpline_iff.mpr ⟨p, hp, fun _ => c, fun x => by simp [oneKnot]⟩

theorem iteratedDeriv_one_oneKnot (p : ℝ[X]) (c x : ℝ) :
    iteratedDeriv 1 (oneKnot p c) x = (derivative p).eval x + c * (3 * truncPow 2 0 x) := by
  rw [iteratedDeriv_one]
  refine ((p.hasDerivAt x).add ((hasDerivAt_truncPow 1 0 x).const_mul c)).deriv.trans ?_
  norm_num

theorem iteratedDeriv_two_oneKnot (p : ℝ[X]) (c x : ℝ) :
    iteratedDeriv 2 (oneKnot p c) x =
      (derivative (derivative p)).eval x + c * (6 * truncPow 1 0 x) := by
  rw [iteratedDeriv_succ, funext (iteratedDeriv_one_oneKnot p c)]
  refine (((derivative p).hasDerivAt x).add
    (((hasDerivAt_truncPow 0 0 x).const_mul 3).const_mul c)).deriv.trans ?_
  simp only [Nat.cast_zero, zero_add]
  ring

/-- The natural spline with the values `0, 1, 0`. -/
noncomputable def naturalSpline : ℝ → ℝ :=
  oneKnot (1 - C (3 / 2) * X ^ 2 - C (1 / 2) * X ^ 3) 1

theorem naturalSpline_eq (x : ℝ) : naturalSpline x = 1 - 3 / 2 * x ^ 2 + 1 / 2 * |x| ^ 3 := by
  rw [naturalSpline, oneKnot, abs_cube_eq_truncPow]
  simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_one]
  ring

theorem isSpline_naturalSpline : IsSpline 2 (interiorKnots shiftedNodes 2) naturalSpline :=
  isSpline_oneKnot (by compute_degree) _

theorem iteratedDeriv_two_naturalSpline (x : ℝ) :
    iteratedDeriv 2 naturalSpline x = 3 * |x| - 3 := by
  rw [naturalSpline, iteratedDeriv_two_oneKnot, abs_eq_truncPow]
  simp
  ring

theorem naturalSpline_spec : (∀ i ≤ 2, naturalSpline (shiftedNodes i) = if i = 1 then 1 else 0) ∧
    iteratedDeriv 2 naturalSpline (shiftedNodes 0) = 0 ∧
      iteratedDeriv 2 naturalSpline (shiftedNodes 2) = 0 := by
  refine ⟨fun i hi => ?_, ?_, ?_⟩
  · rw [naturalSpline_eq]
    interval_cases i <;> norm_num [shiftedNodes]
  · rw [iteratedDeriv_two_naturalSpline, shiftedNodes_values.1]
    norm_num
  · rw [iteratedDeriv_two_naturalSpline, shiftedNodes_values.2.2]
    norm_num

/-- It is the only natural spline with these values. -/
theorem eq_naturalSpline {s : ℝ → ℝ} (hs : IsSpline 2 (interiorKnots shiftedNodes 2) s)
    (h : ∀ i ≤ 2, s (shiftedNodes i) = if i = 1 then 1 else 0)
    (ha : iteratedDeriv 2 s (shiftedNodes 0) = 0) (hb : iteratedDeriv 2 s (shiftedNodes 2) = 0) :
    s = naturalSpline :=
  (existsUnique_cubicSpline (shiftedNodes_lt 2) two_pos (.inr rfl) (.inr rfl)
    (fun i => if i = 1 then 1 else 0) 0 0).unique ⟨hs, h, ha, hb⟩
      ⟨isSpline_naturalSpline, naturalSpline_spec⟩

/-- The energy of the natural spline is six. -/
theorem energy_naturalSpline :
    ∫ t in shiftedNodes 0..shiftedNodes 2, iteratedDeriv 2 naturalSpline t ^ 2 = 6 := by
  rw [shiftedNodes_values.1, shiftedNodes_values.2.2]
  simp only [iteratedDeriv_two_naturalSpline]
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
    ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  have h1 : ∫ t in (-1 : ℝ)..0, (3 * |t| - 3) ^ 2 = ∫ t in (-1 : ℝ)..0, (3 * t + 3) ^ 2 :=
    intervalIntegral.integral_congr fun t ht => by
      rw [uIcc_of_le (by norm_num)] at ht
      simp only [abs_of_nonpos ht.2]
      ring
  have h2 : ∫ t in (0 : ℝ)..1, (3 * |t| - 3) ^ 2 = ∫ t in (0 : ℝ)..1, (3 * t - 3) ^ 2 :=
    intervalIntegral.integral_congr fun t ht => by
      rw [uIcc_of_le zero_le_one] at ht
      simp only [abs_of_nonneg ht.1]
  have h3 : ∀ a b c : ℝ, ∫ t in a..b, (3 * t + c) ^ 2 =
      ((3 * b + c) ^ 3 - (3 * a + c) ^ 3) / 9 := fun a b c => by
    have h4 : ∀ t ∈ uIcc a b, HasDerivAt (fun t => (3 * t + c) ^ 3 / 9) ((3 * t + c) ^ 2) t :=
      fun t _ => by
        convert ((((hasDerivAt_id' t).const_mul 3).add_const c).pow 3).div_const 9 using 1
        norm_num
        ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h4
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    ring
  rw [h1, h2, h3]
  simp only [sub_eq_add_neg (3 * _) (3 : ℝ), h3]
  norm_num

/-- Every function through the three points has an energy of six at least. -/
theorem six_le_energy {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (ha : g (-1) = 0) (h0 : g 0 = 1)
    (hb : g 1 = 0) : 6 ≤ ∫ t in (-1 : ℝ)..1, iteratedDeriv 2 g t ^ 2 := by
  have h := isSpline_naturalSpline.integral_sq_le (shiftedNodes_lt 2) (g := g)
    (g' := iteratedDeriv 1 g) (g'' := iteratedDeriv 2 g)
    (fun t _ => by
      simpa using (hasDerivAt_iteratedDeriv (j := 0) hg two_pos t).hasDerivWithinAt)
    (fun t _ => (hasDerivAt_iteratedDeriv (j := 1) hg one_lt_two t).hasDerivWithinAt)
    (hg.continuous_iteratedDeriv 2 le_rfl).continuousOn
    (fun i hi => by
      rw [naturalSpline_spec.1 i hi]
      interval_cases i <;> norm_num [shiftedNodes, ha, h0, hb])
    (.inl naturalSpline_spec.2.1) (.inl naturalSpline_spec.2.2)
  rwa [energy_naturalSpline, shiftedNodes_values.1, shiftedNodes_values.2.2] at h

/-- The parabola `1 - x ^ 2` has the energy eight, so it is not the best function. -/
theorem bending_parabola :
    ∫ t in (-1 : ℝ)..1, iteratedDeriv 2 (fun x : ℝ => 1 - x ^ 2) t ^ 2 = 8 := by
  have h : iteratedDeriv 2 (fun x : ℝ => 1 - x ^ 2) = fun _ => -2 := by
    have h1 : (fun x : ℝ => 1 - x ^ 2) = fun x => (1 - X ^ 2 : ℝ[X]).eval x := by
      ext x
      simp
    rw [h1, iteratedDeriv_eval]
    ext x
    norm_num
  rw [h]
  norm_num

/-- A function with the energy six is the spline. -/
theorem eq_naturalSpline_of_energy {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (ha : g (-1) = 0)
    (h0 : g 0 = 1) (hb : g 1 = 0) (hE : ∫ t in (-1 : ℝ)..1, iteratedDeriv 2 g t ^ 2 ≤ 6) :
    ∀ t ∈ Icc (-1 : ℝ) 1, g t = 1 - 3 / 2 * t ^ 2 + 1 / 2 * |t| ^ 3 := fun t ht => by
  have h := isSpline_naturalSpline.eqOn_of_integral_sq_le (shiftedNodes_lt 2) two_pos (g := g)
    (g' := iteratedDeriv 1 g) (g'' := iteratedDeriv 2 g)
    (fun t _ => by
      simpa using (hasDerivAt_iteratedDeriv (j := 0) hg two_pos t).hasDerivWithinAt)
    (fun t _ => (hasDerivAt_iteratedDeriv (j := 1) hg one_lt_two t).hasDerivWithinAt)
    (hg.continuous_iteratedDeriv 2 le_rfl).continuousOn
    (fun i hi => by
      rw [naturalSpline_spec.1 i hi]
      interval_cases i <;> norm_num [shiftedNodes, ha, h0, hb])
    (.inl naturalSpline_spec.2.1) (.inl naturalSpline_spec.2.2)
    (by rwa [energy_naturalSpline, shiftedNodes_values.1, shiftedNodes_values.2.2])
  rw [← naturalSpline_eq]
  exact h (by rwa [shiftedNodes_values.1, shiftedNodes_values.2.2])

/-- In particular no parabola has the energy six. -/
theorem parabola_ne_naturalSpline : naturalSpline (1 / 2) ≠ 1 - (1 / 2) ^ 2 := by
  rw [naturalSpline_eq, abs_of_pos (by norm_num)]
  norm_num

/-! ### Reproduction of polynomials, and the conditions at the endpoints -/

/-- The clamped spline of a cubic polynomial is the polynomial. -/
theorem clampedSpline_cubic {x : ℕ → ℝ} {n : ℕ} (hx : ∀ i < n, x i < x (i + 1)) (hn : 0 < n)
    {p : ℝ[X]} (hp : p.natDegree ≤ 3) {s : ℝ → ℝ} (hs : IsSpline 2 (interiorKnots x n) s)
    (h : ∀ i ≤ n, s (x i) = p.eval (x i)) (ha : iteratedDeriv 1 s (x 0) = (derivative p).eval (x 0))
    (hb : iteratedDeriv 1 s (x n) = (derivative p).eval (x n)) : s = fun t => p.eval t :=
  (existsUnique_cubicSpline hx hn (.inl rfl) (.inl rfl) (fun i => p.eval (x i)) _ _).unique
    ⟨hs, h, ha, hb⟩ ⟨isSpline_eval _ hp, fun _ _ => rfl, by simp, by simp⟩

/-- The natural spline of a linear function is the function. -/
theorem naturalSpline_linear {x : ℕ → ℝ} {n : ℕ} (hx : ∀ i < n, x i < x (i + 1)) (hn : 0 < n)
    (a b : ℝ) {s : ℝ → ℝ} (hs : IsSpline 2 (interiorKnots x n) s)
    (h : ∀ i ≤ n, s (x i) = a * x i + b) (ha : iteratedDeriv 2 s (x 0) = 0)
    (hb : iteratedDeriv 2 s (x n) = 0) : s = fun t => a * t + b := by
  have h1 : (fun t => a * t + b) = fun t => (C a * X + C b).eval t := by
    ext t
    simp
  rw [h1]
  refine (existsUnique_cubicSpline hx hn (.inr rfl) (.inr rfl) (fun i => a * x i + b) 0 0).unique
    ⟨hs, h, ha, hb⟩
      ⟨isSpline_eval _ (natDegree_linear_le.trans (by norm_num)), fun i _ => ?_, ?_, ?_⟩
  · simp
  · rw [iteratedDeriv_eval]
    simp
  · rw [iteratedDeriv_eval]
    simp

/-- Without conditions at the endpoints the spline is not unique: `x ^ 3 - x` vanishes at the
nodes. -/
theorem cubic_vanishes : IsSpline 2 (interiorKnots shiftedNodes 2) (oneKnot (X ^ 3 - X) 0) ∧
    (∀ i ≤ 2, oneKnot (X ^ 3 - X) 0 (shiftedNodes i) = 0) ∧ oneKnot (X ^ 3 - X) 0 ≠ 0 := by
  refine ⟨isSpline_oneKnot (by compute_degree) _, fun i hi => ?_, fun h => ?_⟩
  · interval_cases i <;> norm_num [shiftedNodes, oneKnot]
  · have h1 := congrFun h 2
    norm_num [oneKnot] at h1

/-- One condition more at each endpoint makes it zero. -/
theorem eq_zero_of_shifted {s : ℝ → ℝ} (hs : IsSpline 2 (interiorKnots shiftedNodes 2) s)
    (ha : s (-1) = 0) (h0 : s 0 = 0) (hb : s 1 = 0) (ha' : iteratedDeriv 1 s (-1) = 0)
    (hb' : iteratedDeriv 2 s 1 = 0) : s = 0 :=
  hs.eq_zero (shiftedNodes_lt 2) two_pos
    (fun i hi => by interval_cases i <;> norm_num [shiftedNodes, ha, h0, hb])
    (.inl (by rwa [shiftedNodes_values.1])) (.inr (by rwa [shiftedNodes_values.2.2]))

/-! ### Errors -/

/-- **The constant `1 / 24` of Taylor's formula for the derivative is attained** by `x ^ 4`. -/
theorem derivResidual_pow_four : |((1 : ℝ) - 0) * (2 * iteratedDeriv 1 (fun x : ℝ => x ^ 4) 0 +
      iteratedDeriv 1 (fun x : ℝ => x ^ 4) 1) - 3 * (1 ^ 4 - 0 ^ 4) +
        (1 - 0) ^ 2 / 2 * iteratedDeriv 2 (fun x : ℝ => x ^ 4) 0| = 24 / 24 * (1 - 0) ^ 4 := by
  have h : (fun x : ℝ => x ^ 4) = fun x => (X ^ 4 : ℝ[X]).eval x := by
    ext x
    simp
  simp only [h, iteratedDeriv_eval]
  norm_num

/-- **The constant `1 / 24` of Taylor's formula for the moments is attained** by `x ^ 4`. -/
theorem momentResidual_pow_four : |(1 : ℝ) ^ 4 - 0 ^ 4 -
      (1 - 0) * iteratedDeriv 1 (fun x : ℝ => x ^ 4) 0 - (1 - 0) ^ 2 / 6 *
        (2 * iteratedDeriv 2 (fun x : ℝ => x ^ 4) 0 + iteratedDeriv 2 (fun x : ℝ => x ^ 4) 1)| =
      24 / 24 * (1 - 0) ^ 4 := by
  have h : (fun x : ℝ => x ^ 4) = fun x => (X ^ 4 : ℝ[X]).eval x := by
    ext x
    simp
  simp only [h, iteratedDeriv_eval]
  norm_num

/-- The clamped spline of `x ^ 4` with the nodes `-1, 0, 1`. -/
noncomputable def clampedSpline : ℝ → ℝ := oneKnot (-X ^ 2 - C 2 * X ^ 3) 4

theorem clampedSpline_eq (x : ℝ) : clampedSpline x = 2 * |x| ^ 3 - x ^ 2 := by
  rw [clampedSpline, oneKnot, abs_cube_eq_truncPow]
  simp only [eval_sub, eval_neg, eval_mul, eval_C, eval_pow, eval_X]
  ring

theorem iteratedDeriv_one_pow_four (x : ℝ) :
    iteratedDeriv 1 (fun x : ℝ => x ^ 4) x = 4 * x ^ 3 := by
  simp

theorem clampedSpline_spec : IsSpline 2 (interiorKnots shiftedNodes 2) clampedSpline ∧
    (∀ i ≤ 2, clampedSpline (shiftedNodes i) = shiftedNodes i ^ 4) ∧
      iteratedDeriv 1 clampedSpline (shiftedNodes 0) =
        iteratedDeriv 1 (fun x : ℝ => x ^ 4) (shiftedNodes 0) ∧
      iteratedDeriv 1 clampedSpline (shiftedNodes 2) =
        iteratedDeriv 1 (fun x : ℝ => x ^ 4) (shiftedNodes 2) := by
  refine ⟨isSpline_oneKnot (by compute_degree) _, fun i hi => ?_, ?_, ?_⟩
  · rw [clampedSpline_eq]
    interval_cases i <;> norm_num [shiftedNodes]
  · rw [clampedSpline, iteratedDeriv_one_oneKnot, iteratedDeriv_one_pow_four, shiftedNodes_values.1]
    norm_num [truncPow]
  · rw [clampedSpline, iteratedDeriv_one_oneKnot, iteratedDeriv_one_pow_four,
      shiftedNodes_values.2.2]
    norm_num [truncPow]

/-- The clamped spline has the smallest energy among the functions with its values and its
derivatives at the endpoints, and it is the only one. -/
theorem clampedSpline_energy {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (h0 : ∀ i ≤ 2, g (shiftedNodes i) = clampedSpline (shiftedNodes i))
    (ha : iteratedDeriv 1 g (shiftedNodes 0) = deriv clampedSpline (shiftedNodes 0))
    (hb : iteratedDeriv 1 g (shiftedNodes 2) = deriv clampedSpline (shiftedNodes 2)) :
    ∫ t in shiftedNodes 0..shiftedNodes 2, iteratedDeriv 2 clampedSpline t ^ 2 ≤
        ∫ t in shiftedNodes 0..shiftedNodes 2, iteratedDeriv 2 g t ^ 2 ∧
      (∫ t in shiftedNodes 0..shiftedNodes 2, iteratedDeriv 2 g t ^ 2 ≤
        ∫ t in shiftedNodes 0..shiftedNodes 2, iteratedDeriv 2 clampedSpline t ^ 2 →
          EqOn g clampedSpline (Icc (shiftedNodes 0) (shiftedNodes 2))) := by
  have h1 : ∀ t ∈ Icc (shiftedNodes 0) (shiftedNodes 2),
      HasDerivWithinAt g (iteratedDeriv 1 g t) (Icc (shiftedNodes 0) (shiftedNodes 2)) t :=
    fun t _ => by
      simpa using (hasDerivAt_iteratedDeriv (j := 0) hg two_pos t).hasDerivWithinAt
  have h2 : ∀ t ∈ Icc (shiftedNodes 0) (shiftedNodes 2), HasDerivWithinAt (iteratedDeriv 1 g)
      (iteratedDeriv 2 g t) (Icc (shiftedNodes 0) (shiftedNodes 2)) t := fun t _ =>
    (hasDerivAt_iteratedDeriv (j := 1) hg one_lt_two t).hasDerivWithinAt
  have hc := (hg.continuous_iteratedDeriv 2 le_rfl).continuousOn
    (s := Icc (shiftedNodes 0) (shiftedNodes 2))
  have hs := clampedSpline_spec.1
  exact ⟨hs.integral_sq_le (shiftedNodes_lt 2) h1 h2 hc h0 (.inr ha) (.inr hb),
    hs.eqOn_of_integral_sq_le (shiftedNodes_lt 2) two_pos h1 h2 hc h0 (.inr ha) (.inr hb)⟩

/-- The four bounds for `x ^ 4`, where `M = 24` and `h = 1`. The error at `1 / 2` is `1 / 16`. -/
theorem clampedSpline_error {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    |t ^ 4 - clampedSpline t| ≤ 5 / 16 ∧ |4 * t ^ 3 - iteratedDeriv 1 clampedSpline t| ≤ 1 ∧
      |iteratedDeriv 2 (fun x : ℝ => x ^ 4) t - iteratedDeriv 2 clampedSpline t| ≤ 9 := by
  obtain ⟨hs, h0, ha, hb⟩ := clampedSpline_spec
  have hh : ∀ i < 2, shiftedNodes (i + 1) - shiftedNodes i ≤ 1 := fun i _ => by
    simp [shiftedNodes]
  have hM : ∀ t ∈ Icc (shiftedNodes 0) (shiftedNodes 2),
      |iteratedDeriv 4 (fun x : ℝ => x ^ 4) t| ≤ 24 := fun t _ => by
    rw [iteratedDeriv_pow_four, abs_of_pos (by norm_num)]
  have hf : ContDiff ℝ 4 fun x : ℝ => x ^ 4 := contDiff_id.pow 4
  rw [← shiftedNodes_values.1, ← shiftedNodes_values.2.2] at ht
  have h1 := hs.abs_sub_le (shiftedNodes_lt 2) two_pos hh hf hM h0 (.inl ha) (.inl hb) t ht
  have h2 := hs.abs_deriv_sub_le (shiftedNodes_lt 2) two_pos hh hf hM h0 (.inl ha) (.inl hb) t ht
  have h3 := hs.abs_iteratedDeriv_two_sub_le (shiftedNodes_lt 2) two_pos hh hf hM h0 (.inl ha)
    (.inl hb) t ht
  rw [iteratedDeriv_one_pow_four] at h2
  exact ⟨h1.trans (by norm_num), h2.trans (by norm_num), h3.trans (by norm_num)⟩

theorem clampedSpline_error_half : |(1 / 2 : ℝ) ^ 4 - clampedSpline (1 / 2)| = 1 / 16 := by
  rw [clampedSpline_eq, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  norm_num

/-- The third derivative of the spline is `±12`, the one of `x ^ 4` is `24 x`. -/
theorem clampedSpline_third {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    |iteratedDeriv 3 (fun x : ℝ => x ^ 4) t - iteratedDeriv 3 clampedSpline t| ≤ 24 := by
  obtain ⟨hs, h0, ha, hb⟩ := clampedSpline_spec
  have hf : ContDiff ℝ 4 fun x : ℝ => x ^ 4 := contDiff_id.pow 4
  have h := hs.abs_iteratedDeriv_three_sub_le (shiftedNodes_lt 2) two_pos (h := 1) (M := 24)
    (fun i _ => by simp [shiftedNodes]) hf
    (fun t _ => by rw [iteratedDeriv_pow_four, abs_of_pos (by norm_num)]) h0 (.inl ha) (.inl hb)
    one_lt_two (t := t)
    (by rwa [shiftedNodes_values.2.1, shiftedNodes_values.2.2])
  refine h.trans ?_
  rw [shiftedNodes_values.2.1, shiftedNodes_values.2.2]
  norm_num

theorem abs_iteratedDeriv_four_sin_le (t : ℝ) : |iteratedDeriv 4 Real.sin t| ≤ 1 := by
  rw [Real.iteratedDeriv_even_sin 2]
  simpa using Real.abs_sin_le_one t

/-- The natural splines of the sine on `[0, π]`, with any nodes: the second derivative of the sine
is zero at the endpoints. -/
theorem naturalSpline_sin {x : ℕ → ℝ} {n : ℕ} {h : ℝ} (hx : ∀ i < n, x i < x (i + 1)) (hn : 0 < n)
    (hh : ∀ i < n, x (i + 1) - x i ≤ h) (ha : x 0 = 0) (hb : x n = Real.pi) :
    ∃ s, IsSpline 2 (interiorKnots x n) s ∧ ∀ t ∈ Icc 0 Real.pi,
      |Real.sin t - s t| ≤ 5 / 384 * h ^ 4 ∧ |Real.cos t - iteratedDeriv 1 s t| ≤ h ^ 3 / 24 ∧
        |-Real.sin t - iteratedDeriv 2 s t| ≤ 3 / 8 * h ^ 2 := by
  obtain ⟨s, ⟨hs, h0, hs0, hsn⟩, -⟩ := existsUnique_cubicSpline hx hn (.inr rfl) (.inr rfl)
    (fun i => Real.sin (x i)) 0 0
  have h2 : ∀ t, iteratedDeriv 2 Real.sin t = -Real.sin t := fun t => by
    rw [Real.iteratedDeriv_even_sin 1]
    simp
  have h1 : ∀ t, iteratedDeriv 1 Real.sin t = Real.cos t := fun t => by simp
  have ha' : iteratedDeriv 2 s (x 0) = iteratedDeriv 2 Real.sin (x 0) := by
    rw [hs0, h2, ha, Real.sin_zero, neg_zero]
  have hb' : iteratedDeriv 2 s (x n) = iteratedDeriv 2 Real.sin (x n) := by
    rw [hsn, h2, hb, Real.sin_pi, neg_zero]
  refine ⟨s, hs, fun t ht => ?_⟩
  rw [← ha, ← hb] at ht
  have e1 := hs.abs_sub_le hx hn hh Real.contDiff_sin
    (fun t _ => abs_iteratedDeriv_four_sin_le t) h0 (.inr ha') (.inr hb') t ht
  have e2 := hs.abs_deriv_sub_le hx hn hh Real.contDiff_sin
    (fun t _ => abs_iteratedDeriv_four_sin_le t) h0 (.inr ha') (.inr hb') t ht
  have e3 := hs.abs_iteratedDeriv_two_sub_le hx hn hh Real.contDiff_sin
    (fun t _ => abs_iteratedDeriv_four_sin_le t) h0 (.inr ha') (.inr hb') t ht
  rw [h1] at e2
  rw [h2] at e3
  exact ⟨e1.trans (by rw [mul_one]), e2.trans (by rw [one_div_mul_eq_div]),
    e3.trans (by rw [mul_one])⟩

/-- The third derivative converges for the sine when the steps are equal. -/
theorem spline_sin_third {x : ℕ → ℝ} {n : ℕ} {h : ℝ} (hh : 0 < h)
    (hx : ∀ i < n, x (i + 1) - x i = h) (hn : 0 < n) {s : ℝ → ℝ}
    (hs : IsSpline 2 (interiorKnots x n) s) (h0 : ∀ i ≤ n, s (x i) = Real.sin (x i))
    (ha : iteratedDeriv 1 s (x 0) = iteratedDeriv 1 Real.sin (x 0))
    (hb : iteratedDeriv 1 s (x n) = iteratedDeriv 1 Real.sin (x n)) {i : ℕ} (hi : i < n) {t : ℝ}
    (ht : t ∈ Ioo (x i) (x (i + 1))) :
    |iteratedDeriv 3 Real.sin t - iteratedDeriv 3 s t| ≤ h := by
  have h1 := hs.abs_iteratedDeriv_three_sub_le (fun i hi => by linarith [hx i hi]) hn
    (fun i hi => (hx i hi).le) Real.contDiff_sin (fun t _ => abs_iteratedDeriv_four_sin_le t) h0
    (.inl ha) (.inl hb) hi ht
  refine h1.trans (le_of_eq ?_)
  rw [hx i hi]
  field_simp
  norm_num

end NumericalAnalysis.Test
