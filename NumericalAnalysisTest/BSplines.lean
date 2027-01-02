/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Approximation.BSplineBasis
public import NumericalAnalysis.Approximation.SchoenbergOperator
public import NumericalAnalysisTest.HermiteNodes

/-!
# B-splines with numbers

Equispaced knots, for which the values are known fractions, and knots repeated at the two endpoints,
for which the B-splines are the polynomials of Bernstein. Each hypothesis on the knots has a case
that fails without it.
-/

@[expose] public section

open Finset Polynomial

namespace NumericalAnalysis.Test

/-- The integers as knots. -/
def unitKnots (i : ℕ) : ℝ := i

/-- The knot `0` repeated `k + 1` times, then `1`. -/
noncomputable def endKnots (k i : ℕ) : ℝ := if i ≤ k then 0 else 1

theorem unitKnots_strictMono : StrictMono unitKnots := fun _ _ h => by
  simpa [unitKnots] using h

theorem endKnots_monotone (k : ℕ) : Monotone (endKnots k) := fun i j h => by
  unfold endKnots
  split_ifs <;> first | omega | norm_num

/-! ### Values -/

theorem bspline_two_values : bspline unitKnots 2 0 (1 / 2) = 1 / 8 ∧
    bspline unitKnots 2 0 (3 / 2) = 3 / 4 ∧ bspline unitKnots 2 0 (5 / 2) = 1 / 8 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [bspline, unitKnots]

theorem bspline_three_values : bspline unitKnots 3 0 1 = 1 / 6 ∧
    bspline unitKnots 3 0 2 = 2 / 3 ∧ bspline unitKnots 3 0 3 = 1 / 6 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [bspline, unitKnots]

/-- **Repeated endpoints give the polynomials of Bernstein.** -/
theorem bspline_endKnots {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    bspline (endKnots 2) 2 0 x = (1 - x) ^ 2 ∧ bspline (endKnots 2) 2 1 x = 2 * x * (1 - x) ∧
      bspline (endKnots 2) 2 2 x = x ^ 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [bspline, endKnots, h0, h1, h0.not_gt, h1.not_ge] <;> ring

/-- With equal knots all the quotients have a zero denominator. -/
theorem bspline_equal_knots (k i : ℕ) (x : ℝ) : bspline (fun _ => 0) k i x = 0 := by
  cases k with
  | zero => simp [bspline]
  | succ k => simp [bspline]

/-- The support, from both sides. -/
theorem bspline_support : bspline unitKnots 2 1 (1 / 2) = 0 ∧ bspline unitKnots 2 0 3 = 0 :=
  ⟨bspline_of_lt unitKnots_strictMono.monotone (by norm_num [unitKnots]),
    bspline_of_ge unitKnots_strictMono.monotone (by norm_num [unitKnots])⟩

theorem mem_Ico_of_cubic {x : ℝ} (h : bspline unitKnots 3 4 x ≠ 0) : 4 ≤ x ∧ x < 8 := by
  have h1 := mem_Ico_of_bspline_ne_zero unitKnots_strictMono.monotone h
  norm_num [unitKnots] at h1
  exact h1

/-- Positive inside the support, zero at its left endpoint. -/
theorem bspline_pos_interior (k : ℕ) {x : ℝ} (h0 : 0 < x) (h1 : x < k + 1) :
    0 < bspline unitKnots k 0 x :=
  bspline_pos unitKnots_strictMono.monotone (by simpa [unitKnots] using h0.le)
    (by simpa [unitKnots] using h1) (.inl (by simpa [unitKnots] using h0))

theorem bspline_left_endpoint : bspline unitKnots 1 0 0 = 0 := by
  norm_num [bspline, unitKnots]

theorem bspline_pos_endKnots : 0 < bspline (endKnots 2) 2 0 0 :=
  bspline_pos (endKnots_monotone 2) (by simp [endKnots]) (by simp [endKnots])
    (.inr (by simp [endKnots]))

/-! ### Sums -/

theorem sum_bspline_unitKnots (k n : ℕ) {x : ℝ} (h1 : k ≤ x) (h2 : x < n) :
    ∑ i ∈ range n, bspline unitKnots k i x = 1 :=
  sum_bspline unitKnots_strictMono.monotone h1 h2

/-- Before the knot `t k` some B-splines are missing. -/
theorem sum_bspline_ne_one : ∑ i ∈ range 3, bspline unitKnots 2 i (1 / 2) ≠ 1 := by
  norm_num [sum_range_succ, bspline, unitKnots]

/-- **Identity of Marsden** for the square: the coefficients are the products of two knots. -/
theorem sum_bspline_sq (n : ℕ) {x : ℝ} (h1 : 2 ≤ x) (h2 : x < n) :
    ∑ i ∈ range n, bspline unitKnots 2 i x * ((i + 1) * (i + 2)) = x ^ 2 := by
  have h3 := sum_bspline_mul_prod unitKnots_strictMono.monotone (k := 2) (n := n)
    (by simpa [unitKnots] using h1) (by simpa [unitKnots] using h2) 0
  rw [zero_sub, neg_sq] at h3
  rw [← h3]
  refine sum_congr rfl fun i _ => ?_
  simp only [prod_range_succ, range_zero, prod_empty, unitKnots]
  push_cast
  ring

theorem sum_bspline_endKnots_prod {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    ∑ i ∈ range 3, bspline (endKnots 2) 2 i x * ∏ j ∈ range 2, (2 - endKnots 2 (i + j + 1)) =
      (2 - x) ^ 2 :=
  sum_bspline_mul_prod (endKnots_monotone 2) (by simpa [endKnots] using h0)
    (by simpa [endKnots] using h1) 2

/-- The points of a spline curve are in any ball with the coefficients. -/
theorem spline_curve_mem_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ℕ → E)
    {r : ℝ} (hc : ∀ i, ‖c i‖ ≤ r) {n : ℕ} {x : ℝ} (h1 : 3 ≤ x) (h2 : x < n) :
    ‖∑ i ∈ range n, bspline unitKnots 3 i x • c i‖ ≤ r := by
  simpa using sum_bspline_smul_mem unitKnots_strictMono.monotone (k := 3)
    (by simpa [unitKnots] using h1) (by simpa [unitKnots] using h2) (convex_closedBall (0 : E) r)
    fun i _ _ => by simpa using hc i

theorem bezier_mem_segment {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    ∑ i ∈ range 3, bspline (endKnots 2) 2 i x • (i : ℝ) ∈ Set.Icc (0 : ℝ) 2 :=
  sum_bspline_smul_mem (endKnots_monotone 2) (by simpa [endKnots] using h0)
    (by simpa [endKnots] using h1) (convex_Icc 0 2) fun i hi _ =>
      ⟨by positivity, by exact_mod_cast Nat.lt_succ_iff.mp hi⟩

/-! ### Polynomials and splines -/

theorem cube_eq_sum_bspline : ∃ c : ℕ → ℝ, ∀ (n : ℕ) (x : ℝ), 3 ≤ x → x < n →
    ∑ i ∈ range n, bspline unitKnots 3 i x * c i = x ^ 3 := by
  simpa [unitKnots] using exists_sum_bspline_eq_eval (k := 3) (p := X ^ 3)
    unitKnots_strictMono.monotone (natDegree_X_pow 3).le

/-- A power of degree larger than the one of the B-splines is not a combination: with degree zero
the combinations are constant between two knots. -/
theorem id_ne_sum_bspline_zero : ¬ ∃ c : ℕ → ℝ, ∀ x, 0 ≤ x → x < 1 →
    ∑ i ∈ range 1, bspline unitKnots 0 i x * c i = x := by
  rintro ⟨c, h⟩
  have h1 := h 0 le_rfl one_pos
  have h2 := h (1 / 2) (by norm_num) (by norm_num)
  norm_num [bspline, unitKnots] at h1 h2
  linarith

/-- The corner at `2` from hat functions: the coefficients are its values at the knots. -/
theorem corner_eq_sum_bspline (n : ℕ) {x : ℝ} (h1 : 1 ≤ x) (h2 : x < n) :
    ∑ i ∈ range n, bspline unitKnots 1 i x * (if 2 ≤ i then (i : ℝ) - 1 else 0) =
      truncPow 1 2 x := by
  have h3 := sum_bspline_mul_eq_truncPow (k := 0) unitKnots_strictMono.monotone 2 (n := n)
    (by simpa [unitKnots] using h1) (by simpa [unitKnots] using h2)
  norm_num [unitKnots] at h3
  rw [← h3]
  exact sum_congr rfl fun i _ => by split_ifs <;> ring

/-- Different coefficients give different splines. -/
theorem coeff_eq_of_sum_bspline_eq {c d : ℕ → ℝ} {n : ℕ} (hn : 3 < n)
    (h : ∀ x : ℝ, 3 ≤ x → x < n → ∑ i ∈ range n, bspline unitKnots 3 i x * c i =
      ∑ i ∈ range n, bspline unitKnots 3 i x * d i) : ∀ i < n, c i = d i := fun i hi => by
  have h1 := (bspline_basis (k := 2) (n := n) unitKnots_strictMono.monotone
    (unitKnots_strictMono.strictMonoOn _) hn).1 (fun i => c i - d i) (fun x hx => by
      simp only [mul_sub, sum_sub_distrib]
      exact sub_eq_zero.mpr
        (h x (by simpa [unitKnots] using hx.1) (by simpa [unitKnots] using hx.2)))
  exact sub_eq_zero.mp (h1 i hi)

/-- **With a knot repeated too many times a B-spline is zero**, and its coefficient is arbitrary. -/
theorem coeff_not_unique : ∃ c : ℕ → ℝ, c 0 ≠ 0 ∧
    ∀ x, ∑ i ∈ range 3, bspline (endKnots 2) 1 i x * c i = 0 := by
  refine ⟨fun i => if i = 0 then 1 else 0, by simp, fun x => ?_⟩
  simp [bspline, endKnots]

/-- The parabola in the basis of the quadratic splines. -/
theorem existsUnique_sum_bspline_sq : ∃! c : Fin 5 → ℝ, ∀ x ∈ Set.Ico (2 : ℝ) 5,
    ∑ i : Fin 5, bspline unitKnots 2 i x * c i = x ^ 2 := by
  have h := IsSpline.existsUnique_sum_bspline (k := 1) (n := 5) (s := fun x => x ^ 2)
    unitKnots_strictMono.monotone (unitKnots_strictMono.strictMonoOn _) (by norm_num)
    (isSpline_iff.mpr ⟨X ^ 2, (natDegree_X_pow 2).le, 0, by simp⟩)
  simpa [unitKnots] using h

theorem exists_sum_bspline_corner : ∃ c : ℕ → ℝ, ∀ (n : ℕ) (x : ℝ), 2 ≤ x → x < n →
    ∑ i ∈ range n, bspline unitKnots 2 i x * c i = truncPow 2 3 x := by
  have h := IsSpline.exists_eq_sum_bspline (k := 1) (T := {3}) unitKnots_strictMono.monotone
    (by simpa using ⟨3, by norm_num [unitKnots]⟩) (isSpline_truncPow 1 (mem_singleton_self 3))
  simpa [unitKnots] using h

/-- The corner at `2` in the basis of the hat functions. -/
theorem existsUnique_sum_bspline_corner : ∃! c : Fin 4 → ℝ, ∀ x ∈ Set.Ico (1 : ℝ) 4,
    ∑ i : Fin 4, bspline unitKnots 1 i x * c i = truncPow 1 2 x := by
  have h := IsSpline.existsUnique_sum_bspline (k := 0) (n := 4) unitKnots_strictMono.monotone
    (unitKnots_strictMono.strictMonoOn _) (by norm_num) (isSpline_truncPow 0
      (mem_image.mpr ⟨2, by simp, by norm_num [unitKnots]⟩ : (2 : ℝ) ∈ (Ico 2 4).image unitKnots))
  simpa [unitKnots] using h

/-! ### Divided differences -/

/-- The divided difference of a truncated power, from the value of a B-spline. -/
theorem divDiff_truncData_quadratic : divDiff ((Multiset.range 4).map fun j => unitKnots (0 + j))
    (truncData 2 (3 / 2)) = 1 / 4 := by
  have h := bspline_eq_divDiff unitKnots_strictMono.monotone 2 0 (3 / 2)
  rw [bspline_two_values.2.1] at h
  norm_num [unitKnots] at h ⊢
  linarith

theorem bspline_eq_divDiff_hat (x : ℝ) : bspline unitKnots 1 3 x = 2 *
    divDiff ((Multiset.range 3).map fun j => unitKnots (3 + j)) (truncData 1 x) := by
  rw [bspline_eq_divDiff unitKnots_strictMono.monotone]
  norm_num [unitKnots]

theorem divDiff_truncData_far : divDiff ((Multiset.range 4).map fun j => unitKnots (0 + j))
    (truncData 2 7) = 0 :=
  divDiff_truncData_eq_zero (by simp) (.inr fun y hy => by
    obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp hy
    have h1 : j < 4 := Multiset.mem_range.mp hj
    have h2 : ((0 + j : ℕ) : ℝ) ≤ 3 := by exact_mod_cast (by omega : 0 + j ≤ 3)
    exact h2.trans (by norm_num))

/-- The rule of Leibniz for the second derivative. -/
theorem mulData_two (c d : ℝ → ℕ → ℝ) (y : ℝ) :
    mulData c d y 2 = c y 0 * d y 2 + 2 * (c y 1 * d y 1) + c y 2 * d y 0 := by
  norm_num [mulData, sum_range_succ]
  ring

/-- **Leibniz's formula** for `t ^ 4` as a product, on the nodes `1` and `3`. -/
theorem divDiff_mulData_two : divDiff ((Multiset.range 2).map fun j : ℕ => 1 + 2 * (j : ℝ))
    (mulData (jet fun t => t ^ 2) (jet fun t => t ^ 2)) = 40 := by
  have h1 : ({3, 1} : Multiset ℝ) = (Multiset.range 2).map fun j : ℕ => 1 + 2 * (j : ℝ) := by
    norm_num [Multiset.range_succ]
  have h2 := divDiff_sq (by norm_num : (3 : ℝ) ≠ 1)
  rw [Multiset.insert_eq_cons] at h2
  rw [divDiff_mulData, sum_range_succ, sum_range_one]
  norm_num [← h1, h2, Multiset.range_succ, divDiff_singleton, jet]

/-- A factor `t` moves the nodes: `t ^ 3` on `0, 1, 2` from `t ^ 2` on `1, 2`. -/
theorem divDiff_mulData_cube : divDiff ((Multiset.range 3).map fun j : ℕ => (j : ℝ))
    (mulData (fun y j => (derivative^[j] (X - C (0 : ℝ))).eval y) (jet fun t => t ^ 2)) = 3 := by
  have h1 : ({2, 1} : Multiset ℝ) = (Multiset.range 2).map fun j : ℕ => ((1 + j : ℕ) : ℝ) := by
    norm_num [Multiset.range_succ]
  rw [divDiff_mulData_X_sub_C (fun j : ℕ => (j : ℝ)) 0 _ 1, ← h1,
    divDiff_sq (by norm_num : (2 : ℝ) ≠ 1)]
  norm_num

/-! ### Regularity and derivatives -/

theorem isSpline_cubic (i : ℕ) :
    IsSpline 2 ((range 5).image fun j => unitKnots (i + j)) (bspline unitKnots 3 i) :=
  isSpline_bspline unitKnots_strictMono.monotone (unitKnots_strictMono.strictMonoOn _)

/-- **With a repeated knot the regularity is lower**: a jump at `0`. -/
theorem not_isSpline_endKnots (T : Finset ℝ) : ¬ IsSpline 0 T (bspline (endKnots 1) 1 0) := by
  intro h
  have h1 : Filter.Tendsto (bspline (endKnots 1) 1 0) (nhdsWithin 0 (Set.Iio 0)) (nhds 1) := by
    have h2 := h.contDiff.continuous.tendsto 0
    rw [show bspline (endKnots 1) 1 0 0 = 1 by norm_num [bspline, endKnots]] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have h2 : Filter.Tendsto (bspline (endKnots 1) 1 0) (nhdsWithin 0 (Set.Iio 0)) (nhds 0) :=
    tendsto_const_nhds.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun x hx =>
      (bspline_of_lt (endKnots_monotone 1) (by simpa [endKnots] using hx)).symm)
  exact zero_ne_one (tendsto_nhds_unique h2 h1)

/-- The quadratic B-spline has slope one at the first interior knot and zero at the middle. -/
theorem hasDerivAt_bspline_two :
    HasDerivAt (bspline unitKnots 2 0) 1 1 ∧ HasDerivAt (bspline unitKnots 2 0) 0 (3 / 2) := by
  have h (x : ℝ) := hasDerivAt_bspline (k := 0) (i := 0) unitKnots_strictMono.monotone
    (unitKnots_strictMono.strictMonoOn _) x
  constructor
  · convert h 1 using 1
    norm_num [bspline, unitKnots]
  · convert h (3 / 2) using 1
    norm_num [bspline, unitKnots]

/-- The cubic B-spline has slope `1 / 2` at the first interior knot and its maximum at `2`. -/
theorem hasDerivAt_bspline_three :
    HasDerivAt (bspline unitKnots 3 0) (1 / 2) 1 ∧ HasDerivAt (bspline unitKnots 3 0) 0 2 := by
  have h (x : ℝ) := hasDerivAt_bspline (k := 1) (i := 0) unitKnots_strictMono.monotone
    (unitKnots_strictMono.strictMonoOn _) x
  constructor
  · convert h 1 using 1
    norm_num [bspline, unitKnots]
  · convert h 2 using 1
    norm_num [bspline, unitKnots]

theorem hasDerivWithinAt_hat : HasDerivWithinAt (bspline unitKnots 1 0) (-1) (Set.Ici 1) 1 := by
  convert hasDerivWithinAt_bspline unitKnots_strictMono.monotone 0 0 1 using 1
  norm_num [bspline, unitKnots]

/-- At a knot the hat function has only the derivative from the right. -/
theorem not_differentiableAt_hat : ¬ DifferentiableAt ℝ (bspline unitKnots 1 0) 1 := by
  intro h
  have h1 : deriv (bspline unitKnots 1 0) 1 = -1 :=
    (uniqueDiffWithinAt_Ici 1).eq_deriv _ h.hasDerivAt.hasDerivWithinAt hasDerivWithinAt_hat
  have h2 : HasDerivWithinAt (bspline unitKnots 1 0) 1 (Set.Ico 0 1) 1 := by
    refine (hasDerivAt_id (1 : ℝ)).hasDerivWithinAt.congr (fun x hx => ?_) ?_
    · have h3 : x < 2 := hx.2.trans (by norm_num)
      norm_num [bspline, unitKnots, hx.1, hx.2, hx.2.not_ge]
    · norm_num [bspline, unitKnots]
  have h3 : UniqueDiffWithinAt ℝ (Set.Ico (0 : ℝ) 1) 1 :=
    uniqueDiffWithinAt_convex (convex_Ico 0 1) (by rw [interior_Ico]; exact ⟨1 / 2, by norm_num⟩)
      (by rw [closure_Ico (by norm_num)]; exact Set.right_mem_Icc.mpr zero_le_one)
  have h4 := h3.eq_deriv _ h.hasDerivAt.hasDerivWithinAt h2
  linarith

/-- Equal coefficients give a constant curve. -/
theorem hasDerivWithinAt_sum_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E)
    {n : ℕ} {x : ℝ} (h1 : 3 ≤ x) (h2 : x < n) :
    HasDerivWithinAt (fun y => ∑ i ∈ range n, bspline unitKnots 3 i y • v) 0 (Set.Ici x) x := by
  simpa using hasDerivWithinAt_sum_bspline (k := 2) unitKnots_strictMono.monotone (fun _ => v)
    (by simpa [unitKnots] using h1) (by simpa [unitKnots] using h2)

/-- The combination with the means of the knots is the identity, so its derivative is one. -/
theorem hasDerivWithinAt_sum_knotMean {n : ℕ} {x : ℝ} (h1 : 2 ≤ x) (h2 : x < n) :
    HasDerivWithinAt (fun y => ∑ i ∈ range n, bspline unitKnots 2 i y • ((i : ℝ) + 3 / 2)) 1
      (Set.Ici x) x := by
  convert hasDerivWithinAt_sum_bspline (k := 1) unitKnots_strictMono.monotone
    (fun i : ℕ => (i : ℝ) + 3 / 2) (by simpa [unitKnots] using h1)
    (by simpa [unitKnots] using h2) using 1
  refine (sum_bspline_unitKnots 1 n (x := x) (by norm_num; linarith) h2).symm.trans
    (sum_congr rfl fun i _ => ?_)
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [bspline_of_ge unitKnots_strictMono.monotone (by norm_num [unitKnots]; exact h1), zero_smul]
  · have h4 : ((i - 1 : ℕ) : ℝ) = i - 1 := by rw [Nat.cast_sub hi, Nat.cast_one]
    norm_num [unitKnots, h4]
    rw [show (i : ℝ) + 1 + 1 - i = 2 by ring, div_self two_ne_zero, mul_one]

/-! ### Schoenberg's operator -/

theorem knotMean_unitKnots {k : ℕ} (hk : k ≠ 0) (i : ℕ) :
    knotMean unitKnots k i = i + (k + 1) / 2 := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  have h1 : ∀ m : ℕ, ∑ j ∈ range m, unitKnots (i + j + 1) = m * (i + (m + 1) / 2) := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, ih, unitKnots]; push_cast; ring
  rw [knotMean, h1, mul_div_cancel_left₀ _ hk0]

/-- **The constant `(k + 1) / 24` is attained** by `x ^ 2`, whose second derivative is two, with
equispaced knots and at every point. -/
theorem schoenbergOp_sq {k n : ℕ} (hk : 2 ≤ k) {x : ℝ} (h1 : k ≤ x) (h2 : x < n) :
    schoenbergOp unitKnots k n (fun y => y ^ 2) x - x ^ 2 = 2 * (k + 1) / 24 * 1 ^ 2 := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : (k : ℝ) - 1 ≠ 0 := by linarith
  have hk0 : (k : ℝ) ≠ 0 := by linarith
  have ht := unitKnots_strictMono.monotone
  have h3 := sum_bspline_mul_knotMean_sq ht h1 h2 hk
  have h4 : ∀ i, ∑ p ∈ range k, ∑ q ∈ range k,
      (unitKnots (i + p + 1) - unitKnots (i + q + 1)) ^ 2 = k ^ 2 * (k ^ 2 - 1) / 6 := fun i => by
    rw [← sum_sum_natCast_sub_sq]
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    simp only [unitKnots]
    push_cast
    ring
  simp only [h4, ← sum_mul] at h3
  rw [sum_bspline ht h1 h2] at h3
  have h5 : ∑ i ∈ range n, bspline unitKnots k i x * (knotMean unitKnots k i - x) ^ 2 =
      schoenbergOp unitKnots k n (fun y => y ^ 2) x - 2 * x *
        ∑ i ∈ range n, bspline unitKnots k i x * knotMean unitKnots k i +
          x ^ 2 * ∑ i ∈ range n, bspline unitKnots k i x := by
    rw [schoenbergOp, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [smul_eq_mul]; ring
  rw [h5, sum_bspline ht h1 h2, sum_bspline_mul_knotMean ht h1 h2 (by omega)] at h3
  have h6 : (1 : ℝ) * (k ^ 2 * (k ^ 2 - 1) / 6) / (2 * k ^ 2 * (k - 1)) = 2 * (k + 1) / 24 := by
    field_simp
    ring
  linarith

/-- **The degree has to be at least two**: with hat functions the constant is `1 / 8`. -/
theorem schoenbergOp_one : schoenbergOp unitKnots 1 2 (fun y => y ^ 2) (3 / 2) - (3 / 2) ^ 2 =
    2 * 1 / 8 ∧ (2 * (1 + 1) / 24 : ℝ) < 2 * 1 / 8 := by
  constructor <;> norm_num [schoenbergOp, sum_range_succ, bspline, unitKnots, knotMean]

/-- The polynomial of Bernstein of degree two. -/
theorem schoenbergOp_bernstein (f : ℝ → ℝ) {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    schoenbergOp (endKnots 2) 2 3 f x =
      (1 - x) ^ 2 * f 0 + 2 * x * (1 - x) * f (1 / 2) + x ^ 2 * f 1 := by
  obtain ⟨h2, h3, h4⟩ := bspline_endKnots h0 h1
  have h5 : knotMean (endKnots 2) 2 0 = 0 := by norm_num [knotMean, sum_range_succ, endKnots]
  have h6 : knotMean (endKnots 2) 2 1 = 1 / 2 := by norm_num [knotMean, sum_range_succ, endKnots]
  have h7 : knotMean (endKnots 2) 2 2 = 1 := by norm_num [knotMean, sum_range_succ, endKnots]
  simp only [schoenbergOp, sum_range_succ, range_zero, sum_empty, zero_add, smul_eq_mul, h2, h3, h4,
    h5, h6, h7]

theorem schoenbergOp_affine_unitKnots {n : ℕ} {x : ℝ} (h1 : 3 ≤ x) (h2 : x < n) :
    schoenbergOp unitKnots 3 n (fun y => (5 : ℝ) + y • (-2 : ℝ)) x = 5 + x • (-2 : ℝ) :=
  schoenbergOp_affine unitKnots_strictMono.monotone (by simpa [unitKnots] using h1)
    (by simpa [unitKnots] using h2) (by norm_num) 5 (-2)

theorem schoenbergOp_affine_endKnots {k : ℕ} (hk : k ≠ 0) {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    schoenbergOp (endKnots k) k (k + 1) (fun y => (1 : ℝ) + y • (3 : ℝ)) x = 1 + x • (3 : ℝ) :=
  schoenbergOp_affine (endKnots_monotone k) (by simpa [endKnots] using h0)
    (by simpa [endKnots] using h1) hk 1 3

theorem variance_cubic_le {n : ℕ} {x : ℝ} (h1 : 3 ≤ x) (h2 : x < n) :
    ∑ i ∈ range n, bspline unitKnots 3 i x * (knotMean unitKnots 3 i - x) ^ 2 ≤ 1 / 3 := by
  have h := sum_bspline_mul_knotMean_sq_le (k := 3) unitKnots_strictMono.monotone
    (by simpa [unitKnots] using h1) (by simpa [unitKnots] using h2) (by norm_num) (h := 1)
    fun i _ => by norm_num [unitKnots]
  norm_num at h ⊢
  exact h

theorem variance_endKnots_le {k : ℕ} (hk : 2 ≤ k) {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    ∑ i ∈ range (k + 1), bspline (endKnots k) k i x * (knotMean (endKnots k) k i - x) ^ 2 ≤
      (1 - 0) ^ 2 / (4 * (k - 1)) :=
  sum_bspline_mul_knotMean_sq_le_of_mem_Icc (endKnots_monotone k)
    (by simpa [endKnots] using h0) (by simpa [endKnots] using h1) hk
    fun i _ _ => by unfold endKnots; split_ifs <;> norm_num

theorem abs_two_mul_sub_le (y z : ℝ) : ‖2 * z - 2 * y‖ ≤ 2 * ‖z - y‖ := by
  rw [← mul_sub, norm_mul, Real.norm_ofNat]

/-- The bound for `x ^ 2` is the value of `schoenbergOp_sq`. -/
theorem schoenbergOp_sq_le {k n : ℕ} (hk : 2 ≤ k) {x : ℝ} (h1 : k ≤ x) (h2 : x < n) :
    ‖schoenbergOp unitKnots k n (fun y => y ^ 2) x - x ^ 2‖ ≤ 2 * (k + 1) / 24 * 1 ^ 2 :=
  norm_schoenbergOp_sub_le unitKnots_strictMono.monotone h1 h2 hk convex_univ
    (fun y _ => by simpa using hasDerivAt_pow 2 y) zero_le_two
    (fun y _ z _ => abs_two_mul_sub_le y z) (fun _ _ => Set.mem_univ _)
    fun i _ => by norm_num [unitKnots]

theorem schoenbergOp_sq_endKnots_le {k : ℕ} (hk : 2 ≤ k) {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    ‖schoenbergOp (endKnots k) k (k + 1) (fun y => y ^ 2) x - x ^ 2‖ ≤
      2 * (1 - 0) ^ 2 / (8 * (k - 1)) :=
  norm_schoenbergOp_sub_le_of_mem_Icc (endKnots_monotone k) (by simpa [endKnots] using h0)
    (by simpa [endKnots] using h1) hk
    (fun i _ _ => by unfold endKnots; split_ifs <;> norm_num)
    (fun y _ => by simpa using (hasDerivAt_pow 2 y).hasDerivWithinAt) zero_le_two
    fun y _ z _ => abs_two_mul_sub_le y z

theorem abs_deriv_sin_sub_le (y z : ℝ) : ‖Real.cos z - Real.cos y‖ ≤ 1 * ‖z - y‖ := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Real.cos)
    (f' := fun t => -Real.sin t) (s := Set.univ) (C := 1)
    (fun t _ => (Real.hasDerivAt_cos t).hasDerivWithinAt)
    (fun t _ => by simpa using Real.abs_sin_le_one t) convex_univ (Set.mem_univ y) (Set.mem_univ z)
  exact h

/-- The sine with cubic B-splines and knots of distance one. -/
theorem schoenbergOp_sin {n : ℕ} {x : ℝ} (h1 : 3 ≤ x) (h2 : x < n) :
    |schoenbergOp unitKnots 3 n Real.sin x - Real.sin x| ≤ 1 / 6 := by
  have h := norm_schoenbergOp_sub_le (k := 3) unitKnots_strictMono.monotone
    (by simpa [unitKnots] using h1) (by simpa [unitKnots] using h2) (by norm_num) convex_univ
    (fun y _ => (Real.hasDerivAt_sin y).hasDerivWithinAt) zero_le_one
    (fun y _ z _ => abs_deriv_sin_sub_le y z) (fun _ _ => Set.mem_univ _) (h := 1)
    fun i _ => by norm_num [unitKnots]
  rw [Real.norm_eq_abs] at h
  norm_num at h
  exact h

/-- **Polynomials of Bernstein** for the sine: the error vanishes when the degree grows. -/
theorem schoenbergOp_sin_endKnots {k : ℕ} (hk : 2 ≤ k) {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    |schoenbergOp (endKnots k) k (k + 1) Real.sin x - Real.sin x| ≤ 1 / (8 * (k - 1)) := by
  have h := norm_schoenbergOp_sub_le_of_mem_Icc (k := k) (n := k + 1) (endKnots_monotone k)
    (by simpa [endKnots] using h0) (by simpa [endKnots] using h1) hk (a := 0) (b := 1)
    (fun i _ _ => by unfold endKnots; split_ifs <;> norm_num)
    (fun y _ => (Real.hasDerivAt_sin y).hasDerivWithinAt) zero_le_one
    (fun y _ z _ => abs_deriv_sin_sub_le y z)
  simpa using h

end NumericalAnalysis.Test
