/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Exponential fitting for advection and diffusion in one dimension

Three-point schemes for `-μ u'' + b u' = f` on a uniform grid of size `h`, with the centred
difference for `u'` and a viscosity `m` that can be different from `μ`. The number
`P = b h / (2 m)` is the Péclet number of the scheme.

## Main results

* `advectionScheme_solution`: the solution with data `0` and `1`.
* `advectionScheme_monotone`, `advectionScheme_oscillates`: it is increasing for `0 < P < 1`, and
  its increments change sign at every node for `P > 1`.
* `fittedViscosity_peclet`: with the viscosity of Allen and Southwell, and of Scharfetter and
  Gummel, `P` is the hyperbolic tangent of the Péclet number of the problem.
* `fitted_exact`: this scheme is exact at the nodes for every `f`, if the right hand side is the
  average of `f` with the weight `fittedWeight`.
* `integral_fittedWeight`, `fitted_exact_const`: the weight has different integrals on the two sides
  of the node, with sum `h`; for a constant `f` it can be dropped.
-/

@[expose] public section

open Set intervalIntegral

namespace NumericalAnalysis

/-- **The three-point scheme** for `-m u'' + b u'`, with centred differences. -/
noncomputable def advectionScheme (m b h : ℝ) (l c r : ℝ) : ℝ :=
  -m * (r - 2 * c + l) / h ^ 2 + b * (r - l) / (2 * h)

/-- The ratio of two consecutive increments of a solution. -/
noncomputable def advectionRatio (m b h : ℝ) : ℝ := (2 * m + b * h) / (2 * m - b * h)

section Scheme

variable {m b h : ℝ}

/-- The scheme relates two consecutive increments. -/
theorem advectionScheme_eq_zero_iff (hh : h ≠ 0) (hP : 2 * m - b * h ≠ 0) (l c r : ℝ) :
    advectionScheme m b h l c r = 0 ↔ r - c = advectionRatio m b h * (c - l) := by
  have h1 : advectionScheme m b h l c r =
      -((2 * m - b * h) * (r - c) - (2 * m + b * h) * (c - l)) / (2 * h ^ 2) := by
    rw [advectionScheme]
    field_simp
    ring
  rw [h1, div_eq_zero_iff, neg_eq_zero, sub_eq_zero, advectionRatio, div_mul_eq_mul_div,
    eq_div_iff hP, or_iff_left (by positivity), mul_comm (r - c)]

/-- The increments of a solution are in geometric progression. -/
theorem advectionScheme_eq (hh : h ≠ 0) (hP : 2 * m - b * h ≠ 0) {M : ℕ} {u : ℕ → ℝ}
    (hu : ∀ i, i + 1 < M → advectionScheme m b h (u i) (u (i + 1)) (u (i + 2)) = 0) :
    ∀ i ≤ M, u i = u 0 + (u 1 - u 0) * ∑ j ∈ Finset.range i, advectionRatio m b h ^ j := by
  have h1 : ∀ i < M, u (i + 1) - u i = advectionRatio m b h ^ i * (u 1 - u 0) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      rw [(advectionScheme_eq_zero_iff hh hP _ _ _).1 (hu i hi), ih (by omega)]
      ring
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    intro hi
    rw [Finset.sum_range_succ, mul_add, ← add_assoc, ← ih (by omega), mul_comm _ (_ ^ i),
      ← h1 i (by omega)]
    ring

/-- **The solution of the scheme** with the values `0` and `1` at the ends, when the increments have
ratio `q ≠ 1`, `q ^ M ≠ 1`. -/
theorem advectionScheme_solution (hh : h ≠ 0) (hP : 2 * m - b * h ≠ 0) {M : ℕ}
    (hM : advectionRatio m b h ^ M ≠ 1) {u : ℕ → ℝ} (h0 : u 0 = 0) (h1 : u M = 1) :
    (∀ i, i + 1 < M → advectionScheme m b h (u i) (u (i + 1)) (u (i + 2)) = 0) ↔
      ∀ i ≤ M, u i = (advectionRatio m b h ^ i - 1) / (advectionRatio m b h ^ M - 1) := by
  set q := advectionRatio m b h
  have hq : q ≠ 1 := fun h2 => hM (by rw [h2, one_pow])
  have hq' := sub_ne_zero.2 hq
  have hM' := sub_ne_zero.2 hM
  constructor
  · intro hu i hi
    have h2 := advectionScheme_eq hh hP hu
    have h3 := h2 M le_rfl
    rw [h2 i hi, h0, zero_add, geom_sum_eq hq]
    rw [h1, h0, zero_add, geom_sum_eq hq] at h3
    field_simp at h3 ⊢
    rw [← h3]
  · intro hu i hi
    rw [advectionScheme_eq_zero_iff hh hP, hu i (by omega), hu (i + 1) (by omega),
      hu (i + 2) (by omega), ← sub_div, ← sub_div, mul_div_assoc']
    congr 1
    ring

/-- **The solution is increasing** when the Péclet number of the scheme is less than one. -/
theorem advectionScheme_monotone (hh : 0 < h) (hb : 0 < b) (hP : b * h < 2 * m) {M : ℕ} {u : ℕ → ℝ}
    (h0 : u 0 = 0) (h1 : u M = 1)
    (hu : ∀ i, i + 1 < M → advectionScheme m b h (u i) (u (i + 1)) (u (i + 2)) = 0) :
    ∀ i < M, u i < u (i + 1) := by
  have hq : 1 < advectionRatio m b h := by
    rw [advectionRatio, one_lt_div (by linarith)]
    nlinarith
  have hM0 : M ≠ 0 := fun h2 => by rw [h2, h0] at h1; exact zero_ne_one h1
  have hM := one_lt_pow₀ hq hM0
  have h2 := (advectionScheme_solution hh.ne' (by linarith) hM.ne' h0 h1).1 hu
  intro i hi
  rw [h2 i hi.le, h2 (i + 1) hi, div_lt_div_iff_of_pos_right (by linarith)]
  have : advectionRatio m b h ^ i < advectionRatio m b h ^ (i + 1) :=
    pow_lt_pow_right₀ hq i.lt_succ_self
  linarith

/-- **The solution oscillates** when the Péclet number of the scheme is larger than one: two
consecutive increments have opposite signs. -/
theorem advectionScheme_oscillates (hh : 0 < h) (hm : 0 < m) (hP : 2 * m < b * h) {M : ℕ}
    {u : ℕ → ℝ} (h0 : u 0 = 0) (h1 : u M = 1)
    (hu : ∀ i, i + 1 < M → advectionScheme m b h (u i) (u (i + 1)) (u (i + 2)) = 0) :
    ∀ i, i + 1 < M → (u (i + 2) - u (i + 1)) * (u (i + 1) - u i) < 0 := by
  have hq : advectionRatio m b h < 0 := div_neg_of_pos_of_neg (by linarith) (by linarith)
  have hP' : 2 * m - b * h ≠ 0 := by linarith
  have h2 := advectionScheme_eq hh.ne' hP' hu
  have h3 : u 1 - u 0 ≠ 0 := fun h3 => by
    have h4 := h2 M le_rfl
    rw [h3, h1, h0] at h4
    norm_num at h4
  have h4 : ∀ i < M, u (i + 1) - u i ≠ 0 := by
    intro i hi
    rw [h2 i hi.le, h2 (i + 1) hi, Finset.sum_range_succ]
    have h5 := mul_ne_zero h3 (pow_ne_zero i hq.ne)
    intro h6
    exact h5 (by linear_combination h6)
  intro i hi
  rw [(advectionScheme_eq_zero_iff hh.ne' hP' _ _ _).1 (hu i hi)]
  have h5 := pow_pos (abs_pos.2 (h4 i (by omega))) 2
  rw [sq_abs] at h5
  nlinarith

/-- The upwind scheme is the centred one with the viscosity `m + b h / 2`. -/
theorem advectionScheme_upwind (hh : h ≠ 0) (l c r : ℝ) :
    advectionScheme (m + b * h / 2) b h l c r = -m * (r - 2 * c + l) / h ^ 2 + b * (c - l) / h := by
  rw [advectionScheme]
  field_simp
  ring

end Scheme

/-! ### Exponential fitting -/

section Fitted

variable {μ b h : ℝ}

/-- **The fitted viscosity** `μ P coth P`, with `P = b h / (2 μ)`. -/
noncomputable def fittedViscosity (μ b h : ℝ) : ℝ :=
  b * h / 2 * (1 + Real.exp (-(b * h / μ))) / (1 - Real.exp (-(b * h / μ)))

/-- The weight of the right hand side, as a function of the distance from the node: it is one at the
node, zero at the two neighbours, and a solution of the adjoint equation between them. -/
noncomputable def fittedWeight (μ b h t : ℝ) : ℝ :=
  if t ≤ 0 then (1 - Real.exp (-(b * (t + h) / μ))) / (1 - Real.exp (-(b * h / μ)))
  else (Real.exp (-(b * t / μ)) - Real.exp (-(b * h / μ))) / (1 - Real.exp (-(b * h / μ)))

theorem one_sub_exp_ne_zero (hμ : 0 < μ) (hb : b ≠ 0) (hh : 0 < h) :
    1 - Real.exp (-(b * h / μ)) ≠ 0 := by
  rw [sub_ne_zero, ne_comm, Ne, Real.exp_eq_one_iff, neg_eq_zero, div_eq_zero_iff, not_or]
  exact ⟨mul_ne_zero hb hh.ne', hμ.ne'⟩

/-- **The Péclet number of the fitted scheme** is the hyperbolic tangent of the one of the problem,
thus it is less than one for every `h`. -/
theorem fittedViscosity_peclet (hμ : 0 < μ) (hb : b ≠ 0) (hh : 0 < h) :
    b * h / (2 * fittedViscosity μ b h) = Real.tanh (b * h / (2 * μ)) := by
  have h1 := one_sub_exp_ne_zero hμ hb hh
  have h2 : Real.exp (-(b * h / μ)) =
      Real.exp (-(b * h / (2 * μ))) * Real.exp (-(b * h / (2 * μ))) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  have h3 : Real.exp (b * h / (2 * μ)) * Real.exp (-(b * h / (2 * μ))) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, fittedViscosity]
  rw [h2] at h1 ⊢
  set x := Real.exp (b * h / (2 * μ))
  set y := Real.exp (-(b * h / (2 * μ)))
  have hx : 0 < x := Real.exp_pos _
  have hy : 0 < y := Real.exp_pos _
  have h4 : x - y = x * (1 - y * y) := by linear_combination y * h3
  have h5 : x + y = x * (1 + y * y) := by linear_combination -y * h3
  have h6 : 1 + y * y ≠ 0 := by positivity
  rw [h4, h5]
  field_simp

/-- **The increments of the fitted scheme** have the ratio of the exact solution `exp (b x / μ)`. -/
theorem advectionRatio_fittedViscosity (hμ : 0 < μ) (hb : b ≠ 0) (hh : 0 < h) :
    advectionRatio (fittedViscosity μ b h) b h = Real.exp (b * h / μ) := by
  have h1 := one_sub_exp_ne_zero hμ hb hh
  have h2 := Real.exp_ne_zero (-(b * h / μ))
  have h3 : Real.exp (b * h / μ) = (Real.exp (-(b * h / μ)))⁻¹ := by rw [Real.exp_neg, inv_inv]
  rw [advectionRatio, fittedViscosity, h3]
  set E := Real.exp (-(b * h / μ))
  have h4 : 2 * (b * h / 2 * (1 + E) / (1 - E)) + b * h = 2 * (b * h) / (1 - E) := by
    field_simp
    ring
  have h5 : 2 * (b * h / 2 * (1 + E) / (1 - E)) - b * h = 2 * (b * h) * E / (1 - E) := by
    field_simp
    ring
  rw [h4, h5]
  field_simp

theorem hasDerivAt_exp_shift (c a t : ℝ) :
    HasDerivAt (fun t => Real.exp (-(c * (t - a)))) (-c * Real.exp (-(c * (t - a)))) t := by
  have h1 : HasDerivAt (fun t => -(c * (t - a))) (-c) t := by
    simpa using (((hasDerivAt_id t).sub_const a).const_mul c).fun_neg
  simpa [mul_comm] using h1.exp

/-- **The fitted scheme is exact at the nodes**: for `-μ u'' + b u' = f` in `[x - h, x + h]` the
scheme gives the average of `f` with the weight `fittedWeight`. -/
theorem fitted_exact (hμ : 0 < μ) (hb : b ≠ 0) (hh : 0 < h) {u u' u'' f : ℝ → ℝ} {x : ℝ}
    (hu : ∀ t ∈ Icc (x - h) (x + h), HasDerivAt u (u' t) t)
    (hu' : ∀ t ∈ Icc (x - h) (x + h), HasDerivAt u' (u'' t) t)
    (hf : ContinuousOn f (Icc (x - h) (x + h)))
    (heq : ∀ t ∈ Icc (x - h) (x + h), -μ * u'' t + b * u' t = f t) :
    advectionScheme (fittedViscosity μ b h) b h (u (x - h)) (u x) (u (x + h)) =
      ((∫ t in (x - h)..x, fittedWeight μ b h (t - x) * f t) +
        ∫ t in x..(x + h), fittedWeight μ b h (t - x) * f t) / h := by
  have hE := one_sub_exp_ne_zero hμ hb hh
  set E := Real.exp (-(b * h / μ))
  have hcE : Real.exp (-(b / μ * h)) = E := by rw [div_mul_eq_mul_div]
  have hc : μ * (b / μ) = b := mul_div_cancel₀ b hμ.ne'
  -- the left half
  have h1 : ∫ t in (x - h)..x, fittedWeight μ b h (t - x) * f t =
      (b * u x - μ * u' x * (1 - E)) / (1 - E) - b * u (x - h) / (1 - E) := by
    have h2 : ∀ t ∈ uIcc (x - h) x, HasDerivAt (fun t => (b * u t -
        μ * u' t * (1 - Real.exp (-(b / μ * (t - (x - h)))))) / (1 - E))
          ((1 - Real.exp (-(b / μ * (t - (x - h))))) / (1 - E) * f t) t := fun t ht => by
      rw [uIcc_of_le (by linarith)] at ht
      have h3 : t ∈ Icc (x - h) (x + h) := ⟨ht.1, by linarith [ht.2]⟩
      have h4 := ((((hu t h3).const_mul b).sub (((hu' t h3).const_mul μ).mul
        ((hasDerivAt_exp_shift (b / μ) (x - h) t).const_sub 1))).div_const (1 - E))
      refine h4.congr_deriv ?_
      rw [← heq t h3]
      linear_combination (-(u' t * Real.exp (-(b / μ * (t - (x - h)))) / (1 - E))) * hc
    have h3 := integral_eq_sub_of_hasDerivAt h2 (ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le (by linarith)]
      exact (Continuous.continuousOn (by fun_prop)).mul
        (hf.mono (Icc_subset_Icc_right (by linarith)))))
    have h4 : ∫ t in (x - h)..x, fittedWeight μ b h (t - x) * f t = ∫ t in (x - h)..x,
        (1 - Real.exp (-(b / μ * (t - (x - h))))) / (1 - E) * f t := by
      refine integral_congr fun t ht => ?_
      rw [uIcc_of_le (by linarith)] at ht
      simp only [fittedWeight, ite_eq_left (sub_nonpos.2 ht.2)]
      congr 5
      ring
    rw [h4, h3, sub_sub_cancel, hcE, sub_self, mul_zero, neg_zero, Real.exp_zero, sub_self,
      mul_zero, sub_zero]
  -- the right half
  have h2 : ∫ t in x..(x + h), fittedWeight μ b h (t - x) * f t =
      -(b * E * u (x + h)) / (1 - E) - (-(b * E * u x) - μ * u' x * (1 - E)) / (1 - E) := by
    have h2 : ∀ t ∈ uIcc x (x + h), HasDerivAt (fun t => (-(b * E * u t) -
        μ * u' t * (Real.exp (-(b / μ * (t - x))) - E)) / (1 - E))
          ((Real.exp (-(b / μ * (t - x))) - E) / (1 - E) * f t) t := fun t ht => by
      rw [uIcc_of_le (by linarith)] at ht
      have h3 : t ∈ Icc (x - h) (x + h) := ⟨by linarith [ht.1], ht.2⟩
      have h4 := ((((hu t h3).const_mul (b * E)).neg.sub (((hu' t h3).const_mul μ).mul
        ((hasDerivAt_exp_shift (b / μ) x t).sub_const E))).div_const (1 - E))
      refine h4.congr_deriv ?_
      rw [← heq t h3]
      linear_combination (u' t * Real.exp (-(b / μ * (t - x))) / (1 - E)) * hc
    have h3 := integral_eq_sub_of_hasDerivAt h2 (ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le (by linarith)]
      exact (Continuous.continuousOn (by fun_prop)).mul
        (hf.mono (Icc_subset_Icc_left (by linarith)))))
    have h4 : ∫ t in x..(x + h), fittedWeight μ b h (t - x) * f t = ∫ t in x..(x + h),
        (Real.exp (-(b / μ * (t - x))) - E) / (1 - E) * f t := by
      refine integral_congr fun t ht => ?_
      rw [uIcc_of_le (by linarith)] at ht
      rcases ht.1.eq_or_lt with h5 | h5
      · simp only [fittedWeight, ← h5, sub_self, le_refl, ite_true, zero_add, mul_zero, neg_zero,
          Real.exp_zero]
        rfl
      · simp only [fittedWeight, ite_eq_right (sub_pos.2 h5).not_ge]
        congr 5
        ring
    rw [h4, h3, add_sub_cancel_left, hcE, sub_self, mul_zero, sub_zero, sub_self, mul_zero,
      neg_zero, Real.exp_zero]
  rw [h1, h2, advectionScheme, fittedViscosity]
  change -(b * h / 2 * (1 + E) / (1 - E)) * _ / h ^ 2 + _ = _
  field_simp
  ring

/-- **The integral of the weight** on the two sides of the node: the two values are different, and
their sum is `h`. -/
theorem integral_fittedWeight (hμ : 0 < μ) (hb : b ≠ 0) (hh : 0 < h) :
    (∫ t in (-h)..0, fittedWeight μ b h t) = h / (1 - Real.exp (-(b * h / μ))) - μ / b ∧
      (∫ t in (0)..h, fittedWeight μ b h t) =
        μ / b - h * Real.exp (-(b * h / μ)) / (1 - Real.exp (-(b * h / μ))) := by
  have hE := one_sub_exp_ne_zero hμ hb hh
  set E := Real.exp (-(b * h / μ))
  have hcE : Real.exp (-(b / μ * h)) = E := by rw [div_mul_eq_mul_div]
  have hc : b / μ ≠ 0 := div_ne_zero hb hμ.ne'
  have hc' : μ / b = (b / μ)⁻¹ := (inv_div b μ).symm
  -- the primitive of the exponential
  have h1 : ∀ a t : ℝ, HasDerivAt (fun t => (b / μ)⁻¹ * Real.exp (-(b / μ * (t - a))))
      (-Real.exp (-(b / μ * (t - a)))) t := fun a t =>
    ((hasDerivAt_exp_shift (b / μ) a t).const_mul _).congr_deriv (by field_simp)
  constructor
  · have h2 : ∫ t in (-h)..0, fittedWeight μ b h t =
        ∫ t in (-h)..0, (1 + -Real.exp (-(b / μ * (t - -h)))) / (1 - E) := by
      refine integral_congr fun t ht => ?_
      rw [uIcc_of_le (by linarith)] at ht
      simp only [fittedWeight, ite_eq_left ht.2]
      rw [sub_neg_eq_add, ← sub_eq_add_neg, div_mul_eq_mul_div]
    rw [h2, integral_eq_sub_of_hasDerivAt (fun t _ => ((hasDerivAt_id t).add (h1 (-h) t)).div_const
      (1 - E)) (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp only [Pi.add_apply, id_eq, sub_neg_eq_add, zero_add, neg_add_cancel, mul_zero, neg_zero,
      Real.exp_zero, hcE, hc']
    field_simp
    ring
  · have h2 : ∫ t in (0)..h, fittedWeight μ b h t =
        ∫ t in (0)..h, -(-Real.exp (-(b / μ * (t - 0))) + E) / (1 - E) := by
      refine integral_congr fun t ht => ?_
      rw [uIcc_of_le hh.le] at ht
      rcases ht.1.eq_or_lt with h5 | h5
      · simp only [fittedWeight, ← h5, le_refl, ite_true, zero_add, sub_self, mul_zero, neg_zero,
          Real.exp_zero, neg_add_rev, neg_neg]
        rw [neg_add_eq_sub]
      · simp only [fittedWeight, ite_eq_right h5.not_ge]
        rw [sub_zero, div_mul_eq_mul_div, neg_add_rev, neg_neg, neg_add_eq_sub]
    rw [h2, integral_eq_sub_of_hasDerivAt (fun t _ => (((h1 0 t).add
      ((hasDerivAt_id t).const_mul E)).fun_neg.congr_deriv (by rw [mul_one])).div_const (1 - E))
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp only [Pi.add_apply, id_eq, sub_zero, mul_zero, neg_zero, Real.exp_zero, hcE, hc', add_zero]
    field_simp
    ring

/-- **For a constant right hand side** no weight is needed: the fitted scheme with the value `c` is
exact at the nodes. -/
theorem fitted_exact_const (hμ : 0 < μ) (hb : b ≠ 0) (hh : 0 < h) {u u' u'' : ℝ → ℝ} {x c : ℝ}
    (hu : ∀ t ∈ Icc (x - h) (x + h), HasDerivAt u (u' t) t)
    (hu' : ∀ t ∈ Icc (x - h) (x + h), HasDerivAt u' (u'' t) t)
    (heq : ∀ t ∈ Icc (x - h) (x + h), -μ * u'' t + b * u' t = c) :
    advectionScheme (fittedViscosity μ b h) b h (u (x - h)) (u x) (u (x + h)) = c := by
  have hE := one_sub_exp_ne_zero hμ hb hh
  obtain ⟨h1, h2⟩ := integral_fittedWeight hμ hb hh
  rw [fitted_exact hμ hb hh hu hu' continuousOn_const heq, integral_mul_const, integral_mul_const,
    integral_comp_sub_right (fittedWeight μ b h), integral_comp_sub_right (fittedWeight μ b h),
    sub_sub_cancel_left, sub_self, add_sub_cancel_left, h1, h2]
  generalize Real.exp (-(b * h / μ)) = E at hE ⊢
  field_simp
  ring

end Fitted

end NumericalAnalysis
