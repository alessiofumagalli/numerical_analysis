/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysisTest.LineMesh

/-!
# Functions continuous on each element

The scalar product of the functions on the two intervals `(0, 1)` and `(1, 2)`.
-/

@[expose] public section

open Finset MeasureTheory
open scoped InnerProductSpace

namespace NumericalAnalysis.Test

/-- **A function with a jump**: `a` on the first interval and `b` on the second one. -/
def jump (a b : ℝ) : BrokenL2 (volume : Measure ℝ) (twoMesh unitSeg) ℝ :=
  ⟨fun K _ => if K then b else a, fun _ => continuousOn_const⟩

/-- The function `x ^ k` on both intervals. -/
def monomial (k : ℕ) : BrokenL2 (volume : Measure ℝ) (twoMesh unitSeg) ℝ :=
  ⟨fun _ x => x ^ k, fun _ => by fun_prop⟩

/-- A function with different values on the two sides of `1` is allowed, one with a jump inside is
not. -/
theorem jump_mem (a b : ℝ) : (fun K (_ : ℝ) => if K then b else a) ∈
    brokenContinuous (twoMesh unitSeg) ℝ := (jump a b).property

theorem step_notMem : (fun (_ : Bool) (x : ℝ) => if x ≤ 1 / 2 then (1 : ℝ) else 0) ∉
    brokenContinuous (twoMesh unitSeg) ℝ := fun h => by
  have h1 : ContinuousOn (fun x : ℝ => if x ≤ 1 / 2 then (1 : ℝ) else 0) (Set.Icc 0 1) := by
    have h2 := h false
    rwa [hull_two] at h2
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) h1
    (show (1 / 2 : ℝ) ∈ Set.Icc _ _ by norm_num)
  dsimp only at hx
  split_ifs at hx <;> norm_num at hx

/-- **The scalar product** is the sum of the integrals on the intervals. -/
theorem inner_jump (a b c d : ℝ) : ⟪jump a b, jump c d⟫_ℝ = a * c + b * d := by
  rw [BrokenL2.inner_def, Fintype.sum_bool, volume_two, volume_two]
  simp [jump, simplexAverage_const]
  ring

theorem inner_monomial (j k : ℕ) :
    ⟪monomial j, monomial k⟫_ℝ = 2 ^ (j + k + 1) / (j + k + 1) := by
  rw [BrokenL2.inner_def, Fintype.sum_bool, volume_two, volume_two, one_mul, one_mul]
  have h (x : ℝ) : ⟪x ^ j, x ^ k⟫_ℝ = x ^ (j + k) := by
    rw [pow_add]
    simp [mul_comm]
  simp only [monomial, h]
  rw [average_two_false (by fun_prop), average_two_true (by fun_prop), integral_pow, integral_pow]
  push_cast
  field_simp
  ring

/-- The square of the norm. -/
theorem norm_jump (a b : ℝ) : ‖jump a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [BrokenL2.norm_sq_eq, Fintype.sum_bool, volume_two, volume_two]
  simp [jump, simplexAverage_const]
  ring

theorem norm_monomial : ‖monomial 1‖ ^ 2 = 8 / 3 := by
  rw [← real_inner_self_eq_norm_sq, inner_monomial]
  norm_num

/-- **The axioms of a scalar product**, from the structure of mathlib. -/
theorem core_jump (a b : ℝ) :
    (BrokenL2.core (μ := volume) (b := twoMesh unitSeg) (E := ℝ)).inner (jump a b) (jump a b) =
      a ^ 2 + b ^ 2 :=
  (real_inner_self_eq_norm_sq (jump a b)).trans (norm_jump a b)

theorem core_monomial :
    (BrokenL2.core (μ := volume) (b := twoMesh unitSeg) (E := ℝ)).inner (monomial 0)
      (monomial 0) = 2 := (inner_monomial 0 0).trans (by norm_num)

/-- **The integral.** -/
theorem integral_jump (a b : ℝ) : BrokenL2.integral volume (jump a b) = a + b := by
  change ∑ K, volume.real (convexHull ℝ (Set.range (twoMesh unitSeg K))) *
    simplexAverage (twoMesh unitSeg K) (fun _ => if K then b else a) = _
  simp [volume_two, simplexAverage_const]
  ring

theorem integral_monomial : BrokenL2.integral volume (monomial 2) = 8 / 3 := by
  change ∑ K, volume.real (convexHull ℝ (Set.range (twoMesh unitSeg K))) *
    simplexAverage (twoMesh unitSeg K) (fun x => x ^ 2) = _
  rw [Fintype.sum_bool, volume_two, volume_two, average_two_false (by fun_prop),
    average_two_true (by fun_prop), integral_pow, integral_pow]
  norm_num

/-- The scalar product is the integral of the product. -/
theorem integral_pointwise (a b c d : ℝ) :
    BrokenL2.integral volume (BrokenL2.pointwiseInner (jump a b) (jump c d)) = a * c + b * d := by
  rw [← BrokenL2.inner_eq_integral, inner_jump]

theorem pointwise_value (a b c d x : ℝ) :
    (BrokenL2.pointwiseInner (jump a b) (jump c d)).val true x = b * d := by
  change ⟪b, d⟫_ℝ = b * d
  simp [mul_comm]

/-- Only the values on the elements count. -/
theorem integral_abs (a b : ℝ) : BrokenL2.integral volume
    (⟨fun K x => if K then b * |x| / x else a, fun K => by
      cases K
      · exact continuousOn_const
      · refine continuousOn_const.congr (f := fun _ => b) fun x hx => ?_
        rw [hull_two] at hx
        have h : (0 : ℝ) < x := one_pos.trans_le hx.1
        simp only [ite_true]
        rw [abs_of_pos h, mul_div_assoc, div_self h.ne', mul_one]⟩ :
          brokenContinuous (twoMesh unitSeg) ℝ) = a + b := by
  rw [← integral_jump]
  refine BrokenL2.integral_congr fun K x hx => ?_
  cases K
  · rfl
  · rw [hull_two] at hx
    have h : (0 : ℝ) < x := one_pos.trans_le hx.1
    change b * |x| / x = b
    rw [abs_of_pos h, mul_div_assoc, div_self h.ne', mul_one]

/-- **A function with norm zero is zero on the elements.** -/
theorem jump_eq_zero {a b : ℝ} (h : ‖jump a b‖ = 0) : a = 0 ∧ b = 0 := by
  have h1 := fun K => BrokenL2.eq_zero_of_norm_eq_zero (fun K => by rw [volume_two]; exact one_pos)
    h K (subset_convexHull ℝ _ ⟨0, rfl⟩)
  exact ⟨h1 false, h1 true⟩

theorem monomial_ne_zero (k : ℕ) : ‖monomial k‖ ≠ 0 := fun h => by
  have h1 := BrokenL2.eq_zero_of_norm_eq_zero (fun K => by rw [volume_two]; exact one_pos)
    h false (subset_convexHull ℝ _ ⟨1, rfl⟩)
  have h2 : ((1 : ℝ)) ^ k = 0 := h1
  norm_num at h2

/-- **The comparison of the norms** from the one of the values. -/
theorem norm_le_monomial : 1 * ‖jump 0 1‖ ^ 2 ≤ ‖monomial 1‖ ^ 2 :=
  BrokenL2.norm_sq_le fun K x hx => by
    rw [hull_two] at hx
    cases K
    · change 1 * ‖(0 : ℝ)‖ ^ 2 ≤ ‖x ^ 1‖ ^ 2
      rw [norm_zero, zero_pow two_ne_zero, mul_zero]
      positivity
    · have h : (1 : ℝ) ≤ x := hx.1
      change 1 * ‖(1 : ℝ)‖ ^ 2 ≤ ‖x ^ 1‖ ^ 2
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      nlinarith

theorem norm_jump_le (a b : ℝ) : 4 * ‖jump a b‖ ^ 2 ≤ ‖jump (2 * a) (3 * b)‖ ^ 2 :=
  BrokenL2.norm_sq_le fun K x _ => by
    cases K
    · change 4 * ‖a‖ ^ 2 ≤ ‖2 * a‖ ^ 2
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      nlinarith [sq_nonneg a]
    · change 4 * ‖b‖ ^ 2 ≤ ‖3 * b‖ ^ 2
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      nlinarith [sq_nonneg b]

/-- **The multiplication by a function**: the product with `x`. -/
theorem mul_monomial (k : ℕ) : BrokenL2.mul volume (fun _ x => x • ContinuousLinearMap.id ℝ ℝ)
    (fun _ => by fun_prop) (monomial k) = monomial (k + 1) := by
  refine Subtype.ext (funext fun K => funext fun x => ?_)
  change x • x ^ k = x ^ (k + 1)
  rw [smul_eq_mul, pow_succ']

theorem mul_jump (a b c d : ℝ) : BrokenL2.mul volume
    (fun K _ => (if K then d else c) • ContinuousLinearMap.id ℝ ℝ) (fun _ => continuousOn_const)
      (jump a b) = jump (c * a) (d * b) := by
  refine Subtype.ext (funext fun K => funext fun x => ?_)
  cases K <;> rfl

end NumericalAnalysis.Test
