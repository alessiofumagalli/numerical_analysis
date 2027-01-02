/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.ODE.AdamsBashforth
public import NumericalAnalysis.ODE.Dahlquist

/-!
# Methods with two steps

The backward differentiation formula of order two, the method of Adams and Bashforth, and the
explicit method of order three, which is not convergent.
-/

@[expose] public section

open Filter Finset Polynomial Set
open scoped Topology

namespace NumericalAnalysis.Test

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Polynomials of degree two -/

/-- The monic polynomial `r² + b r + c`. -/
noncomputable def quad (b c : ℝ) : ℝ[X] := X ^ 2 + C b * X + C c

theorem quad_natDegree (b c : ℝ) : (quad b c).natDegree = 2 := by
  rw [quad]
  compute_degree!

theorem quad_monic (b c : ℝ) : (quad b c).Monic := by
  rw [quad]
  monicity!

theorem quad_coeff (b c : ℝ) :
    (quad b c).coeff 0 = c ∧ (quad b c).coeff 1 = b ∧ (quad b c).coeff 2 = 1 := by
  simp [quad, coeff_X, coeff_C]

/-- The constant of zero-stability with the equation written in full. -/
theorem quad_zeroStable_iff (b c S : ℝ) : IsZeroStableWith (quad b c) S ↔
    ∀ u : ℕ → ℝ, (∀ n, u (n + 2) = -b * u (n + 1) - c * u n) →
      ∀ M, |u 0| ≤ M → |u 1| ≤ M → ∀ n, |u n| ≤ S * M := by
  obtain ⟨h0, h1, h2⟩ := quad_coeff b c
  have h3 : ∀ (u : ℕ → ℝ) n, ∑ i ∈ range (2 + 1), (quad b c).coeff i * u (n + i) = 0 ↔
      u (n + 2) = -b * u (n + 1) - c * u n := fun u n => by
    rw [sum_range_succ, sum_range_succ, sum_range_one, h0, h1, h2]
    constructor <;> intro h <;> simp only [add_zero, one_mul] at * <;> linarith
  simp only [IsZeroStableWith, quad_natDegree, h3]
  refine forall₂_congr fun u _ => forall_congr' fun M => ⟨fun h a b => h fun j hj => ?_,
    fun h a => h (a 0 (by norm_num)) (a 1 (by norm_num))⟩
  interval_cases j <;> assumption

/-- The defect of a method with two steps. -/
theorem quad_defect (b c : ℝ) (q : ℝ[X]) (h : ℝ) (f : ℕ → E → E) (u : ℕ → E) (n : ℕ) :
    multistepDefect (quad b c) q h f u n = c • u n + b • u (n + 1) + u (n + 2) -
      h • (q.coeff 0 • f n (u n) + q.coeff 1 • f (n + 1) (u (n + 1)) +
        q.coeff 2 • f (n + 2) (u (n + 2))) := by
  obtain ⟨h0, h1, h2⟩ := quad_coeff b c
  simp [multistepDefect, quad_natDegree, sum_range_succ, h0, h1, h2]

/-- The conditions of order three for a method with two steps. -/
theorem quad_order_three (b c : ℝ) (q : ℝ[X]) : HasMultistepOrder (quad b c) q 3 ↔
    c + b + 1 = 0 ∧ b + 2 = q.coeff 0 + q.coeff 1 + q.coeff 2 ∧
      b + 4 = 2 * (q.coeff 1 + 2 * q.coeff 2) ∧ b + 8 = 3 * (q.coeff 1 + 4 * q.coeff 2) := by
  obtain ⟨h0, h1, h2⟩ := quad_coeff b c
  have h3 : ∀ m : ℕ, ∑ i ∈ range ((quad b c).natDegree + 1), (quad b c).coeff i * (i : ℝ) ^ m =
      c * 0 ^ m + b + 2 ^ m := fun m => by
    simp [quad_natDegree, sum_range_succ, h0, h1, h2]
  have h4 : ∀ m : ℕ, ∑ i ∈ range ((quad b c).natDegree + 1), q.coeff i * (i : ℝ) ^ m =
      q.coeff 0 * 0 ^ m + q.coeff 1 + q.coeff 2 * 2 ^ m := fun m => by
    simp [quad_natDegree, sum_range_succ]
  simp only [HasMultistepOrder, h3, h4]
  constructor
  · intro h
    have a0 := h 0 (by norm_num)
    have a1 := h 1 (by norm_num)
    have a2 := h 2 (by norm_num)
    have a3 := h 3 (by norm_num)
    norm_num at a0 a1 a2 a3
    refine ⟨a0, a1, ?_, ?_⟩ <;> linarith
  · rintro ⟨a0, a1, a2, a3⟩ m hm
    interval_cases m <;> norm_num <;> linarith

/-! ### Backward differentiation of order two -/

/-- **The formula `BDF2` is zero-stable with constant two**: the roots are `1` and `1 / 3`. -/
theorem bdf_zeroStable : IsZeroStableWith (quad (-4 / 3) (1 / 3)) 2 := by
  refine (quad_zeroStable_iff _ _ _).mpr fun u hu M h0 h1 n => ?_
  have h2 : ∀ n, u (n + 1) - u n = (1 / 3) ^ n * (u 1 - u 0) := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [hu n, pow_succ]; linarith
  have h3 : ∀ n, u n = u 0 + 3 / 2 * (1 - (1 / 3) ^ n) * (u 1 - u 0) := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ]; linarith [h2 n]
  have h4 : (0 : ℝ) < (1 / 3) ^ n := by positivity
  have h5 : ((1 : ℝ) / 3) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  rw [h3, abs_le]
  generalize ((1 : ℝ) / 3) ^ n = r at *
  obtain ⟨a1, a2⟩ := abs_le.mp h0
  obtain ⟨a3, a4⟩ := abs_le.mp h1
  constructor <;> nlinarith

/-- The constant two is the best one: from `-1` and `1` the solution tends to `2`. -/
theorem bdf_constant {S : ℝ} (hS : IsZeroStableWith (quad (-4 / 3) (1 / 3)) S) : 2 ≤ S := by
  have h1 := (quad_zeroStable_iff _ _ _).mp hS (fun n => 2 - 3 * (1 / 3) ^ n)
    (fun n => by rw [pow_succ, pow_succ]; ring) 1 (by norm_num) (by norm_num)
  have h2 : Tendsto (fun n : ℕ => (2 : ℝ) - 3 * (1 / 3) ^ n) atTop (𝓝 (2 - 3 * 0)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul 3).const_sub 2
  rw [mul_zero, sub_zero] at h2
  exact le_of_tendsto' h2 fun n => (le_abs_self _).trans ((h1 n).trans_eq (mul_one S))

/-- It has order two and not three. -/
theorem bdf_order : HasMultistepOrder (quad (-4 / 3) (1 / 3)) (C (2 / 3) * X ^ 2) (1 + 1) ∧
    ¬ HasMultistepOrder (quad (-4 / 3) (1 / 3)) (C (2 / 3) * X ^ 2) 3 := by
  refine ⟨fun m hm => ?_, fun h => ?_⟩
  · obtain ⟨h0, h1, h2⟩ := quad_coeff (-4 / 3) (1 / 3)
    rw [quad_natDegree]
    interval_cases m <;> simp only [sum_range_succ, h0, h1, h2] <;> norm_num [coeff_X_pow]
  · have h1 := ((quad_order_three _ _ _).mp h).2.2.2
    norm_num [coeff_X_pow] at h1

/-- **Error of `BDF2` for `y' = a y`**, with exact starting values: `g` is the solution with its
derivatives up to the second one. -/
theorem bdf_error {a h M : ℝ} {N : ℕ} {g : ℕ → ℝ → ℝ} {u : ℕ → ℝ} (hh : 0 ≤ h) (hM : 0 ≤ M)
    (ha : h * |a| ≤ 3 / 8) (hg : ∀ j t, HasDerivAt (g j) (g (j + 1) t) t)
    (hg1 : ∀ t, g 1 t = a * g 0 t) (hgM : ∀ s t, |g 2 s - g 2 t| ≤ M * |s - t|)
    (hu : ∀ n, 1 / 3 * u n - 4 / 3 * u (n + 1) + u (n + 2) = h * (2 / 3 * (a * u (n + 2))))
    (h0 : u 0 = g 0 0) (h1 : u 1 = g 0 h) : ∀ n < 2 + N, |g 0 (n * h) - u n| ≤
      2 * (N * h * (M * h ^ 2 * (26 / 9)) / (1 / 2)) * Real.exp (N * h * (8 / 3 * |a|)) := by
  obtain ⟨c0, c1, c2⟩ := quad_coeff (-4 / 3) (1 / 3)
  have hq : ∀ i, (C (2 / 3) * X ^ 2 : ℝ[X]).coeff i = if i = 2 then 2 / 3 else 0 := fun i => by
    simp [coeff_X_pow]
  have hκ : (1 : ℝ) / 2 ≤ 1 - h * |a| * 2 * |(C (2 / 3) * X ^ 2 : ℝ[X]).coeff 2| := by
    rw [hq, ite_eq_left rfl, show |(2 / 3 : ℝ)| = 2 / 3 by norm_num]
    linarith
  intro n hn
  have h2 := bdf_zeroStable.convergence (quad_monic _ _) (by rw [quad_natDegree]; norm_num)
    bdf_order.1 (f := fun _ v => a * v) (g := g) (u := u) (t₀ := 0) (h := h) (Λ := |a|) (M := M)
    (e₀ := 0) (N := N) hh (abs_nonneg a) hM (fun t v w => by rw [← mul_sub, norm_mul]; rfl) rfl
    (by rw [quad_natDegree]; linarith) (fun s _ => hg1 s) (fun j _ s _ => (hg j s).hasDerivWithinAt)
    (fun s _ t _ => hgM s t) (fun n _ => by
      rw [quad_defect, hq, hq, hq]
      simp only [smul_eq_mul]
      norm_num
      linarith [hu n])
    (fun j hj => by
      rw [quad_natDegree] at hj
      interval_cases j
      · simp [h0]
      · simp [h1]) n (by rw [quad_natDegree]; exact hn)
  rw [quad_natDegree] at h2
  have e1 : ∑ i ∈ range (2 + 1), (|(quad (-4 / 3) (1 / 3)).coeff i| * (i : ℝ) ^ (1 + 2) /
      (1 + 2).factorial + |(C (2 / 3) * X ^ 2 : ℝ[X]).coeff i| * (i : ℝ) ^ (1 + 1) /
        (1 + 1).factorial) = 26 / 9 := by
    simp only [sum_range_succ, c0, c1, c2, hq]
    norm_num [Nat.factorial]
  have e2 : ∑ i ∈ range (2 + 1), |(C (2 / 3) * X ^ 2 : ℝ[X]).coeff i| = 2 / 3 := by
    simp only [sum_range_succ, hq]
    norm_num
  rw [e1, e2, zero_add, zero_add] at h2
  refine h2.trans ?_
  have h3 : |a| * 2 * (2 / 3) / (1 - h * |a| * 2 * |(C (2 / 3) * X ^ 2 : ℝ[X]).coeff 2|) ≤
      8 / 3 * |a| := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [abs_nonneg a]
  gcongr

/-! ### The midpoint rule -/

/-- The polynomials of the midpoint rule `u (n + 2) = u n + 2 h f (n + 1)`: order two. -/
theorem midpoint_order : HasMultistepOrder (quad 0 (-1)) (C 2 * X) (1 + 1) := by
  obtain ⟨h0, h1, h2⟩ := quad_coeff 0 (-1)
  intro m hm
  rw [quad_natDegree]
  interval_cases m <;> simp only [sum_range_succ, h0, h1, h2] <;> norm_num [coeff_X]

/-- It is zero-stable with constant one: the solutions have period two. -/
theorem midpoint_zeroStable : IsZeroStableWith (quad 0 (-1)) 1 := by
  refine (quad_zeroStable_iff _ _ _).mpr fun u hu M h0 h1 n => ?_
  rw [one_mul]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => exact h0
    | 1 => exact h1
    | n + 2 =>
      rw [hu n, show -0 * u (n + 1) - -1 * u n = u n by ring]
      exact ih n (by omega)

/-- The coefficients in the bound of the local error of the midpoint rule. -/
theorem midpoint_constant : ∑ i ∈ range (2 + 1), (|(quad 0 (-1)).coeff i| * (i : ℝ) ^ (1 + 2) /
    (1 + 2).factorial + |(C 2 * X : ℝ[X]).coeff i| * (i : ℝ) ^ (1 + 1) / (1 + 1).factorial) =
      7 / 3 := by
  obtain ⟨h0, h1, h2⟩ := quad_coeff 0 (-1)
  simp only [sum_range_succ, h0, h1, h2]
  norm_num [Nat.factorial, coeff_X]

/-- **Local error of the midpoint rule for `t ^ 3`**: it is `2 h ^ 3`, and the bound is
`14 h ^ 3`. -/
theorem midpoint_cube {t h : ℝ} (hh : 0 ≤ h) :
    |(t + 2 * h) ^ 3 - t ^ 3 - h * (2 * (3 * (t + h) ^ 2))| ≤ 6 * h ^ 3 * (7 / 3) := by
  have h1 := midpoint_order.norm_sub_le (t := t) (M := 6) hh
    (g := fun j t => if j = 0 then t ^ 3 else if j = 1 then 3 * t ^ 2 else 6 * t)
    (fun j hj s _ => by
      interval_cases j
      · simpa using (hasDerivAt_pow 3 s).hasDerivWithinAt
      · exact (((hasDerivAt_pow 2 s).const_mul 3).congr_deriv (by norm_num; ring)).hasDerivWithinAt)
    (fun s hs => by
      norm_num
      rw [← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.mpr hs.1)]
      norm_num)
  obtain ⟨c0, c1, c2⟩ := quad_coeff 0 (-1)
  rw [quad_natDegree, midpoint_constant] at h1
  refine le_of_eq_of_le ?_ h1
  simp only [sum_range_succ, c0, c1, c2, Real.norm_eq_abs, smul_eq_mul]
  congr 1
  norm_num [coeff_X]
  ring

/-- **Error of the midpoint rule for `y' = a y`** with exact starting values, for every step
size. -/
theorem midpoint_error {a h M : ℝ} {N : ℕ} {g : ℕ → ℝ → ℝ} {u : ℕ → ℝ} (hh : 0 ≤ h) (hM : 0 ≤ M)
    (hg : ∀ j t, HasDerivAt (g j) (g (j + 1) t) t) (hg1 : ∀ t, g 1 t = a * g 0 t)
    (hgM : ∀ s t, |g 2 s - g 2 t| ≤ M * |s - t|)
    (hu : ∀ n, u (n + 2) = u n + h * (2 * (a * u (n + 1)))) (h0 : u 0 = g 0 0) (h1 : u 1 = g 0 h) :
    ∀ n < 2 + N, |g 0 (n * h) - u n| ≤
      N * h * (M * h ^ 2 * (7 / 3)) * Real.exp (N * h * (2 * |a|)) := by
  have hq : ∀ i, (C 2 * X : ℝ[X]).coeff i = if i = 1 then 2 else 0 := fun i => by
    rcases eq_or_ne i 1 with rfl | h
    · simp
    · rw [coeff_C_mul, coeff_X_of_ne_one h, mul_zero, ite_eq_right h]
  intro n hn
  have h2 := midpoint_zeroStable.convergence (quad_monic _ _) (by rw [quad_natDegree]; norm_num)
    midpoint_order (f := fun _ v => a * v) (g := g) (u := u) (t₀ := 0) (h := h) (Λ := |a|) (M := M)
    (e₀ := 0) (N := N) (κ := 1) hh (abs_nonneg a) hM
    (fun t v w => by rw [← mul_sub, norm_mul]; rfl) (by rw [quad_natDegree, hq]; simp) one_pos
    (fun s _ => hg1 s) (fun j _ s _ => (hg j s).hasDerivWithinAt) (fun s _ t _ => hgM s t)
    (fun n _ => by
      rw [quad_defect, hq, hq, hq, hu n]
      simp only [smul_eq_mul]
      norm_num)
    (fun j hj => by
      rw [quad_natDegree] at hj
      interval_cases j
      · simp [h0]
      · simp [h1]) n (by rw [quad_natDegree]; exact hn)
  have e2 : ∑ i ∈ range (2 + 1), |(C 2 * X : ℝ[X]).coeff i| = 2 := by
    simp only [sum_range_succ, hq]
    norm_num
  rw [quad_natDegree, midpoint_constant, e2, zero_add, zero_add, one_mul, div_one, div_one, mul_one,
    mul_comm |a|] at h2
  exact h2

/-- The trapezoidal rule `p = X - 1`, `q = (X + 1) / 2` is consistent; with `q = X + 1` it is
not. -/
theorem trapezoid_consistent : HasMultistepOrder (X - C 1) (C (1 / 2) * (X + C 1)) 1 ∧
    ¬ HasMultistepOrder (X - C 1) (X + C 1) 1 := by
  have h1 : (X - C 1 : ℝ[X]).natDegree = 1 := natDegree_X_sub_C 1
  rw [hasMultistepOrder_one_iff (by rw [h1]; compute_degree!),
    hasMultistepOrder_one_iff (by rw [h1]; compute_degree!)]
  norm_num

/-! ### Convergence -/

/-- **The method of Adams and Bashforth with two steps is convergent.** -/
theorem adams_convergent :
    IsConvergentMultistep (X ^ (1 + 1) - X ^ 1) (C (3 / 2) * X - C (1 / 2)) := by
  have hdeg : (X ^ (1 + 1) - X ^ 1 : ℝ[X]).natDegree = 2 := by compute_degree!
  have hp : (X ^ (1 + 1) - X ^ 1 : ℝ[X]).Monic := by monicity!
  refine (isConvergentMultistep_iff hp (by rw [hdeg]; norm_num)).mpr
    ⟨(isZeroStable_map_iff hp).mpr ⟨1, isZeroStableWith_adams 1⟩,
      (hasMultistepOrder_one_iff ?_).mpr ⟨by simp, ?_⟩⟩
  · rw [hdeg]
    compute_degree!
  · norm_num [derivative_X_pow]

/-- The formula `BDF2` is convergent. -/
theorem bdf_convergent : IsConvergentMultistep (quad (-4 / 3) (1 / 3)) (C (2 / 3) * X ^ 2) :=
  (isConvergentMultistep_iff (quad_monic _ _) (by rw [quad_natDegree]; norm_num)).mpr
    ⟨(isZeroStable_map_iff (quad_monic _ _)).mpr ⟨2, bdf_zeroStable⟩,
      fun m hm => bdf_order.1 m (by omega)⟩

/-- **The explicit method of order three with two steps does not converge**: `(-5) ^ n` solves the
homogeneous equation. -/
theorem order_three_not_convergent : HasMultistepOrder (quad 4 (-5)) (C 4 * X + C 2) 3 ∧
    ¬ IsConvergentMultistep (quad 4 (-5)) (C 4 * X + C 2) := by
  refine ⟨(quad_order_three _ _ _).mpr ?_, fun h => ?_⟩
  · norm_num [coeff_X, coeff_C]
  · obtain ⟨c0, c1, c2⟩ := quad_coeff 4 (-5)
    obtain ⟨C, hC⟩ := h.exists_bound (w := fun n => (-5) ^ n) fun n => by
      rw [quad_natDegree, sum_range_succ, sum_range_succ, sum_range_one, c0, c1, c2]
      ring
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C (by norm_num : (1 : ℝ) < 5)
    have h1 := hC n
    rw [abs_pow, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 5)] at h1
    exact hn.not_ge h1

/-- **A zero-stable method which is not consistent does not converge**: `u (n + 2) = u (n + 1)` for
every equation. -/
theorem not_consistent_not_convergent : ¬ IsConvergentMultistep (quad (-1) 0) 0 := fun h => by
  have h1 := ((isConvergentMultistep_iff (quad_monic _ _)
    (by rw [quad_natDegree]; norm_num)).mp h).2 1 le_rfl
  obtain ⟨c0, c1, c2⟩ := quad_coeff (-1) 0
  rw [quad_natDegree] at h1
  simp only [sum_range_succ, c0, c1, c2] at h1
  norm_num at h1

/-! ### Taylor -/

/-- **Alternating sums for the exponential**, with the remainder of any order. -/
theorem exp_neg_taylor (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    |Real.exp (-t) - ∑ j ∈ range (n + 1), (-t) ^ j / j.factorial| ≤
      t ^ (n + 1) / (n + 1).factorial := by
  have hd : ∀ (c t : ℝ), HasDerivAt (fun t => c * Real.exp (-t)) (-c * Real.exp (-t)) t :=
    fun c t => (((hasDerivAt_neg t).exp).const_mul c).congr_deriv (by ring)
  have h := norm_sub_taylorSum_le (g := fun j t => (-1) ^ j * Real.exp (-t)) (a := 0) (b := t)
    (L := 1) (n := n)
    (fun j _ s _ => ((hd ((-1) ^ j) s).congr_deriv (by rw [pow_succ]; ring)).hasDerivWithinAt)
    (fun s hs => ?_) t (right_mem_Icc.mpr ht)
  · have h1 : ∀ j : ℕ, ((t - 0) ^ j / j.factorial) • ((-1) ^ j * Real.exp (-0)) =
        (-t) ^ j / j.factorial := fun j => by
      rw [neg_zero, Real.exp_zero, smul_eq_mul, neg_pow t]
      ring
    rw [Finset.sum_congr rfl fun j _ => h1 j] at h
    simpa using h
  · rw [← mul_sub, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, one_mul, neg_zero,
      Real.exp_zero, Real.norm_eq_abs, abs_sub_comm, sub_zero, abs_of_nonneg]
    · linarith [Real.add_one_le_exp (-s)]
    · linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs.1)]

/-- The remainder is attained for `t ^ 3`. -/
theorem taylor_cube {t : ℝ} (ht : 0 ≤ t) : |t ^ 3| ≤ 6 * t ^ 3 / 6 := by
  have h := norm_sub_taylorSum_le (a := 0) (b := t) (L := 6) (n := 2)
    (g := fun j t => if j = 0 then t ^ 3 else if j = 1 then 3 * t ^ 2 else 6 * t)
    (fun j hj s _ => by
      interval_cases j
      · simpa using (hasDerivAt_pow 3 s).hasDerivWithinAt
      · exact (((hasDerivAt_pow 2 s).const_mul 3).congr_deriv (by norm_num; ring)).hasDerivWithinAt)
    (fun s hs => by simp [abs_of_nonneg hs.1]) t (right_mem_Icc.mpr ht)
  simpa [sum_range_succ, Nat.factorial] using h

end NumericalAnalysis.Test
