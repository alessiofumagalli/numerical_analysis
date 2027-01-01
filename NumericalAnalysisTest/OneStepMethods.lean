/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.ODE.Heun
public import NumericalAnalysis.ODE.OneStep
public import NumericalAnalysis.ODE.RungeKutta
public import NumericalAnalysis.ODE.ThetaMethod
public import NumericalAnalysis.ODE.ThetaTruncation

/-!
# One-step methods with numbers

The equations `y' = y` and `y' = p t`. For the second one the method is a quadrature rule and the
constants of the local errors are attained.
-/

@[expose] public section

open Finset Polynomial

namespace NumericalAnalysis.Test

/-! ### Euler -/

/-- The exponential is Lipschitz on `[0, 1]` with constant `e`. -/
theorem abs_exp_sub_exp_le {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖Real.exp t - Real.exp s‖ ≤ Real.exp 1 * |t - s| := by
  refine (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) (fun x hx => ?_) hs ht
  rw [Real.norm_of_nonneg (Real.exp_pos x).le]
  exact Real.exp_le_exp.2 hx.2

/-- **The number `e` as the limit of `(1 + 1 / N) ^ N`**, with the error of the method of Euler. -/
theorem euler_exp {N : ℕ} (hN : 0 < N) :
    ‖Real.exp 1 - (1 + 1 / N) ^ N‖ ≤ Real.exp 1 ^ 2 / (2 * N) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : (N : ℝ) * (1 / N) = 1 := by field_simp
  have h := euler_norm_sub_le (f := fun _ v => v) (y := Real.exp) (t₀ := 0) (h := 1 / N) (Λ := 1)
    (M := Real.exp 1) (u := fun n => (1 + 1 / N : ℝ) ^ n) (N := N) (by positivity) zero_le_one
    (Real.exp_pos 1).le (fun _ v w => by rw [one_mul]) (fun t _ => Real.hasDerivAt_exp t)
    (fun s hs t ht => by
      rw [zero_add, h1] at hs ht
      exact abs_exp_sub_exp_le hs ht) (by simp) (fun n _ => by rw [smul_eq_mul]; ring) N le_rfl
  rw [zero_add, h1] at h
  exact h.trans_eq (by rw [one_mul, one_mul]; field_simp)

/-- **The bound is attained** for `y' = 2 t`: the error of `n ^ 2 h ^ 2` is `n h ^ 2`. -/
theorem euler_sq {h : ℝ} (hh : 0 < h) (n : ℕ) :
    let u : ℕ → ℝ := fun n => n * (n - 1) * h ^ 2
    ‖(0 + n * h) ^ 2 - u n‖ ≤ n * h * (2 / 2 * h) * Real.exp (n * h * 0) ∧
      ‖(0 + n * h) ^ 2 - u n‖ = n * h * (2 / 2 * h) * Real.exp (n * h * 0) := by
  intro u
  constructor
  · refine euler_norm_sub_le (f := fun t _ => 2 * t) (y := fun t => t ^ 2) (t₀ := 0) hh le_rfl
      zero_le_two (N := n) (fun _ v w => by simp) (fun t _ => by simpa using hasDerivAt_pow 2 t)
      (fun s _ t _ => ?_) (by simp [u]) (fun k _ => ?_) n le_rfl
    · rw [← mul_sub, norm_mul, Real.norm_ofNat, Real.norm_eq_abs]
    · simp only [u, smul_eq_mul]
      push_cast
      ring
  · rw [show (0 + n * h) ^ 2 - u n = n * h ^ 2 by simp only [u]; ring,
      Real.norm_of_nonneg (by positivity), mul_zero, Real.exp_zero]
    ring

/-! ### Heun -/

/-- The increment of the method for `y' = y`. -/
theorem heunIncrement_exp (h t v : ℝ) :
    v + h • heunIncrement (fun _ v => v) h t v = (1 + h + h ^ 2 / 2) * v := by
  simp only [heunIncrement, smul_eq_mul]
  ring

/-- For a function of the time only it is the rule of the trapezoids. -/
theorem heunIncrement_trapezoid (g : ℝ → ℝ) (h t v : ℝ) :
    h • heunIncrement (fun t _ => g t) h t v = h / 2 * (g t + g (t + h)) := by
  simp only [heunIncrement, smul_eq_mul]
  ring

/-- **The second order** for the number `e`. -/
theorem heun_exp {N : ℕ} (hN : 0 < N) :
    ‖Real.exp 1 - (1 + 1 / N + (1 / N) ^ 2 / 2) ^ N‖ ≤
      Real.exp 1 / 3 * (1 / N) ^ 2 * Real.exp (1 + 1 / (2 * N)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : (N : ℝ) * (1 / N) = 1 := by field_simp
  have h := heun_norm_sub_le (f := fun _ v => v) (y := Real.exp) (y₂ := Real.exp) (t₀ := 0)
    (h := 1 / N) (Λ := 1) (M := Real.exp 1) (M₂ := Real.exp 1)
    (u := fun n => (1 + 1 / N + (1 / N) ^ 2 / 2 : ℝ) ^ n) (N := N) (by positivity) zero_le_one
    (Real.exp_pos 1).le (Real.exp_pos 1).le (fun _ v w => by rw [one_mul])
    (fun t _ => Real.hasDerivAt_exp t) (fun t _ => Real.hasDerivAt_exp t)
    (fun t ht => by
      rw [zero_add, h1] at ht
      rw [Real.norm_of_nonneg (Real.exp_pos t).le]
      exact Real.exp_le_exp.2 ht.2)
    (fun s hs t ht => by
      rw [zero_add, h1] at hs ht
      exact abs_exp_sub_exp_le hs ht) (by simp)
    (fun n _ => by rw [heunIncrement_exp, pow_succ, mul_comm]) N le_rfl
  rw [zero_add, h1] at h
  refine h.trans_eq ?_
  rw [show 1 * (1 * (1 + 1 / N * 1 / 2)) = (1 + 1 / (2 * N) : ℝ) by field_simp]
  ring

/-- **The constant `1 / 12` is attained** for `y' = 3 t ^ 2`, where the method is the rule of the
trapezoids. -/
theorem heun_cubic {h : ℝ} (hh : 0 < h) (n : ℕ) :
    let u : ℕ → ℝ := fun n => (n * h) ^ 3 + n * h ^ 3 / 2
    ‖(0 + n * h) ^ 3 - u n‖ ≤ n * h * (6 / 12 * h ^ 2) ∧
      ‖(0 + n * h) ^ 3 - u n‖ = n * h * (6 / 12 * h ^ 2) := by
  intro u
  constructor
  · refine (heun_norm_sub_le (f := fun t _ => 3 * t ^ 2) (y := fun t => t ^ 3)
      (y₂ := fun t => 6 * t) (M₂ := 6 * (n * h)) (M := 6) (t₀ := 0) hh le_rfl (by norm_num)
      (by positivity) (N := n) (fun _ v w => by simp)
      (fun t _ => by simpa using hasDerivAt_pow 3 t) (fun t _ => ?_) (fun t ht => ?_)
      (fun s _ t _ => ?_) (by simp [u]) (fun k _ => ?_) n le_rfl).trans_eq ?_
    · exact ((hasDerivAt_pow 2 t).const_mul 3).congr_deriv (by norm_num; ring)
    · rw [zero_add] at ht
      rw [norm_mul, Real.norm_ofNat, Real.norm_of_nonneg ht.1]
      linarith [ht.2]
    · rw [← mul_sub, norm_mul, Real.norm_ofNat, Real.norm_eq_abs]
    · rw [heunIncrement_trapezoid]
      simp only [u]
      push_cast
      ring
    · rw [show n * h * (0 * (1 + h * 0 / 2)) = 0 by ring, Real.exp_zero]
      ring
  · rw [show (0 + n * h) ^ 3 - u n = -(n * h ^ 3 / 2) by simp only [u]; ring, norm_neg,
      Real.norm_of_nonneg (by positivity)]
    ring

/-! ### Runge-Kutta methods -/

/-- The coefficients of the classical method of order four. -/
noncomputable def rk4A (i j : ℕ) : ℝ :=
  if i = 1 ∧ j = 0 ∨ i = 2 ∧ j = 1 then 1 / 2 else if i = 3 ∧ j = 2 then 1 else 0

/-- The weights of the classical method of order four. -/
noncomputable def rk4B (i : ℕ) : ℝ := if i = 0 ∨ i = 3 then 1 / 6 else 1 / 3

/-- The coefficients of Heun's method. -/
noncomputable def heunA (i j : ℕ) : ℝ := if i = 1 ∧ j = 0 then 1 else 0

/-- A stage from the previous ones. -/
theorem rkStage_eq (a : ℕ → ℕ → ℝ) (c : ℕ → ℝ) (f : ℝ → ℝ → ℝ) (h t v : ℝ) (i : ℕ) :
    rkStage a c f h t v i =
      f (t + c i * h) (v + h • ∑ j ∈ range i, a i j • rkStage a c f h t v j) := by
  rw [rkStage, Fin.sum_univ_eq_sum_range (fun j => a i j • rkStage a c f h t v j) i]

theorem rkLip_eq (a : ℕ → ℕ → ℝ) (h Λ : ℝ) (i : ℕ) :
    rkLip a h Λ i = Λ * (1 + h * ∑ j ∈ range i, |a i j| * rkLip a h Λ j) := by
  rw [rkLip, Fin.sum_univ_eq_sum_range (fun j => |a i j| * rkLip a h Λ j) i]

theorem rkStagePoly_eq (a : ℕ → ℕ → ℝ) (i : ℕ) :
    rkStagePoly a i = 1 + X * ∑ j ∈ range i, C (a i j : ℂ) * rkStagePoly a j := by
  rw [rkStagePoly, Fin.sum_univ_eq_sum_range (fun j => C (a i j : ℂ) * rkStagePoly a j) i]

/-- **Heun's method is a method of Runge and Kutta** with two stages. -/
theorem rkIncrement_heun (f : ℝ → ℝ → ℝ) (h t v : ℝ) :
    rkIncrement heunA (fun _ => 1 / 2) (fun i => i) 2 f h t v = heunIncrement f h t v := by
  have h0 : rkStage heunA (fun i => i) f h t v 0 = f t v := by rw [rkStage_eq]; simp
  have h1 : rkStage heunA (fun i => i) f h t v 1 = f (t + h) (v + h * f t v) := by
    rw [rkStage_eq, sum_range_one, h0]
    simp [heunA]
  rw [rkIncrement, sum_range_succ, sum_range_one, h0, h1, heunIncrement, smul_add, smul_eq_mul h]

/-- The first two stages for `y' = y`. -/
theorem rkStage_numbers : rkStage heunA (fun i => i) (fun _ v => v) (1 / 2) 0 (4 : ℝ) 0 = 4 ∧
    rkStage heunA (fun i => i) (fun _ v => v) (1 / 2) 0 (4 : ℝ) 1 = 6 := by
  have h0 : rkStage heunA (fun i => i) (fun _ v => v) (1 / 2) 0 (4 : ℝ) 0 = 4 := by
    rw [rkStage_eq]; simp
  refine ⟨h0, ?_⟩
  rw [rkStage_eq, sum_range_one, h0]
  norm_num [heunA]

/-- The stages of the method of order four for the equation `y' = t`: the values of the time. -/
theorem rkStage_time (h t v : ℝ) (i : ℕ) :
    rkStage rk4A (fun i => i / 2) (fun t _ => t) h t v i = t + i / 2 * h := by
  rw [rkStage]

/-- The Lipschitz constants of the stages. -/
theorem rkLip_heun (h Λ : ℝ) : rkLip heunA h Λ 0 = Λ ∧ rkLip heunA h Λ 1 = Λ * (1 + h * Λ) := by
  have h0 : rkLip heunA h Λ 0 = Λ := by rw [rkLip_eq]; simp
  refine ⟨h0, ?_⟩
  rw [rkLip_eq, sum_range_one, h0]
  simp [heunA]

theorem rkLip_rk4 : rkLip rk4A 1 1 0 = 1 ∧ rkLip rk4A 1 1 1 = 3 / 2 ∧
    rkLip rk4A 1 1 2 = 7 / 4 ∧ rkLip rk4A 1 1 3 = 11 / 4 := by
  have h0 : rkLip rk4A 1 1 0 = 1 := by rw [rkLip_eq]; simp
  have h1 : rkLip rk4A 1 1 1 = 3 / 2 := by
    rw [rkLip_eq, sum_range_one, h0]
    norm_num [rk4A, abs_of_pos]
  have h2 : rkLip rk4A 1 1 2 = 7 / 4 := by
    rw [rkLip_eq, sum_range_succ, sum_range_one, h1]
    norm_num [rk4A, abs_of_pos]
  refine ⟨h0, h1, h2, ?_⟩
  rw [rkLip_eq, sum_range_succ, sum_range_succ, sum_range_one, h2]
  norm_num [rk4A, abs_of_pos]

/-- **The Lipschitz constant of Heun's method**, the one of the direct estimate. -/
theorem rkIncrement_heun_sub_le {h : ℝ} (hh : 0 ≤ h) (t v w : ℝ) :
    ‖rkIncrement heunA (fun _ => 1 / 2) (fun i => i) 2 (fun _ v => v) h t v -
      rkIncrement heunA (fun _ => 1 / 2) (fun i => i) 2 (fun _ v => v) h t w‖ ≤
        (1 + h / 2) * ‖v - w‖ := by
  refine (norm_rkIncrement_sub_le heunA _ _ 2 hh zero_le_one (fun _ v w => by rw [one_mul])
    t v w).trans_eq ?_
  rw [sum_range_succ, sum_range_one, (rkLip_heun h 1).1, (rkLip_heun h 1).2,
    abs_of_pos (by norm_num)]
  ring

/-- The same for the method of order four, for the steps `h ≤ 1`. -/
theorem rkIncrement_rk4_sub_le (v w : ℝ) :
    ‖rkIncrement rk4A rk4B (fun i => i / 2) 4 (fun _ v => v) 1 0 v -
      rkIncrement rk4A rk4B (fun i => i / 2) 4 (fun _ v => v) 1 0 w‖ ≤ 41 / 24 * ‖v - w‖ := by
  refine (norm_rkIncrement_sub_le rk4A _ _ 4 zero_le_one zero_le_one (fun _ v w => by rw [one_mul])
    0 v w).trans_eq ?_
  obtain ⟨h0, h1, h2, h3⟩ := rkLip_rk4
  rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_one, h0, h1, h2, h3]
  norm_num [rk4B, abs_of_pos]

theorem rkStagePoly_heun (z : ℂ) : (rkStagePoly heunA 0).eval z = 1 ∧
    (rkStagePoly heunA 1).eval z = 1 + z := by
  have h0 : rkStagePoly heunA 0 = 1 := by rw [rkStagePoly_eq]; simp
  refine ⟨by rw [h0, eval_one], ?_⟩
  rw [rkStagePoly_eq, sum_range_one, h0]
  simp [heunA]

theorem rkStagePoly_rk4 (z : ℂ) : (rkStagePoly rk4A 0).eval z = 1 ∧
    (rkStagePoly rk4A 1).eval z = 1 + z / 2 ∧
      (rkStagePoly rk4A 2).eval z = 1 + z / 2 + z ^ 2 / 4 ∧
        (rkStagePoly rk4A 3).eval z = 1 + z + z ^ 2 / 2 + z ^ 3 / 4 := by
  have h0 : (rkStagePoly rk4A 0).eval z = 1 := by rw [rkStagePoly_eq]; simp
  have h1 : (rkStagePoly rk4A 1).eval z = 1 + z / 2 := by
    rw [rkStagePoly_eq, sum_range_one]
    simp [rk4A, h0]
    ring
  have h2 : (rkStagePoly rk4A 2).eval z = 1 + z / 2 + z ^ 2 / 4 := by
    rw [rkStagePoly_eq, sum_range_succ, sum_range_one]
    simp [rk4A, h1]
    ring
  refine ⟨h0, h1, h2, ?_⟩
  rw [rkStagePoly_eq, sum_range_succ, sum_range_succ, sum_range_one]
  simp [rk4A, h2]
  ring

/-- **The stability function of Heun's method** is `1 + z + z² / 2`. -/
theorem rkPoly_heun (z : ℂ) :
    (rkPoly heunA (fun _ => 1 / 2) 2).eval z = 1 + z + z ^ 2 / 2 := by
  obtain ⟨h0, h1⟩ := rkStagePoly_heun z
  rw [rkPoly, sum_range_succ, sum_range_one]
  simp [h0, h1]
  ring

/-- **The stability function of the classical method of order four** is the polynomial of Taylor of
the exponential. -/
theorem rkPoly_rk4 (z : ℂ) :
    (rkPoly rk4A rk4B 4).eval z = 1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 := by
  obtain ⟨h0, h1, h2, h3⟩ := rkStagePoly_rk4 z
  rw [rkPoly, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_one]
  simp [rk4B, h0, h1, h2, h3]
  ring

/-- The degree is at most the number of the stages. -/
theorem natDegree_rk4 : (rkPoly rk4A rk4B 4).natDegree ≤ 4 ∧
    (rkPoly heunA (fun _ => 1 / 2) 2).natDegree ≤ 2 :=
  ⟨natDegree_rkPoly_le _ _ 4, natDegree_rkPoly_le _ _ 2⟩

theorem natDegree_euler (a : ℕ → ℕ → ℝ) : (rkPoly a (fun _ => 1) 1).natDegree ≤ 1 :=
  natDegree_rkPoly_le _ _ 1

/-- One step of the method of order four for the equation of the test. -/
theorem rk4_step (μ v : ℂ) : v + (1 : ℝ) • rkIncrement rk4A rk4B (fun i => i / 2) 4
    (fun _ y => μ * y) 1 0 v = (1 + μ + μ ^ 2 / 2 + μ ^ 3 / 6 + μ ^ 4 / 24) * v := by
  rw [rkIncrement_linear, rkPoly_rk4, Complex.ofReal_one, one_mul]

theorem heun_step (μ v : ℂ) : v + (2 : ℝ) • rkIncrement heunA (fun _ => 1 / 2) (fun i => i) 2
    (fun _ y => μ * y) 2 0 v = (1 + 2 * μ + 2 * μ ^ 2) * v := by
  rw [rkIncrement_linear, rkPoly_heun]
  push_cast
  ring

/-- **The explicit methods are not A-stable**: for a negative number the iteration does not
decay. -/
theorem rk4_not_stable : ∃ x : ℝ, 0 < x ∧
    1 ≤ ‖(1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 : ℂ)‖ := by
  obtain ⟨x, hx, h⟩ := exists_one_le_norm_rkPoly rk4A rk4B 4
  rw [rkPoly_rk4] at h
  exact ⟨x, hx, h.trans_eq (by congr 1; ring)⟩

/-- For Heun's method the number is two. -/
theorem heun_not_stable : (∃ x : ℝ, 0 < x ∧
    1 ≤ ‖(rkPoly heunA (fun _ => 1 / 2) 2).eval (-x : ℂ)‖) ∧
      ‖(rkPoly heunA (fun _ => 1 / 2) 2).eval (-2 : ℂ)‖ = 1 := by
  refine ⟨exists_one_le_norm_rkPoly _ _ 2, ?_⟩
  rw [rkPoly_heun]
  norm_num

/-! ### The theta method -/

/-- The explicit and the implicit method of Euler. -/
theorem thetaStability_euler (z : ℂ) :
    thetaStability 0 z = 1 + z ∧ thetaStability 1 z = 1 / (1 - z) := by
  constructor <;> simp [thetaStability]

/-- The method of Crank and Nicolson does not damp the large frequencies: at `-6` the factor is
`-1 / 2`. -/
theorem thetaStability_crankNicolson : thetaStability (1 / 2) (-6) = -(1 / 2) := by
  simp only [thetaStability]
  push_cast
  norm_num

/-- **A-stability**: it holds for the implicit method of Euler and for the one of Crank and
Nicolson. -/
theorem implicitEuler_stable {z : ℂ} (hz : z.re ≤ 0) : ‖1 / (1 - z)‖ ≤ 1 := by
  rw [← (thetaStability_euler z).2]
  exact (forall_norm_thetaStability_le_one_iff zero_le_one).2 (by norm_num) z hz

/-- It does not hold for `θ = 1 / 4`. -/
theorem not_stable_quarter : ∃ z : ℂ, z.re ≤ 0 ∧ 1 < ‖thetaStability (1 / 4) z‖ := by
  by_contra! h
  have h1 := (forall_norm_thetaStability_le_one_iff (by norm_num : (0 : ℝ) ≤ 1 / 4)).1 h
  norm_num at h1

/-- **The implicit method of Euler for `u' + 2 u = f`**, for any step. -/
theorem implicitEuler_energy {k : ℝ} (hk : 0 ≤ k) {u f : ℕ → ℝ}
    (h : ∀ n, u (n + 1) - u n + k • (2 * u (n + 1)) = k • f n) (N : ℕ) :
    ‖u N‖ ^ 2 ≤ ‖u 0‖ ^ 2 + k / 4 * ∑ n ∈ range N, ‖f n‖ ^ 2 := by
  refine (theta_energy_le (θ := 1) (α := 2) (g := fun n => 2 * u (n + 1)) (by norm_num) hk two_pos
    (fun n _ => ?_) fun n _ => h n).trans_eq (by norm_num)
  simp only [one_smul, sub_self, zero_smul, add_zero, Real.norm_eq_abs, sq_abs]
  rw [RCLike.inner_apply, conj_trivial]
  exact le_of_eq (by ring)

/-- **Crank-Nicolson without source**: the norm does not grow, for any step; with the step
`k = 2` the solution of `u' + u = 0` becomes zero after one step. -/
theorem crankNicolson_energy {k : ℝ} (hk : 0 ≤ k) {u : ℕ → ℝ}
    (h : ∀ n, u (n + 1) - u n + k • ((1 / 2) * u (n + 1) + (1 / 2) * u n) = 0) (N : ℕ) :
    ‖u N‖ ^ 2 ≤ ‖u 0‖ ^ 2 ∧ (k = 2 → u 1 = 0) := by
  constructor
  · have h1 := theta_energy_le (θ := 1 / 2) (α := 1)
      (g := fun n => (1 / 2) * u (n + 1) + (1 / 2) * u n) (f := 0) le_rfl hk one_pos (N := N)
      (fun n _ => ?_) fun n _ => by simpa using h n
    · simpa using h1
    · rw [RCLike.inner_apply, conj_trivial, one_mul, Real.norm_eq_abs, sq_abs]
      simp only [smul_eq_mul]
      exact le_of_eq (by ring)
  · rintro rfl
    have h1 := h 0
    simp only [smul_eq_mul, zero_add] at h1
    linarith

/-- **The constant `1 / 2` is attained** by `t ^ 2`, for the implicit and for the explicit
method. -/
theorem theta_rule_sq {k : ℝ} (hk : 0 ≤ k) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    ‖(0 + k) ^ 2 - (0 : ℝ) ^ 2 - k • (θ • (2 * (0 + k)) + (1 - θ) • (2 * (0 : ℝ)))‖ ≤
        2 / 2 * k ^ 2 ∧
      ‖(0 + k) ^ 2 - (0 : ℝ) ^ 2 - k • ((1 : ℝ) • (2 * (0 + k)) + (1 - 1 : ℝ) • (2 * (0 : ℝ)))‖ =
        2 / 2 * k ^ 2 := by
  constructor
  · refine norm_sub_theta_rule_le (u := fun t => t ^ 2) (u' := fun t => 2 * t) hk hθ
      (fun t _ => by simpa using hasDerivAt_pow 2 t) fun t _ r _ => ?_
    rw [← mul_sub, norm_mul, Real.norm_ofNat, Real.norm_eq_abs]
  · simp only [smul_eq_mul]
    rw [show (0 + k) ^ 2 - (0 : ℝ) ^ 2 - k * (1 * (2 * (0 + k)) + (1 - 1) * (2 * 0)) = -k ^ 2 by
      ring, norm_neg, Real.norm_of_nonneg (sq_nonneg k)]
    ring

/-- The same rule for the sine. -/
theorem theta_rule_sin (s : ℝ) {k θ : ℝ} (hk : 0 ≤ k) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    ‖Real.sin (s + k) - Real.sin s - k • (θ • Real.cos (s + k) + (1 - θ) • Real.cos s)‖ ≤
      1 / 2 * k ^ 2 :=
  norm_sub_theta_rule_le hk hθ (fun t _ => Real.hasDerivAt_sin t) fun t _ r _ => by
    rw [one_mul]
    exact Real.abs_cos_sub_cos_le r t

/-- **The constant `1 / 12` is attained** by `t ^ 3`. -/
theorem trapezoidal_rule_cubic {k : ℝ} (hk : 0 ≤ k) :
    ‖(0 + k) ^ 3 - (0 : ℝ) ^ 3 - k • ((1 / 2 : ℝ) • (3 * (0 + k) ^ 2) +
        (1 - 1 / 2 : ℝ) • (3 * (0 : ℝ) ^ 2))‖ ≤ 6 / 12 * k ^ 3 ∧
      ‖(0 + k) ^ 3 - (0 : ℝ) ^ 3 - k • ((1 / 2 : ℝ) • (3 * (0 + k) ^ 2) +
        (1 - 1 / 2 : ℝ) • (3 * (0 : ℝ) ^ 2))‖ = 6 / 12 * k ^ 3 := by
  constructor
  · refine norm_sub_trapezoidal_rule_le (u := fun t => t ^ 3) (u' := fun t => 3 * t ^ 2)
      (u'' := fun t => 6 * t) hk (fun t _ => by simpa using hasDerivAt_pow 3 t)
      (fun t _ => ((hasDerivAt_pow 2 t).const_mul 3).congr_deriv (by norm_num; ring))
      (by fun_prop) fun t _ r _ => ?_
    rw [← mul_sub, norm_mul, Real.norm_ofNat, Real.norm_eq_abs]
  · simp only [smul_eq_mul]
    rw [show (0 + k) ^ 3 - (0 : ℝ) ^ 3 - k * (1 / 2 * (3 * (0 + k) ^ 2) +
      (1 - 1 / 2) * (3 * 0 ^ 2)) = -(k ^ 3 / 2) by ring, norm_neg,
        Real.norm_of_nonneg (by positivity)]
    ring

theorem trapezoidal_rule_sin (s : ℝ) {k : ℝ} (hk : 0 ≤ k) :
    ‖Real.sin (s + k) - Real.sin s - k • ((1 / 2 : ℝ) • Real.cos (s + k) +
      (1 - 1 / 2 : ℝ) • Real.cos s)‖ ≤ 1 / 12 * k ^ 3 :=
  norm_sub_trapezoidal_rule_le hk (fun t _ => Real.hasDerivAt_sin t)
    (fun t _ => Real.hasDerivAt_cos t) (by fun_prop) fun t _ r _ => by
      rw [one_mul, ← neg_sub_neg, norm_sub_rev, neg_sub_neg, norm_sub_rev, ← norm_neg]
      refine (le_of_eq ?_).trans (Real.abs_sin_sub_sin_le r t)
      rw [Real.norm_eq_abs]
      congr 1
      ring

end NumericalAnalysis.Test
