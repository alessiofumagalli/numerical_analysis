/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.ODE.AdamsBashforth
public import NumericalAnalysis.ODE.Leapfrog
public import NumericalAnalysis.ODE.ZeroStability
public import NumericalAnalysisTest.Plane

/-!
# Multistep methods and the leapfrog scheme with numbers
-/

@[expose] public section

open Finset Polynomial
open scoped InnerProductSpace

namespace NumericalAnalysis.Test

/-! ### Adams and Bashforth -/

/-- **The constant `5 / 12` is attained** for `y' = 3 t ^ 2`, from exact initial values. -/
theorem adamsBashforth_cubic {h : ℝ} (hh : 0 ≤ h) (n : ℕ) :
    let u : ℕ → ℝ := fun n => if n = 0 then 0 else (n * h) ^ 3 - (n - 1) * (5 / 2 * h ^ 3)
    ‖(0 + (n + 1 : ℕ) * h) ^ 3 - u (n + 1)‖ ≤ n * h * (5 / 12 * 6 * h ^ 2) ∧
      ‖(0 + (n + 1 : ℕ) * h) ^ 3 - u (n + 1)‖ = n * h * (5 / 12 * 6 * h ^ 2) := by
  intro u
  have hu1 (k : ℕ) : u (k + 1) = ((k + 1 : ℕ) * h) ^ 3 - k * (5 / 2 * h ^ 3) := by
    simp only [u, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
    push_cast
    ring
  constructor
  · refine (adamsBashforth_norm_sub_le (f := fun t _ => 3 * t ^ 2) (y := fun t => t ^ 3)
      (y₂ := fun t => 6 * t) (M := 6) (e₀ := 0) (t₀ := 0) hh le_rfl (by norm_num) (N := n)
      (fun _ v w => by simp) (fun t _ => by simpa using hasDerivAt_pow 3 t) (fun t _ => ?_)
      (fun s _ t _ => ?_) (fun k _ => ?_) (by simp [u]) (by rw [hu1]; simp) n le_rfl).trans_eq ?_
    · exact ((hasDerivAt_pow 2 t).const_mul 3).congr_deriv (by norm_num; ring)
    · rw [← mul_sub, norm_mul, Real.norm_ofNat, Real.norm_eq_abs]
    · rw [hu1, hu1]
      simp only [smul_eq_mul]
      push_cast
      ring
    · rw [show n * h * (2 * 0) = 0 by ring, Real.exp_zero]
      ring
  · rw [hu1, show (0 + (n + 1 : ℕ) * h) ^ 3 - (((n + 1 : ℕ) * h) ^ 3 - n * (5 / 2 * h ^ 3)) =
      n * (5 / 2 * h ^ 3) by ring, Real.norm_of_nonneg (by positivity)]
    ring

/-- The method is exact for `y' = 2 t`. -/
theorem adamsBashforth_sq {h : ℝ} (hh : 0 ≤ h) {u : ℕ → ℝ} (h0 : u 0 = 0) (h1 : u 1 = h ^ 2)
    (hu : ∀ n, u (n + 2) = u (n + 1) + h • ((3 / 2 : ℝ) • (2 * ((n + 1 : ℕ) * h)) -
      (1 / 2 : ℝ) • (2 * (n * h)))) (n : ℕ) : u (n + 1) = ((n + 1 : ℕ) * h) ^ 2 := by
  have h2 := adamsBashforth_norm_sub_le (f := fun t _ => 2 * t) (y := fun t => t ^ 2)
    (y₂ := fun _ => 2) (M := 0) (e₀ := 0) (t₀ := 0) (u := u) hh le_rfl le_rfl (N := n)
    (fun _ v w => by simp) (fun t _ => by simpa using hasDerivAt_pow 2 t)
    (fun t _ => by simpa using (hasDerivAt_id t).const_mul 2) (fun s _ t _ => by simp)
    (fun k _ => by simpa using hu k) (by simp [h0]) (by simp [h1]) n le_rfl
  simp only [mul_zero, zero_mul, add_zero, zero_add, norm_le_zero_iff, sub_eq_zero] at h2
  exact h2.symm

/-! ### Zero-stability -/

/-- **The methods of Adams are zero-stable**: the first polynomial is `r² - r`. -/
theorem adams_isZeroStable : IsZeroStable (X ^ 2 - X) := by
  have h0 : (X ^ 2 - X : ℂ[X]) = (X - C 0) * (X - C 1) := by simp; ring
  have h1 : (X ^ 2 - X : ℂ[X]) ≠ 0 := by
    rw [h0]
    exact mul_ne_zero (X_sub_C_ne_zero 0) (X_sub_C_ne_zero 1)
  refine (isZeroStable_iff_rootCondition h1).2 fun r hr => ?_
  rw [h0] at hr h1 ⊢
  rw [rootMultiplicity_mul h1]
  rw [IsRoot, eval_mul, mul_eq_zero] at hr
  rcases hr with hr | hr
  · obtain rfl : r = 0 := by simpa using hr
    simp
  · obtain rfl : r = 1 := by simpa [sub_eq_zero] using hr
    rw [rootMultiplicity_X_sub_C_self, rootMultiplicity_eq_zero (by simp)]
    simp

/-- **The method of order three with two steps is not zero-stable**: for
`r² + 4 r - 5 = (r - 1) (r + 5)` the sequence `(-5) ^ n` is a solution. -/
theorem not_isZeroStable : ¬ IsZeroStable (X ^ 2 + 4 * X - 5) ∧
    ¬ RootCondition (X ^ 2 + 4 * X - 5) := by
  have h1 : ¬ RootCondition (X ^ 2 + 4 * X - 5) := fun h => by
    have h2 := (h (-5) (by simp [IsRoot]; norm_num)).1
    norm_num at h2
  refine ⟨fun h => h1 ?_, h1⟩
  refine (isZeroStable_iff_rootCondition fun h0 => ?_).1 h
  have h2 := congrArg (eval 0) h0
  simp at h2

/-- **A double root on the circle is not allowed**: `(r - 1)²` has the solution `n`. -/
theorem not_isZeroStable_double : ¬ IsZeroStable ((X - C 1) ^ 2) := by
  intro h
  have h1 := h.rootCondition 1 (by simp [IsRoot])
  rw [rootMultiplicity_X_sub_C_pow] at h1
  exact absurd (h1.2 (by simp)) (by norm_num)

/-- The shift of a sequence, on the powers and on the constants. -/
theorem shift_pow (r : ℂ) : shift (fun n => r ^ n) = r • fun n => r ^ n := by
  ext n
  simp [pow_succ']

theorem shift_const (c : ℂ) : shift (fun _ => c) = fun _ => c := rfl

/-! ### Leapfrog -/

/-- **The scheme with the numbers** `k = 1`, `C = 1`: the values `(1, 0)`, `(1, -1)`, `(0, -1)`,
`(-1, 0)`, ... repeat after six steps. -/
theorem leapfrog_numbers : IsLeapfrog (.id ℝ ℝ) 1 0 0
    (fun n => ![1, 1, 0, -1, -1, 0] (Fin.ofNat 6 n))
    (fun n => ![0, -1, -1, 0, 1, 1] (Fin.ofNat 6 n)) := by
  have h (n : ℕ) : Fin.ofNat 6 (n + 1) = Fin.ofNat 6 n + 1 := Fin.ext (by simp [Fin.val_add])
  constructor <;> intro n v <;> rw [h] <;> generalize Fin.ofNat 6 n = i <;>
    fin_cases i <;> simp

/-- **The discrete energy is conserved**, and for these numbers it is `1`. -/
theorem leapfrogEnergy_numbers : leapfrogEnergy (.id ℝ ℝ) 1 (1 : ℝ) (0 : ℝ) = 1 ∧
    leapfrogEnergy (.id ℝ ℝ) 1 (1 : ℝ) (-1 : ℝ) = 1 ∧
      leapfrogEnergy (.id ℝ ℝ) 1 (0 : ℝ) (-1 : ℝ) = 1 := by
  norm_num [leapfrogEnergy]

/-- At the limit `k γ = 2` the energy does not control the solution: it is zero for a vector that
is not zero. -/
theorem leapfrogEnergy_limit : leapfrogEnergy (.id ℝ ℝ) 2 (1 : ℝ) (-1 : ℝ) = 0 := by
  norm_num [leapfrogEnergy]

/-- **The scheme has a solution for any data**, and the first step is explicit. -/
theorem exists_leapfrog_two (e₀ h₀ : ℝ) : ∃ E H : ℕ → ℝ,
    IsLeapfrog ((2 : ℝ) • .id ℝ ℝ) (1 / 2) 0 0 E H ∧ E 0 = e₀ ∧ H 0 = h₀ ∧ E 1 = e₀ + h₀ := by
  obtain ⟨E, H, h, h0, h1⟩ := exists_leapfrog ((2 : ℝ) • .id ℝ ℝ) (1 / 2) 0 0 e₀ h₀
  refine ⟨E, H, h, h0, h1, ?_⟩
  have h2 := h.ampere 0 1
  simp [h0, h1] at h2
  linarith

/-- **Above the limit of stability the scheme explodes**: `k = 1` and `γ = 3`. -/
theorem leapfrog_unbounded : ∃ E H : ℕ → ℝ, IsLeapfrog ((3 : ℝ) • .id ℝ ℝ) 1 0 0 E H ∧
    ∀ B, ∃ n, B < ‖E n‖ := by
  obtain ⟨E, H, h, q, hq, h1⟩ := exists_leapfrog_unbounded (C := (3 : ℝ) • .id ℝ ℝ) (k := 1)
    (γ := 3) (by norm_num) (φ := (1 : ℝ)) (ψ := (1 : ℝ)) (by simp) (fun v => by simp)
  refine ⟨E, H, h, fun B => ?_⟩
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt B hq
  exact ⟨n, by rw [h1, norm_one, mul_one]; exact hn⟩

/-- The solution from the data `(0, 0)` and without sources is zero, below the limit. -/
theorem leapfrog_zero {E H : ℕ → ℝ} (h : IsLeapfrog (.id ℝ ℝ) 1 0 0 E H) (h0 : E 0 = 0)
    (h1 : H 0 = 0) (n : ℕ) : E n = 0 := by
  have h2 := h.norm_le zero_le_one zero_le_one (fun v => by simp) (by norm_num) n
  have h3 : √(‖E n‖ ^ 2 + ‖H n‖ ^ 2) ≤ 0 := by simpa [h0, h1] using h2
  have h3 := (Real.sqrt_eq_zero (by positivity)).1 (le_antisymm h3 (Real.sqrt_nonneg _))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at h3
  nlinarith [sq_nonneg (E n), sq_nonneg (H n)]

/-- **The component in the kernel of the operator does not change** without sources. -/
theorem leapfrog_gauss {E : ℕ → Plane} {H : ℕ → ℝ} {k : ℝ}
    (h : IsLeapfrog (EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ) k 0 0 E H) (n : ℕ) :
    E n 1 = E 0 1 := by
  simpa [inner_plane] using h.inner_gauss (φ := !₂[0, 1]) (by simp) n

/-- With a constant source it grows with the time. -/
theorem leapfrog_gauss_source {E : ℕ → Plane} {H : ℕ → ℝ} {k : ℝ}
    (h : IsLeapfrog (EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ) k (fun _ => !₂[0, -1]) 0 E H) (n : ℕ) :
    E n 1 = E 0 1 + k * n := by
  simpa [inner_plane] using h.inner_gauss (φ := !₂[0, 1]) (by simp) n

/-- **The energy of the wave `(sin t, cos t)` is constant.** -/
theorem wave_energy (t : ℝ) :
    HasDerivAt (fun t => (‖Real.sin t‖ ^ 2 + ‖Real.cos t‖ ^ 2) / 2) 0 t := by
  have h := hasDerivAt_wave_energy (C := .id ℝ ℝ) (j := 0) (e := Real.sin) (e' := Real.cos)
    (η := Real.cos) (η' := fun t => -Real.sin t) (Real.hasDerivAt_sin t)
    (Real.hasDerivAt_cos t) (fun v => by simp) (by simp)
  simpa using h

/-- With the resistance `j = e` and without the operator the energy of `exp (-t)` decreases. -/
theorem wave_energy_damped (t : ℝ) :
    HasDerivAt (fun t => (‖Real.exp (-t)‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2) / 2) (-Real.exp (-t) ^ 2) t := by
  have h1 : HasDerivAt (fun t => Real.exp (-t)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_neg t).exp
  have h := hasDerivAt_wave_energy (C := (0 : ℝ →L[ℝ] ℝ)) (j := fun t => Real.exp (-t))
    (e := fun t => Real.exp (-t)) (e' := fun t => -Real.exp (-t)) (η := fun _ => (0 : ℝ))
    (η' := fun _ => 0) h1 (hasDerivAt_const t (0 : ℝ)) (fun v => by simp) (by simp)
  simpa [sq] using h

/-- **Convergence for the wave `(sin t, cos t)`**, with the step `k = 1` and with the constants in
numbers. -/
theorem leapfrog_wave {E H : ℕ → ℝ} {k : ℝ} (hk : 0 < k) (hk1 : k ≤ 1)
    (h : IsLeapfrog (.id ℝ ℝ) k 0 0 E H) (h0 : E 0 = 0) (h1 : H 0 = Real.cos (k / 2)) (n : ℕ) :
    |E n - Real.sin (n * k)| ≤ n * k * (k ^ 2 / 8) := by
  have h2 := leapfrog_convergence (e := Real.sin) (e' := Real.cos) (e'' := fun t => -Real.sin t)
    (η := Real.cos) (η' := fun t => -Real.sin t) (η'' := fun t => -Real.cos t) (j := 0) (M := 1)
    hk zero_le_one (C := .id ℝ ℝ) (fun v => by simp) (by linarith) Real.hasDerivAt_sin
    Real.hasDerivAt_cos Real.hasDerivAt_cos (fun t => (Real.hasDerivAt_sin t).neg)
    (fun t r => by
      rw [one_mul, ← neg_sub', norm_neg]
      exact Real.abs_sin_sub_sin_le r t)
    (fun t r => by
      rw [one_mul, ← neg_sub', norm_neg]
      exact Real.abs_cos_sub_cos_le r t) (fun t v => by simp) (fun t => by simp) h n
  rw [h0, h1, Real.sin_zero, sub_self, sub_self, norm_zero] at h2
  norm_num at h2
  refine (Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))).trans (h2.trans ?_)
  have h3 : 2 / (2 - k) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  calc 2 / (2 - k) * (n * k * (1 / 16 * k ^ 2)) ≤ 2 * (n * k * (1 / 16 * k ^ 2)) := by gcongr
    _ = n * k * (k ^ 2 / 8) := by ring

/-- **Without the operator the scheme is the midpoint rule** for the source: here the error for
`t ^ 3`. -/
theorem leapfrog_midpoint {E H : ℕ → ℝ} {k : ℝ} (hk : 0 < k)
    (h : IsLeapfrog (0 : ℝ →L[ℝ] ℝ) k (fun n => -(3 * ((n + 1 / 2) * k) ^ 2)) 0 E H) (h0 : E 0 = 0)
    (h1 : H 0 = 0) (n : ℕ) : |E n - (n * k) ^ 3| ≤ n * k * (3 / 8 * k ^ 2) := by
  have h2 := leapfrog_convergence (e := fun t => t ^ 3) (e' := fun t => 3 * t ^ 2)
    (e'' := fun t => 6 * t) (η := fun _ => (0 : ℝ)) (η' := fun _ => 0) (η'' := fun _ => 0)
    (j := fun t => -(3 * t ^ 2)) (M := 6) (γ := 0) hk le_rfl (C := (0 : ℝ →L[ℝ] ℝ))
    (fun v => by simp) (by simp) (fun t => by simpa using hasDerivAt_pow 3 t)
    (fun t => ((hasDerivAt_pow 2 t).const_mul 3).congr_deriv (by norm_num; ring))
    (fun t => hasDerivAt_const t 0) (fun t => hasDerivAt_const t 0)
    (fun t r => by rw [← mul_sub, norm_mul, Real.norm_ofNat, Real.norm_eq_abs])
    (fun t r => by simp) (fun t v => by simp) (fun t => by simp) h n
  rw [h0, h1] at h2
  norm_num at h2
  refine (Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))).trans (h2.trans_eq ?_)
  ring

end NumericalAnalysis.Test
