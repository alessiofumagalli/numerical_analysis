/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FiniteDifference.ExponentialFitting
public import NumericalAnalysis.FiniteDifference.LaxWendroff
public import NumericalAnalysis.FiniteDifference.PositiveScheme
public import NumericalAnalysis.FiniteDifference.Upwind
public import NumericalAnalysisTest.Plane

/-!
# Schemes for transport and advection-diffusion with numbers
-/

@[expose] public section

open Finset
open scoped InnerProductSpace

namespace NumericalAnalysis.Test

/-! ### Upwind on the line -/

/-- One step for a jump, with the Courant number `1 / 4`. -/
theorem upwindStep_jump : upwindStep (1 / 4) (fun j : ℤ => if j ≤ 0 then (1 : ℝ) else 0) 1 = 1 / 4 ∧
    upwindStep (1 / 4) (fun j : ℤ => if j ≤ 0 then (1 : ℝ) else 0) 0 = 1 ∧
      upwindStep (1 / 4) (fun j : ℤ => if j ≤ 0 then (1 : ℝ) else 0) 2 = 0 := by
  norm_num [upwindStep]

/-- For the Courant number one the scheme is exact: it is a translation. -/
theorem upwindStep_one (u : ℤ → ℝ) (j : ℤ) : upwindStep 1 u j = u (j - 1) := by
  simp [upwindStep]

/-- **Above the limit of stability the scheme explodes**: for `ν = 2` an oscillation is multiplied
by `3` at each step. -/
theorem upwind_unstable (n : ℕ) (j : ℤ) :
    (upwindStep 2)^[n] (fun j : ℤ => ((-1 : ℤˣ) ^ j : ℤˣ).val.cast) j =
      (-3 : ℝ) ^ n * ((-1 : ℤˣ) ^ j : ℤˣ).val := by
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', upwindStep, ih, ih, zpow_sub_one, pow_succ]
    simp
    ring

/-- The maximum does not grow, for any number of steps. -/
theorem upwind_max {ν : ℝ} (h0 : 0 ≤ ν) (h1 : ν ≤ 1) (n : ℕ) (j : ℤ) :
    ‖(upwindStep ν)^[n] (fun j : ℤ => Real.sin j) j‖ ≤ 1 :=
  norm_upwind_le ⟨h0, h1⟩ (fun j => Real.abs_sin_le_one j) n j

/-- The maximum of the jump. -/
theorem upwind_max_jump (n : ℕ) (j : ℤ) :
    ‖(upwindStep (1 / 4))^[n] (fun j : ℤ => if j ≤ 0 then (1 : ℝ) else 0) j‖ ≤ 1 :=
  norm_upwind_le ⟨by norm_num, by norm_num⟩ (fun j => by split_ifs <;> simp) n j

/-- The scheme for `x ^ 2`: each step adds `ν (1 - ν) h ^ 2`. -/
theorem upwind_sq (ν h : ℝ) (n : ℕ) (j : ℤ) : (upwindStep ν)^[n] (fun j : ℤ => (j * h) ^ 2) j =
    (j * h - n * (ν * h)) ^ 2 + n * (ν * (1 - ν)) * h ^ 2 := by
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', upwindStep, ih, ih]
    push_cast
    simp only [smul_eq_mul]
    ring

/-- **The estimate of the error is attained** by `x ^ 2`. -/
theorem upwind_sq_error {ν h : ℝ} (hh : 0 ≤ h) (h0 : 0 ≤ ν) (h1 : ν ≤ 1) (n : ℕ) (j : ℤ) :
    ‖(upwindStep ν)^[n] (fun j : ℤ => (j * h) ^ 2) j - (j * h - n * (ν * h)) ^ 2‖ ≤
        n * (2 / 2 * (ν * (1 - ν)) * h ^ 2) ∧
      ‖(upwindStep ν)^[n] (fun j : ℤ => (j * h) ^ 2) j - (j * h - n * (ν * h)) ^ 2‖ =
        n * (2 / 2 * (ν * (1 - ν)) * h ^ 2) := by
  constructor
  · exact norm_upwind_sub_le (g := fun x => x ^ 2) (g' := fun x => 2 * x) hh ⟨h0, h1⟩
      (fun s => by simpa using hasDerivAt_pow 2 s)
      (fun s r => by rw [← mul_sub, norm_mul, Real.norm_ofNat, Real.norm_eq_abs]) n j
  · have h2 : 0 ≤ 1 - ν := sub_nonneg.2 h1
    rw [upwind_sq, add_sub_cancel_left, Real.norm_of_nonneg (by positivity)]
    ring

/-- The sine, transported up to the time one with `N` steps: the error is at most `h / 8`. -/
theorem upwind_sin {N : ℕ} {h : ℝ} (hh : 0 ≤ h) (hN : N * h = 2) (j : ℤ) :
    ‖(upwindStep (1 / 2))^[N] (fun j : ℤ => Real.sin (j * h)) j - Real.sin (j * h - 1)‖ ≤
      h / 4 := by
  have h1 := norm_upwind_sub_le (g := Real.sin) (g' := Real.cos) (M := 1) (ν := 1 / 2) hh
    ⟨by norm_num, by norm_num⟩ Real.hasDerivAt_sin
    (fun s r => by rw [one_mul]; exact Real.abs_cos_sub_cos_le r s) N j
  rw [show (N : ℝ) * (1 / 2 * h) = 1 by linarith] at h1
  refine h1.trans_eq ?_
  calc (N : ℝ) * (1 / 2 * (1 / 2 * (1 - 1 / 2)) * h ^ 2) = N * h * h / 8 := by ring
    _ = h / 4 := by rw [hN]; ring

/-! ### Positive schemes -/

/-- The mean of two values. -/
theorem positiveStep_mean (u : ℝ → ℝ) (x : ℝ) :
    positiveStep ![1 / 2, 1 / 2] ![-1, 1] u x = (u (x - 1) + u (x + 1)) / 2 := by
  simp [positiveStep, Fin.sum_univ_two, sub_eq_add_neg]
  ring

/-- The maximum does not grow for the scheme of the mean values. -/
theorem positiveStep_mean_le (n : ℕ) (x : ℝ) :
    ‖(positiveStep ![1 / 2, 1 / 2] ![-1, 1])^[n] Real.cos x‖ ≤ 1 :=
  norm_positiveStep_iterate_le (fun i => by fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_two]) _ (fun x => Real.abs_cos_le_one x) n x

/-- **Without positive weights the maximum can grow**: for `(2, -1)` and the values `1`, `-1`. -/
theorem not_positive : ∃ u : ℝ → ℝ, (∀ x, ‖u x‖ ≤ 1) ∧
    3 ≤ ‖positiveStep ![2, -1] ![0, 1] u 0‖ := by
  refine ⟨fun x => if x = 0 then 1 else -1, fun x => ?_, ?_⟩
  · dsimp only
    split_ifs <;> simp
  norm_num [positiveStep, Fin.sum_univ_two]

/-- The weights of the upwind scheme in the plane, for the Courant numbers `1 / 2` and `1 / 4`. -/
theorem upwindWeight_numbers : upwindWeight ![1 / 2, 1 / 4] none = 1 / 4 ∧
    upwindWeight ![1 / 2, 1 / 4] (some 0) = 1 / 2 := by
  constructor
  · norm_num [upwindWeight, Fin.sum_univ_two]
  · rfl

/-- The sum of the weights is always one. -/
theorem sum_upwindWeight (ν : Fin 2 → ℝ) : ∑ o, upwindWeight ν o = 1 := by
  rw [Fintype.sum_option]
  simp [upwindWeight]

theorem upwindOffset_numbers (h : Fin 2 → Plane) :
    upwindOffset h none = 0 ∧ upwindOffset h (some 1) = -h 1 := ⟨rfl, rfl⟩

/-- One step of the upwind scheme in the plane. -/
theorem upwind_plane_step (u : Plane → ℝ) (h : Fin 2 → Plane) (x : Plane) :
    positiveStep (upwindWeight ![1 / 2, 1 / 4]) (upwindOffset h) u x =
      1 / 4 * u x + 1 / 2 * u (x - h 0) + 1 / 4 * u (x - h 1) := by
  rw [positiveStep, Fintype.sum_option, Fin.sum_univ_two]
  norm_num [upwindWeight, upwindOffset, sub_eq_add_neg, add_assoc]

/-- The maximum in the plane. -/
theorem upwind_plane_le (h : Fin 2 → Plane) (n : ℕ) (x : Plane) :
    ‖(positiveStep (upwindWeight ![1 / 2, 1 / 4]) (upwindOffset h))^[n]
      (fun x => Real.sin (x 0)) x‖ ≤ 1 :=
  norm_positiveStep_iterate_le (fun o => by
    rcases o with _ | i
    · rw [upwindWeight_numbers.1]; norm_num
    · fin_cases i <;> norm_num [upwindWeight]) (sum_upwindWeight _) _
    (fun x => Real.abs_sin_le_one _) n x

/-- **The scheme in the plane for `|x| ^ 2`**: the estimate of the error after one step is
attained, with the mesh sizes `1` and the Courant numbers `1 / 2`, `1 / 4`. -/
theorem upwind_plane_sq (x : Plane) :
    let h : Fin 2 → Plane := ![!₂[1, 0], !₂[0, 1]]
    let ν : Fin 2 → ℝ := ![1 / 2, 1 / 4]
    ‖(positiveStep (upwindWeight ν) (upwindOffset h))^[1] (fun x : Plane => ‖x‖ ^ 2) x -
        ‖x - 1 • ∑ i, ν i • h i‖ ^ 2‖ ≤ 7 / 16 ∧
      (positiveStep (upwindWeight ν) (upwindOffset h))^[1] (fun x : Plane => ‖x‖ ^ 2) x -
        ‖x - 1 • ∑ i, ν i • h i‖ ^ 2 = 7 / 16 := by
  intro h ν
  have hg (x : Plane) : HasFDerivAt (fun x : Plane => ‖x‖ ^ 2) (2 • innerSL ℝ x) x := by
    simpa using (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  constructor
  · refine (norm_upwind_iterate_sub_le (ν := ν) (fun i => by fin_cases i <;> norm_num [ν])
      (by norm_num [ν, Fin.sum_univ_two]) h hg (M := 2) (fun x y => ?_) 1 x).trans_eq ?_
    · rw [← smul_sub, ← map_sub]
      refine (norm_nsmul_le).trans_eq ?_
      rw [innerSL_apply_norm]
      norm_num
    · rw [Fin.sum_univ_two, Fin.sum_univ_two, norm_sq_plane, norm_sq_plane, norm_sq_plane]
      norm_num [h, ν]
  · rw [Function.iterate_one, upwind_plane_step]
    simp only [norm_sq_plane, Fin.sum_univ_two, one_smul, PiLp.sub_apply, PiLp.add_apply,
      PiLp.smul_apply]
    simp [h, ν]
    ring

/-- The error for the sine of the first component. -/
theorem upwind_plane_sin {k : ℝ} (n : ℕ) (x : ℝ) :
    ‖(positiveStep (upwindWeight ![1 / 2, 1 / 4]) (upwindOffset ![k, -k]))^[n] Real.sin x -
      Real.sin (x - n • (1 / 4 * k))‖ ≤ n * (11 / 32 * k ^ 2) := by
  have h := norm_upwind_iterate_sub_le (ν := ![1 / 2, 1 / 4])
    (fun i => by fin_cases i <;> norm_num) (by norm_num [Fin.sum_univ_two]) ![k, -k]
    (g := Real.sin) (M := 1) (fun x => (Real.hasDerivAt_sin x).hasFDerivAt) (fun x y => ?_) n x
  · rw [Fin.sum_univ_two, Fin.sum_univ_two] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, norm_neg,
      Real.norm_eq_abs, sq_abs] at h
    rw [show 1 / 2 * k + 1 / 4 * -k = 1 / 4 * k by ring] at h
    exact h.trans_eq (by ring)
  · rw [← ContinuousLinearMap.toSpanSingleton_sub, ContinuousLinearMap.norm_toSpanSingleton,
      one_mul]
    exact Real.abs_cos_sub_cos_le y x

/-! ### Energy on periodic grids -/

/-- The four schemes for a point with value one, on a grid with three points. -/
theorem schemes_point (ν : ℝ) :
    let u : Fin 3 → ℝ := ![1, 0, 0]
    upwind ν 1 u = ![1 - ν, ν, 0] ∧ centred ν 1 u = ![1, ν / 2, -(ν / 2)] ∧
      laxFriedrichs ν 1 u = ![0, (1 + ν) / 2, (1 - ν) / 2] ∧
        laxWendroff ν 1 u = ![1 - ν ^ 2, (ν ^ 2 + ν) / 2, (ν ^ 2 - ν) / 2] := by
  intro u
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;>
    simp [upwind, centred, laxFriedrichs, laxWendroff, threePoint, u]

/-- The three coefficients on a grid with three points. -/
theorem threePoint_point (a b c : ℝ) :
    threePoint a b c 1 (![1, 0, 0] : Fin 3 → ℝ) = ![b, a, c] := by
  ext i
  fin_cases i <;> simp [threePoint]

/-- On an oscillation every scheme is a multiplication. -/
theorem schemes_oscillation {G : Type*} [AddCommGroup G] {s : G} {u : G → ℝ}
    (hu : ∀ j, u (j + s) = -u j) (ν : ℝ) (j : G) :
    upwind ν s u j = (1 - 2 * ν) * u j ∧ centred ν s u j = u j ∧
      laxFriedrichs ν s u j = -u j ∧ laxWendroff ν s u j = (1 - 2 * ν ^ 2) * u j := by
  have h1 : u (j - s) = -u j := by rw [← neg_neg (u (j - s)), ← hu, sub_add_cancel]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [upwind, centred, laxFriedrichs, laxWendroff, threePoint, hu, h1, smul_eq_mul] <;>
    ring

/-- The energy of the upwind scheme for the point: `1 - 2 ν (1 - ν)`. -/
theorem upwind_energy_point (ν : ℝ) :
    ∑ j, ‖upwind ν 1 (![1, 0, 0] : Fin 3 → ℝ) j‖ ^ 2 = 1 - 2 * ν * (1 - ν) := by
  rw [upwind_energy]
  simp [Fin.sum_univ_three]
  ring

/-- **For `ν = 2` the energy grows**: for an oscillation it is multiplied by nine. -/
theorem upwind_energy_grows {G : Type*} [Fintype G] [AddCommGroup G] {s : G} {u : G → ℝ}
    (hu : ∀ j, u (j + s) = -u j) : ∑ j, ‖upwind 2 s u j‖ ^ 2 = 9 * ∑ j, ‖u j‖ ^ 2 := by
  have h (j : G) : u (j - s) = -u j := by rw [← neg_neg (u (j - s)), ← hu, sub_add_cancel]
  rw [upwind_energy]
  simp only [h, sub_neg_eq_add, ← two_mul, norm_mul, mul_pow, ← mul_sum]
  norm_num
  ring

/-- **The centred scheme increases the energy** for every Courant number: for the point it becomes
`1 + ν ^ 2 / 2`. -/
theorem centred_energy_point (ν : ℝ) :
    ∑ j, ‖centred ν 1 (![1, 0, 0] : Fin 3 → ℝ) j‖ ^ 2 = 1 + ν ^ 2 / 2 := by
  rw [centred_energy]
  simp [Fin.sum_univ_three]
  ring

theorem centred_energy_le {G : Type*} [Fintype G] [AddCommGroup G] (ν : ℝ) (s : G) (u : G → ℝ) :
    ∑ j, ‖u j‖ ^ 2 ≤ ∑ j, ‖centred ν s u j‖ ^ 2 := by
  rw [centred_energy]
  exact le_add_of_nonneg_right (by positivity)

/-- The scheme of Lax and Friedrichs for the point, with the numbers. -/
theorem laxFriedrichs_energy_point {ν : ℝ} (hν : |ν| ≤ 1) :
    ((1 + ν) / 2) ^ 2 + ((1 - ν) / 2) ^ 2 ≤ 1 := by
  have h := laxFriedrichs_energy_le hν 1 (![1, 0, 0] : Fin 3 → ℝ)
  rw [(schemes_point ν).2.2.1] at h
  simpa [Fin.sum_univ_three] using h

/-- The oscillation is not damped by the scheme of Lax and Friedrichs, for any `ν`: equality. -/
theorem laxFriedrichs_oscillation {G : Type*} [Fintype G] [AddCommGroup G] {s : G} {u : G → ℝ}
    (hu : ∀ j, u (j + s) = -u j) {ν : ℝ} (hν : |ν| ≤ 1) :
    ∑ j, ‖laxFriedrichs ν s u j‖ ^ 2 ≤ ∑ j, ‖u j‖ ^ 2 ∧
      ∑ j, ‖laxFriedrichs ν s u j‖ ^ 2 = ∑ j, ‖u j‖ ^ 2 := by
  refine ⟨laxFriedrichs_energy_le hν s u, sum_congr rfl fun j _ => ?_⟩
  rw [(schemes_oscillation hu ν j).2.2.1, norm_neg]

/-! ### Lax-Wendroff -/

theorem gridNorm_numbers : gridNorm (![3, 4] : Fin 2 → ℝ) = 5 := by
  rw [gridNorm, Fin.sum_univ_two, show ‖(![3, 4] : Fin 2 → ℝ) 0‖ ^ 2 +
    ‖(![3, 4] : Fin 2 → ℝ) 1‖ ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- The norm of the constant one is the square root of the number of points. -/
theorem gridNorm_one (N : ℕ) : gridNorm (fun _ : Fin N => (1 : ℝ)) = √N := by
  simp [gridNorm]

/-- One direction after the other. -/
theorem splitLaxWendroff_two {G : Type*} [AddCommGroup G] (ν : Fin 2 → ℝ)
    (s : Fin 2 → G) (u : G → ℝ) : splitLaxWendroff ν s [0, 1] u =
      laxWendroff (ν 0) (s 0) (laxWendroff (ν 1) (s 1) u) := rfl

/-- For the Courant numbers equal to one each step is a translation. -/
theorem splitLaxWendroff_one {G : Type*} [AddCommGroup G] (s : Fin 2 → G) (u : G → ℝ)
    (j : G) : splitLaxWendroff (fun _ => 1) s [0, 1] u j = u (j - s 0 - s 1) := by
  rw [splitLaxWendroff_two]
  simp [laxWendroff, threePoint]

/-- The sine with period one. -/
noncomputable def wave (x : ℝ) : ℝ := Real.sin (2 * Real.pi * x)

theorem wave_sub_nat (x : ℝ) (n : ℕ) : wave (x - n) = wave x := by
  rw [wave, wave, show 2 * Real.pi * (x - n) = 2 * Real.pi * x - n * (2 * Real.pi) by ring,
    Real.sin_sub_nat_mul_two_pi]

theorem hasDerivAt_wave (x k t : ℝ) :
    HasDerivAt (fun t => wave (x + t * k))
      (2 * Real.pi * k * Real.cos (2 * Real.pi * (x + t * k))) t ∧
    HasDerivAt (fun t => 2 * Real.pi * k * Real.cos (2 * Real.pi * (x + t * k)))
      (-(2 * Real.pi * k) ^ 2 * Real.sin (2 * Real.pi * (x + t * k))) t := by
  have h : HasDerivAt (fun t => 2 * Real.pi * (x + t * k)) (2 * Real.pi * k) t := by
    simpa using (((hasDerivAt_id' t).mul_const k).const_add x).const_mul (2 * Real.pi)
  exact ⟨h.sin.congr_deriv (by ring), (h.cos.const_mul _).congr_deriv (by ring)⟩

theorem wave_second_le (x k t : ℝ) :
    ‖-(2 * Real.pi * k) ^ 2 * Real.sin (2 * Real.pi * (x + t * k)) -
      -(2 * Real.pi * k) ^ 2 * Real.sin (2 * Real.pi * x)‖ ≤ |2 * Real.pi * k| ^ 3 * |t| := by
  rw [← mul_sub, norm_mul, norm_neg, norm_pow, Real.norm_eq_abs, pow_succ _ 2,
    mul_assoc (|2 * Real.pi * k| ^ 2)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  refine (Real.abs_sin_sub_sin_le _ _).trans_eq ?_
  rw [← abs_mul]
  congr 1
  ring

/-- The wave on a grid with `N` points is periodic. -/
theorem wave_succ {N : ℕ} [NeZero N] (j : ZMod N) (y : ℝ) :
    wave ((j + 1).val / N + y) = wave (j.val / N + 1 / N + y) := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have h1 := Nat.mod_add_div (j.val + 1) N
  have h2 : (j + 1).val = (j.val + 1) % N := by
    rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
  rw [← h2] at h1
  have h3 : ((j + 1).val : ℝ) + N * ((j.val + 1) / N : ℕ) = j.val + 1 := by exact_mod_cast h1
  rw [← wave_sub_nat (j.val / N + 1 / N + y) ((j.val + 1) / N)]
  congr 1
  field_simp
  linarith

/-- **The scheme of Lax and Wendroff for a wave on a periodic grid** with `N` points: the error
after `n` steps. -/
theorem laxWendroff_wave {N : ℕ} [NeZero N] {ν : ℝ} (hν : |ν| ≤ 1) (n : ℕ) :
    gridNorm ((splitLaxWendroff (fun _ : Unit => ν) (fun _ => (1 : ZMod N)) [()])^[n]
      (fun j : ZMod N => wave (j.val / N)) - fun j => wave (j.val / N - n • (ν • (1 / N : ℝ)))) ≤
        n * (√N * (|2 * Real.pi * (1 / N)| ^ 3 / 6 * (|ν| + |ν| ^ 3))) := by
  have h := gridNorm_split_iterate_sub_le (G := ZMod N) (κ := Unit) (ν := fun _ => ν)
    (s := fun _ => 1) (φ := fun j : ZMod N => (j.val / N : ℝ)) (h := fun _ => (1 / N : ℝ))
    (g := wave) (M := fun _ => |2 * Real.pi * (1 / N)| ^ 3)
    (g₁ := fun _ x => 2 * Real.pi * (1 / N) * Real.cos (2 * Real.pi * x))
    (g₂ := fun _ x => -(2 * Real.pi * (1 / N)) ^ 2 * Real.sin (2 * Real.pi * x)) (fun _ => hν)
    (fun _ => by positivity) (fun _ j y => wave_succ j y)
    (fun _ x t => (hasDerivAt_wave x (1 / N) t).1) (fun _ x t => (hasDerivAt_wave x (1 / N) t).2)
    (fun _ x t => wave_second_le x (1 / N) t) [()] n
  simpa using h

/-- **The split scheme for a plane wave** `sin (2 π (x + y))` on a grid with `N × N` points, with
the Courant numbers `ν` and `σ`. -/
theorem splitLaxWendroff_wave {N : ℕ} [NeZero N] {ν σ : ℝ} (hν : |ν| ≤ 1) (hσ : |σ| ≤ 1) (n : ℕ) :
    gridNorm ((splitLaxWendroff ![ν, σ] ![((1 : ZMod N), (0 : ZMod N)), (0, 1)] [0, 1])^[n]
      (fun j : ZMod N × ZMod N => wave (j.1.val / N + j.2.val / N)) -
        fun j => wave (j.1.val / N + j.2.val / N - n • (ν * (1 / N) + σ * (1 / N)))) ≤
      n * (N * (|2 * Real.pi * (1 / N)| ^ 3 / 6 * (|ν| + |ν| ^ 3) +
        |2 * Real.pi * (1 / N)| ^ 3 / 6 * (|σ| + |σ| ^ 3))) := by
  have h := gridNorm_split_iterate_sub_le (G := ZMod N × ZMod N) (κ := Fin 2) (ν := ![ν, σ])
    (s := ![(1, 0), (0, 1)]) (φ := fun j => (j.1.val / N + j.2.val / N : ℝ))
    (h := fun _ => (1 / N : ℝ)) (g := wave) (M := fun _ => |2 * Real.pi * (1 / N)| ^ 3)
    (g₁ := fun _ x => 2 * Real.pi * (1 / N) * Real.cos (2 * Real.pi * x))
    (g₂ := fun _ x => -(2 * Real.pi * (1 / N)) ^ 2 * Real.sin (2 * Real.pi * x))
    (fun i => by fin_cases i; exacts [hν, hσ]) (fun _ => by positivity) (fun i j y => ?_)
    (fun _ x t => (hasDerivAt_wave x (1 / N) t).1) (fun _ x t => (hasDerivAt_wave x (1 / N) t).2)
    (fun _ x t => wave_second_le x (1 / N) t) [0, 1] n
  · rw [Fintype.card_prod, ZMod.card, Nat.cast_mul, Real.sqrt_mul_self (Nat.cast_nonneg N)] at h
    simpa using h
  · fin_cases i
    · change wave ((j.1 + 1).val / N + (j.2 + 0).val / N + y) = _
      rw [add_zero, add_assoc, wave_succ]
      congr 1
      ring
    · change wave ((j.1 + 0).val / N + (j.2 + 1).val / N + y) = _
      rw [add_zero, add_comm (_ / _ : ℝ), add_assoc, wave_succ]
      congr 1
      ring

/-! ### Exponential fitting -/

/-- The ratio for the local number of Peclet `1 / 2`, and the one for `2`, which is negative. -/
theorem advectionRatio_numbers : advectionRatio 1 1 1 = 3 ∧ advectionRatio 1 4 1 = -3 := by
  norm_num [advectionRatio]

/-- The values of the scheme on a line and on a parabola, with `m = 1`, `b = 2`, `h = 1`. -/
theorem advectionScheme_numbers : advectionScheme 1 2 1 (-1) 0 1 = 2 ∧
    advectionScheme 1 2 1 1 0 1 = -2 := by
  norm_num [advectionScheme]

/-- **Two intervals, with a small transport**: the value at the middle point is `1 / 4`, between
the two ends. -/
theorem advection_small {u : ℕ → ℝ} (h0 : u 0 = 0) (h2 : u 2 = 1)
    (hu : advectionScheme 1 1 1 (u 0) (u 1) (u 2) = 0) : u 1 = 1 / 4 ∧ 0 < u 1 ∧ u 1 < 1 := by
  have h1 : u 1 = 1 / 4 := by
    rw [h0, h2] at hu
    norm_num [advectionScheme] at hu
    linarith
  have hu' : ∀ i, i + 1 < 2 → advectionScheme 1 1 1 (u i) (u (i + 1)) (u (i + 2)) = 0 :=
    fun i hi => by
      obtain rfl : i = 0 := by omega
      exact hu
  have h := advectionScheme_monotone one_pos one_pos (by norm_num) h0 h2 hu'
  exact ⟨h1, h0 ▸ h 0 (by norm_num), h2 ▸ h 1 (by norm_num)⟩

/-- **The values of the monotone case** are positive at every point. -/
theorem advection_pos {M : ℕ} {u : ℕ → ℝ} (h0 : u 0 = 0) (h1 : u M = 1)
    (hu : ∀ i, i + 1 < M → advectionScheme 1 1 1 (u i) (u (i + 1)) (u (i + 2)) = 0) :
    ∀ i < M, 0 ≤ u i := by
  have h := advectionScheme_monotone one_pos one_pos (by norm_num) h0 h1 hu
  intro i
  induction i with
  | zero => intro _; rw [h0]
  | succ i ih => exact fun hi => (ih (by omega)).trans (h i (by omega)).le

/-- **Three intervals, with a large transport**: the values `0`, `1 / 7`, `-2 / 7`, `1` of the
centred scheme, which oscillate. -/
theorem advection_large : let u : ℕ → ℝ := fun i => (1 - (-3) ^ i) / 28
    (∀ i, advectionScheme 1 4 1 (u i) (u (i + 1)) (u (i + 2)) = 0) ∧ u 0 = 0 ∧ u 1 = 1 / 7 ∧
      u 2 = -(2 / 7) ∧ u 3 = 1 ∧ (u 2 - u 1) * (u 1 - u 0) < 0 := by
  intro u
  have h (i : ℕ) : advectionScheme 1 4 1 (u i) (u (i + 1)) (u (i + 2)) = 0 := by
    simp only [advectionScheme, u]
    ring
  refine ⟨h, by norm_num [u], by norm_num [u], by norm_num [u], by norm_num [u], ?_⟩
  exact advectionScheme_oscillates (M := 3) one_pos one_pos (by norm_num) (by norm_num [u])
    (by norm_num [u]) (fun i _ => h i) 0 (by norm_num)

/-- For a large transport some value is outside the interval between the two ends. -/
theorem advection_outside {u : ℕ → ℝ} (h0 : u 0 = 0) (h1 : u 2 = 1)
    (hu : ∀ i, i + 1 < 2 → advectionScheme 1 4 1 (u i) (u (i + 1)) (u (i + 2)) = 0) :
    u 1 < 0 ∨ 1 < u 1 := by
  have h := advectionScheme_oscillates one_pos one_pos (by norm_num) h0 h1 hu 0 (by norm_num)
  rw [zero_add, h1, h0, sub_zero] at h
  by_contra! h2
  nlinarith

/-- **With the viscosity of the upwind scheme** the matrix has the signs of an M-matrix, here on the
parabola and on the line. -/
theorem advection_upwind_numbers : advectionScheme (1 + 4 * 1 / 2) 4 1 1 0 1 = -6 ∧
    advectionScheme (1 + 4 * 1 / 2) 4 1 (-1) 0 1 = 4 := by
  rw [advectionScheme_upwind one_ne_zero, advectionScheme_upwind one_ne_zero]
  norm_num

/-- The upwind scheme is always monotone: the ratio is `1 + b h / m`. -/
theorem advectionRatio_upwind {m b h : ℝ} (hm : m ≠ 0) :
    advectionRatio (m + b * h / 2) b h = 1 + b * h / m := by
  rw [advectionRatio]
  field_simp
  ring

theorem advection_upwind_zero {m b h : ℝ} (hh : h ≠ 0) (c : ℝ) :
    advectionScheme (m + b * h / 2) b h c c c = 0 := by
  rw [advectionScheme_upwind hh]
  ring

/-- **The fitted scheme is exact for a line**: with a constant datum `1` and `b = 1`. -/
theorem fitted_line {μ h : ℝ} (hμ : 0 < μ) (hh : 0 < h) (x : ℝ) :
    advectionScheme (fittedViscosity μ 1 h) 1 h (x - h) x (x + h) = 1 :=
  fitted_exact_const (u := fun t => t) (u' := fun _ => 1) (u'' := fun _ => 0) hμ one_ne_zero hh
    (fun t _ => hasDerivAt_id' t) (fun t _ => hasDerivAt_const t 1) fun t _ => by ring

/-- **The fitted scheme is exact for the boundary layer** `exp (x / μ)`. -/
theorem fitted_layer {μ h : ℝ} (hμ : 0 < μ) (hh : 0 < h) (x : ℝ) :
    advectionScheme (fittedViscosity μ 1 h) 1 h (Real.exp ((x - h) / μ)) (Real.exp (x / μ))
      (Real.exp ((x + h) / μ)) = 0 := by
  have h1 (t : ℝ) : HasDerivAt (fun t => Real.exp (t / μ)) (Real.exp (t / μ) / μ) t :=
    ((hasDerivAt_id' t).div_const μ).exp.congr_deriv (by ring)
  refine fitted_exact_const (u := fun t => Real.exp (t / μ)) hμ one_ne_zero hh (fun t _ => h1 t)
    (fun t _ => (h1 t).div_const μ) fun t _ => ?_
  field_simp
  ring

/-- **The fitted viscosity is larger than the physical one** by the factor that gives the hyperbolic
tangent: for `μ = b = 1` and `h = 2` the local number of Peclet is `tanh 1 < 1`. -/
theorem fitted_peclet : 1 * 2 / (2 * fittedViscosity 1 1 2) = Real.tanh 1 ∧
    1 * 2 / (2 * fittedViscosity 1 1 2) < 1 := by
  have h := fittedViscosity_peclet one_pos one_ne_zero two_pos
  rw [show (1 * 2 / (2 * 1) : ℝ) = 1 by norm_num] at h
  exact ⟨h, h ▸ Real.tanh_lt_one 1⟩

theorem fitted_peclet_small {h : ℝ} (hh : 0 < h) :
    1 * h / (2 * fittedViscosity 1 1 h) = Real.tanh (h / 2) := by
  rw [fittedViscosity_peclet one_pos one_ne_zero hh, one_mul, mul_one]

/-- The ratio of the fitted scheme is the one of the exact solution. -/
theorem fitted_ratio : advectionRatio (fittedViscosity 1 1 2) 1 2 = Real.exp 2 ∧
    advectionRatio (fittedViscosity 2 1 2) 1 2 = Real.exp 1 := by
  rw [advectionRatio_fittedViscosity one_pos one_ne_zero two_pos,
    advectionRatio_fittedViscosity two_pos one_ne_zero two_pos]
  norm_num

theorem fitted_ratio_pos {μ b h : ℝ} (hμ : 0 < μ) (hb : 0 < b) (hh : 0 < h) :
    1 < advectionRatio (fittedViscosity μ b h) b h := by
  rw [advectionRatio_fittedViscosity hμ hb.ne' hh]
  exact Real.one_lt_exp_iff.2 (by positivity)

/-- The function of the basis is one at the node and zero at the two ends. -/
theorem fittedWeight_nodes {μ h : ℝ} (hμ : 0 < μ) (hh : 0 < h) : fittedWeight μ 1 h 0 = 1 ∧
    fittedWeight μ 1 h (-h) = 0 ∧ fittedWeight μ 1 h h = 0 := by
  have h1 := one_sub_exp_ne_zero hμ one_ne_zero hh
  refine ⟨?_, ?_, ?_⟩
  · rw [fittedWeight, ite_eq_left le_rfl, zero_add, div_self h1]
  · rw [fittedWeight, ite_eq_left (by linarith)]
    simp
  · rw [fittedWeight, ite_eq_right (not_le.2 hh), sub_self, zero_div]

/-- The mean of the function of the basis is one, as for the linear ones: the two integrals have
sum `h`. -/
theorem integral_fittedWeight_add {μ h : ℝ} (hμ : 0 < μ) (hh : 0 < h) :
    (∫ t in (-h)..0, fittedWeight μ 1 h t) + ∫ t in (0)..h, fittedWeight μ 1 h t = h := by
  obtain ⟨h1, h2⟩ := integral_fittedWeight hμ one_ne_zero hh
  have h3 := one_sub_exp_ne_zero hμ one_ne_zero hh
  rw [h1, h2]
  generalize Real.exp _ = e at h3 ⊢
  field_simp
  ring

end NumericalAnalysis.Test
