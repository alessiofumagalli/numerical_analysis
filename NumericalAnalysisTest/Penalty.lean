/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysisTest.SaddlePoint

/-!
# Penalization, stabilization, Uzawa's method and Navier-Stokes with numbers

The problem is `u + (0, p) = f`, `u₁ = g` in the plane.
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace

namespace NumericalAnalysis.Test

theorem norm_bil_one : ‖bil (diag 1 1)‖ = 1 := by
  rw [norm_bil, norm_diag zero_le_one le_rfl]

theorem bil_diag (a b : ℝ) (u v : Plane) :
    bil (diag a b) u v = a * (u 0 * v 0) + b * (u 1 * v 1) := by
  rw [bil_apply, inner_plane, diag_zero, diag_one]
  ring

theorem bil_one_self (v : Plane) : bil (diag 1 1) v v = 1 * ‖v‖ ^ 2 := by
  rw [bil_diag, norm_sq_plane]
  ring

theorem bil_diag_symm (a b : ℝ) (u v : Plane) : bil (diag a b) u v = bil (diag a b) v u := by
  rw [bil_diag, bil_diag]
  ring

/-- The penalty `ε p q`. -/
noncomputable def pen (ε : ℝ) : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ε • ContinuousLinearMap.mul ℝ ℝ

@[simp] theorem pen_apply (ε p q : ℝ) : pen ε p q = ε * (p * q) := rfl

theorem norm_pen {ε : ℝ} (hε : 0 ≤ ε) : ‖pen ε‖ = ε := by
  rw [pen, norm_smul, ContinuousLinearMap.opNorm_mul, mul_one, Real.norm_of_nonneg hε]

/-- The solution of the problem with the constraint. -/
theorem saddle_id (f g h : ℝ) :
    IsSaddlePoint (bil (diag 1 1)) (constr 1) (innerSL ℝ !₂[f, h]) (num g) !₂[f, g] (h - g) := by
  refine ⟨fun v => ?_, fun q => by simp⟩
  change _ = ⟪!₂[f, h], v⟫_ℝ
  rw [bil_diag, constr_apply, inner_plane]
  simp
  ring

/-! ### Penalization -/

/-- **The solution of the penalized problem**: the multiplier is divided by `1 + ε`. -/
theorem penalized (f g h : ℝ) {ε : ℝ} (hε : 0 ≤ ε) : IsPerturbedSaddlePoint (bil (diag 1 1))
    (constr 1) (pen ε) (innerSL ℝ !₂[f, h]) (num g) !₂[f, (g + ε * h) / (1 + ε)]
      ((h - g) / (1 + ε)) := by
  have h1 : 1 + ε ≠ 0 := by positivity
  refine ⟨fun v => ?_, fun q => ?_⟩
  · change _ = ⟪!₂[f, h], v⟫_ℝ
    rw [bil_diag, constr_apply, inner_plane]
    simp
    field_simp
    ring
  · rw [constr_apply, pen_apply, num_apply]
    simp
    field_simp
    ring

/-- **The error of the penalization is of order one**: for the multiplier it is
`ε |p| / (1 + ε)`, and the bound is `ε |p|`. -/
theorem penalized_error (g h : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    |h - g - (h - g) / (1 + ε)| ≤ ε * |h - g| ∧
      |h - g - (h - g) / (1 + ε)| = ε / (1 + ε) * |h - g| := by
  constructor
  · have h1 := (norm_sub_perturbed_le (bil_diag_symm 1 1)
      (fun v => (bil_one_self v).ge.trans' (by positivity))
      (fun p q => by rw [pen_apply, pen_apply, mul_comm p]) (fun q => by
        rw [pen_apply]
        exact mul_nonneg hε (mul_self_nonneg q)) one_pos one_pos
      (fun v _ => (bil_one_self v).ge) (constr_infsup zero_le_one) (saddle_id 0 g h)
      (penalized 0 g h hε)).2
    rw [norm_bil_one, norm_pen hε] at h1
    exact h1.trans_eq (by rw [Real.norm_eq_abs]; ring)
  · have h1 : 1 + ε ≠ 0 := by positivity
    rw [show h - g - (h - g) / (1 + ε) = ε / (1 + ε) * (h - g) by field_simp; ring, abs_mul,
      abs_of_nonneg (div_nonneg hε (by positivity))]

/-- The error of the unknown with `ε = 1`: it is half of the multiplier. -/
theorem penalized_error_one : ‖(!₂[0, 0] - !₂[0, 1] : Plane)‖ ≤
    (1 + 1 / 1) * (1 + √(1 * 1) / 1) / 1 * (1 * ‖(2 : ℝ)‖) := by
  have h1 := (norm_sub_perturbed_le (bil_diag_symm 1 1)
    (fun v => (bil_one_self v).ge.trans' (by positivity))
    (fun p q => by rw [pen_apply, pen_apply, mul_comm p]) (fun q => by
      rw [pen_apply]
      exact mul_nonneg zero_le_one (mul_self_nonneg q)) one_pos one_pos
    (fun v _ => (bil_one_self v).ge) (constr_infsup zero_le_one) (saddle_id 0 0 2)
    (penalized 0 0 2 zero_le_one)).1
  rw [norm_bil_one, norm_pen zero_le_one] at h1
  norm_num at h1 ⊢
  exact h1

/-- **The form can be zero outside the kernel**: with `1 0; 0 0` and the penalty `ε` the solution is
`u = (f, g + ε h)` and `p = h`. -/
theorem penalized_semidefinite {f g h ε : ℝ} (hε : 0 ≤ ε) {u : Plane} {p : ℝ}
    (hu : IsPerturbedSaddlePoint (bil (diag 1 0)) (constr 1) (pen ε) (innerSL ℝ !₂[f, h]) (num g)
      u p) : u = !₂[f, g + ε * h] ∧ p = h := by
  have h1 := (exists_isPerturbedSaddlePoint (bil_diag_symm 1 0)
    (fun v => by rw [bil_diag]; nlinarith [sq_nonneg (v 0)])
    (fun p q => by rw [pen_apply, pen_apply, mul_comm p]) (fun q => by
      rw [pen_apply]
      exact mul_nonneg hε (mul_self_nonneg q)) one_pos one_pos (fun v hv => by
      rw [bil_diag, norm_sq_plane, (mem_ker_constr one_ne_zero).1 hv]
      exact le_of_eq (by ring)) (constr_infsup zero_le_one) (innerSL ℝ !₂[f, h]) (num g)).unique
    (y₁ := (u, p)) (y₂ := (!₂[f, g + ε * h], h)) hu ⟨fun v => ?_, fun q => ?_⟩
  · exact Prod.ext_iff.1 h1
  · change _ = ⟪!₂[f, h], v⟫_ℝ
    rw [bil_diag, constr_apply, inner_plane]
    simp
    ring
  · rw [constr_apply, pen_apply, num_apply]
    simp
    ring

/-- With `ε = 0` the problem is the one with the constraint. -/
theorem penalized_zero {f g h : ℝ} {u : Plane} {p : ℝ} (hu : IsPerturbedSaddlePoint
    (bil (diag 1 1)) (constr 1) (pen 0) (innerSL ℝ !₂[f, h]) (num g) u p) :
    u = !₂[f, g] ∧ p = h - g := by
  have h1 := (exists_isPerturbedSaddlePoint (bil_diag_symm 1 1)
    (fun v => (bil_one_self v).ge.trans' (by positivity))
    (fun p q => by rw [pen_apply, pen_apply, mul_comm p]) (fun q => by simp) one_pos one_pos
    (fun v _ => (bil_one_self v).ge) (constr_infsup zero_le_one) (innerSL ℝ !₂[f, h])
    (num g)).unique (y₁ := (u, p)) (y₂ := (!₂[f, (g + 0 * h) / (1 + 0)], (h - g) / (1 + 0))) hu
    (penalized f g h le_rfl)
  simpa using Prod.ext_iff.1 h1

theorem perturbedEnergyBound_id {ε : ℝ} (hε : 0 ≤ ε) (F G : ℝ) :
    perturbedEnergyBound (bil (diag 1 1)) (pen ε) 1 1 F G =
      2 * F ^ 2 + 6 * F * G + 4 * ε * F ^ 2 + G ^ 2 := by
  rw [perturbedEnergyBound, norm_bil_one, norm_pen hε]
  ring

/-- **The energy of the solution and its bound**: for `f = (1, 0)`, `g = 0` they are `1` and
`2 + 4 ε`. -/
theorem perturbedEnergy_numbers {ε : ℝ} (hε : 0 ≤ ε) : bil (diag 1 1) !₂[1, 0] !₂[1, 0] ≤
    perturbedEnergyBound (bil (diag 1 1)) (pen ε) 1 1 1 0 ∧
      perturbedEnergyBound (bil (diag 1 1)) (pen ε) 1 1 1 0 = 2 + 4 * ε := by
  have h2 : perturbedEnergyBound (bil (diag 1 1)) (pen ε) 1 1 1 0 = 2 + 4 * ε := by
    rw [perturbedEnergyBound_id hε]
    ring
  refine ⟨?_, h2⟩
  rw [h2, bil_diag]
  norm_num
  linarith

/-! ### Stabilization -/

/-- **On the axis, where the constraint is always satisfied, only the stabilization remains**: the
norm of the restriction is zero and the term `s` is the norm of the multiplier. -/
theorem weak_infsup_axis (q : ℝ) :
    1 * ‖q‖ ≤ 1 * ‖((constr 1).flip q).comp axis.subtypeL‖ + ‖q‖ :=
  weak_inf_sup (Qh := ⊤) (Pi := fun v : Plane => !₂[v 0, 0]) (s := fun q => ‖q‖) zero_le_one
    (fun q _ => norm_nonneg q) (fun q _ => constr_infsup zero_le_one q) (fun v => by simp)
    (fun v => by
      rw [one_mul, norm_plane]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]
      exact PiLp.norm_apply_le v 0) (fun v q _ => by
      have h : constr 1 (v - !₂[v 0, 0]) q = v 1 * q := by simp
      rw [h, abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v 1) (abs_nonneg q)) q trivial

/-- On the whole plane there is no need of a stabilization. -/
theorem weak_infsup_plane (q : ℝ) :
    1 * ‖q‖ ≤ 1 * ‖((constr 1).flip q).comp (⊤ : Submodule ℝ Plane).subtypeL‖ + 0 :=
  weak_inf_sup (Qh := ⊤) (Pi := id) (s := fun _ => 0) zero_le_one (fun _ _ => le_rfl)
    (fun q _ => constr_infsup zero_le_one q) (fun _ => trivial) (fun v => by simp)
    (fun v q _ => by simp) q trivial

theorem stabilizedBound_id (δ F G : ℝ) : stabilizedBound (bil (diag 1 1)) 1 1 δ F G =
    (F + G) ^ 2 + 2 * F * G + δ ^ 2 * G ^ 2 := by
  rw [stabilizedBound, norm_bil_one]
  ring

/-- Without a datum for the constraint the bound is the one of the coercive problem. -/
theorem stabilizedBound_zero {α : ℝ} (β δ F : ℝ) :
    stabilizedBound (bil (diag 1 1)) α β δ F 0 = F ^ 2 / α := by
  rw [stabilizedBound]
  ring

/-- **With the stabilization the problem has one solution also without constraint**: `p = -g`. -/
theorem stabilized_no_constraint {f g h : ℝ} {u : Plane} {p : ℝ} (hu : IsPerturbedSaddlePoint
    (bil (diag 1 1)) (constr 0) (pen 1) (innerSL ℝ !₂[f, h]) (num g) u p) :
    u = !₂[f, h] ∧ p = -g := by
  have h1 := (existsUnique_stabilized (a := bil (diag 1 1)) (b := constr 0) (c := pen 1)
    (δ := 1) one_pos one_pos zero_le_one (fun v => (bil_one_self v).ge)
    (fun q => by simpa using mul_self_nonneg q) (fun q => by
      rw [norm_constr_flip le_rfl, pen_apply, one_mul, one_mul, one_mul, zero_mul, zero_add,
        Real.sqrt_mul_self_eq_abs]
      exact le_rfl) (innerSL ℝ !₂[f, h]) (num g)).unique
    (y₁ := (u, p)) (y₂ := (!₂[f, h], -g)) hu ⟨fun v => ?_, fun q => by simp⟩
  · exact Prod.ext_iff.1 h1
  · change _ = ⟪!₂[f, h], v⟫_ℝ
    rw [bil_diag, constr_apply, inner_plane]
    simp

/-- With the constraint and the stabilization the solution is the penalized one. -/
theorem stabilized_unique {f g h ε : ℝ} (hε : 0 ≤ ε) {u : Plane} {p : ℝ}
    (hu : IsPerturbedSaddlePoint (bil (diag 1 1)) (constr 1) (pen ε) (innerSL ℝ !₂[f, h]) (num g)
      u p) : p = (h - g) / (1 + ε) := by
  have h1 := (existsUnique_stabilized (a := bil (diag 1 1)) (b := constr 1) (c := pen ε)
    (δ := 0) one_pos one_pos le_rfl (fun v => (bil_one_self v).ge)
    (fun q => by rw [pen_apply]; exact mul_nonneg hε (mul_self_nonneg q)) (fun q => by
      rw [zero_mul, add_zero]
      exact constr_infsup zero_le_one q) (innerSL ℝ !₂[f, h]) (num g)).unique
    (y₁ := (u, p)) (y₂ := (!₂[f, (g + ε * h) / (1 + ε)], (h - g) / (1 + ε))) hu
    (penalized f g h hε)
  exact (Prod.ext_iff.1 h1).2

/-- The stabilized inf-sup condition on the axis. -/
theorem axis_stabilized (q : ℝ) (_ : q ∈ (⊤ : Submodule ℝ ℝ)) :
    1 * ‖q‖ ≤ ‖((constr 1).flip q).comp axis.subtypeL‖ + 1 * √(pen 1 q q) := by
  rw [pen_apply, one_mul, one_mul, one_mul, Real.sqrt_mul_self_eq_abs]
  exact le_add_of_nonneg_left (norm_nonneg _)

/-- **The stabilized method on an unstable pair**: on the axis the discrete solution is `(f, 0)`
with the multiplier `-g`. The errors are `|g|` and `|h|`, and both go to zero with the distance from
the discrete spaces. -/
theorem stabilized_axis (f g h : ℝ) :
    ‖(!₂[f, g] - !₂[f, 0] : Plane)‖ ≤ ‖(!₂[f, g] - !₂[f, 0] : Plane)‖ +
      √(stabilizedBound (bil (diag 1 1)) 1 1 1
        (‖bil (diag 1 1)‖ * ‖(!₂[f, g] - !₂[f, 0] : Plane)‖ + ‖constr 1‖ * ‖h - g - 0‖)
        (‖constr 1‖ * ‖(!₂[f, g] - !₂[f, 0] : Plane)‖ +
          ‖(pen 1 0).comp (⊤ : Submodule ℝ ℝ).subtypeL‖) / 1) :=
  (stabilized_galerkin_error (Vh := axis) (Qh := ⊤) (ph := -g) one_pos one_pos zero_le_one
    (fun v _ => (bil_one_self v).ge) (fun q _ => by simpa using mul_self_nonneg q)
    axis_stabilized (by simp) trivial (fun v hv => by
      rw [bil_diag, constr_apply, mem_axis.1 hv]
      simp) (fun q _ => by simp) (by simp) trivial).1

/-- **If the solution is in the discrete spaces and the stabilization is zero on it, the method is
exact.** -/
theorem stabilized_exact {f : ℝ} {uh : Plane} {ph : ℝ} (huh : uh ∈ axis)
    (h1 : ∀ v ∈ axis, bil (diag 1 1) (!₂[f, 0] - uh) v + constr 1 v (0 - ph) = 0)
    (h2 : ∀ q, constr 1 (!₂[f, 0] - uh) q + pen 1 ph q = 0) : uh = !₂[f, 0] ∧ ph = 0 := by
  have h := stabilized_galerkin_error (Vh := axis) (Qh := ⊤) one_pos one_pos zero_le_one
    (fun v _ => (bil_one_self v).ge) (fun q _ => by simpa using mul_self_nonneg q)
    axis_stabilized huh trivial h1 (fun q _ => h2 q) (vh := !₂[f, 0]) (by simp) (qh := 0) trivial
  have h3 : (pen 1 0).comp (⊤ : Submodule ℝ ℝ).subtypeL = 0 := by
    ext
    simp
  simp only [sub_self, norm_zero, mul_zero, add_zero, h3, stabilizedBound_id] at h
  norm_num at h
  exact ⟨(sub_eq_zero.1 h.1).symm, h.2⟩

/-! ### Uzawa's method -/

/-- The factor is the square of `1 - ρ`. -/
theorem uzawaFactor_id (ρ : ℝ) : uzawaFactor (bil (diag 1 1)) (constr 1) 1 1 ρ = (1 - ρ) ^ 2 := by
  rw [uzawaFactor, norm_bil_one, norm_constr zero_le_one]
  ring

theorem uzawaFactor_one : uzawaFactor (bil (diag 1 1)) (constr 1) 1 1 1 = 0 ∧
    uzawaFactor (bil (diag 1 1)) (constr 1) 1 1 2 = 1 ∧
      uzawaFactor (bil (diag 1 1)) (constr 1) 1 1 3 = 4 := by
  rw [uzawaFactor_id, uzawaFactor_id, uzawaFactor_id]
  norm_num

theorem uzawaFactor_lt {ρ : ℝ} (h0 : 0 < ρ) (h2 : ρ < 2) : (1 - ρ) ^ 2 < 1 := by
  rw [← uzawaFactor_id]
  refine uzawaFactor_lt_one (by rw [norm_bil_one]; exact one_pos) one_pos h0 ?_
  rw [norm_constr zero_le_one]
  linarith

/-- With a constraint that is two times larger the limit for the parameter is four times smaller. -/
theorem uzawaFactor_lt' {ρ : ℝ} (h0 : 0 < ρ) (h2 : ρ < 1 / 2) :
    uzawaFactor (bil (diag 1 1)) (constr 2) 1 2 ρ < 1 := by
  refine uzawaFactor_lt_one (by rw [norm_bil_one]; exact one_pos) two_pos h0 ?_
  rw [norm_constr zero_le_two]
  linarith

/-- The multipliers of Uzawa's method for `f = 0`, `g = 0` and the initial value one. -/
theorem uzawa_steps (ρ : ℝ) (k : ℕ) :
    (∀ v, bil (diag 1 1) !₂[0, -(1 - ρ) ^ k] v + constr 1 v ((1 - ρ) ^ k) =
      innerSL ℝ (!₂[0, 0] : Plane) v) ∧
    ∀ q : ℝ, ⟪(1 - ρ) ^ (k + 1) - (1 - ρ) ^ k, q⟫_ℝ =
      ρ * (constr 1 !₂[0, -(1 - ρ) ^ k] q - num 0 q) := by
  constructor
  · intro v
    change _ = ⟪!₂[0, 0], v⟫_ℝ
    rw [bil_diag, constr_apply, inner_plane]
    simp
    ring
  · intro q
    simp
    ring

/-- **The estimate for Uzawa's method is attained**: the error of the multiplier is
`|1 - ρ| ^ k`. -/
theorem uzawa_sharp {ρ : ℝ} (h0 : 0 ≤ ρ) (h2 : ρ ≤ 2) (k : ℕ) :
    ‖(0 - 0 : ℝ) - (1 - ρ) ^ k‖ ≤ √((1 - ρ) ^ 2) ^ k * ‖(0 - 0 : ℝ) - (1 - ρ) ^ 0‖ ∧
    ‖(0 - 0 : ℝ) - (1 - ρ) ^ k‖ = √((1 - ρ) ^ 2) ^ k * ‖(0 - 0 : ℝ) - (1 - ρ) ^ 0‖ := by
  constructor
  · have h := (uzawa_norm_sub_le_pow (ρ := ρ) (U := fun k => !₂[0, -(1 - ρ) ^ k])
      (P := fun k => (1 - ρ) ^ k) one_pos (fun v => (bil_one_self v).ge) zero_le_one
      (constr_infsup zero_le_one) h0 (by rw [norm_constr zero_le_one]; linarith)
      (saddle_id 0 0 0) (fun k => (uzawa_steps ρ k).1) (fun k => (uzawa_steps ρ k).2) k).1
    rwa [uzawaFactor_id] at h
  · simp [Real.sqrt_sq_eq_abs]

/-- **With the best parameter the method converges in one step**, from every initial value. -/
theorem uzawa_one_step {f g h : ℝ} {U : ℕ → Plane} {P : ℕ → ℝ}
    (hU : ∀ k v, bil (diag 1 1) (U k) v + constr 1 v (P k) = innerSL ℝ !₂[f, h] v)
    (hP : ∀ k q, ⟪P (k + 1) - P k, q⟫_ℝ = 1 * (constr 1 (U k) q - num g q)) :
    P 1 = h - g ∧ U 1 = !₂[f, g] := by
  have h1 := uzawa_norm_sub_le_pow one_pos (fun v => (bil_one_self v).ge) zero_le_one
    (constr_infsup zero_le_one) zero_le_one (by rw [norm_constr zero_le_one]; norm_num)
    (saddle_id f g h) hU hP 1
  rw [uzawaFactor_id, sub_self, zero_pow two_ne_zero, Real.sqrt_zero, pow_one, zero_mul,
    mul_zero] at h1
  exact ⟨(sub_eq_zero.1 (norm_le_zero_iff.1 h1.1)).symm,
    (sub_eq_zero.1 (norm_le_zero_iff.1 h1.2)).symm⟩

end NumericalAnalysis.Test
