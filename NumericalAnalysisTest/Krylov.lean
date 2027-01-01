/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Analysis.InnerProductSpace.ConjugateGradient
public import NumericalAnalysis.Analysis.InnerProductSpace.GMRES
public import NumericalAnalysisTest.Plane

/-!
# Conjugate gradient and GMRES with numbers

The iterations for `x = 1`, `3 y = 3`, by hand, and what happens without positivity.
-/

@[expose] public section

open scoped InnerProductSpace

namespace NumericalAnalysis.Test

open CG

/-- The operator of the tests. -/
noncomputable abbrev T (a b : ℝ) : Plane →ₗ[ℝ] Plane := diag a b

theorem T_apply (a b : ℝ) (x : Plane) : T a b x = diag a b x := rfl

theorem T_pos {a b : ℝ} (ha : 0 < a) (h : a ≤ b) (v : Plane) (hv : v ≠ 0) : 0 < ⟪T a b v, v⟫_ℝ :=
  (mul_pos ha (by positivity)).trans_le (le_inner_diag h v)

/-! ### Conjugate gradient -/

/-- **The numbers of the first step** from `0`, for the solution `(1, 1)`. -/
theorem cg_numbers :
    let s : State Plane := ⟨0, !₂[1, 3], !₂[1, 3]⟩
    alpha (T 1 3) s = 5 / 14 ∧ nextR (T 1 3) s = !₂[9 / 14, -(3 / 14)] ∧
      beta (T 1 3) s = -(9 / 196) := by
  intro s
  have h1 : alpha (T 1 3) s = 5 / 14 := by
    simp only [alpha, inner_plane, T_apply, diag_zero, diag_one]
    norm_num [s]
  have h2 : nextR (T 1 3) s = !₂[9 / 14, -(3 / 14)] := by
    rw [nextR, h1]
    refine ext_plane ?_ ?_ <;>
      simp only [PiLp.sub_apply, PiLp.smul_apply, T_apply, diag_zero, diag_one] <;> norm_num [s]
  refine ⟨h1, h2, ?_⟩
  rw [beta, h2]
  simp only [inner_plane, T_apply, diag_zero, diag_one]
  norm_num [s]

/-- The state after the first step. -/
theorem cg_one : iter (T 1 3) !₂[1, 3] 0 1 =
    ⟨!₂[5 / 14, 15 / 14], !₂[9 / 14, -(3 / 14)], !₂[135 / 196, -(15 / 196)]⟩ := by
  obtain ⟨h1, h2, h3⟩ := cg_numbers
  have h0 : iter (T 1 3) !₂[1, 3] 0 0 = ⟨0, !₂[1, 3], !₂[1, 3]⟩ := by simp [iter]
  rw [iter, h0, step, h1, h2, h3, State.mk.injEq]
  refine ⟨ext_plane ?_ ?_, rfl, ext_plane ?_ ?_⟩ <;>
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply] <;> norm_num

/-- **After two steps the solution is exact.** -/
theorem cg_two : (iter (T 1 3) !₂[1, 3] 0 2).x = !₂[1, 1] ∧
    (iter (T 1 3) !₂[1, 3] 0 2).r = 0 := by
  have h1 : alpha (T 1 3) (iter (T 1 3) !₂[1, 3] 0 1) = 14 / 15 := by
    rw [cg_one]
    simp only [alpha, inner_plane, T_apply, diag_zero, diag_one]
    norm_num
  have h2 : (iter (T 1 3) !₂[1, 3] 0 2).x = !₂[1, 1] := by
    rw [iter_succ_x, h1, cg_one]
    refine ext_plane ?_ ?_ <;> simp only [PiLp.add_apply, PiLp.smul_apply] <;> norm_num
  refine ⟨h2, ?_⟩
  rw [residual_eq, h2]
  refine ext_plane ?_ ?_ <;>
    simp only [PiLp.sub_apply, T_apply, diag_zero, diag_one] <;> norm_num

/-- The same in general, for every positive diagonal operator of the plane. -/
theorem cg_exact {a b : ℝ} (ha : 0 < a) (h : a ≤ b) (f x₀ : Plane) :
    T a b (iter (T a b) f x₀ 2).x = f := by
  have h1 := residual_eq_zero_of_finrank_le f x₀ (diag_isSymmetric a b) (T_pos ha h)
    (finrank_euclideanSpace_fin (n := 2)).le
  rw [residual_eq, sub_eq_zero] at h1
  exact h1.symm

/-- **Without definiteness the method can stop far from the solution**: for the eigenvalues `1` and
`-1` the energy of the first direction is zero. -/
theorem cg_indefinite (n : ℕ) : iter (T 1 (-1)) !₂[1, 1] 0 n = ⟨0, !₂[1, 1], !₂[1, 1]⟩ := by
  induction n with
  | zero => simp [iter]
  | succ n ih =>
    have h1 : alpha (T 1 (-1)) ⟨0, !₂[1, 1], !₂[1, 1]⟩ = 0 := by
      simp only [alpha, inner_plane, T_apply, diag_zero, diag_one]
      norm_num
    have h2 : nextR (T 1 (-1)) ⟨0, !₂[1, 1], !₂[1, 1]⟩ = !₂[1, 1] := by simp [nextR, h1]
    have h3 : beta (T 1 (-1)) ⟨0, !₂[1, 1], !₂[1, 1]⟩ = 0 := by
      rw [beta, h2]
      simp only [inner_plane, T_apply, diag_zero, diag_one]
      norm_num
    rw [iter, ih, step, h1, h2, h3]
    simp

/-- For a multiple of the identity one step is enough. -/
theorem cg_identity {a : ℝ} (ha : 0 < a) (f : Plane) : (step (T a a) ⟨0, f, f⟩).r = 0 := by
  by_cases hf : f = 0
  · simp [step, nextR, hf]
  have h0 : ∀ x, T a a x = a • x := fun x => ext_plane (by simp) (by simp)
  have h1 : alpha (T a a) ⟨0, f, f⟩ = a⁻¹ := by
    have h2 : ⟪f, f⟫_ℝ ≠ 0 := inner_self_ne_zero.2 hf
    simp only [alpha, h0, real_inner_smul_left]
    field_simp
  simp [step, nextR, h0, h1, smul_smul, ha.ne']

/-- **The directions are conjugate**: the two of `cg_one`, and in general. -/
theorem cg_conjugate : ⟪T 1 3 !₂[1, 3], !₂[135 / 196, -(15 / 196)]⟫_ℝ = 0 ∧
    ⟪(!₂[1, 3] : Plane), !₂[9 / 14, -(3 / 14)]⟫_ℝ = 0 := by
  have h1 := inner_direction !₂[1, 3] 0 (diag_isSymmetric 1 3) (T_pos one_pos (by norm_num))
    zero_ne_one
  have h2 := inner_residual !₂[1, 3] 0 (diag_isSymmetric 1 3) (T_pos one_pos (by norm_num))
    zero_ne_one
  have h3 : iter (T 1 3) !₂[1, 3] 0 0 = ⟨0, !₂[1, 3], !₂[1, 3]⟩ := by simp [iter]
  rw [cg_one, h3] at h1 h2
  exact ⟨h1, h2⟩

theorem cg_conjugate_ten (f x₀ : Plane) (i : ℕ) : ⟪T 1 10 (iter (T 1 10) f x₀ i).p,
    (iter (T 1 10) f x₀ (i + 1)).p⟫_ℝ = 0 :=
  inner_direction f x₀ (diag_isSymmetric 1 10) (T_pos one_pos (by norm_num))
    (Nat.succ_ne_self i).symm

/-- **The energy after one step**, for the eigenvalues `1` and `4`: the factor is `(3 / 5)²`. -/
theorem cg_energy_one (x : Plane) :
    ⟪T 1 4 (x - (iter (T 1 4) (T 1 4 x) 0 1).x), x - (iter (T 1 4) (T 1 4 x) 0 1).x⟫_ℝ ≤
      9 / 25 * ⟪T 1 4 x, x⟫_ℝ := by
  have h4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have h := CG.energy_error_le (diag_isSymmetric 1 4) one_pos (by norm_num)
    (le_inner_diag (by norm_num)) (inner_diag_le (by norm_num)) (x := x) rfl 0 1
  rw [h4, Real.sqrt_one, sub_zero] at h
  exact h.trans_eq (by norm_num)

/-- **The factor is attained** for the solution `(4, 1)`. -/
theorem cg_energy_one_eq :
    let x : Plane := !₂[4, 1]
    ⟪T 1 4 (x - (iter (T 1 4) (T 1 4 x) 0 1).x), x - (iter (T 1 4) (T 1 4 x) 0 1).x⟫_ℝ =
      9 / 25 * ⟪T 1 4 x, x⟫_ℝ := by
  intro x
  have h0 : iter (T 1 4) (T 1 4 x) 0 0 = ⟨0, !₂[4, 4], !₂[4, 4]⟩ := by
    have h1 : T 1 4 x = !₂[4, 4] := ext_plane (by simp [x]) (by simp [x])
    simp [iter, h1]
  have h1 : alpha (T 1 4) ⟨0, !₂[4, 4], !₂[4, 4]⟩ = 2 / 5 := by
    simp only [alpha, inner_plane, T_apply, diag_zero, diag_one]
    norm_num
  have h2 : (iter (T 1 4) (T 1 4 x) 0 1).x = !₂[8 / 5, 8 / 5] := by
    rw [iter_succ_x, h0, h1]
    refine ext_plane ?_ ?_ <;> simp only [PiLp.add_apply, PiLp.smul_apply] <;> norm_num
  rw [h2]
  simp only [inner_plane, T_apply, diag_zero, diag_one, PiLp.sub_apply]
  norm_num [x]

/-! ### Krylov spaces -/

/-- Two different eigenvalues and a vector with both components: the space is the plane. -/
theorem krylov_top : krylov (T 1 3) !₂[1, 1] 2 = ⊤ := by
  refine eq_top_iff.2 fun v _ => ?_
  have h0 := pow_apply_mem_krylov (T 1 3) !₂[1, 1] (i := 0) (n := 2) two_pos
  have h1 := pow_apply_mem_krylov (T 1 3) !₂[1, 1] (i := 1) (n := 2) one_lt_two
  have h2 : v = ((3 * v 0 - v 1) / 2) • ((T 1 3) ^ 0) !₂[1, 1] +
      ((v 1 - v 0) / 2) • ((T 1 3) ^ 1) !₂[1, 1] := by
    rw [pow_zero, pow_one, one_apply_eq_self]
    refine ext_plane ?_ ?_ <;>
      simp only [PiLp.add_apply, PiLp.smul_apply, T_apply, diag_zero, diag_one] <;>
      norm_num <;> ring
  rw [h2]
  exact add_mem (Submodule.smul_mem _ _ h0) (Submodule.smul_mem _ _ h1)

/-- From an eigenvector the space never grows. -/
theorem krylov_eigenvector (a b : ℝ) (n : ℕ) :
    krylov (T a b) !₂[1, 0] n ≤ Submodule.span ℝ {!₂[1, 0]} := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨i, -, rfl⟩
  refine Submodule.mem_span_singleton.2 ⟨a ^ i, ?_⟩
  change _ = (T a b ^ i) !₂[1, 0]
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ' (T a b), mul_apply_eq_comp, ← ih, map_smul, pow_succ, mul_smul]
    congr 1
    exact ext_plane (by simp) (by simp)

theorem krylov_zero (A : Plane →ₗ[ℝ] Plane) (r : Plane) : krylov A r 0 = ⊥ := by
  simp [krylov]

/-! ### GMRES -/

/-- The rotation of ninety degrees. -/
noncomputable def rot : Plane →ₗ[ℝ] Plane where
  toFun x := !₂[-x 1, x 0]
  map_add' x y := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c x := by ext i; fin_cases i <;> simp

theorem inner_rot (x : Plane) : ⟪rot x, x⟫_ℝ = 0 := by
  rw [inner_plane]
  change -x 1 * x 0 + x 0 * x 1 = 0
  ring

theorem norm_rot (x : Plane) : ‖rot x‖ = ‖x‖ := by
  rw [norm_plane, norm_plane]
  change √((-x 1) ^ 2 + x 0 ^ 2) = _
  rw [neg_sq, add_comm]

/-- **No progress without coercivity**: for a rotation the first iterate is the initial one. -/
theorem gmres_rot (b : Plane) : IsGMRESIterate rot b 0 1 0 where
  mem := by simp
  norm_le y hy := by
    have h1 : krylov rot (b - rot 0) 1 ≤ Submodule.span ℝ {b} := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨i, hi, rfl⟩
      obtain rfl : i = 0 := Nat.lt_one_iff.1 hi
      simp
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (h1 hy)
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [map_zero, sub_zero, zero_add, map_smul, norm_sub_sq_real, real_inner_smul_right,
      real_inner_comm, inner_rot]
    nlinarith [sq_nonneg ‖c • rot b‖]

/-- With the constant of coercivity equal to zero the estimate says this, and it is attained. -/
theorem gmres_rot_le {b x : Plane} {n : ℕ} (h : IsGMRESIterate rot b 0 n x) :
    ‖b - rot x‖ ≤ ‖b‖ := by
  have h1 := h.norm_residual_sq_le le_rfl one_pos (fun v => by rw [inner_rot, zero_mul])
    (fun v => by rw [norm_rot, one_mul])
  rw [map_zero, sub_zero] at h1
  exact le_of_sq_le_sq (h1.trans_eq (by norm_num)) (norm_nonneg _)

/-- For a right-hand side that is an eigenvector the first iterate is the solution. -/
theorem gmres_eigenvector : IsGMRESIterate (T 2 3) !₂[1, 0] 0 1 !₂[1 / 2, 0] where
  mem := by
    have h := pow_apply_mem_krylov (T 2 3) (!₂[1, 0] - T 2 3 0) (i := 0) (n := 1) one_pos
    have h1 : (!₂[1 / 2, 0] : Plane) - 0 = (1 / 2 : ℝ) • ((T 2 3) ^ 0) (!₂[1, 0] - T 2 3 0) :=
      ext_plane (by simp) (by simp)
    rw [h1]
    exact Submodule.smul_mem _ _ h
  norm_le y _ := by
    have h1 : (!₂[1, 0] : Plane) - T 2 3 !₂[1 / 2, 0] = 0 := ext_plane (by simp) (by simp)
    rw [h1, norm_zero]
    exact norm_nonneg _

/-- The reduction of the residual for the eigenvalues `1` and `3`. -/
theorem gmres_diag {b x : Plane} {n : ℕ} (h : IsGMRESIterate (T 1 3) b 0 n x) :
    ‖b - T 1 3 x‖ ^ 2 ≤ (8 / 9) ^ n * ‖b‖ ^ 2 := by
  have h1 := h.norm_residual_sq_le zero_le_one three_pos (le_inner_diag (by norm_num)) fun v =>
    ((diag 1 3).le_opNorm v).trans_eq (by rw [norm_diag zero_le_one (by norm_num)])
  rw [map_zero, sub_zero] at h1
  exact h1.trans_eq (by norm_num)

end NumericalAnalysis.Test
