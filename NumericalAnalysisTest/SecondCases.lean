/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.LinearAlgebra.DiagonalDominance
public import NumericalAnalysis.LinearAlgebra.JacobiGaussSeidel
public import NumericalAnalysis.LinearAlgebra.Matrix.SOR
public import NumericalAnalysis.ODE.Leapfrog
public import NumericalAnalysis.FiniteDifference.EnergyIdentity
public import NumericalAnalysisTest.Krylov
public import NumericalAnalysisTest.Operators

/-!
# Linear algebra, second cases

Every positive diagonal operator of the plane, negative eigenvalues, one equation alone: cases that
are different from the ones with the eigenvalues `1` and `3`.
-/

@[expose] public section

open Finset Matrix
open scoped InnerProductSpace

namespace NumericalAnalysis.Test

/-! ## Operators of the plane -/

/-- **The best parameter of Richardson** for all the positive diagonal operators. -/
theorem richardson_general {a b : ℝ} (ha : 0 < a) (h : a ≤ b) :
    ‖1 - (2 / (a + b)) • diag a b‖ ≤ (b - a) / (b + a) :=
  norm_one_sub_optimal_smul_le (diag_isSymmetric a b) ha h (le_inner_diag h) (inner_diag_le h)

/-- With the inverse of the largest eigenvalue the factor is `1 - a / b`. -/
theorem richardson_safe {a b : ℝ} (ha : 0 < a) (h : a ≤ b) :
    ‖1 - b⁻¹ • diag a b‖ ≤ 1 - a / b := by
  have hb := ha.trans_le h
  refine (norm_one_sub_smul_le (diag_isSymmetric a b) (le_inner_diag h) (inner_diag_le h)
    b⁻¹).trans ?_
  have h1 : a / b ≤ 1 := (div_le_one hb).2 h
  rw [inv_mul_cancel₀ hb.ne', sub_self, abs_zero, inv_mul_eq_div, abs_of_nonneg (by linarith)]
  exact max_le le_rfl (by linarith)

/-- For the eigenvalues `1` and `9` no parameter has a factor below `4 / 5`. -/
theorem richardson_nine (ω : ℝ) : 4 / 5 ≤ max |1 - ω * 1| |1 - ω * 9| :=
  (by norm_num : (4 / 5 : ℝ) = (9 - 1) / (9 + 1)).trans_le
    (optimal_factor_le one_pos (by norm_num) ω)

/-- **Steepest descent with equal eigenvalues** is exact after one step. -/
theorem steepest_descent_exact {a : ℝ} (ha : 0 < a) (e : Plane) :
    let A := (diag a a : Plane →ₗ[ℝ] Plane)
    ⟪A (e - (‖A e‖ ^ 2 / ⟪A (A e), A e⟫_ℝ) • A e),
      e - (‖A e‖ ^ 2 / ⟪A (A e), A e⟫_ℝ) • A e⟫_ℝ ≤ 0 := by
  intro A
  have h := steepest_descent_energy_le (diag_isSymmetric a a) ha le_rfl (le_inner_diag le_rfl)
    (inner_diag_le le_rfl) e
  rwa [sub_self, zero_div, zero_pow two_ne_zero, zero_mul] at h

/-- **Kantorovich's inequality is an equality** for the eigenvalues `1`, `4` and the vector
`(2, 1)`. -/
theorem kantorovich_eq : let e : Plane := !₂[2, 1 / 2]
    4 * 1 * 4 * (⟪T 1 4 e, e⟫_ℝ * ⟪T 1 4 (T 1 4 e), T 1 4 e⟫_ℝ) =
      (4 + 1) ^ 2 * (‖T 1 4 e‖ ^ 2) ^ 2 := by
  intro e
  simp only [T_apply, norm_sq_plane, inner_plane, diag_zero, diag_one]
  norm_num [e]

theorem kantorovich_diag (e : Plane) :
    4 * 1 * 4 * (⟪T 1 4 e, e⟫_ℝ * ⟪T 1 4 (T 1 4 e), T 1 4 e⟫_ℝ) ≤
      (4 + 1) ^ 2 * (‖T 1 4 e‖ ^ 2) ^ 2 :=
  kantorovich (diag_isSymmetric 1 4) one_pos (by norm_num) (le_inner_diag (by norm_num))
    (inner_diag_le (by norm_num)) e

/-- The energy and the residual: `⟪A e, e⟫ ≤ ‖A e‖² ≤ 4 ⟪A e, e⟫`. -/
theorem energy_residual (e : Plane) : 1 * ⟪T 1 4 e, e⟫_ℝ ≤ ‖T 1 4 e‖ ^ 2 ∧
    ‖T 1 4 e‖ ^ 2 ≤ 4 * ⟪T 1 4 e, e⟫_ℝ :=
  energy_le_norm_sq (diag_isSymmetric 1 4) one_pos (le_inner_diag (by norm_num))
    (inner_diag_le (by norm_num)) e

/-- **The energy of an iteration** whose eigenvalues are at most `1 / 2` in absolute value. -/
theorem energy_half (x : Plane) :
    ⟪T 2 7 (T (1 / 2) (-(1 / 3)) x), T (1 / 2) (-(1 / 3)) x⟫_ℝ ≤ (1 / 2) ^ 2 * ⟪T 2 7 x, x⟫_ℝ := by
  refine energy_apply_le (fun x => ?_) (fun x y => ?_) (by norm_num) (fun x => ?_) x
  · simp only [T_apply, inner_plane, diag_zero, diag_one]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  · simp only [T_apply, inner_plane, diag_zero, diag_one]
    ring
  · simp only [T_apply, inner_plane, diag_zero, diag_one]
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

/-- **The power method with a negative eigenvalue**: for `1` and `-2` the signs alternate, and the
normalized iterates converge with ratio `1 / 2`. -/
theorem powerMethod_negative (c : ℝ) (k : ℕ) :
    ‖((-2 : ℝ) ^ k)⁻¹ • (T 1 (-2) ^ k) (!₂[0, 1] + !₂[c, 0]) - !₂[0, 1]‖ ≤ (1 / 2) ^ k * |c| := by
  refine (norm_powerMethod_sub_le (diag_isSymmetric 1 (-2)) (diag_eigenvector 1 (-2)) (by norm_num)
    zero_le_one (fun u hu => norm_diag_orthogonal zero_le_one u hu)
      (by rw [inner_plane]; simp) k).trans_eq ?_
  rw [norm_plane]
  norm_num [Real.sqrt_sq_eq_abs]

/-- The quotient of Rayleigh in the same case. -/
theorem rayleigh_negative (k : ℕ) :
    |⟪T 1 (-2) ((T 1 (-2) ^ k) (!₂[0, 1] + !₂[1, 0])), (T 1 (-2) ^ k) (!₂[0, 1] + !₂[1, 0])⟫_ℝ /
      ‖(T 1 (-2) ^ k) (!₂[0, 1] + !₂[1, 0])‖ ^ 2 - (-2)| ≤ 3 * (1 / 4) ^ k := by
  refine (abs_rayleigh_powerMethod_sub_le (diag_isSymmetric 1 (-2)) (diag_eigenvector 1 (-2))
    (by norm_num) (fun h => by simpa using congrArg (· 1) h) zero_le_one
      (fun u hu => norm_diag_orthogonal zero_le_one u hu) (by rw [inner_plane]; simp) k).trans_eq ?_
  rw [norm_plane, norm_plane]
  norm_num

/-- **The quotient of Rayleigh is exact to second order**: `t ^ 2 / (1 + t ^ 2)` for the
perturbation `t` of the eigenvector, and the constant `r + |μ|` is attained for opposite
eigenvalues. -/
theorem rayleigh_second_order (t : ℝ) :
    |⟪T 1 (-1) (!₂[0, 1] + !₂[t, 0]), !₂[0, 1] + !₂[t, 0]⟫_ℝ /
      ‖(!₂[0, 1] + !₂[t, 0] : Plane)‖ ^ 2 - (-1)| ≤ (1 + |-1|) * t ^ 2 / (t ^ 2 + 1) ∧
    ⟪T 1 (-1) (!₂[0, 1] + !₂[t, 0]), !₂[0, 1] + !₂[t, 0]⟫_ℝ /
      ‖(!₂[0, 1] + !₂[t, 0] : Plane)‖ ^ 2 - (-1) = (1 + |-1|) * t ^ 2 / (t ^ 2 + 1) := by
  have h0 : (!₂[0, 1] + !₂[t, 0] : Plane) ≠ 0 := fun h => by simpa using congrArg (· 1) h
  constructor
  · have h := abs_rayleigh_sub_le (diag_isSymmetric 1 (-1)) (diag_eigenvector 1 (-1))
      (fun u hu => norm_diag_orthogonal zero_le_one u hu) (w := !₂[t, 0])
        (by rw [inner_plane]; simp) h0
    have h1 : ‖(!₂[t, 0] : Plane)‖ ^ 2 = t ^ 2 := by rw [norm_sq_plane]; simp
    have h2 : ‖(!₂[0, 1] + !₂[t, 0] : Plane)‖ ^ 2 = t ^ 2 + 1 := by rw [norm_sq_plane]; simp
    rw [h1, h2] at h
    rw [h2]
    exact h
  · have h3 : t ^ 2 + 1 ≠ 0 := by positivity
    simp only [T_apply, inner_plane, norm_sq_plane, diag_zero, diag_one, PiLp.add_apply]
    norm_num
    field_simp
    ring

/-- **An exact eigenpair**: the residual is zero, so `5` is an eigenvalue. -/
theorem exact_eigenvalue {n : ℕ} (hn : Module.finrank ℝ Plane = n) :
    ∃ i, (diag_isSymmetric 2 5).eigenvalues hn i = 5 := by
  obtain ⟨i, hi⟩ := exists_eigenvalue_abs_sub_mul_le (diag_isSymmetric 2 5) hn 5
    (x := !₂[0, 1]) (fun h => by simpa using congrArg (· 1) h)
  have h1 : (diag 2 5 : Plane →ₗ[ℝ] Plane) !₂[0, 1] - (5 : ℝ) • !₂[0, 1] = 0 :=
    sub_eq_zero.2 (diag_eigenvector 2 5)
  have h2 : ‖(!₂[0, 1] : Plane)‖ = 1 := by rw [norm_plane]; simp
  rw [h1, norm_zero, h2, mul_one] at hi
  exact ⟨i, sub_eq_zero.1 (abs_nonpos_iff.1 hi)⟩

/-- **The identity is perfectly conditioned**: the relative error is the relative residual. -/
theorem relative_error_identity {x : Plane} (y : Plane) (hx : x ≠ 0) :
    ‖y - x‖ / ‖x‖ = ‖x - diagEquiv 1 1 one_ne_zero one_ne_zero y‖ / ‖x‖ := by
  have h0 : diagEquiv 1 1 one_ne_zero one_ne_zero x = x := diag_one_one x
  have h1 := relative_error_le_residual (diagEquiv 1 1 one_ne_zero one_ne_zero) (y := y) hx h0
  have h2 := residual_le_relative_error (diagEquiv 1 1 one_ne_zero one_ne_zero) (y := y) hx h0
  rw [cond_one] at h1 h2
  linarith

theorem one_le_cond_shear : 1 ≤ cond shear := one_le_cond _

/-- **The series of Neumann for an imaginary number** with modulus `1 / 2`. -/
theorem neumann_complex (n : ℕ) :
    1 / (1 + 1 / 2) ≤ ‖Ring.inverse (1 - Complex.I / 2)‖ ∧
      ‖Ring.inverse (1 - Complex.I / 2) - ∑ k ∈ range n, (Complex.I / 2) ^ k‖ ≤
        (1 / 2) ^ n / (1 - 1 / 2) := by
  have h : ‖Complex.I / 2‖ = 1 / 2 := by simp
  have h1 := le_norm_inverse_one_sub (a := Complex.I / 2) (by rw [h]; norm_num)
  have h2 := norm_inverse_one_sub_sub_sum_le (a := Complex.I / 2) (by rw [h]; norm_num) n
  rw [h] at h1 h2
  exact ⟨h1, h2⟩

/-- **A stationary iteration in the plane**, with the contraction `diag (1 / 3) (1 / 2)`. -/
theorem affineIter_plane {f x : Plane} (hx : x = diag (1 / 3) (1 / 2) x + f) (x₀ : Plane) (k : ℕ) :
    ‖affineIter (diag (1 / 3) (1 / 2)) f x₀ k - x‖ ≤ (1 / 2) ^ k * ‖x₀ - x‖ ∧
      ‖affineIter (diag (1 / 3) (1 / 2)) f x₀ (k + 1) - x‖ ≤
        ‖affineIter (diag (1 / 3) (1 / 2)) f x₀ (k + 1) -
          affineIter (diag (1 / 3) (1 / 2)) f x₀ k‖ := by
  have h : ‖diag (1 / 3) (1 / 2)‖ = 1 / 2 := norm_diag (by norm_num) (by norm_num)
  have h1 := norm_affineIter_sub_le _ hx x₀ k
  have h2 := norm_affineIter_succ_sub_le _ (by rw [h]; norm_num) hx x₀ k
  rw [h] at h1 h2
  exact ⟨h1, h2.trans_eq (by norm_num)⟩

/-! ## Krylov spaces -/

/-- **One equation**: the conjugate gradient is exact after one step. -/
theorem cg_real {a : ℝ} (ha : 0 < a) (f x₀ : ℝ) :
    a * (CG.iter (a • LinearMap.id : ℝ →ₗ[ℝ] ℝ) f x₀ 1).x = f := by
  have h := CG.residual_eq_zero_of_finrank_le (A := a • LinearMap.id) f x₀
    (fun x y => by simp; ring) (fun v hv => by
      have h1 : 0 < v * v := mul_self_pos.2 hv
      simpa [mul_left_comm] using mul_pos ha h1) (n := 1) (by simp)
  rw [CG.residual_eq, sub_eq_zero] at h
  simpa using h.symm

/-- The energy with the eigenvalues `1` and `9` after `n` steps, with ratio `1 / 2`. -/
theorem cg_energy_nine (x x₀ : Plane) (n : ℕ) :
    ⟪T 1 9 (x - (CG.iter (T 1 9) (T 1 9 x) x₀ n).x), x - (CG.iter (T 1 9) (T 1 9 x) x₀ n).x⟫_ℝ ≤
      (2 * (1 / 2) ^ n / (1 + (1 / 2) ^ (2 * n))) ^ 2 * ⟪T 1 9 (x - x₀), x - x₀⟫_ℝ := by
  have h9 : √(9 : ℝ) = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq zero_le_three]
  have h := CG.energy_error_le (diag_isSymmetric 1 9) one_pos (by norm_num)
    (le_inner_diag (by norm_num)) (inner_diag_le (by norm_num)) (x := x) rfl x₀ n
  rw [h9, Real.sqrt_one, show ((3 : ℝ) - 1) / (3 + 1) = 1 / 2 by norm_num] at h
  exact h

/-- **The residual is orthogonal to the previous Krylov space**, and the error is not larger in
energy than the one of the initial guess. -/
theorem cg_orthogonal (x x₀ : Plane) :
    ⟪(CG.iter (T 2 5) (T 2 5 x) x₀ 1).r, T 2 5 x - T 2 5 x₀⟫_ℝ = 0 ∧
      ⟪T 2 5 (x - (CG.iter (T 2 5) (T 2 5 x) x₀ 1).x), x - (CG.iter (T 2 5) (T 2 5 x) x₀ 1).x⟫_ℝ ≤
        ⟪T 2 5 (x - (x₀ + 0)), x - (x₀ + 0)⟫_ℝ := by
  have h := pow_apply_mem_krylov (T 2 5) (T 2 5 x - T 2 5 x₀) (i := 0) (n := 1) one_pos
  rw [pow_zero, one_apply_eq_self] at h
  exact ⟨CG.inner_residual_eq_zero_of_mem_krylov _ _ (diag_isSymmetric 2 5)
      (T_pos two_pos (by norm_num)) h,
    CG.energy_error_le_of_mem_krylov _ _ (diag_isSymmetric 2 5) (T_pos two_pos (by norm_num)) rfl
      (Submodule.zero_mem _)⟩

theorem krylov_two_le (A : Plane →ₗ[ℝ] Plane) (r : Plane) :
    krylov A r 2 ≤ krylov A r 5 ∧ A (A r) ∈ krylov A r 3 := by
  refine ⟨krylov_mono A r (by norm_num), ?_⟩
  have h := pow_apply_mem_krylov A r (i := 0) (n := 1) one_pos
  rw [pow_zero, one_apply_eq_self] at h
  exact apply_mem_krylov A r (apply_mem_krylov A r h)

/-- **The polynomial of degree one** for the interval `[1, 9]` is `1 - t / 5`, with maximum
`4 / 5`. -/
theorem polynomial_degree_one : ∃ q : Polynomial ℝ, q.natDegree ≤ 1 ∧ q.eval 0 = 1 ∧
    ∀ t ∈ Set.Icc (1 : ℝ) 9, |q.eval t| ≤ 4 / 5 := by
  have h9 : √(9 : ℝ) = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq zero_le_three]
  obtain ⟨q, h1, h2, h3⟩ := exists_polynomial_abs_eval_le one_pos (show (1 : ℝ) ≤ 9 by norm_num) 1
  refine ⟨q, h1, h2, fun t ht => (h3 t ht).trans_eq ?_⟩
  rw [h9, Real.sqrt_one]
  norm_num

/-! ## Matrices -/

/-- **The matrix of the second difference plus one** is strictly dominant, so it is an M-matrix. -/
theorem isMMatrix_three :
    IsMMatrix (!![3, -1, 0; -1, 3, -1; 0, -1, 3] : Matrix (Fin 3) (Fin 3) ℝ) := by
  refine isMMatrix_of_diagDominant (fun i => ?_) (fun i => by fin_cases i <;> norm_num)
    fun i j h => by fin_cases i <;> fin_cases j <;> simp at h ⊢
  have h0 : univ.erase (0 : Fin 3) = {1, 2} := by decide
  have h1 : univ.erase (1 : Fin 3) = {0, 2} := by decide
  have h2 : univ.erase (2 : Fin 3) = {0, 1} := by decide
  fin_cases i <;> norm_num [h0, h1, h2]

/-- **The maximum principle**: with a nonpositive right-hand side the solution is nonpositive. -/
theorem nonpos_three {x : Fin 3 → ℝ}
    (h : (!![3, -1, 0; -1, 3, -1; 0, -1, 3] : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x ≤ 0) : x ≤ 0 :=
  isMMatrix_three.nonpos_of_mulVec_nonpos h

/-- The inverse of the same matrix has norm at most one in the maximum norm. -/
theorem norm_le_three (x : Fin 3 → ℝ) :
    ‖x‖ ≤ 1 / 1 * ‖(!![3, -1, 0; -1, 3, -1; 0, -1, 3] : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x‖ := by
  refine norm_le_of_diagDominant one_pos (fun i => ?_) x
  have h0 : univ.erase (0 : Fin 3) = {1, 2} := by decide
  have h1 : univ.erase (1 : Fin 3) = {0, 2} := by decide
  have h2 : univ.erase (2 : Fin 3) = {0, 1} := by decide
  fin_cases i <;> norm_num [h0, h1, h2]

/-- **The solution is the fixed point of Jacobi's method.** -/
theorem isJacobiStep_fixed :
    IsJacobiStep !![2, 1; 1, 2] ![3, 3] ![1, 1] (![1, 1] : Fin 2 → ℝ) := fun i => by
  fin_cases i <;> norm_num [univ.erase_eq, show (univ : Finset (Fin 2)) \ {0} = {1} by decide,
    show (univ : Finset (Fin 2)) \ {1} = {0} by decide]

/-- For this matrix the error is halved at each step. -/
theorem jacobi_half {x y : Fin 2 → ℝ} (h : IsJacobiStep !![2, 1; 1, 2] ![3, 3] x y) :
    ‖y - ![1, 1]‖ ≤ 1 / 2 * ‖x - ![1, 1]‖ := by
  have h0 : univ.erase (0 : Fin 2) = {1} := by decide
  have h1 : univ.erase (1 : Fin 2) = {0} := by decide
  refine h.norm_sub_le (by norm_num) (fun i => by fin_cases i <;> norm_num)
    (fun i => by fin_cases i <;> norm_num [h0, h1]) ?_
  ext i
  fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- **The identity of the energy of SOR** for one equation: `(1 - ω)² = 1 - (2 / ω - 1) ω²`. -/
theorem sor_energy_one {ω x y : ℝ} (hω : ω ≠ 0) (h : IsSORStep !![1] 0 ω ![x] ![y]) :
    y ^ 2 = x ^ 2 - (2 / ω - 1) * (y - x) ^ 2 := by
  have h1 := h.energy_eq (s := 0) (by ext i j; fin_cases i; fin_cases j; rfl) hω (by simp)
  simpa [dotProduct, Matrix.mulVec, pow_two] using h1

/-! ## Three point formula and leapfrog -/

/-- The second difference of `i ^ 2`. -/
theorem threePoint_sq (x : ℝ) : threePoint 1 (-2) 1 1 (fun x : ℝ => x ^ 2) x = 2 := by
  simp [threePoint]
  ring

/-- **The scheme in the plane**: the solution exists and its first step is explicit. -/
theorem leapfrog_plane (e₀ h₀ : Plane) : ∃ E H : ℕ → Plane,
    IsLeapfrog (diag 1 2) 1 0 0 E H ∧ E 0 = e₀ ∧ H 0 = h₀ := exists_leapfrog _ _ _ _ _ _

/-- Above the limit `k γ = 2` in only one direction: it is enough for the instability. -/
theorem leapfrog_plane_unbounded : ∃ E H : ℕ → Plane,
    IsLeapfrog (diag 1 3) 1 0 0 E H ∧ ∀ B, ∃ n, B < ‖E n‖ := by
  obtain ⟨E, H, h, q, hq, h1⟩ := exists_leapfrog_unbounded (C := diag 1 3) (k := 1) (γ := 3)
    (by norm_num) (diag_eigenvector 1 3) fun v => by
      rw [inner_plane, inner_plane]
      simp
  refine ⟨E, H, h, fun B => ?_⟩
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt B hq
  have h2 : ‖(!₂[0, 1] : Plane)‖ = 1 := by rw [norm_plane]; simp
  exact ⟨n, by rw [h1, h2, mul_one]; exact hn⟩

/-- **The maximum principle** for the second difference on two nodes. -/
theorem nonpos_two {x : Fin 2 → ℝ}
    (h : (!![2, -1; -1, 2] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x ≤ 0) : x ≤ 0 := by
  refine (isMMatrix_of_diagDominant (fun i => ?_) (fun i => by fin_cases i <;> norm_num)
    fun i j h => by fin_cases i <;> fin_cases j <;> simp at h ⊢).nonpos_of_mulVec_nonpos h
  have h0 : univ.erase (0 : Fin 2) = {1} := by decide
  have h1 : univ.erase (1 : Fin 2) = {0} := by decide
  fin_cases i <;> norm_num [h0, h1]

/-- With the margin `3` the norm of the inverse is at most `1 / 3`. -/
theorem norm_le_two (x : Fin 2 → ℝ) :
    ‖x‖ ≤ 1 / 3 * ‖(!![4, 1; -2, 5] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x‖ := by
  refine norm_le_of_diagDominant three_pos (fun i => ?_) x
  have h0 : univ.erase (0 : Fin 2) = {1} := by decide
  have h1 : univ.erase (1 : Fin 2) = {0} := by decide
  fin_cases i <;> norm_num [h0, h1]

/-- **The energy of one step of SOR** for a matrix of order two. -/
theorem sor_energy_two {ω : ℝ} (hω : ω ≠ 0) {x y : Fin 2 → ℝ}
    (h : IsSORStep !![4, 2; 2, 5] 0 ω x y) : 4 * y 0 ^ 2 + 4 * y 0 * y 1 + 5 * y 1 ^ 2 =
      4 * x 0 ^ 2 + 4 * x 0 * x 1 + 5 * x 1 ^ 2 -
        (2 / ω - 1) * (4 * (y 0 - x 0) ^ 2 + 5 * (y 1 - x 1) ^ 2) := by
  have h1 := h.energy_eq (s := 0) (by ext i j; fin_cases i <;> fin_cases j <;> rfl) hω (by simp)
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two] at h1
  linarith

end NumericalAnalysis.Test
