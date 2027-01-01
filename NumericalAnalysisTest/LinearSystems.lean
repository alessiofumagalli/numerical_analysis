/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Analysis.Matrix.Cholesky
public import NumericalAnalysis.Analysis.Matrix.QR
public import NumericalAnalysis.LinearAlgebra.DiagonalDominance
public import NumericalAnalysis.LinearAlgebra.JacobiGaussSeidel
public import NumericalAnalysis.LinearAlgebra.Matrix.LU
public import NumericalAnalysis.LinearAlgebra.Matrix.SOR

/-!
# Linear systems with numbers

The factorizations and the iterative methods on matrices of order two, with the numbers that one
finds by hand, and examples where a hypothesis does not hold and the conclusion is false.
-/

@[expose] public section

open Finset Matrix

namespace NumericalAnalysis.Test

theorem sum_erase_zero (f : Fin 2 → ℝ) : ∑ j ∈ univ.erase 0, f j = f 1 := by
  rw [show univ.erase (0 : Fin 2) = {1} by decide, sum_singleton]

theorem sum_erase_one (f : Fin 2 → ℝ) : ∑ j ∈ univ.erase 1, f j = f 0 := by
  rw [show univ.erase (1 : Fin 2) = {0} by decide, sum_singleton]

/-! ### Factorizations -/

/-- The factors of Gaussian elimination. -/
theorem isLU_two : IsLU !![2, 1; 4, 5] !![1, 0; 2, 1] (!![2, 1; 0, 3] : Matrix (Fin 2) (Fin 2) ℝ)
    where
  lower i j h := by
    have h : i < j := h
    fin_cases i <;> fin_cases j <;> simp_all
  lower_diag i := by fin_cases i <;> rfl
  upper i j h := by fin_cases i <;> fin_cases j <;> simp_all
  mul_eq := by ext i j; fin_cases i <;> fin_cases j <;> norm_num

/-- **Without pivoting the factorization can fail**, also for an invertible matrix. -/
theorem not_exists_isLU (L U : Matrix (Fin 2) (Fin 2) ℝ) : ¬ IsLU !![0, 1; 1, 0] L U := fun h => by
  have h1 := congrFun (congrFun h.mul_eq 0) 0
  have h2 := congrFun (congrFun h.mul_eq 1) 0
  have h3 : L 0 1 = 0 := h.lower (by decide : (0 : Fin 2) < 1)
  have h4 : U 1 0 = 0 := h.upper (by decide : (0 : Fin 2) < 1)
  simp only [Matrix.mul_apply, Fin.sum_univ_two, h3, h4, h.lower_diag] at h1 h2
  norm_num at h1 h2
  rw [h1] at h2
  norm_num at h2

/-- **The factorization is not unique** if a leading minor is zero. -/
theorem not_unique_isLU (t : ℝ) : IsLU !![0, 1; 0, 1] !![1, 0; t, 1] !![0, 1; 0, 1 - t] where
  lower i j h := by
    have h : i < j := h
    fin_cases i <;> fin_cases j <;> simp_all
  lower_diag i := by fin_cases i <;> rfl
  upper i j h := by fin_cases i <;> fin_cases j <;> simp_all
  mul_eq := by ext i j; fin_cases i <;> fin_cases j <;> norm_num

theorem isCholesky_two :
    IsCholesky !![4, 2; 2, 5] (!![2, 1; 0, 2] : Matrix (Fin 2) (Fin 2) ℝ) where
  upper i j h := by fin_cases i <;> fin_cases j <;> simp_all
  diag_pos i := by fin_cases i <;> norm_num
  mul_eq := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply]

/-- **A symmetric matrix with positive entries can have no Cholesky factor.** -/
theorem not_isCholesky (H : Matrix (Fin 2) (Fin 2) ℝ) : ¬ IsCholesky !![1, 2; 2, 1] H := fun h => by
  have h1 := h.posDef.det_pos
  norm_num [Matrix.det_fin_two] at h1

/-- A rotation with the numbers `3, 4, 5`. -/
theorem isQR_two : IsQR !![3, 7; 4, 1] !![3 / 5, 4 / 5; 4 / 5, -3 / 5]
    (!![5, 5; 0, 5] : Matrix (Fin 2) (Fin 2) ℝ) where
  orthonormal := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply]
  upper i j h := by fin_cases i <;> fin_cases j <;> simp_all
  diag_pos i := by fin_cases i <;> norm_num
  mul_eq := by ext i j; fin_cases i <;> fin_cases j <;> norm_num

/-- The factors of QR give those of Cholesky for the normal equations. -/
theorem isCholesky_of_isQR : IsCholesky (!![3, 7; 4, 1]ᴴ * !![3, 7; 4, 1])
    (!![5, 5; 0, 5] : Matrix (Fin 2) (Fin 2) ℝ) := isQR_two.isCholesky

/-! ### Diagonal dominance -/

theorem isStrictDiagDominant_two :
    IsStrictDiagDominant (!![4, -1; -2, 3] : Matrix (Fin 2) (Fin 2) ℝ) := Fin.forall_fin_two.2
    ⟨by rw [sum_erase_zero]; norm_num, by rw [sum_erase_one]; norm_num⟩

theorem isMMatrix_two : IsMMatrix (!![4, -1; -2, 3] : Matrix (Fin 2) (Fin 2) ℝ) :=
  isMMatrix_of_diagDominant isStrictDiagDominant_two (fun i => by fin_cases i <;> norm_num)
    fun i j h => by fin_cases i <;> fin_cases j <;> simp_all

/-- **Without the sign condition** a dominant matrix is not an M-matrix. -/
theorem not_isMMatrix : IsStrictDiagDominant (!![2, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℝ) ∧
    ¬ IsMMatrix (!![2, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℝ) := by
  refine ⟨Fin.forall_fin_two.2 ⟨by rw [sum_erase_zero]; norm_num, by rw [sum_erase_one]; norm_num⟩,
    fun h => ?_⟩
  · have h1 := h.offDiag_nonpos 0 1 (by decide)
    norm_num at h1

/-! ### Iterative methods, for `4 x - y = 3`, `-2 x + 3 y = 1`, with solution `(1, 1)` -/

theorem isJacobiStep_two :
    IsJacobiStep !![4, -1; -2, 3] ![3, 1] ![0, 0] (![3 / 4, 1 / 3] : Fin 2 → ℝ) :=
  Fin.forall_fin_two.2
    ⟨by rw [sum_erase_zero]; norm_num, by rw [sum_erase_one]; norm_num⟩

/-- The second component uses the first one that is already computed. -/
theorem isGaussSeidelStep_two :
    IsGaussSeidelStep !![4, -1; -2, 3] ![3, 1] ![0, 0] (![3 / 4, 5 / 6] : Fin 2 → ℝ) :=
  Fin.forall_fin_two.2
    ⟨by rw [sum_erase_zero]; norm_num, by rw [sum_erase_one]; norm_num⟩

/-- For `ω = 1` the relaxation is the method of Gauss and Seidel. -/
theorem isSORStep_one_iff {n : Type*} [Fintype n] [LinearOrder n] (A : Matrix n n ℝ)
    (b x y : n → ℝ) : IsSORStep A b 1 x y ↔ IsGaussSeidelStep A b x y :=
  forall_congr' fun i => by rw [sub_self, zero_mul, zero_add, one_mul, eq_sub_iff_add_eq]

/-- The numbers of one step with `ω = 6 / 5`. -/
theorem isSORStep_two : IsSORStep !![4, -1; -2, 3] ![3, 1] (6 / 5) ![0, 0]
    (![9 / 10, 28 / 25] : Fin 2 → ℝ) := Fin.forall_fin_two.2
    ⟨by rw [sum_erase_zero]; norm_num, by rw [sum_erase_one]; norm_num⟩

/-- The estimate of Jacobi's method on these numbers: the factor is `2 / 3`. -/
theorem jacobi_error_le : ‖![3 / 4, 1 / 3] - (![1, 1] : Fin 2 → ℝ)‖ ≤
    2 / 3 * ‖![0, 0] - (![1, 1] : Fin 2 → ℝ)‖ := by
  refine isJacobiStep_two.norm_sub_le (by norm_num) (fun i => by fin_cases i <;> norm_num)
    (Fin.forall_fin_two.2 ⟨by rw [sum_erase_zero]; norm_num [abs_of_pos], by
      rw [sum_erase_one]; norm_num [abs_of_pos]⟩)
    (by ext i; fin_cases i <;> norm_num [Matrix.mulVec, dotProduct])

/-- The bound is attained by the second component: the constant cannot be improved. -/
theorem jacobi_error_eq : ‖![3 / 4, 1 / 3] - (![1, 1] : Fin 2 → ℝ)‖ =
    2 / 3 * ‖![0, 0] - (![1, 1] : Fin 2 → ℝ)‖ := by
  have h : ∀ x y : ℝ, ‖(![x, y] : Fin 2 → ℝ)‖ = max |x| |y| := fun x y => by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_) (max_le ?_ ?_)
    · fin_cases i <;> simp
    · simpa using norm_le_pi_norm (![x, y] : Fin 2 → ℝ) 0
    · simpa using norm_le_pi_norm (![x, y] : Fin 2 → ℝ) 1
  rw [show ![3 / 4, 1 / 3] - (![1, 1] : Fin 2 → ℝ) = ![-(1 / 4), -(2 / 3)] by
    ext i; fin_cases i <;> norm_num, show ![0, 0] - (![1, 1] : Fin 2 → ℝ) = ![-1, -1] by
    ext i; fin_cases i <;> norm_num, h, h]
  norm_num [abs_of_pos]

end NumericalAnalysis.Test
