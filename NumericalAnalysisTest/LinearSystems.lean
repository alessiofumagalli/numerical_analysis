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
public import NumericalAnalysis.LinearAlgebra.Matrix.Pivoting
public import NumericalAnalysis.LinearAlgebra.Matrix.ProjectedSOR

/-!
# Linear systems with numbers

The factorizations and the iterative methods on matrices of order two, with the numbers that one
finds by hand, and examples where a hypothesis does not hold and the conclusion is false.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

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

/-- The pivots of the tridiagonal matrix of order three are `2`, `3 / 2`, `4 / 3`. -/
theorem isLU_three : IsLU !![2, -1, 0; -1, 2, -1; 0, -1, 2] !![1, 0, 0; -1 / 2, 1, 0; 0, -2 / 3, 1]
    (!![2, -1, 0; 0, 3 / 2, -1; 0, 0, 4 / 3] : Matrix (Fin 3) (Fin 3) ℝ) where
  lower i j h := by
    have h : i < j := h
    fin_cases i <;> fin_cases j <;> simp_all
  lower_diag i := by fin_cases i <;> rfl
  upper i j h := by fin_cases i <;> fin_cases j <;> simp_all
  mul_eq := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_three]

/-- **The factors exist and are unique for a dominant matrix**: here `[1, t; t, 1]`, `|t| < 1`. -/
theorem existsUnique_isLU_two {t : ℝ} (ht : |t| < 1) :
    ∃! LU : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ,
      IsLU !![1, t; t, 1] LU.1 LU.2 :=
  existsUnique_isLU_of_sum_row_lt_diag (Fin.forall_fin_two.2
    ⟨by rw [sum_erase_zero]; simpa using ht, by rw [sum_erase_one]; simpa using ht⟩)

/-- The factors of `[4, -1; -2, 3]` are the ones found by hand, and no others. -/
theorem isLU_iff (L U : Matrix (Fin 2) (Fin 2) ℝ) : IsLU !![4, -1; -2, 3] L U ↔
    L = !![1, 0; -1 / 2, 1] ∧ U = !![4, -1; 0, 5 / 2] := by
  have h0 : IsLU !![4, -1; -2, 3] !![1, 0; -1 / 2, 1]
      (!![4, -1; 0, 5 / 2] : Matrix (Fin 2) (Fin 2) ℝ) :=
    { lower := fun i j h => by
        have h : i < j := h
        fin_cases i <;> fin_cases j <;> simp_all
      lower_diag := fun i => by fin_cases i <;> rfl
      upper := fun i j h => by fin_cases i <;> fin_cases j <;> simp_all
      mul_eq := by ext i j; fin_cases i <;> fin_cases j <;> norm_num }
  refine ⟨fun h => ?_, fun h => by rw [h.1, h.2]; exact h0⟩
  have h1 := (existsUnique_isLU_of_sum_row_lt_diag (A := !![4, -1; -2, 3]) (Fin.forall_fin_two.2
    ⟨by rw [sum_erase_zero]; norm_num, by rw [sum_erase_one]; norm_num⟩)).unique
      (y₁ := (L, U)) (y₂ := (_, _)) h h0
  exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩

/-- **With an exchange of rows the factorization exists**, for `[0, 1; 1, t]`, and the exchange is
necessary. -/
theorem exists_perm_isLU_swap (t : ℝ) : ∃ L U : Matrix (Fin 2) (Fin 2) ℝ,
    IsLU ((!![0, 1; 1, t] : Matrix (Fin 2) (Fin 2) ℝ).submatrix (Equiv.swap 0 1) id) L U := by
  obtain ⟨σ, L, U, h⟩ := exists_perm_isLU (A := !![0, 1; 1, t]) (by simp [Matrix.det_fin_two])
  have h0 : ∀ σ : Equiv.Perm (Fin 2), σ = 1 ∨ σ = Equiv.swap 0 1 := by decide
  rcases h0 σ with rfl | rfl
  · have h1 := congrFun (congrFun h.mul_eq 0) 0
    have h2 := congrFun (congrFun h.mul_eq 1) 0
    have h3 : L 0 1 = 0 := h.lower (by decide : (0 : Fin 2) < 1)
    have h4 : U 1 0 = 0 := h.upper (by decide : (0 : Fin 2) < 1)
    simp only [Matrix.mul_apply, Fin.sum_univ_two, h3, h4, h.lower_diag] at h1 h2
    norm_num at h1 h2
    rw [h1] at h2
    norm_num at h2
  · exact ⟨L, U, h⟩

/-- Every invertible matrix of order three with rational entries has its factors after an exchange
of the rows, and the determinant is the product of the pivots up to the sign. -/
theorem det_eq_pivots {A : Matrix (Fin 3) (Fin 3) ℚ} (hA : A.det ≠ 0) :
    ∃ (σ : Equiv.Perm (Fin 3)) (U : Matrix (Fin 3) (Fin 3) ℚ),
      Equiv.Perm.sign σ * A.det = U 0 0 * U 1 1 * U 2 2 := by
  obtain ⟨σ, L, U, h⟩ := exists_perm_isLU hA
  refine ⟨σ, U, ?_⟩
  have h1 : (A.submatrix σ id).det = Equiv.Perm.sign σ * A.det := by
    simpa using Matrix.det_permute σ A
  rw [← h1, ← h.mul_eq, det_mul, det_of_isLowerTriangular L h.lower,
    det_of_isUpperTriangular h.upper, Fin.prod_univ_three, Fin.prod_univ_three, h.lower_diag,
    h.lower_diag, h.lower_diag, one_mul, one_mul, one_mul]

/-- The factor of `[4, 2; 2, 5]` is the one found by hand, and no other. -/
theorem isCholesky_iff (H : Matrix (Fin 2) (Fin 2) ℝ) :
    IsCholesky !![4, 2; 2, 5] H ↔ H = !![2, 1; 0, 2] :=
  ⟨fun h => (existsUnique_isCholesky isCholesky_two.posDef).unique h isCholesky_two,
    fun h => h ▸ isCholesky_two⟩

/-- **A Hermitian matrix with complex entries.** -/
theorem isCholesky_complex : IsCholesky !![1, Complex.I; -Complex.I, 2]
    (!![1, Complex.I; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) where
  upper i j h := by fin_cases i <;> fin_cases j <;> simp_all
  diag_pos i := by fin_cases i <;> simp
  mul_eq := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    norm_num

theorem existsUnique_isCholesky_complex : ∃! H : Matrix (Fin 2) (Fin 2) ℂ,
    IsCholesky !![1, Complex.I; -Complex.I, 2] H :=
  existsUnique_isCholesky isCholesky_complex.posDef

/-- **The entries of the factor do not grow**: the bound of each column is the square root of the
diagonal entry, here `√5` for the second one. -/
theorem isCholesky_entry_le {H : Matrix (Fin 2) (Fin 2) ℝ} (h : IsCholesky !![4, 2; 2, 5] H)
    (i : Fin 2) : ‖H i 1‖ ≤ √5 := by simpa using h.norm_apply_le i 1

/-- The bound is attained by a diagonal matrix. -/
theorem isCholesky_diag {a : ℝ} (ha : 0 < a) : IsCholesky !![a ^ 2] (!![a] : Matrix _ _ ℝ) ∧
    ‖(!![a] : Matrix (Fin 1) (Fin 1) ℝ) 0 0‖ = √((!![a ^ 2] : Matrix (Fin 1) (Fin 1) ℝ) 0 0) := by
  have h : IsCholesky !![a ^ 2] (!![a] : Matrix (Fin 1) (Fin 1) ℝ) :=
    { upper := fun i j h => absurd h (by simp [Subsingleton.elim i j])
      diag_pos := fun i => by fin_cases i; exact ha
      mul_eq := by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, sq] }
  refine ⟨h, le_antisymm (by simpa using h.norm_apply_le 0 0) ?_⟩
  simp [Real.sqrt_sq ha.le, abs_of_pos ha]

/-- **A matrix with three rows and two columns.** -/
theorem isQR_three : IsQR !![3, 0; 4, 5; 0, 4] !![3 / 5, -12 / 25; 4 / 5, 9 / 25; 0, 4 / 5]
    (!![5, 4; 0, 5] : Matrix (Fin 2) (Fin 2) ℝ) where
  orthonormal := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_three]
  upper i j h := by fin_cases i <;> fin_cases j <;> simp_all
  diag_pos i := by fin_cases i <;> norm_num
  mul_eq := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

theorem injective_three :
    Function.Injective (!![3, 0; 4, 5; 0, 4] : Matrix (Fin 3) (Fin 2) ℝ).mulVec := fun x y h => by
  have h0 := congrFun h 0
  have h2 := congrFun h 2
  ext i
  fin_cases i
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h2

/-- The factors are only these. -/
theorem isQR_three_iff (Q : Matrix (Fin 3) (Fin 2) ℝ) (R : Matrix (Fin 2) (Fin 2) ℝ) :
    IsQR !![3, 0; 4, 5; 0, 4] Q R ↔
      Q = !![3 / 5, -12 / 25; 4 / 5, 9 / 25; 0, 4 / 5] ∧ R = !![5, 4; 0, 5] := by
  refine ⟨fun h => ?_, fun h => by rw [h.1, h.2]; exact isQR_three⟩
  have h1 := (existsUnique_isQR injective_three).unique (y₁ := (Q, R)) (y₂ := (_, _)) h isQR_three
  exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩

/-- **Dependent columns have no factors**: the injectivity is necessary. -/
theorem not_isQR (Q : Matrix (Fin 2) (Fin 2) ℝ) (R : Matrix (Fin 2) (Fin 2) ℝ) :
    ¬ IsQR !![1, 1; 1, 1] Q R := fun h => by
  have h1 := h.isCholesky.posDef.det_pos
  norm_num [Matrix.det_fin_two, Matrix.mul_apply] at h1

/-- For an invertible matrix the two factors exist. -/
theorem existsUnique_isQR_of_det {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det ≠ 0) :
    ∃! QR : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ, IsQR A QR.1 QR.2 :=
  existsUnique_isQR (Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det A).2 hA.isUnit))

/-- **The normal equations by the factors**: for the data `(19, -3, 19)` the solution is
`(1, 1)`. -/
theorem normal_equations_three :
    let A : Matrix (Fin 3) (Fin 2) ℝ := !![3, 0; 4, 5; 0, 4]
    Aᴴ *ᵥ (A *ᵥ ![1, 1]) = Aᴴ *ᵥ ![19, -3, 19] :=
  (isQR_three.normal_equations_iff _ _).2 (by
    ext i; fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three])

theorem normal_equations_two (x b : Fin 2 → ℝ) :
    !![3, 7; 4, 1]ᴴ *ᵥ (!![3, 7; 4, 1] *ᵥ x) = !![3, 7; 4, 1]ᴴ *ᵥ b ↔
      5 * x 0 + 5 * x 1 = 3 / 5 * b 0 + 4 / 5 * b 1 ∧ 5 * x 1 = 4 / 5 * b 0 - 3 / 5 * b 1 := by
  rw [isQR_two.normal_equations_iff, funext_iff, Fin.forall_fin_two]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg, neg_div]

/-- **The mean is the best constant**, in the sense of least squares. -/
theorem least_squares_mean (b : EuclideanSpace ℝ (Fin 2)) (c : ℝ) :
    (∀ d : ℝ, ‖c • !₂[1, 1] - b‖ ≤ ‖d • !₂[1, 1] - b‖) ↔ c = (b 0 + b 1) / 2 := by
  have h := norm_sub_le_iff_inner_eq_zero
    (LinearMap.toSpanSingleton ℝ (EuclideanSpace ℝ (Fin 2)) !₂[1, 1]) (b := b) (x := c)
  simp only [LinearMap.toSpanSingleton_apply] at h
  rw [h]
  simp only [PiLp.inner_apply, Fin.sum_univ_two, PiLp.sub_apply, PiLp.smul_apply]
  constructor
  · intro h1
    have h2 := h1 1
    norm_num at h2
    linarith
  · rintro rfl d
    norm_num
    ring

/-- The distance of the point `(0, 1)` from the line through `(1, 1)` is the one from
`(1 / 2, 1 / 2)`. -/
theorem least_squares_line (d : ℝ) :
    √(1 / 2) ≤ ‖d • !₂[1, 1] - (!₂[0, 1] : EuclideanSpace ℝ _)‖ := by
  have h := (least_squares_mean !₂[0, 1] (1 / 2)).2 (by norm_num) d
  refine le_trans (le_of_eq ?_) h
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  norm_num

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

/-- The estimate of the method of Gauss and Seidel on the same numbers. -/
theorem gaussSeidel_error_le : ‖![3 / 4, 5 / 6] - (![1, 1] : Fin 2 → ℝ)‖ ≤
    2 / 3 * ‖![0, 0] - (![1, 1] : Fin 2 → ℝ)‖ := by
  refine isGaussSeidelStep_two.norm_sub_le (by norm_num) (by norm_num)
    (fun i => by fin_cases i <;> norm_num)
    (Fin.forall_fin_two.2 ⟨by rw [sum_erase_zero]; norm_num [abs_of_pos], by
      rw [sum_erase_one]; norm_num [abs_of_pos]⟩)
    (by ext i; fin_cases i <;> norm_num [Matrix.mulVec, dotProduct])

/-- For a triangular system the method of Gauss and Seidel is exact after one step, with the factor
`θ = 1 / 2` as for any other dominant matrix. -/
theorem gaussSeidel_triangular {x y : Fin 2 → ℝ}
    (h : IsGaussSeidelStep !![2, 0; 1, 2] ![2, 3] x y) : y = ![1, 1] ∧
      ‖y - ![1, 1]‖ ≤ 1 / 2 * ‖x - ![1, 1]‖ := by
  refine ⟨?_, h.norm_sub_le (by norm_num) (by norm_num) (fun i => by fin_cases i <;> norm_num)
    (Fin.forall_fin_two.2 ⟨by rw [sum_erase_zero]; norm_num, by rw [sum_erase_one]; norm_num⟩)
    (by ext i; fin_cases i <;> norm_num [Matrix.mulVec, dotProduct])⟩
  have h0 := h 0
  have h1 := h 1
  rw [sum_erase_zero] at h0
  rw [sum_erase_one] at h1
  change 2 * y 0 + 0 * (if (1 : Fin 2) < 0 then y 1 else x 1) = 2 at h0
  change 2 * y 1 + 1 * (if (0 : Fin 2) < 1 then y 0 else x 0) = 3 at h1
  rw [ite_eq_left (by decide)] at h1
  ext i
  fin_cases i
  · change y 0 = 1
    linarith
  · change y 1 = 1
    linarith

/-- The triangular parts of a matrix, and the splitting for `ω = 1 / 2`. -/
theorem triangular_parts : strictLower !![4, -1; -2, 3] = !![0, 0; -2, (0 : ℝ)] ∧
    strictUpper !![4, -1; -2, 3] = !![0, -1; 0, (0 : ℝ)] ∧
      sorSplitting !![4, -1; -2, 3] (1 / 2) = !![8, 0; -2, 6] := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [strictLower, strictUpper, sorSplitting]

/-- A matrix is the sum of its diagonal and of the two triangular parts. -/
theorem triangular_decomposition {n : Type*} [LinearOrder n] (A : Matrix n n ℝ) :
    diagonal (fun i => A i i) + strictLower A + strictUpper A = A ∧
      sorSplitting A 1 + strictUpper A = A := by
  have h : diagonal (fun i => A i i) + strictLower A + strictUpper A = A := by
    ext i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [strictLower, strictUpper, h, h.ne, h.not_gt]
    · simp [strictLower, strictUpper]
    · simp [strictLower, strictUpper, h, h.ne', h.not_gt]
  exact ⟨h, by simpa [sorSplitting] using h⟩

theorem posDef_two : (!![4, 2; 2, 5] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := isCholesky_two.posDef

/-- **SOR converges for `0 < ω < 2`** and a positive definite matrix: the energy of the error is
reduced by a factor less than one. -/
theorem sor_energy {ω : ℝ} (h0 : 0 < ω) (h2 : ω < 2) : ∃ q < 1, ∀ x y : Fin 2 → ℝ,
    IsSORStep !![4, 2; 2, 5] 0 ω x y →
      y ⬝ᵥ !![4, 2; 2, 5] *ᵥ y ≤ q * (x ⬝ᵥ !![4, 2; 2, 5] *ᵥ x) := by
  obtain ⟨q, hq, -, h⟩ := exists_sor_energy_le posDef_two h0 h2
  exact ⟨q, hq, fun x y hxy => by simpa using h 0 0 x y (by simp) hxy⟩

/-- For a number the factor is `(1 - ω) ^ 2`: it is less than one only for `0 < ω < 2`. -/
theorem sor_number (ω x : ℝ) : IsSORStep !![1] 0 ω ![x] ![(1 - ω) * x] := fun i => by
  fin_cases i
  simp

theorem sor_number_factor {ω : ℝ} (h0 : 0 < ω) (h2 : ω < 2) : (1 - ω) ^ 2 < 1 := by
  have h1 : (!![1] : Matrix (Fin 1) (Fin 1) ℝ).PosDef := by
    simpa using (isCholesky_diag one_pos).1.posDef
  obtain ⟨q, hq, -, h⟩ := exists_sor_energy_le h1 h0 h2
  have h3 := h 0 0 ![1] ![(1 - ω) * 1] (by simp) (sor_number ω 1)
  simp [Matrix.mulVec, dotProduct] at h3
  nlinarith

/-- **The relaxation parameter is at distance at most one from one**: an eigenvalue of the matrix
of the iteration is not smaller than `|1 - ω|`. For a diagonal matrix it is that number. -/
theorem sor_eigenvalue (ω : ℂ) :
    ∃ μ ∈ spectrum ℂ ((1 - ω) • (1 : Matrix (Fin 2) (Fin 2) ℂ)), ‖1 - ω‖ ≤ ‖μ‖ := by
  refine exists_eigenvalue_sor (A := (1 : Matrix (Fin 2) (Fin 2) ℂ)) (by simp) (ω := ω) ?_
  have h1 : strictLower (1 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [strictLower]
  have h2 : strictUpper (1 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [strictUpper]
  rw [h1, h2]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The matrix of the iteration for `[2, 1; 1, 2]` and `ω = 1`, with eigenvalues `0` and
`1 / 4`. -/
theorem gaussSeidel_eigenvalue :
    ∃ μ ∈ spectrum ℂ (!![0, -1 / 2; 0, 1 / 4] : Matrix (Fin 2) (Fin 2) ℂ), ‖(1 : ℂ) - 1‖ ≤ ‖μ‖ := by
  refine exists_eigenvalue_sor (A := !![2, 1; 1, 2])
    (fun i => by fin_cases i <;> simp) (ω := 1) ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [strictLower, strictUpper, Matrix.mul_apply, Fin.sum_univ_two]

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
