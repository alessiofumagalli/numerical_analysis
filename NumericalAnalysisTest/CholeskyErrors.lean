/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Analysis.Matrix.Cholesky
public import NumericalAnalysis.FloatingPoint.Cholesky
public import NumericalAnalysisTest.DiagonalScaling
public import NumericalAnalysisTest.LinearSystemErrors
public import NumericalAnalysisTest.LinearSystems

/-!
# The method of Cholesky with rounding errors: numbers

A factor computed with an error of one percent, a matrix for which the method breaks down with an
error of ten percent, and a matrix which is not positive definite any more after the rounding of
its entries to one digit, unless the diagonal is increased.
-/

@[expose] public section

open Finset Matrix

namespace NumericalAnalysis.Test

variable {n : ℕ} {u : ℝ}

/-! ### Pivots and factors -/

/-- The pivot without errors. -/
theorem floatPivot_exact (A R : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    floatPivot A R 0 0 j = A j j - ∑ k with k < j, R k j ^ 2 := by
  rw [floatPivot, floatDot_extend]
  simp only [sq]

/-- The first pivot has no errors. -/
theorem floatPivot_first (A R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (ε δ : ℕ → ℝ) :
    floatPivot A R ε δ 0 = A 0 0 := rfl

/-- A sum over the indices up to `i`, for a product of triangular factors. -/
theorem mul_apply_triangular {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.IsUpperTriangular)
    (i j : Fin n) : (Rᵀ * R) i j = ∑ k with k < i, R k i * R k j + R i i * R i j := by
  rw [Matrix.mul_apply, ← sum_col_mul_eq hR i]
  rfl

/-- **The exact factor is among those that can be computed.** -/
theorem isFloatCholesky_of_isCholesky {A R : Matrix (Fin n) (Fin n) ℝ} (h : IsCholesky A R)
    (hu : 0 ≤ u) : IsFloatCholesky u A R n where
  upper := h.upper
  eq_of_lt i j _ _ := by
    convert isRoundedQuotient_exact hu _ _ _ _ _ using 1
    rw [← h.mul_eq, conjTranspose_eq_transpose_of_trivial, mul_apply_triangular h.upper,
      add_sub_cancel_left, mul_div_cancel_left₀ _ (h.diag_pos i).ne']
  diag j _ := by
    have h1 : floatPivot A R 0 0 j = R j j ^ 2 := by
      rw [floatPivot_exact, ← h.mul_eq, conjTranspose_eq_transpose_of_trivial,
        mul_apply_triangular h.upper]
      simp only [← sq, add_sub_cancel_left]
    refine ⟨0, 0, 0, fun _ => by simpa using hu, fun _ => by simpa using hu, by simpa using hu, ?_⟩
    rw [h1, Real.sqrt_sq (h.diag_pos j).le, add_zero, mul_one]
    exact ⟨pow_pos (h.diag_pos j) 2, rfl⟩

/-- **Without errors the method gives the factor of Cholesky.** -/
theorem isFloatCholesky_zero {A R : Matrix (Fin n) (Fin n) ℝ} (h : IsFloatCholesky 0 A R n)
    (hA : A.IsSymm) : IsCholesky A R where
  upper := h.upper
  diag_pos j := by
    obtain ⟨ε, δ, η, -, -, hη, hp, h1⟩ := h.diag j j.isLt
    rw [h1, abs_nonpos_iff.mp hη, add_zero, mul_one]
    exact Real.sqrt_pos.mpr hp
  mul_eq := by
    ext i j
    have h1 := h.abs_sub_le hA le_rfl (by simp) i.isLt j.isLt
    rw [mul_zero, zero_div, zero_mul, abs_nonpos_iff, sub_eq_zero] at h1
    exact h1

/-- The factor `[2, 1; 0, 2]` of `[4, 2; 2, 5]` can be computed, whatever `u` is. -/
theorem isFloatCholesky_exact (hu : 0 ≤ u) : IsFloatCholesky u !![4, 2; 2, 5] !![2, 1; 0, 2] 2 :=
  isFloatCholesky_of_isCholesky isCholesky_two hu

/-- **A factor with an error of one percent** in the first square root, and no other error. -/
theorem isFloatCholesky_two :
    IsFloatCholesky (1 / 100) !![4, 101 / 50; 101 / 50, 5] !![101 / 50, 1; 0, 2] 2 where
  upper i j (hij : j < i) := by fin_cases i <;> fin_cases j <;> simp_all
  eq_of_lt i j hij _ := by
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by
      revert i j
      decide
    convert isRoundedQuotient_exact (by norm_num : (0 : ℝ) ≤ 1 / 100) _ _ _ _ _ using 1
    norm_num [sum_filter, Fin.sum_univ_two]
  diag j _ := by
    have h4 : √(4 : ℝ) = 2 := by rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
    fin_cases j
    · refine ⟨0, 0, 1 / 100, by simp, by simp, by norm_num [abs_of_pos], ?_⟩
      rw [floatPivot_exact]
      norm_num [sum_filter, Fin.sum_univ_two, h4]
    · refine ⟨0, 0, 0, by simp, by simp, by simp, ?_⟩
      rw [floatPivot_exact]
      norm_num [sum_filter, Fin.sum_univ_two, h4]

/-- **The bound of Demmel and the error** of this factor, which is the one of a square:
`201 / 2500` against `6 / 47`. -/
theorem isFloatCholesky_two_error {R : Matrix (Fin 2) (Fin 2) ℝ}
    (hR : R = !![101 / 50, 1; 0, 2]) :
    |(Rᵀ * R) 0 0 - 4| = 201 / 2500 ∧ |(Rᵀ * R) 0 0 - 4| ≤ 6 / 47 := by
  refine ⟨by norm_num [hR, Matrix.mul_apply, Fin.sum_univ_two, abs_of_pos], ?_⟩
  have h := isFloatCholesky_two.abs_sub_le_sqrt (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
    (by norm_num) (by norm_num) (i := 0) (j := 0) (by simp) (by simp)
  rw [Real.mul_self_sqrt (by simp), ← hR] at h
  exact h.trans_eq (by norm_num)

/-- **The columns do not grow**, for any matrix of order nine with ones on the diagonal and
`u = 1 / 100`: the sum of the squares is at most `9 / 8`. -/
theorem isFloatCholesky_columns {A R : Matrix (Fin 9) (Fin 9) ℝ}
    (h : IsFloatCholesky (1 / 100) A R 9) (hA : A.IsSymm) (h1 : ∀ i, A i i = 1) (i j : Fin 9) :
    ∑ k, R k j ^ 2 ≤ 9 / 8 ∧ ∑ k, |R k i| * |R k j| ≤ 9 / 8 := by
  have h2 := h.sum_sq_le hA (by norm_num) (by norm_num) j.isLt
  have h3 := h.sum_abs_mul_abs_le hA (by norm_num) (by norm_num) i.isLt j.isLt
  rw [h1] at h2
  rw [h1, h1] at h3
  norm_num at h2 h3
  exact ⟨h2, h3⟩

/-! ### Breakdown -/

/-- **The method breaks down for a positive definite matrix**, with relative errors of ten percent
in the first column: the second pivot is negative. The smallest eigenvalue is `1 / 100`, and the
theorem asks for more than `3 / 2`. -/
theorem cholesky_breakdown : (!![1, 99 / 100; 99 / 100, 1] : Matrix (Fin 2) (Fin 2) ℝ).PosDef ∧
    IsFloatCholesky (1 / 10) !![1, 99 / 100; 99 / 100, 1] !![9 / 10, 121 / 100; 0, 0] 1 ∧
    floatPivot !![1, 99 / 100; 99 / 100, 1] !![9 / 10, 121 / 100; 0, 0] 0 0 1 < 0 := by
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
    · ext i j
      fin_cases i <;> fin_cases j <;> rfl
    · have h1 : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
        by_contra! h
        exact hx (funext (Fin.forall_fin_two.mpr h))
      have h2 : 0 < x 0 ^ 2 + x 1 ^ 2 := by rcases h1 with h | h <;> positivity
      simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, of_apply, cons_val',
        cons_val_zero, cons_val_one, cons_val_fin_one]
      nlinarith [sq_nonneg (x 0 + x 1)]
  · intro i j (hij : j < i)
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i j hij hj
    exact absurd (Fin.lt_def.mp hij) (by omega)
  · intro j hj
    obtain rfl : j = 0 := Fin.ext (by simpa using hj)
    refine ⟨0, 0, -(1 / 10), by simp, by simp, by norm_num [abs_of_pos], ?_⟩
    rw [floatPivot_first]
    norm_num
  · rw [floatPivot_exact]
    norm_num [sum_filter, Fin.sum_univ_two]

/-- **No breakdown for `[4, 2; 2, 5]`** with errors of one percent, for any rule of rounding. -/
theorem cholesky_no_breakdown {R : Matrix (Fin 2) (Fin 2) ℝ}
    (h : IsFloatCholesky (1 / 100) !![4, 2; 2, 5] R 1)
    (hR : IsRoundedQuotient (1 / 100) 2 (R · 0) (R · 1) (R 0 0) 0 (R 0 1)) {ε δ : ℕ → ℝ}
    (hε : ∀ k, |ε k| ≤ 1 / 100) (hδ : ∀ k, |δ k| ≤ 1 / 100) :
    0 < floatPivot !![4, 2; 2, 5] R ε δ 1 := by
  refine IsFloatCholesky.floatPivot_pos (m := 1) (u := 1 / 100) (lam := 1 / 2) h
    (by ext i j; fin_cases i <;> fin_cases j <;> rfl) (Fin.forall_fin_two.mpr ⟨by simp, by simp⟩)
    (by norm_num) (by norm_num) (fun x => ?_) (by norm_num) (fun i hi => ?_) hε hδ
  · simp only [dotProduct, mulVec, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
      cons_val_one, cons_val_fin_one]
    nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]
  · obtain rfl : i = 0 := Fin.ext (by simpa using hi)
    exact hR

/-- **The same matrix can break the method** also for `u = 1 / 90`, by the general theorem: the
smallest eigenvalue `1 / 100` is less than `u / (1 + u) = 1 / 91`. -/
theorem cholesky_can_break : ∃ (m : Fin 2) (R : Matrix (Fin 2) (Fin 2) ℝ) (ε δ : ℕ → ℝ),
    IsFloatCholesky (1 / 90) !![1, 99 / 100; 99 / 100, 1] R m ∧ (∀ k, |ε k| ≤ 1 / 90) ∧
      (∀ k, |δ k| ≤ 1 / 90) ∧ floatPivot !![1, 99 / 100; 99 / 100, 1] R ε δ m ≤ 0 := by
  obtain ⟨m, R, ε, δ, h, -, h1⟩ := exists_floatPivot_nonpos
    (A := !![1, 99 / 100; 99 / 100, 1]) (u := 1 / 90) (x := ![1, -1])
    (by ext i j; fin_cases i <;> fin_cases j <;> rfl) (Fin.forall_fin_two.mpr ⟨by simp, by simp⟩)
    (by norm_num) (fun h => one_ne_zero (congrFun h 0)) (by
      simp only [dotProduct, mulVec, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
        cons_val_one, cons_val_fin_one]
      norm_num)
  exact ⟨m, R, ε, δ, h, h1⟩

/-- **A singular matrix stops the exact method**: the matrix of ones, of any order from two. -/
theorem cholesky_ones : ∃ (m : Fin (n + 2)) (R : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ),
    IsFloatCholesky 0 (of fun _ _ => 1) R m ∧ 1 ≤ ∑ k with k < m, R k m ^ 2 := by
  obtain ⟨m, R, ε, δ, h, -, hε, hδ, h1⟩ := exists_floatPivot_nonpos
    (A := (of fun _ _ => 1 : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ)) (u := 0)
    (x := Pi.single 0 1 - Pi.single 1 1) (by ext; rfl) (by simp) le_rfl
    (fun h => by simpa using congrFun h 0) (by simp [mulVec_sub, dotProduct])
  have h2 : ε = 0 := funext fun k => by simpa using hε k
  have h3 : δ = 0 := funext fun k => by simpa using hδ k
  rw [h2, h3, floatPivot_exact] at h1
  exact ⟨m, R, h, by simpa using h1⟩

/-- **A certificate in double precision**: if the method reaches the end for a matrix of order
`1000`, the matrix is positive semidefinite up to `2 ^ (-33)` times the diagonal. -/
theorem cholesky_certificate {A R : Matrix (Fin 1000) (Fin 1000) ℝ}
    (h : IsFloatCholesky (1 / 2 ^ 53) A R 1000) (hA : A.IsSymm) (x : Fin 1000 → ℝ) :
    -(1 / 2 ^ 33 * ∑ i, A i i * x i ^ 2) ≤ x ⬝ᵥ A *ᵥ x := by
  refine le_trans (neg_le_neg (mul_le_mul_of_nonneg_right (by norm_num) (sum_nonneg fun i _ => ?_)))
    (h.neg_le_dotProduct_mulVec hA (by norm_num) (by norm_num) x)
  exact mul_nonneg (h.diag_pos hA (by norm_num) (by norm_num) i.isLt).le (sq_nonneg _)

/-- Without errors: the method reaches the end only for a positive semidefinite matrix. -/
theorem cholesky_certificate_exact {A R : Matrix (Fin n) (Fin n) ℝ} (h : IsFloatCholesky 0 A R n)
    (hA : A.IsSymm) (x : Fin n → ℝ) : 0 ≤ x ⬝ᵥ A *ᵥ x := by
  simpa using h.neg_le_dotProduct_mulVec hA le_rfl (by simp) x

/-! ### A matrix rounded to one digit -/

/-- **The rounding to one digit of a positive definite matrix is not positive definite.** -/
theorem rounded_not_posSemidef :
    (!![1, 96 / 100; 96 / 100, 93 / 100] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef ∧
      ¬(!![1, 1; 1, 9 / 10] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
  refine ⟨posSemidef_two one_pos (by norm_num), fun h => ?_⟩
  have h1 := h.det_nonneg
  rw [det_fin_two_of] at h1
  norm_num at h1

/-- **With the double of the diagonal the method does not break down**, with relative errors of five
percent in the entries and in the operations. -/
theorem rounded_no_breakdown {R : Matrix (Fin 2) (Fin 2) ℝ}
    (h : IsFloatCholesky (1 / 20) !![2, 1; 1, 19 / 10] R 1)
    (hR : IsRoundedQuotient (1 / 20) 1 (R · 0) (R · 1) (R 0 0) 0 (R 0 1)) {ε δ : ℕ → ℝ}
    (hε : ∀ k, |ε k| ≤ 1 / 20) (hδ : ∀ k, |δ k| ≤ 1 / 20) :
    0 < floatPivot !![2, 1; 1, 19 / 10] R ε δ 1 := by
  refine IsFloatCholesky.floatPivot_pos_of_rounded (m := 1) (u := 1 / 20) (lam := 0) (μ := 43 / 100)
    (N := 1) h rounded_not_posSemidef.1 (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
    (Fin.forall_fin_two.mpr ⟨by simp, by simp⟩) (by norm_num) (by norm_num) (fun i => ?_)
    (fun x => ?_) (fun i j hij => ?_) (fun i => ?_) (by norm_num) (fun i hi => ?_) hε hδ
  · refine card_le_one.mpr fun j hj k hk => ?_
    have h1 : ∀ i j k : Fin 2, j ≠ i → k ≠ i → j = k := by decide
    exact h1 i j k (mem_filter.mp hj).2.1 (mem_filter.mp hk).2.1
  · have h1 := rounded_not_posSemidef.1.dotProduct_mulVec_nonneg x
    rw [star_trivial] at h1
    rwa [zero_mul]
  · fin_cases i <;> fin_cases j <;> simp_all [abs_of_pos] <;> norm_num [abs_of_pos]
  · fin_cases i <;> norm_num
  · obtain rfl : i = 0 := Fin.ext (by simpa using hi)
    exact hR

/-- **Half precision**, `u = 2 ^ (-11)`, and order ten: an increase of the diagonal by seven percent
is enough for every positive semidefinite matrix. -/
theorem cholesky_half_precision {A C R : Matrix (Fin 10) (Fin 10) ℝ} {m : Fin 10}
    (h : IsFloatCholesky (1 / 2 ^ 11) C R m) (hA : A.PosSemidef) (hA0 : ∀ i, 0 < A i i)
    (hC : C.IsSymm) (hoff : ∀ i j, i ≠ j → |C i j - A i j| ≤ 1 / 2 ^ 11 * |A i j|)
    (hdiag : ∀ i, 107 / 100 * A i i ≤ C i i)
    (hm : ∀ i < m, IsRoundedQuotient (1 / 2 ^ 11) (C i m) (R · i) (R · m) (R i i) i (R i m))
    {ε δ : ℕ → ℝ} (hε : ∀ k, |ε k| ≤ 1 / 2 ^ 11) (hδ : ∀ k, |δ k| ≤ 1 / 2 ^ 11) :
    0 < floatPivot C R ε δ m := by
  refine h.floatPivot_pos_of_rounded hA hC (fun i => ?_) (by norm_num) (by norm_num) (N := 9)
    (lam := 0) (μ := 6 / 100) (fun i => ?_) (fun x => ?_) hoff (fun i => ?_) (by norm_num) hm hε hδ
  · linarith [hA0 i, hdiag i]
  · refine (card_le_card fun j hj => ?_).trans_eq (card_erase_of_mem (mem_univ i))
    exact mem_erase.mpr ⟨(mem_filter.mp hj).2.1, mem_univ j⟩
  · simpa using hA.dotProduct_mulVec_nonneg x
  · norm_num
    linarith [hA0 i, hdiag i]

/-! ### Linear systems -/

/-- Without errors the two triangular systems give the solution. -/
theorem cholesky_solve_exact {A R : Matrix (Fin n) (Fin n) ℝ} {b x y : Fin n → ℝ}
    (h : IsFloatCholesky 0 A R n) (hA : A.IsSymm) (hy : IsForwardSubstitution 0 Rᵀ b y)
    (hx : IsBackwardSubstitution 0 R y x) : A *ᵥ x = b := by
  obtain ⟨E, hE, h1⟩ := h.exists_solve hA hy hx le_rfl (by simp)
  have h2 : E = 0 := by
    ext i j
    simpa using hE i j
  rwa [h2, add_zero] at h1

/-- **The residual of the computed solution**: with ones on the diagonal, two unknowns and
`u = 1 / 1000`, it is less than one percent of the sum of the unknowns. -/
theorem cholesky_residual {c : ℝ} {R : Matrix (Fin 2) (Fin 2) ℝ} {b x y : Fin 2 → ℝ}
    (h : IsFloatCholesky (1 / 1000) !![1, c; c, 1] R 2)
    (hy : IsForwardSubstitution (1 / 1000) Rᵀ b y) (hx : IsBackwardSubstitution (1 / 1000) R y x) :
    |x 0 + c * x 1 - b 0| ≤ 7 / 990 * (|x 0| + |x 1|) := by
  obtain ⟨E, hE, h1⟩ := h.exists_solve (by ext i j; fin_cases i <;> fin_cases j <;> rfl) hy hx
    (by norm_num) (by norm_num)
  have h2 := congrFun h1 0
  have h3 := hE 0 0
  have h4 := hE 0 1
  simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.add_apply] at h2
  norm_num at h2 h3 h4
  rw [← h2, show x 0 + c * x 1 - ((1 + E 0 0) * x 0 + (c + E 0 1) * x 1) =
    -(E 0 0 * x 0 + E 0 1 * x 1) by ring, abs_neg]
  calc _ ≤ |E 0 0| * |x 0| + |E 0 1| * |x 1| := by
        rw [← abs_mul, ← abs_mul]
        exact abs_add_le _ _
    _ ≤ 7 / 990 * |x 0| + 7 / 990 * |x 1| := by gcongr
    _ = _ := by ring

/-- **A bad scaling does not matter**: the matrix `[1, s / 2; s / 2, s²]` has a condition number
which increases like `s ^ (-2)`, and the error is at most three percent for every `s`. -/
theorem cholesky_scaled_error {s : ℝ} {R : Matrix (Fin 2) (Fin 2) ℝ} {x y z : Fin 2 → ℝ}
    (h : IsFloatCholesky (1 / 1000) !![1, s / 2; s / 2, s ^ 2] R 2)
    (hy : IsForwardSubstitution (1 / 1000) Rᵀ (!![1, s / 2; s / 2, s ^ 2] *ᵥ z) y)
    (hx : IsBackwardSubstitution (1 / 1000) R y x) :
    √((x 0 - z 0) ^ 2 + (s * (x 1 - z 1)) ^ 2) ≤ 14 / 481 * √(z 0 ^ 2 + (s * z 1) ^ 2) := by
  have h1 := h.diagNorm_sub_le (lam := 1 / 2) (θ := 14 / 495)
    (by ext i j; fin_cases i <;> fin_cases j <;> rfl) hy hx (by norm_num) (by norm_num)
    (by norm_num) (fun x => ?_) rfl (by norm_num) (by norm_num)
  · have h2 : ∀ w : Fin 2 → ℝ, diagNorm !![1, s / 2; s / 2, s ^ 2] w =
        √(w 0 ^ 2 + (s * w 1) ^ 2) := fun w => by
      simp [diagNorm, Fin.sum_univ_two, mul_pow]
    rw [h2, h2] at h1
    exact h1.trans_eq (by norm_num)
  · simp only [dotProduct, mulVec, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
      cons_val_one, cons_val_fin_one]
    nlinarith [sq_nonneg (x 0 + s * x 1)]

/-- Without errors the computed solution is the exact one: the constant vanishes. -/
theorem cholesky_scaled_exact {A R : Matrix (Fin n) (Fin n) ℝ} {x y z : Fin n → ℝ} {lam : ℝ}
    (h : IsFloatCholesky 0 A R n) (hA : A.IsSymm)
    (hy : IsForwardSubstitution 0 Rᵀ (A *ᵥ z) y) (hx : IsBackwardSubstitution 0 R y x)
    (hlam0 : 0 < lam) (hlam : ∀ x : Fin n → ℝ, lam * ∑ i, A i i * x i ^ 2 ≤ x ⬝ᵥ A *ᵥ x) :
    diagNorm A (x - z) = 0 := by
  have h1 := h.diagNorm_sub_le hA hy hx le_rfl (by simp) hlam0 hlam rfl rfl (by simp)
  simp only [mul_zero, zero_div, zero_mul] at h1
  exact le_antisymm h1 (diagNorm_nonneg _ _)

end NumericalAnalysis.Test
