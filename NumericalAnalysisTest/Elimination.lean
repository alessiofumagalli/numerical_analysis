/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Analysis.Matrix.GrowthFactor
public import NumericalAnalysis.LinearAlgebra.Matrix.Pivoting

/-!
# Pivoting and growth of the entries on small matrices

The choice of the pivot for the usual and for the `2`-adic absolute value, matrices that attain the
bounds of the growth, and matrices without a hypothesis for which the bounds are false.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace NumericalAnalysis.Test

/-- Every permutation of two rows. -/
theorem perm_two (σ : Equiv.Perm (Fin 2)) : σ = 1 ∨ σ = Equiv.swap 0 1 := by
  revert σ
  decide

/-- If the multipliers are at most one, in a column `(a, b)` with `a` smaller than `b` the rows are
exchanged. -/
theorem swap_of_lt {K : Type*} [Field K] (v : AbsoluteValue K ℝ) {A : Matrix (Fin 2) (Fin 2) K}
    (hA : v (A 0 0) < v (A 1 0)) {σ : Equiv.Perm (Fin 2)} {L U : Matrix (Fin 2) (Fin 2) K}
    (h : IsLU (A.submatrix σ id) L U) (hL : ∀ i j, v (L i j) ≤ 1) : σ = Equiv.swap 0 1 := by
  refine (perm_two σ).resolve_left ?_
  rintro rfl
  have h3 : L 0 1 = 0 := h.lower (by decide : (0 : Fin 2) < 1)
  have h4 : U 1 0 = 0 := h.upper (by decide : (0 : Fin 2) < 1)
  have h1 := congrFun (congrFun h.mul_eq 0) 0
  have h2 := congrFun (congrFun h.mul_eq 1) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, h3, h4, h.lower_diag, submatrix_apply,
    Equiv.Perm.coe_one, id, mul_zero, add_zero, one_mul] at h1 h2
  rw [← h1, ← h2, map_mul] at hA
  exact hA.not_ge (mul_le_of_le_one_left (v.nonneg _) (hL 1 0))

/-- **The pivot depends on the absolute value**: in the column `(1, 4)` the usual one chooses `4`.
-/
theorem pivot_usual : ∃ L U : Matrix (Fin 2) (Fin 2) ℚ,
    IsLU ((!![1, 1; 4, 0] : Matrix (Fin 2) (Fin 2) ℚ).submatrix (Equiv.swap 0 1) id) L U := by
  obtain ⟨σ, L, U, h, hL⟩ := exists_perm_isLU Rat.AbsoluteValue.real !![1, 1; 4, 0]
  rw [swap_of_lt _ (by simp) h hL] at h
  exact ⟨L, U, h⟩

/-- In the column `(4, 1)` the `2`-adic absolute value chooses `1`, which is larger than `4`. -/
theorem pivot_padic : ∃ L U : Matrix (Fin 2) (Fin 2) ℚ,
    IsLU ((!![4, 0; 1, 1] : Matrix (Fin 2) (Fin 2) ℚ).submatrix (Equiv.swap 0 1) id) L U := by
  obtain ⟨σ, L, U, h, hL⟩ := exists_perm_isLU (Rat.AbsoluteValue.padic 2) !![4, 0; 1, 1]
  have h4 : padicNorm 2 4 = 1 / 4 := by
    rw [show (4 : ℚ) = 2 * 2 by norm_num, padicNorm.mul,
      show padicNorm 2 2 = 1 / 2 by simpa using padicNorm.padicNorm_p (p := 2) (by norm_num)]
    norm_num
  have h1 : Rat.AbsoluteValue.padic 2 4 < Rat.AbsoluteValue.padic 2 1 := by
    rw [map_one, Rat.AbsoluteValue.padic_eq_padicNorm, h4]
    norm_num
  rw [swap_of_lt _ h1 h hL] at h
  exact ⟨L, U, h⟩

/-- **A singular matrix**, with no pivot in the first column. -/
theorem pivot_singular : ∃ (σ : Equiv.Perm (Fin 2)) (L U : Matrix (Fin 2) (Fin 2) ℝ),
    IsLU ((!![0, 1; 0, 2] : Matrix (Fin 2) (Fin 2) ℝ).submatrix σ id) L U ∧ U 0 0 = 0 := by
  obtain ⟨σ, L, U, h, -⟩ := exists_perm_isLU .abs !![0, 1; 0, 2]
  refine ⟨σ, L, U, h, ?_⟩
  have h1 := congrFun (congrFun h.mul_eq 0) 0
  have h3 : L 0 1 = 0 := h.lower (by decide : (0 : Fin 2) < 1)
  rw [Matrix.mul_apply, Fin.sum_univ_two, h.lower_diag, h3] at h1
  have h4 : ∀ i, (!![0, 1; 0, 2] : Matrix (Fin 2) (Fin 2) ℝ) i 0 = 0 := by
    simp [Fin.forall_fin_two]
  simpa [h4] using h1

/-- The first minor after the permutation is an entry of the first column which is not zero. -/
theorem exists_entry_ne_zero {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ} (hA : A.det ≠ 0) :
    ∃ i, A i 0 ≠ 0 := by
  obtain ⟨σ, h⟩ := exists_perm_det_toBlock_ne_zero hA
  by_contra! h0
  exact h (· ≤ 0) (IsLowerSet.Iic 0) (det_eq_zero_of_column_eq_zero ⟨0, le_rfl⟩ fun i => h0 _)

/-- For `[0, 1; 1, t]` the permutation with nonzero minors is the exchange. -/
theorem minors_swap (t : ℚ) :
    (((!![0, 1; 1, t] : Matrix (Fin 2) (Fin 2) ℚ).submatrix (Equiv.swap 0 1) id).toBlock
      (· < 1) (· < 1)).det ≠ 0 := by
  obtain ⟨σ, h⟩ := exists_perm_det_toBlock_ne_zero (A := !![0, 1; 1, t])
    (by simp [Matrix.det_fin_two])
  have h1 := h (· < 1) (IsLowerSet.Iio 1)
  rcases perm_two σ with rfl | rfl
  · refine absurd (det_eq_zero_of_row_eq_zero ⟨0, by decide⟩ fun j => ?_) h1
    have h2 : j.val = 0 := Fin.lt_one_iff j.val |>.mp j.property
    simp [h2]
  · exact h1

/-! ### The matrices of the elimination -/

section Steps

variable {L U : Matrix (Fin 2) (Fin 2) ℝ} {a b c d : ℝ}

/-- The Schur complement of order one. -/
theorem schur_two (ha : a ≠ 0) (h : IsLU !![a, b; c, d] L U) :
    activeMatrix L U 1 1 1 = d - c / a * b ∧ U 1 1 = d - c / a * b := by
  have h1 := activeMatrix_succ (X := L) (Y := U) (0 : Fin 2) 1 1
  have h2 := activeMatrix_row (Y := U) h.lower 0 0
  have h3 := activeMatrix_row (Y := U) h.lower 0 1
  have h4 := activeMatrix_col (X := L) h.upper 1 0
  have h5 := activeMatrix_row (Y := U) h.lower 1 1
  simp only [Fin.val_zero, Fin.val_one, zero_add, activeMatrix_zero, h.mul_eq, h.lower_diag,
    one_mul] at h1 h2 h3 h4 h5
  simp only [of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one] at h1 h2 h3 h4
  have h6 : activeMatrix L U 1 1 1 = d - c / a * b := by
    rw [h1, ← h3, h4, ← h2, mul_div_cancel_right₀ _ ha]
  exact ⟨h6, h5 ▸ h6⟩

/-- **The dominance by columns gives the factor two, and no less**: `[1, 1; -1, 1]` has the pivot
`2`. -/
theorem growth_two (h : IsLU !![1, 1; -1, 1] L U) :
    U 1 1 = 2 ∧ ∀ i j, |activeMatrix L U 0 i j| ≤ 2 := by
  have h1 := (schur_two one_ne_zero h).2
  have h2 := activeMatrix_row (Y := U) h.lower 0 0
  rw [h.lower_diag, one_mul, Fin.val_zero, activeMatrix_zero, h.mul_eq] at h2
  norm_num at h1
  refine ⟨h1, fun i j => ?_⟩
  have h3 := h.norm_activeMatrix_le_of_col_dominant
    (Fin.forall_fin_two.mpr ⟨by rw [← h2]; simp, by rw [h1]; norm_num⟩)
    (Fin.forall_fin_two.mpr ⟨by simp [filter_ne', show univ.erase (0 : Fin 2) = {1} by decide],
      by simp [filter_ne', show univ.erase (1 : Fin 2) = {0} by decide]⟩) (Nat.zero_le i) j
  have h4 : ∀ j, ‖(!![1, 1; -1, 1] : Matrix (Fin 2) (Fin 2) ℝ) j j‖ = 1 := by
    simp [Fin.forall_fin_two]
  rwa [h4, mul_one] at h3

/-- Dominance by rows, with an entry `9` in the first column which is not dominated by columns. -/
theorem growth_rows (h : IsLU !![2, 1; 9, 10] L U) : U 1 1 = 11 / 2 ∧ |U 1 1| ≤ 20 := by
  have h1 := (schur_two two_ne_zero h).2
  have h2 := h.norm_activeMatrix_le_of_row_dominant
    (Fin.forall_fin_two.mpr ⟨by simp [filter_ne', show univ.erase (0 : Fin 2) = {1} by decide],
      by simp [filter_ne', show univ.erase (1 : Fin 2) = {0} by decide]; norm_num⟩)
    (k := (1 : Fin 2)) 1 le_rfl
  rw [activeMatrix_row h.lower, h.lower_diag, one_mul] at h2
  norm_num at h1 h2
  exact ⟨h1, h2⟩

/-- **Without any dominance the growth is not bounded**: `[ε, 1; 1, 0]` has the pivot `-1 / ε`. -/
theorem growth_small_pivot (M : ℝ) : ∃ A : Matrix (Fin 2) (Fin 2) ℝ, (∀ i j, |A i j| ≤ 1) ∧
    ∀ L U, IsLU A L U → M < |U 1 1| := by
  have hM : 0 < (|M| + 1)⁻¹ := by positivity
  refine ⟨!![(|M| + 1)⁻¹, 1; 1, 0], ?_, fun L U h => ?_⟩
  · simpa [Fin.forall_fin_two, abs_of_pos hM] using
      inv_le_one_of_one_le₀ (le_add_of_nonneg_left (abs_nonneg M))
  · rw [(schur_two hM.ne' h).2]
    have h1 : 0 < |M| + 1 := by positivity
    simp only [one_div, inv_inv, mul_one, zero_sub, abs_neg, abs_of_pos h1]
    exact (le_abs_self M).trans_lt (lt_add_one _)

/-- A positive definite matrix of order two: the second pivot is at most the second entry. -/
theorem growth_posDef (h : IsLU !![a, b; c, d] L U)
    (hA : (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℝ).PosDef) : |d - c / a * b| ≤ d := by
  have h0 : 0 < a := by simpa using hA.diag_pos (i := 0)
  have h1 : 0 < d := by simpa using hA.diag_pos (i := 1)
  have h2 := h.norm_activeMatrix_le_of_posDef hA 1 1 1
  rw [(schur_two h0.ne' h).1] at h2
  simpa [Real.mul_self_sqrt h1.le] using h2

end Steps

/-- The pivots of a positive definite matrix are at most the entries of the diagonal. -/
theorem pivot_le_diag {n : ℕ} {A L U : Matrix (Fin n) (Fin n) ℝ} (h : IsLU A L U) (hA : A.PosDef)
    (i : Fin n) : U i i ≤ A i i := by
  have h1 := h.norm_activeMatrix_le_of_posDef hA i i i
  rw [activeMatrix_row h.lower, h.lower_diag, one_mul, RCLike.re_to_real,
    Real.mul_self_sqrt hA.diag_pos.le] at h1
  exact (le_abs_self _).trans h1

/-- **Partial pivoting**: the entries of `U` are at most `2 ^ i` times those of the matrix. -/
theorem growth_partial_pivoting {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, |A i j| ≤ 1) :
    ∃ (σ : Equiv.Perm (Fin n)) (L U : Matrix (Fin n) (Fin n) ℝ), IsLU (A.submatrix σ id) L U ∧
      ∀ i j, |U i j| ≤ 2 ^ (i : ℕ) := by
  obtain ⟨σ, L, U, h, hL⟩ := exists_perm_isLU .abs A
  refine ⟨σ, L, U, h, fun i j => ?_⟩
  have h1 := h.norm_activeMatrix_le zero_le_one (fun i j _ => hL i j) (j := j)
    (fun i => hA (σ i) j) (le_refl (i : ℕ))
  rw [activeMatrix_row h.lower, h.lower_diag, one_mul, mul_one, one_add_one_eq_two] at h1
  exact h1

/-- **No better constant**: a bound of the last pivot with multipliers at most one is at least
`2 ^ n`. -/
theorem growth_pow_le {n : ℕ} {c : ℝ} (hc : ∀ A L U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
    IsLU A L U → (∀ i j, |A i j| ≤ 1) → (∀ i j, j < i → |L i j| ≤ 1) →
      |U (Fin.last n) (Fin.last n)| ≤ c) : 2 ^ n ≤ c := by
  obtain ⟨A, L, U, h, hL, hA, -, hU⟩ := exists_isLU_growth n zero_le_one
  have h1 := hc A L U h (by simpa using hA) fun i j hij => by simp [hL i j hij]
  rwa [hU, one_add_one_eq_two, Fin.val_last, abs_of_pos (by positivity)] at h1

/-- Multipliers as large as two, three steps: the factor is `27`, and it is attained. -/
theorem growth_threshold : ∃ A L U : Matrix (Fin 4) (Fin 4) ℝ, IsLU A L U ∧
    (∀ i, |A i 3| ≤ 1) ∧ U 3 3 = 27 ∧ |activeMatrix L U 3 3 3| ≤ 27 := by
  obtain ⟨A, L, U, h, hL, -, hA, hU⟩ := exists_isLU_growth 3 zero_le_two
  have hA' : ∀ i, |A i 3| ≤ 1 := fun i => by simp [show A i 3 = 1 from hA i]
  have h1 := h.norm_activeMatrix_le zero_le_two (fun i j hij => by simp [hL i j hij]) hA'
    (le_refl ((3 : Fin 4) : ℕ))
  have h2 : U 3 3 = (1 + 2) ^ 3 := hU 3
  norm_num at h1 h2
  exact ⟨A, L, U, h, hA', h2, h1⟩

/-- **The sums of the columns of `L` matter**: in the matrix of Wilkinson of order three they are
two, and the last pivot is larger than the sum of the last column. -/
theorem sum_column_lt : ∃ A L U : Matrix (Fin 3) (Fin 3) ℝ, IsLU A L U ∧
    ∑ i, ‖(L * U) i 2‖ = 3 ∧ activeMatrix L U 2 2 2 = 4 := by
  obtain ⟨A, L, U, h, -, -, hA, hU⟩ := exists_isLU_growth 2 zero_le_one
  refine ⟨A, L, U, h, ?_, ?_⟩
  · simp [h.mul_eq, show ∀ i, A i 2 = 1 from hA]
  · have h1 := activeMatrix_row (Y := U) h.lower 2 2
    rw [h.lower_diag, one_mul, show U 2 2 = (1 + 1) ^ 2 from hU 2] at h1
    exact h1.trans (by norm_num)

/-- With `L = 1` no matrix of the elimination changes, and the sums of the columns are those of the
product. -/
theorem sum_column_one {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) {k : ℕ} (hk : k ≤ n) (j : Fin n) :
    ∑ i : Fin n with k ≤ i.val, |activeMatrix 1 U k i j| ≤ ∑ i, |U i j| := by
  have h := sum_norm_activeMatrix_le (X := (1 : Matrix (Fin n) (Fin n) ℝ)) (Y := U)
    (fun i j (hij : i < j) => one_apply_ne hij.ne) (fun k => ?_) hk j
  · simpa using h
  · rw [sum_eq_zero fun i hi => by rw [one_apply_ne (mem_filter.mp hi).2.ne', norm_zero]]
    exact norm_nonneg _

/-- The elimination on the transpose. -/
theorem transpose_three (X Y : Matrix (Fin 3) (Fin 3) ℤ) (i : Fin 3) :
    activeMatrix Yᵀ Xᵀ 1 i i = activeMatrix X Y 1 i i := by
  rw [activeMatrix_transpose, transpose_apply]

/-- The matrix of the second differences, of order three: the pivots are at most `4`. -/
theorem growth_laplace {L U : Matrix (Fin 3) (Fin 3) ℝ}
    (h : IsLU !![2, -1, 0; -1, 2, -1; 0, -1, 2] L U) (i j : Fin 3) (hij : i ≤ j) : |U i j| ≤ 4 := by
  have h1 := h.norm_activeMatrix_le_of_row_dominant (fun i => by
    fin_cases i <;> simp [sum_filter, Fin.sum_univ_three]
    norm_num) (k := i) i hij
  rw [activeMatrix_row h.lower, h.lower_diag, one_mul] at h1
  refine h1.trans_eq ?_
  fin_cases i <;> norm_num

/-- With the dominance by columns every entry of `U` is at most twice the diagonal entry above or
below it. -/
theorem growth_columns {n : ℕ} {A L U : Matrix (Fin n) (Fin n) ℝ} (h : IsLU A L U)
    (hU : ∀ k, U k k ≠ 0) (hd : ∀ j, ∑ i with i ≠ j, |A i j| ≤ |A j j|) (i j : Fin n) :
    |U i j| ≤ 2 * |A j j| := by
  have h1 := h.norm_activeMatrix_le_of_col_dominant hU hd (le_refl (i : ℕ)) j
  rwa [activeMatrix_row h.lower, h.lower_diag, one_mul] at h1

/-- The factor of a matrix dominated by columns is dominated by columns. -/
theorem multipliers_le_one {n : ℕ} {A L U : Matrix (Fin n) (Fin n) ℝ} (h : IsLU A L U)
    (hU : ∀ k, U k k ≠ 0) (hd : ∀ j, ∑ i with i ≠ j, |A i j| ≤ |A j j|) {i k : Fin n}
    (hik : k < i) : |L i k| ≤ 1 := by
  have h1 := sum_norm_le_of_dominant h.lower h.upper hU (by simpa [h.mul_eq] using hd) k
  rw [h.lower_diag, norm_one] at h1
  exact (single_le_sum (f := fun i => ‖L i k‖) (fun _ _ => norm_nonneg _)
    (mem_filter.mpr ⟨mem_univ i, hik⟩)).trans h1

end NumericalAnalysis.Test
