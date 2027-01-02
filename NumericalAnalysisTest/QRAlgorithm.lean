/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Analysis.Matrix.QRConvergence
public import NumericalAnalysisTest.LinearSystems

/-!
# QR iteration on small matrices

The matrix `(2 1; 1 2)`, where the bound is asymptotically sharp, and matrices for which one of the
hypotheses of the convergence is missing.
-/

@[expose] public section

open Matrix Finset Filter Polynomial Topology
open scoped ComplexOrder

namespace NumericalAnalysis.Test

/-! ### Missing hypotheses -/

theorem upper_two (a b c : ℝ) : (!![a, b; 0, c] : Matrix (Fin 2) (Fin 2) ℝ).IsUpperTriangular := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢

theorem lower_two (a b c : ℝ) : (!![a, 0; b, c] : Matrix (Fin 2) (Fin 2) ℝ).IsLowerTriangular := by
  intro i j hij
  replace hij : i < j := hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢

theorem diagonal_two (a b : ℝ) :
    diagonal ![a, b] = (!![a, 0; 0, b] : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem isQRIteration_diag : IsQRIteration (!![1, 0; 0, 2] : Matrix (Fin 2) (Fin 2) ℝ) (fun _ => 0)
    (fun _ => !![1, 0; 0, 2]) (fun _ => 1) fun _ => !![1, 0; 0, 2] where
  zero := rfl
  isQR _ := ⟨by simp, upper_two 1 0 2, fun i => by fin_cases i <;> norm_num, by simp⟩
  succ _ := by simp

/-- `diag(1, 2)` is a fixed point: the eigenvalues are not sorted, because the matrix of the
eigenvectors for the order `2, 1` has no LU factorization (`no_multiplier_swap`). -/
theorem diag_fixed {T Q R : ℕ → Matrix (Fin 2) (Fin 2) ℝ}
    (h : IsQRIteration !![1, 0; 0, 2] (fun _ => 0) T Q R) (k : ℕ) : T k = !![1, 0; 0, 2] := by
  rw [(h.unique isQRIteration_diag).1]

theorem no_multiplier_swap :
    ¬ ∃ G, IsBlockMultiplier (· ≤ (0 : Fin 2)) (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) G := by
  rintro ⟨G, hG⟩
  have h := hG.eq 1 0 (by simp) le_rfl
  rw [Matrix.mul_apply, Fin.sum_univ_two, hG.right 1 1 (by simp)] at h
  norm_num at h

theorem isQRIteration_alternating : IsQRIteration (!![1, 1; 0, -1 / 2] : Matrix (Fin 2) (Fin 2) ℝ)
    (fun _ => 0) (fun k => !![1, (-1) ^ k; 0, -1 / 2]) (fun _ => !![1, 0; 0, -1])
    fun k => !![1, (-1) ^ k; 0, 1 / 2] where
  zero := by simp
  isQR k := ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply],
    upper_two _ _ _, fun i => by fin_cases i <;> norm_num, by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply]⟩
  succ k := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, pow_succ]

/-- **The entries above the diagonal do not converge in general**: with a negative eigenvalue they
change sign at every step. -/
theorem not_tendsto_alternating {T Q R : ℕ → Matrix (Fin 2) (Fin 2) ℝ}
    (h : IsQRIteration !![1, 1; 0, -1 / 2] (fun _ => 0) T Q R) :
    ¬ ∃ l, Tendsto (fun k => T k 0 1) atTop (𝓝 l) := by
  rintro ⟨l, hl⟩
  have h1 : ∀ k, T k 0 1 = (-1) ^ k := fun k => by
    rw [(h.unique isQRIteration_alternating).1]
    simp
  simp only [h1] at hl
  have e2 : ∀ k : ℕ, (-1 : ℝ) ^ (2 * k) = 1 := fun k => by rw [pow_mul, neg_one_sq, one_pow]
  have h2 : Tendsto (fun k : ℕ => (-1 : ℝ) ^ (2 * k)) atTop (𝓝 l) :=
    hl.comp (tendsto_atTop_mono (f := fun k => k) (fun k => by omega) tendsto_id)
  have h3 : Tendsto (fun k : ℕ => (-1 : ℝ) ^ (2 * k + 1)) atTop (𝓝 l) :=
    hl.comp (tendsto_atTop_mono (f := fun k => k) (fun k => by omega) tendsto_id)
  simp only [pow_succ, e2] at h2 h3
  have h4 := tendsto_nhds_unique h2 tendsto_const_nhds
  have h5 := tendsto_nhds_unique h3 tendsto_const_nhds
  norm_num [h4] at h5

/-- A shift equal to an eigenvalue: no factorization with a positive diagonal. -/
theorem no_iteration_eigenvalue : ¬ ∃ T Q R : ℕ → Matrix (Fin 2) (Fin 2) ℝ,
    IsQRIteration !![2, 1; 1, 2] (fun _ => 1) T Q R := by
  rintro ⟨T, Q, R, h⟩
  refine not_isQR (Q 0) (R 0) ?_
  have h1 := h.isQR 0
  rw [h.zero] at h1
  convert h1 using 1
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

/-! ### The matrix `(2 1; 1 2)` -/

/-- The eigenvectors for the eigenvalues `3` and `1`. -/
noncomputable def eigMat : Matrix (Fin 2) (Fin 2) ℝ := (√2)⁻¹ • !![1, 1; 1, -1]

theorem inv_sqrt_two_mul_self : (√2)⁻¹ * (√2)⁻¹ = (1 / 2 : ℝ) := by
  rw [← mul_inv, Real.mul_self_sqrt zero_le_two, one_div]

theorem eigMat_mul_self : eigMat * eigMat = 1 := by
  rw [eigMat, smul_mul, Matrix.mul_smul, smul_smul, inv_sqrt_two_mul_self]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply]

theorem eigMat_conj : (!![2, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℝ) =
    eigMat * diagonal ![3, 1] * eigMat := by
  rw [diagonal_two, eigMat, smul_mul, smul_mul, Matrix.mul_smul, smul_smul, inv_sqrt_two_mul_self]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply]

theorem isLU_eigMat : IsLU eigMat !![1, 0; 1, 1] ((√2)⁻¹ • !![1, 1; 0, -2]) where
  lower := lower_two 1 1 1
  lower_diag i := by fin_cases i <;> simp
  upper i j hij := by fin_cases i <;> fin_cases j <;> simp at hij ⊢
  mul_eq := by
    rw [eigMat, Matrix.mul_smul]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply]

theorem isBlockMultiplier_eigMat :
    IsBlockMultiplier (· ≤ (0 : Fin 2)) eigMat (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) where
  left i l hi := by fin_cases i <;> fin_cases l <;> simp at hi ⊢
  right i l hl := by fin_cases i <;> fin_cases l <;> simp at hl ⊢
  eq i j hi hj := by
    fin_cases i <;> fin_cases j <;> simp [eigMat, Matrix.mul_apply] at hi hj ⊢

open scoped Matrix.Norms.L2Operator in
theorem norm_eigMat : ‖eigMat‖ = 1 := by
  refine CStarRing.norm_of_mem_unitary (Unitary.mem_iff.mpr ?_)
  have h : star eigMat = eigMat := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [eigMat]
  rw [h]
  exact ⟨eigMat_mul_self, eigMat_mul_self⟩

/-- The bound with any shifts: `2` times the ratio of the polynomials at the eigenvalues. -/
theorem two_rate_shifts {μ : ℕ → ℝ} {T Q R : ℕ → Matrix (Fin 2) (Fin 2) ℝ}
    (h : IsQRIteration !![2, 1; 1, 2] μ T Q R) {k : ℕ} {ρ : ℝ}
    (hρ : ∏ m ∈ range k, |1 - μ m| ≤ ρ * ∏ m ∈ range k, |3 - μ m|) : |T k 1 0| ≤ 2 * ρ := by
  have h1 := h.norm_apply_le eigMat_mul_self eigMat_conj (p := (· ≤ (0 : Fin 2)))
    (IsLowerSet.Iic 0) isBlockMultiplier_eigMat (k := k) (ρ := ρ) (fun i l hi hl => by
      obtain rfl : i = 1 := by fin_cases i <;> simp at hi ⊢
      obtain rfl : l = 0 := le_antisymm hl (Fin.zero_le l)
      simpa using hρ) (i := 1) (j := 0) (by simp) le_rfl
  rw [norm_eigMat] at h1
  refine h1.trans (le_of_eq ?_)
  have h2 : ∑ i : Fin 2, ∑ l : Fin 2, ‖((![3, 1] : Fin 2 → ℝ) i - (![3, 1] : Fin 2 → ℝ) l) *
      (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) i l‖ ^ 2 = 2 ^ 2 := by
    norm_num [Fin.sum_univ_two]
  rw [h2, Real.sqrt_sq zero_le_two, mul_one, one_mul]

/-- Without shifts the entry below the diagonal decreases as `(1 / 3) ^ k`. -/
theorem two_rate {T Q R : ℕ → Matrix (Fin 2) (Fin 2) ℝ}
    (h : IsQRIteration !![2, 1; 1, 2] (fun _ => 0) T Q R) (k : ℕ) :
    |T k 1 0| ≤ 2 * (1 / 3) ^ k :=
  two_rate_shifts h (by
    simp only [sub_zero, prod_const, card_range, ← mul_pow]
    norm_num)

/-- The shift `1 / 2` improves the ratio to `1 / 5`. -/
theorem two_rate_half {T Q R : ℕ → Matrix (Fin 2) (Fin 2) ℝ}
    (h : IsQRIteration !![2, 1; 1, 2] (fun _ => 1 / 2) T Q R) (k : ℕ) :
    |T k 1 0| ≤ 2 * (1 / 5) ^ k :=
  two_rate_shifts h (by
    simp only [prod_const, card_range, ← mul_pow]
    norm_num [abs_of_pos])

theorem isHermitian_two : (!![2, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℝ).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem isUnit_two_sub {c : ℝ} (h1 : c ≠ 1) (h3 : c ≠ 3) :
    IsUnit ((!![2, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℝ) - c • 1) := by
  rw [isUnit_iff_isUnit_det, det_fin_two, isUnit_iff_ne_zero]
  have h : (1 - c) * (3 - c) ≠ 0 := mul_ne_zero (sub_ne_zero.mpr h1.symm) (sub_ne_zero.mpr h3.symm)
  intro h0
  refine h ?_
  simp at h0
  linarith

/-- The iteration exists, and it converges to `diag(3, 1)`. -/
theorem two_tendsto : ∃ T Q R : ℕ → Matrix (Fin 2) (Fin 2) ℝ,
    IsQRIteration !![2, 1; 1, 2] (fun _ => 0) T Q R ∧
      Tendsto T atTop (𝓝 (diagonal ![3, 1])) := by
  obtain ⟨T, Q, R, h⟩ := exists_isQRIteration (A := (!![2, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℝ))
    (μ := fun _ => 0) fun _ => isUnit_two_sub (by norm_num) (by norm_num)
  refine ⟨T, Q, R, h, h.tendsto_diagonal isHermitian_two eigMat_mul_self eigMat_conj isLU_eigMat ?_⟩
  refine Fin.strictAnti_iff_succ_lt.mpr fun i => ?_
  fin_cases i
  norm_num

/-! ### The matrix `(0 1; 1 0)` -/

theorem isQRIteration_flip : IsQRIteration (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) (fun _ => 0)
    (fun _ => !![0, 1; 1, 0]) (fun _ => !![0, 1; 1, 0]) fun _ => 1 where
  zero := rfl
  isQR _ := ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply],
    blockTriangular_one, fun i => by simp, by simp⟩
  succ _ := by simp

/-- The eigenvalues `1` and `-1` have the same modulus, and the iteration is constant. -/
theorem flip_fixed {T Q R : ℕ → Matrix (Fin 2) (Fin 2) ℝ}
    (h : IsQRIteration !![0, 1; 1, 0] (fun _ => 0) T Q R) (k : ℕ) : T k = !![0, 1; 1, 0] := by
  rw [(h.unique isQRIteration_flip).1]

/-- With the shift `1 / 2` it converges to `diag(-1, 1)`: the first eigenvalue is the farthest from
the shift. -/
theorem flip_tendsto : ∃ T Q R : ℕ → Matrix (Fin 2) (Fin 2) ℝ,
    IsQRIteration !![0, 1; 1, 0] (fun _ => 1 / 2) T Q R ∧
      Tendsto T atTop (𝓝 (diagonal ![-1, 1])) := by
  obtain ⟨T, Q, R, h⟩ := exists_isQRIteration (A := (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ))
    (μ := fun _ => 1 / 2) fun _ => by
      rw [isUnit_iff_isUnit_det, det_fin_two, isUnit_iff_ne_zero]
      norm_num
  refine ⟨T, Q, R, h, h.tendsto_diagonal (by ext i j; fin_cases i <;> fin_cases j <;> simp)
    (X := !![1, 1; -1, 1]) (Y := !![1 / 2, -1 / 2; 1 / 2, 1 / 2]) ?_ ?_
      (L := !![1, 0; 1, 1]) (U := !![1 / 2, -1 / 2; 0, 1]) ⟨lower_two _ _ _, fun i => ?_,
        upper_two _ _ _, ?_⟩ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply]
  · rw [diagonal_two]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply]
  · fin_cases i <;> simp
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply]
  · refine Fin.strictAnti_iff_succ_lt.mpr fun i => ?_
    fin_cases i
    norm_num [abs_of_neg, abs_of_pos]

/-! ### Hessenberg form -/

/-- The matrix of the second differences with three nodes: the corner stays zero. -/
theorem hessenberg_three {μ : ℕ → ℝ} {T Q R : ℕ → Matrix (Fin 3) (Fin 3) ℝ}
    (h : IsQRIteration !![2, -1, 0; -1, 2, -1; 0, -1, 2] μ T Q R) (k : ℕ) : T k 2 0 = 0 := by
  refine isUpperHessenberg_fin_iff.mp (h.isUpperHessenberg ?_ k) 2 0 (by simp)
  refine isUpperHessenberg_fin_iff.mpr fun i j hij => ?_
  fin_cases i <;> fin_cases j <;> simp at hij ⊢

/-- The iterates of a symmetric tridiagonal matrix are tridiagonal. -/
theorem tridiagonal_iterates {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian)
    (hA' : A.IsUpperHessenberg) {μ : ℕ → ℝ} {T Q R : ℕ → Matrix (Fin m) (Fin m) ℝ}
    (h : IsQRIteration A μ T Q R) (k : ℕ) {i j : Fin m}
    (hij : (j : ℕ) + 1 < i ∨ (i : ℕ) + 1 < j) : T k i j = 0 := by
  have h1 := isUpperHessenberg_fin_iff.mp (h.isUpperHessenberg hA' k)
  rcases hij with hij | hij
  · exact h1 i j hij
  · rw [← (h.isHermitian hA k).apply i j, h1 j i hij, star_zero]

/-! ### Polynomials of the shifts and projections -/

theorem shiftPoly_zero_shift (k : ℕ) : shiftPoly (fun _ => (0 : ℝ)) k = X ^ k := by
  simp [shiftPoly]

theorem shiftPoly_natCast : (shiftPoly (fun m => (m : ℝ)) 3).eval 5 = 60 := by
  norm_num [shiftPoly, prod_range_succ]

/-- Without shifts the unitary factor is the one of `A ^ k`. -/
theorem pow_isQR {A : Matrix (Fin 2) (Fin 2) ℝ} {T Q R : ℕ → Matrix (Fin 2) (Fin 2) ℝ}
    (h : IsQRIteration A (fun _ => 0) T Q R) (k : ℕ) :
    ∃ V W, IsQR (A ^ k) V W ∧ T k = Vᴴ * A * V := by
  simpa [shiftPoly_zero_shift] using h.exists_isQR k

theorem blockProj_values :
    blockProj ℝ (· ≤ (0 : Fin 2)) = (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [blockProj]

theorem blockProj_add_compl :
    blockProj ℝ (· ≤ (0 : Fin 3)) + blockProj ℝ (fun i => ¬ i ≤ 0) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [blockProj]

end NumericalAnalysis.Test
