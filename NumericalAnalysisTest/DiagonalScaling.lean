/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.LinearAlgebra.Matrix.DiagonalScaling

/-!
# Diagonal scaling with numbers

Matrices of order two, the matrix of ones and a tridiagonal one: the constants are attained, and
the bad scaling of a matrix has no effect.
-/

@[expose] public section

open Finset Matrix

namespace NumericalAnalysis.Test

/-! ### The norm with the diagonal -/

theorem diagNorm_two : diagNorm !![4, 1; 1, 9] ![1, -1] = √13 := by
  norm_num [diagNorm, Fin.sum_univ_two]

/-- For the identity it is the Euclidean norm. -/
theorem diagNorm_identity {n : ℕ} (x : Fin n → ℝ) :
    diagNorm (1 : Matrix (Fin n) (Fin n) ℝ) x = ‖WithLp.toLp 2 x‖ := by
  simp [diagNorm, EuclideanSpace.norm_eq]

/-- A system with unknowns in different units: the norm does not see it. -/
theorem diagNorm_units {s : ℝ} (hs : s ≠ 0) (a b : ℝ) :
    diagNorm !![1, 0; 0, s ^ 2] ![a, b / s] = √(a ^ 2 + b ^ 2) := by
  simp only [diagNorm, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one,
    cons_val_fin_one]
  congr 1
  field_simp

theorem diagNorm_sq_two : diagNorm !![4, 1; 1, 9] ![1, 2] ^ 2 = 40 := by
  rw [diagNorm_sq (Fin.forall_fin_two.mpr ⟨by simp, by simp⟩)]
  norm_num [Fin.sum_univ_two]

/-- The triangle `3, 4, 5`. -/
theorem diagNorm_triangle : diagNorm !![9, 1; 1, 16] (![1, 0] + ![0, 1]) = 5 ∧
    diagNorm !![9, 1; 1, 16] (![1, 0] + ![0, 1]) ≤
      diagNorm !![9, 1; 1, 16] ![1, 0] + diagNorm !![9, 1; 1, 16] ![0, 1] := by
  refine ⟨?_, diagNorm_add_le (Fin.forall_fin_two.mpr ⟨by simp, by simp⟩) _ _⟩
  rw [diagNorm, Real.sqrt_eq_iff_mul_self_eq (by simp [Fin.sum_univ_two]; norm_num) (by norm_num)]
  norm_num [Fin.sum_univ_two]

/-! ### Positive semidefinite matrices -/

/-- Matrices of order two, by completing the square. -/
theorem posSemidef_two {a b c : ℝ} (ha : 0 < a) (h : b ^ 2 ≤ a * c) :
    (!![a, b; b, c] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, of_apply, cons_val',
      cons_val_zero, cons_val_one, cons_val_fin_one]
    refine nonneg_of_mul_nonneg_right ?_ ha
    nlinarith [sq_nonneg (a * x 0 + b * x 1), mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (x 1))]

/-- **The entries out of the diagonal**: at most `6` with the diagonal `(4, 9)`, and `6` is
possible. -/
theorem posSemidef_entry : (!![4, 6; 6, 9] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef ∧
    ∀ a : ℝ, (!![4, a; a, 9] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef → |a| ≤ 6 := by
  refine ⟨posSemidef_two (by norm_num) (by norm_num), fun a h => ?_⟩
  have h1 := abs_apply_le_sqrt_mul_sqrt h 0 1
  have h2 : √(4 : ℝ) = 2 := by rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
  have h3 : √(9 : ℝ) = 3 := by rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
  simp only [of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, h2, h3] at h1
  linarith

/-- With a zero on the diagonal all the row is zero. -/
theorem posSemidef_zero_row {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) {i : Fin n}
    (h : A i i = 0) (j : Fin n) : A i j = 0 := by
  have h1 := abs_apply_le_sqrt_mul_sqrt hA i j
  rw [h, Real.sqrt_zero, zero_mul] at h1
  exact abs_nonpos_iff.mp h1

/-! ### The largest eigenvalue of the scaled matrix -/

/-- The matrix of ones. -/
theorem posSemidef_ones (n : ℕ) : (of fun _ _ => 1 : Matrix (Fin n) (Fin n) ℝ).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (by ext; simp) fun x => ?_
  have h : star x ⬝ᵥ (of fun _ _ => 1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x = (∑ i, x i) ^ 2 := by
    simp [dotProduct, mulVec, sq, sum_mul]
  rw [h]
  exact sq_nonneg _

/-- **The constant `N` is attained** by the matrix of ones, with the vector of ones. -/
theorem ones_attained (n : ℕ) : (∀ x : Fin n → ℝ,
      x ⬝ᵥ (of fun _ _ => 1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x ≤ n * ∑ i, x i ^ 2) ∧
    (1 : Fin n → ℝ) ⬝ᵥ (of fun _ _ => 1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ (1 : Fin n → ℝ) =
      n * ∑ i, (1 : Fin n → ℝ) i ^ 2 := by
  refine ⟨fun x => ?_, by simp [dotProduct, mulVec]⟩
  simpa using dotProduct_mulVec_le_card_mul (posSemidef_ones n) (N := n) (by simp) x

/-- The second differences on four nodes. -/
def secondDiff : Matrix (Fin 4) (Fin 4) ℝ :=
  !![2, -1, 0, 0; -1, 2, -1, 0; 0, -1, 2, -1; 0, 0, -1, 2]

theorem secondDiff_form (x : Fin 4 → ℝ) : x ⬝ᵥ secondDiff *ᵥ x =
    x 0 ^ 2 + (x 0 - x 1) ^ 2 + (x 1 - x 2) ^ 2 + (x 2 - x 3) ^ 2 + x 3 ^ 2 := by
  simp [dotProduct, mulVec, secondDiff, Fin.sum_univ_four]
  ring

theorem posSemidef_secondDiff : secondDiff.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [secondDiff]
  · rw [star_trivial, secondDiff_form]
    positivity

/-- **Three entries in each row**: the eigenvalues of a tridiagonal matrix with `2` on the diagonal
are at most `6`, for any order. -/
theorem secondDiff_le (x : Fin 4 → ℝ) : x ⬝ᵥ secondDiff *ᵥ x ≤ 6 * ∑ i, x i ^ 2 := by
  have h1 : ∀ i, secondDiff i i = 2 := fun i => by fin_cases i <;> rfl
  have h2 : ∀ i j, secondDiff i j ≠ 0 → j.val ≤ i.val + 1 ∧ i.val ≤ j.val + 1 := fun i j h => by
    fin_cases i <;> fin_cases j <;> simp_all [secondDiff]
  have h3 : ∀ i : Fin 4, #{j : Fin 4 | j.val ≤ i.val + 1 ∧ i.val ≤ j.val + 1} ≤ 3 := by decide
  have h := dotProduct_mulVec_le_card_mul posSemidef_secondDiff (N := 3) (fun i =>
    (card_le_card fun j hj => by simpa using h2 i j (by simpa using hj)).trans (h3 i)) x
  simp only [h1, ← mul_sum] at h
  exact h.trans_eq (by push_cast; ring)

/-! ### Scaling by the diagonal -/

/-- **No scaling is better** than the one with the diagonal, for this matrix of order two: the
condition number of the scaled matrix is at least `1 / (1 - c)`. -/
theorem no_better_scaling {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) {w : Fin 2 → ℝ} {m M : ℝ}
    (hm : 0 ≤ m) (hM : 0 < M)
    (h1 : ∀ x : Fin 2 → ℝ, m * ∑ i, w i * x i ^ 2 ≤ x ⬝ᵥ !![1, c; c, 1] *ᵥ x)
    (h2 : ∀ x : Fin 2 → ℝ, x ⬝ᵥ !![1, c; c, 1] *ᵥ x ≤ M * ∑ i, w i * x i ^ 2) :
    m ≤ (1 - c) * M := by
  have h := (diag_scaling_le (posSemidef_two (a := 1) (b := c) (c := 1) one_pos (by nlinarith))
    (N := 2) (fun i => (card_le_univ _).trans_eq (by simp)) hm hM h1 h2 ![1, -1]).1
  simp only [Fin.sum_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one,
    dotProduct, mulVec] at h
  rw [← div_le_iff₀ hM]
  linarith

/-- From the eigenvalues, between `2` and `7`, to the scaled matrix. -/
theorem scaling_from_eigenvalues (x : Fin 2 → ℝ) :
    2 / 7 * (4 * x 0 ^ 2 + 5 * x 1 ^ 2) ≤ 4 * x 0 ^ 2 + 4 * (x 0 * x 1) + 5 * x 1 ^ 2 ∧
      4 * x 0 ^ 2 + 4 * (x 0 * x 1) + 5 * x 1 ^ 2 ≤ 2 * (4 * x 0 ^ 2 + 5 * x 1 ^ 2) := by
  have h0 : ∀ x : Fin 2 → ℝ, x ⬝ᵥ !![4, 2; 2, 5] *ᵥ x =
      4 * x 0 ^ 2 + 4 * (x 0 * x 1) + 5 * x 1 ^ 2 := fun x => by
    simp [dotProduct, mulVec, Fin.sum_univ_two]
    ring
  have h := diag_scaling_le (posSemidef_two (a := 4) (b := 2) (c := 5) (by norm_num) (by norm_num))
    (N := 2) (fun i => (card_le_univ _).trans_eq (by simp)) (w := 1) (m := 2) (M := 7) (by norm_num)
    (by norm_num) (fun x => by
      rw [h0]
      simp only [Fin.sum_univ_two, Pi.one_apply]
      nlinarith [sq_nonneg (x 0 + x 1)]) (fun x => by
      rw [h0]
      simp only [Fin.sum_univ_two, Pi.one_apply]
      nlinarith [sq_nonneg (3 * x 0 - 2 * x 1)]) x
  rw [h0] at h
  simpa [Fin.sum_univ_two] using h

/-- **The rounding of the entries, in the worst case**: the matrix of ones is singular, and after
the rounding of the entries out of the diagonal the quadratic form can be equal to the bound. -/
theorem rounded_attained {u : ℝ} (hu : 0 ≤ u) :
    (∀ x : Fin 2 → ℝ, -u * (x 0 ^ 2 + x 1 ^ 2) ≤ x ⬝ᵥ !![1, 1 + u; 1 + u, 1] *ᵥ x) ∧
      -u * (1 ^ 2 + (-1) ^ 2) = ![1, -1] ⬝ᵥ !![1, 1 + u; 1 + u, 1] *ᵥ ![1, -1] := by
  refine ⟨fun x => ?_, by simp [dotProduct, mulVec, Fin.sum_univ_two]; ring⟩
  have h := le_dotProduct_mulVec_of_abs_sub_le (A := !![1, 1; 1, 1]) (C := !![1, 1 + u; 1 + u, 1])
    (posSemidef_two one_pos (by norm_num)) (N := 1) (lam := 0) (μ := -u) (u := u) (fun i => ?_) hu
    (fun x => ?_) (fun i j hij => ?_) (fun i => ?_) x
  · simpa [Fin.sum_univ_two] using h
  · refine card_le_one.mpr fun j hj k hk => ?_
    have h1 : ∀ i j k : Fin 2, j ≠ i → k ≠ i → j = k := by decide
    exact h1 i j k (mem_filter.mp hj).2.1 (mem_filter.mp hk).2.1
  · simpa using (posSemidef_two (a := 1) (b := 1) (c := 1) one_pos
      (by norm_num)).dotProduct_mulVec_nonneg x
  · fin_cases i <;> fin_cases j <;> simp_all [abs_of_nonneg]
  · fin_cases i <;> simp

/-! ### Perturbed systems -/

/-- **The constant `θ / (1 - θ)` is attained** with one equation. -/
theorem perturbed_attained {c z : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (hz : 0 ≤ z) :
    diagNorm !![1] (![z / (1 - c)] - ![z]) = c / (1 - c) * diagNorm !![1] ![z] ∧
      diagNorm !![1] (![z / (1 - c)] - ![z]) ≤ c / (1 - c) * diagNorm !![1] ![z] := by
  have h0 : 0 < 1 - c := by linarith
  have h1 : z / (1 - c) - z = c / (1 - c) * z := by
    field_simp
    ring
  have h2 : ∀ a : ℝ, 0 ≤ a → diagNorm !![1] ![a] = a := fun a ha => by
    simp [diagNorm, Real.sqrt_sq ha]
  refine ⟨?_, ?_⟩
  · rw [show (![z / (1 - c)] - ![z] : Fin 1 → ℝ) = ![c / (1 - c) * z] by
      ext i; fin_cases i; exact h1, h2 _ (by positivity), h2 _ hz]
  · refine diagNorm_sub_le (A := !![1]) (E := !![-c]) (c := c) (lam := 1) (N := 1) (b := ![z])
      (by simp) hc0 (by simp [abs_of_nonneg hc0]) (fun _ => (card_le_univ _).trans_eq (by simp))
      (fun _ => (card_le_univ _).trans_eq (by simp)) one_pos (fun x => ?_) ?_ ?_ (by simp) hc1
    · simp [dotProduct, mulVec, sq]
    · ext i
      simp [mulVec, dotProduct]
    · ext i
      simp only [mulVec, dotProduct, univ_unique, sum_singleton, Matrix.add_apply, of_apply,
        cons_val_fin_one]
      field_simp
      ring

/-- **The units do not matter**: a diagonal matrix, whose condition number is `s ^ (-2)`, with
relative errors of ten percent. -/
theorem perturbed_units {s e₀ e₁ : ℝ} (hs : 0 < s) (h0 : |e₀| ≤ 1 / 10) (h1 : |e₁| ≤ 1 / 10)
    {x z : Fin 2 → ℝ} (hx : !![1 + e₀, 0; 0, (1 + e₁) * s ^ 2] *ᵥ x = !![1, 0; 0, s ^ 2] *ᵥ z) :
    diagNorm !![1, 0; 0, s ^ 2] (x - z) ≤ 1 / 9 * diagNorm !![1, 0; 0, s ^ 2] z := by
  have hs1 : √(s ^ 2) = s := Real.sqrt_sq hs.le
  have hE : ∀ i j, |(!![e₀, 0; 0, e₁ * s ^ 2] : Matrix (Fin 2) (Fin 2) ℝ) i j| ≤ 1 / 10 *
      (√((!![1, 0; 0, s ^ 2] : Matrix (Fin 2) (Fin 2) ℝ) i i) *
        √((!![1, 0; 0, s ^ 2] : Matrix (Fin 2) (Fin 2) ℝ) j j)) := by
    simp only [Fin.forall_fin_two, of_apply, cons_val', cons_val_zero, cons_val_one,
      cons_val_fin_one, Real.sqrt_one, hs1, abs_zero, abs_mul, abs_of_pos (pow_pos hs 2)]
    refine ⟨⟨by linarith, by positivity⟩, by positivity, ?_⟩
    nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg s)]
  have h2 : ∀ i j : Fin 2, i ≠ j →
      (!![e₀, 0; 0, e₁ * s ^ 2] : Matrix (Fin 2) (Fin 2) ℝ) i j = 0 := by
    simp [Fin.forall_fin_two]
  have h3 := diagNorm_sub_le (A := !![1, 0; 0, s ^ 2]) (E := !![e₀, 0; 0, e₁ * s ^ 2])
    (c := 1 / 10) (lam := 1) (N := 1) (θ := 1 / 10) (x := x) (z := z)
    (Fin.forall_fin_two.mpr ⟨by simp, by simp [sq_nonneg]⟩) (by norm_num) hE
    (fun i => card_le_one.mpr fun j hj k hk => ?_) (fun j => card_le_one.mpr fun i hi k hk => ?_)
    one_pos (fun x => ?_) rfl ?_ (by norm_num) (by norm_num)
  · exact h3.trans_eq (by norm_num)
  · rw [not_imp_comm.mp (h2 i j) (mem_filter.mp hj).2 |>.symm,
      not_imp_comm.mp (h2 i k) (mem_filter.mp hk).2 |>.symm]
  · rw [not_imp_comm.mp (h2 i j) (mem_filter.mp hi).2,
      not_imp_comm.mp (h2 k j) (mem_filter.mp hk).2]
  · simp only [dotProduct, mulVec, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
      cons_val_one, cons_val_fin_one]
    linarith
  · rw [← hx]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    ring

end NumericalAnalysis.Test
