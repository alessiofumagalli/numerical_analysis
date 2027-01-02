/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import Mathlib

/-!
# Symmetric matrices scaled by their diagonal

A symmetric positive semidefinite matrix `A` is compared with its diagonal: with `D` the square
root of the diagonal, the matrix `D⁻¹ A D⁻¹` has ones on the diagonal. The constants depend on the
number `N` of entries different from zero in each row. Instead of eigenvalues there are quadratic
forms: `x ⬝ᵥ A *ᵥ x` against `∑ i, A i i * x i ^ 2`.

## Main definitions

* `diagNorm A x`: the Euclidean norm of `D x`.

## Main results

* `sum_abs_mul_le`: sum over the entries of a sparse matrix dominated by the diagonal of `A`.
* `diagNorm_sub_le`: error of a perturbed system, where only the smallest eigenvalue of the scaled
  matrix is needed.
* `dotProduct_mulVec_le_card_mul`: the largest eigenvalue of the scaled matrix is at most `N`.
* `diag_scaling_le`: theorem of van der Sluis, the scaling by the diagonal is the best one among
  the diagonal scalings, up to the factor `N`.
* `le_dotProduct_mulVec_of_abs_sub_le`: a positive definite matrix after the rounding of its
  entries.
-/

@[expose] public section

open Matrix Finset

namespace NumericalAnalysis

variable {n : Type*} [Fintype n]

/-- The Euclidean norm of `D x`, with `D` the square root of the diagonal of `A`. -/
noncomputable def diagNorm (A : Matrix n n ℝ) (x : n → ℝ) : ℝ := √(∑ i, A i i * x i ^ 2)

theorem diagNorm_sq {A : Matrix n n ℝ} (hA : ∀ i, 0 ≤ A i i) (x : n → ℝ) :
    diagNorm A x ^ 2 = ∑ i, A i i * x i ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun i _ => mul_nonneg (hA i) (sq_nonneg _))

theorem diagNorm_nonneg (A : Matrix n n ℝ) (x : n → ℝ) : 0 ≤ diagNorm A x := Real.sqrt_nonneg _

theorem diagNorm_add_le {A : Matrix n n ℝ} (hA : ∀ i, 0 ≤ A i i) (x y : n → ℝ) :
    diagNorm A (x + y) ≤ diagNorm A x + diagNorm A y := by
  have h1 : ∀ x : n → ℝ, diagNorm A x = ‖WithLp.toLp 2 fun i => √(A i i) * x i‖ := fun x => by
    rw [EuclideanSpace.norm_eq]
    exact congrArg _ (sum_congr rfl fun i _ => by
      rw [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (hA i)])
  rw [h1, h1, h1]
  refine le_trans (le_of_eq (congrArg _ ?_)) (norm_add_le _ _)
  ext i
  exact mul_add _ _ _

omit [Fintype n] in
/-- The entries of a positive semidefinite matrix are dominated by the diagonal. -/
theorem abs_apply_le_sqrt_mul_sqrt {A : Matrix n n ℝ} (hA : A.PosSemidef) (i j : n) :
    |A i j| ≤ √(A i i) * √(A j j) := by
  have h1 := (hA.submatrix ![i, j]).det_nonneg
  have h2 : A j i = A i j := by simpa using hA.1.apply i j
  rw [det_fin_two] at h1
  simp only [submatrix_apply, cons_val_zero, cons_val_one, h2] at h1
  rw [← Real.sqrt_mul hA.diag_nonneg]
  refine Real.le_sqrt_of_sq_le ?_
  rw [sq_abs]
  linarith

/-- **Sum over the entries of a sparse matrix**, with at most `N` entries different from zero in
each row and in each column, and dominated by the diagonal of `A`. -/
theorem sum_abs_mul_le {A M : Matrix n n ℝ} {c : ℝ} {N : ℕ} (hA : ∀ i, 0 ≤ A i i) (hc : 0 ≤ c)
    (hM : ∀ i j, |M i j| ≤ c * (√(A i i) * √(A j j))) (hrow : ∀ i, #{j | M i j ≠ 0} ≤ N)
    (hcol : ∀ j, #{i | M i j ≠ 0} ≤ N) (x y : n → ℝ) :
    ∑ i, ∑ j, |M i j| * (|x i| * |y j|) ≤ c * N * (diagNorm A x * diagNorm A y) := by
  let I : n × n → ℝ := fun p => if M p.1 p.2 ≠ 0 then 1 else 0
  have hI : ∀ p, I p ^ 2 = I p := fun p => by simp only [I]; split_ifs <;> norm_num
  have h1 : ∀ x : n → ℝ, ∑ i, (√(A i i) * |x i|) ^ 2 = diagNorm A x ^ 2 := fun x => by
    rw [diagNorm_sq hA]
    exact sum_congr rfl fun i _ => by rw [mul_pow, Real.sq_sqrt (hA i), sq_abs]
  have h2 : ∑ p : n × n, (√(A p.1 p.1) * |x p.1| * I p) ^ 2 ≤ N * diagNorm A x ^ 2 := by
    rw [Fintype.sum_prod_type, ← h1, mul_sum]
    refine sum_le_sum fun i _ => ?_
    simp only [mul_pow _ (I _), hI]
    rw [← mul_sum, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    simp only [I, sum_boole]
    exact_mod_cast hrow i
  have h3 : ∑ p : n × n, (√(A p.2 p.2) * |y p.2| * I p) ^ 2 ≤ N * diagNorm A y ^ 2 := by
    rw [Fintype.sum_prod_type_right, ← h1, mul_sum]
    refine sum_le_sum fun j _ => ?_
    simp only [mul_pow _ (I _), hI]
    rw [← mul_sum, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    simp only [I, sum_boole]
    exact_mod_cast hcol j
  calc ∑ i, ∑ j, |M i j| * (|x i| * |y j|)
      ≤ ∑ i, ∑ j, c * ((√(A i i) * |x i| * I (i, j)) * (√(A j j) * |y j| * I (i, j))) := by
        refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
        by_cases h : M i j = 0
        · simp [h, I]
        · have h4 : I (i, j) = 1 := by simp [I, h]
          rw [h4]
          refine (mul_le_mul_of_nonneg_right (hM i j) (by positivity)).trans_eq ?_
          ring
    _ = c * ∑ p : n × n, (√(A p.1 p.1) * |x p.1| * I p) * (√(A p.2 p.2) * |y p.2| * I p) := by
        rw [Fintype.sum_prod_type, mul_sum]
        exact sum_congr rfl fun i _ => (mul_sum _ _ _).symm
    _ ≤ c * (√(N * diagNorm A x ^ 2) * √(N * diagNorm A y ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ((Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_) hc
        gcongr
    _ = _ := by
        rw [Real.sqrt_mul N.cast_nonneg, Real.sqrt_mul N.cast_nonneg,
          Real.sqrt_sq (diagNorm_nonneg A x), Real.sqrt_sq (diagNorm_nonneg A y),
          mul_mul_mul_comm, Real.mul_self_sqrt N.cast_nonneg]
        ring

/-- The bilinear form of a sparse matrix dominated by the diagonal of `A`. -/
theorem abs_dotProduct_mulVec_le {A M : Matrix n n ℝ} {c : ℝ} {N : ℕ} (hA : ∀ i, 0 ≤ A i i)
    (hc : 0 ≤ c) (hM : ∀ i j, |M i j| ≤ c * (√(A i i) * √(A j j)))
    (hrow : ∀ i, #{j | M i j ≠ 0} ≤ N) (hcol : ∀ j, #{i | M i j ≠ 0} ≤ N) (x y : n → ℝ) :
    |x ⬝ᵥ M *ᵥ y| ≤ c * N * (diagNorm A x * diagNorm A y) := by
  refine le_trans ?_ (sum_abs_mul_le hA hc hM hrow hcol x y)
  simp only [dotProduct, mulVec, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun j _ => le_of_eq ?_))
  rw [abs_mul, abs_mul]
  ring

/-- **Error of a perturbed system, scaled by the diagonal.** The entries of the perturbation `E` are
at most `c` times the square roots of the diagonal entries; `1 / lam` is, up to the norm of the
scaled matrix, its condition number. -/
theorem diagNorm_sub_le {A E : Matrix n n ℝ} {c lam θ : ℝ} {N : ℕ} (hA : ∀ i, 0 ≤ A i i)
    (hc : 0 ≤ c) (hE : ∀ i j, |E i j| ≤ c * (√(A i i) * √(A j j)))
    (hrow : ∀ i, #{j | E i j ≠ 0} ≤ N) (hcol : ∀ j, #{i | E i j ≠ 0} ≤ N) (hlam0 : 0 < lam)
    (hlam : ∀ x : n → ℝ, lam * ∑ i, A i i * x i ^ 2 ≤ x ⬝ᵥ A *ᵥ x) {x z b : n → ℝ}
    (hz : A *ᵥ z = b) (hx : (A + E) *ᵥ x = b) (hθ : θ = c * N / lam) (hθ1 : θ < 1) :
    diagNorm A (x - z) ≤ θ / (1 - θ) * diagNorm A z := by
  set w := x - z with hw
  have hw0 := diagNorm_nonneg A w
  have h1 : A *ᵥ w = -(E *ᵥ x) := by
    rw [hw, mulVec_sub, hz, ← hx, add_mulVec]
    abel
  have h2 : lam * diagNorm A w ^ 2 ≤ c * N * (diagNorm A w * diagNorm A x) := by
    rw [diagNorm_sq hA]
    refine (hlam w).trans ?_
    rw [h1, dotProduct_neg]
    exact (neg_le_abs _).trans (abs_dotProduct_mulVec_le hA hc hE hrow hcol w x)
  have h3 : diagNorm A w ≤ θ * diagNorm A x := by
    rcases hw0.eq_or_lt with h4 | h4
    · rw [← h4, hθ]
      have := diagNorm_nonneg A x
      positivity
    · rw [hθ, div_mul_eq_mul_div, le_div_iff₀ hlam0]
      refine le_of_mul_le_mul_right ?_ h4
      linarith
  have h4 : diagNorm A x ≤ diagNorm A w + diagNorm A z := by
    have h5 := diagNorm_add_le hA w z
    rwa [hw, sub_add_cancel] at h5
  have h5 : 0 ≤ θ := by rw [hθ]; positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  nlinarith

/-- **The largest eigenvalue of the scaled matrix** is at most the number `N` of entries different
from zero in each row. -/
theorem dotProduct_mulVec_le_card_mul {A : Matrix n n ℝ} (hA : A.PosSemidef) {N : ℕ}
    (hN : ∀ i, #{j | A i j ≠ 0} ≤ N) (x : n → ℝ) :
    x ⬝ᵥ A *ᵥ x ≤ N * ∑ i, A i i * x i ^ 2 := by
  have hA0 : ∀ i, 0 ≤ A i i := fun i => hA.diag_nonneg
  have h1 := abs_dotProduct_mulVec_le (A := A) (M := A) hA0 zero_le_one
    (fun i j => (abs_apply_le_sqrt_mul_sqrt hA i j).trans_eq (one_mul _).symm) hN (fun j => by
      have h2 : ∀ i, A i j = A j i := fun i => by simpa using hA.1.apply j i
      simpa only [h2] using hN j) x x
  rw [← diagNorm_sq hA0]
  exact (le_abs_self _).trans (h1.trans_eq (by ring))

/-- **Theorem of van der Sluis**: if for the scaling with the weights `w` the quadratic form is
between `m` and `M`, for the scaling with the diagonal of `A` it is between `m / M` and `N`. The
quotient of the two constants, which is the condition number, is at most `N` times the one of any
other diagonal scaling. -/
theorem diag_scaling_le {A : Matrix n n ℝ} (hA : A.PosSemidef) {N : ℕ}
    (hN : ∀ i, #{j | A i j ≠ 0} ≤ N) {w : n → ℝ} {m M : ℝ} (hm : 0 ≤ m) (hM : 0 < M)
    (h1 : ∀ x : n → ℝ, m * ∑ i, w i * x i ^ 2 ≤ x ⬝ᵥ A *ᵥ x)
    (h2 : ∀ x : n → ℝ, x ⬝ᵥ A *ᵥ x ≤ M * ∑ i, w i * x i ^ 2) (x : n → ℝ) :
    m / M * ∑ i, A i i * x i ^ 2 ≤ x ⬝ᵥ A *ᵥ x ∧ x ⬝ᵥ A *ᵥ x ≤ N * ∑ i, A i i * x i ^ 2 := by
  classical
  refine ⟨le_trans ?_ (h1 x), dotProduct_mulVec_le_card_mul hA hN x⟩
  have h3 : ∀ i, A i i ≤ M * w i := fun i => by
    have h4 := h2 (Pi.single i 1)
    simpa [Pi.single_apply, mulVec_single_one] using h4
  rw [div_mul_eq_mul_div, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hm
  rw [div_le_iff₀ hM, sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [show w i * x i ^ 2 * M = M * w i * x i ^ 2 by ring]
  exact mul_le_mul_of_nonneg_right (h3 i) (sq_nonneg _)

/-- **Rounding of the entries of a positive matrix**, with at most `N` entries different from zero
in each row out of the diagonal. The entries out of the diagonal have relative errors at most `u`;
the diagonal can be increased. If `A` is at least `lam` times its diagonal, `C` is at least `μ`
times its own one. -/
theorem le_dotProduct_mulVec_of_abs_sub_le [DecidableEq n] {A C : Matrix n n ℝ} (hA : A.PosSemidef)
    {N : ℕ} (hN : ∀ i, #{j | j ≠ i ∧ A i j ≠ 0} ≤ N) {lam μ u : ℝ} (hu : 0 ≤ u)
    (hlam : ∀ x : n → ℝ, lam * ∑ i, A i i * x i ^ 2 ≤ x ⬝ᵥ A *ᵥ x)
    (hC : ∀ i j, i ≠ j → |C i j - A i j| ≤ u * |A i j|)
    (hdiag : ∀ i, (1 - lam + u * N) * A i i ≤ (1 - μ) * C i i) (x : n → ℝ) :
    μ * ∑ i, C i i * x i ^ 2 ≤ x ⬝ᵥ C *ᵥ x := by
  have hA0 : ∀ i, 0 ≤ A i i := fun i => hA.diag_nonneg
  have hsymm : ∀ i j, A i j = A j i := fun i j => by simpa using hA.1.apply j i
  -- the errors out of the diagonal
  let M : Matrix n n ℝ := of fun i j => if i = j then 0 else C i j - A i j
  have hM : ∀ i j, M i j ≠ 0 → j ≠ i ∧ A i j ≠ 0 := fun i j h => by
    by_cases h1 : i = j
    · simp [M, h1] at h
    · refine ⟨Ne.symm h1, fun h2 => h ?_⟩
      have h3 := hC i j h1
      rw [h2, abs_zero, mul_zero] at h3
      simpa [M, h1, h2] using abs_nonpos_iff.mp h3
  have h1 := abs_dotProduct_mulVec_le (A := A) (M := M) (c := u) (N := N) hA0 hu (fun i j => by
      by_cases h : i = j
      · simp only [M, of_apply, h, ite_true, abs_zero]
        positivity
      · simp only [M, of_apply, h, ite_false]
        exact (hC i j h).trans (mul_le_mul_of_nonneg_left (abs_apply_le_sqrt_mul_sqrt hA i j) hu))
    (fun i => (card_le_card fun j hj => by simpa using hM i j (by simpa using hj)).trans (hN i))
    (fun j => (card_le_card fun i hi => by
      have h2 := hM i j (by simpa using hi)
      simpa [hsymm j i] using ⟨h2.1.symm, h2.2⟩).trans (hN j)) x x
  have h2 : x ⬝ᵥ C *ᵥ x = x ⬝ᵥ A *ᵥ x + x ⬝ᵥ M *ᵥ x + ∑ i, (C i i - A i i) * x i ^ 2 := by
    have h3 : C = A + M + diagonal fun i => C i i - A i i := by
      ext i j
      by_cases h : i = j
      · simp [M, h]
      · simp [M, h]
    conv_lhs => rw [h3, add_mulVec, add_mulVec, dotProduct_add, dotProduct_add]
    congr 1
    simp only [dotProduct, mulVec_diagonal]
    exact sum_congr rfl fun i _ => by ring
  have h3 : ∑ i, (1 - lam + u * N) * A i i * x i ^ 2 ≤ ∑ i, (1 - μ) * C i i * x i ^ 2 :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hdiag i) (sq_nonneg _)
  have h4 := hlam x
  rw [← sq, diagNorm_sq hA0] at h1
  simp only [mul_assoc, ← mul_sum] at h3
  simp only [sub_mul, sum_sub_distrib] at h2
  rw [h2]
  nlinarith [(abs_le.mp h1).1]

end NumericalAnalysis
