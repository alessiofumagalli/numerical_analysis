/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Analysis.Matrix.Cholesky
public import NumericalAnalysis.FloatingPoint.LinearSystem
public import NumericalAnalysis.LinearAlgebra.Matrix.DiagonalScaling

/-!
# Rounding errors in the method of Cholesky

The factor `R` of a symmetric matrix `A = Rᵀ R` is computed by columns, with relative errors at most
`u` in each operation. The constants depend on the diagonal of `A` and on the number `lam` such that
`lam * ∑ i, A i i * x i ^ 2 ≤ x ⬝ᵥ A *ᵥ x`, the smallest eigenvalue of the matrix scaled to have
ones on the diagonal.

## Main definitions

* `floatPivot`: a computed pivot.
* `IsFloatCholesky u A R m`: the first `m` columns of `R` are computed by the method.

## Main results

* `IsFloatCholesky.abs_sub_le`, `IsFloatCholesky.abs_sub_le_sqrt`: backward error of the factor; the
  second one is the theorem of Demmel, with the square roots of the diagonal entries.
* `IsFloatCholesky.neg_le_dotProduct_mulVec`: if the method reaches the end, the matrix is positive
  semidefinite up to a small multiple of its diagonal.
* `IsFloatCholesky.floatPivot_pos`: all the pivots are positive if `lam > n (n + 1) u`, up to terms
  of the second order.
* `exists_floatPivot_nonpos`: if `lam ≤ u / (1 + u)`, there are rounding errors for which the method
  breaks down.
* `IsFloatCholesky.floatPivot_pos_of_rounded`: a matrix rounded to low precision, with an increase
  of the diagonal.
* `IsFloatCholesky.exists_solve`, `IsFloatCholesky.diagNorm_sub_le`: the computed solution of a
  linear system.
-/

@[expose] public section

open Matrix Finset

namespace NumericalAnalysis

variable {n : ℕ} {u : ℝ}

/-- The pivot of the column `j`: the computed value of `A j j - ∑ k < j, R k j ^ 2`, with the
rounding errors `ε` of the products and `δ` of the sums. -/
noncomputable def floatPivot (A R : Matrix (Fin n) (Fin n) ℝ) (ε δ : ℕ → ℝ) (j : Fin n) : ℝ :=
  floatDot (A j j) (Function.extend Fin.val (-(R · j)) 0) (Function.extend Fin.val (R · j) 0) ε δ j

/-- **The factor computed by the method of Cholesky** `A = Rᵀ R`, by columns: the first `m` columns
of `R` have been computed, and their pivots are positive. -/
structure IsFloatCholesky (u : ℝ) (A R : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) : Prop where
  upper : R.IsUpperTriangular
  eq_of_lt (i j : Fin n) : i < j → j < m →
    IsRoundedQuotient u (A i j) (R · i) (R · j) (R i i) i (R i j)
  diag (j : Fin n) : j < m → ∃ (ε δ : ℕ → ℝ) (η : ℝ), (∀ k, |ε k| ≤ u) ∧ (∀ k, |δ k| ≤ u) ∧
    |η| ≤ u ∧ 0 < floatPivot A R ε δ j ∧ R j j = √(floatPivot A R ε δ j) * (1 + η)

/-- One more rounding error at the denominator. -/
theorem abs_one_add_div_sub_one_le {t θ η : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) (hn : t + u < 1)
    (hθ : |θ| ≤ t / (1 - t)) (hη : |η| ≤ u) :
    |(1 + θ) / (1 + η) - 1| ≤ (t + u) / (1 - (t + u)) := by
  have h1 : 0 < 1 - t := by linarith
  have h2 : 0 < 1 - u := by linarith
  have h3 : 1 - u ≤ 1 + η := by linarith [(abs_le.mp hη).1]
  have h4 : 0 < 1 + η := h2.trans_le h3
  have h5 : |θ - η| ≤ t / (1 - t) + u := (abs_sub _ _).trans (add_le_add hθ hη)
  rw [show (1 + θ) / (1 + η) - 1 = (θ - η) / (1 + η) by field_simp; ring, abs_div, abs_of_pos h4]
  calc _ ≤ (t / (1 - t) + u) / (1 - u) := by gcongr
    _ ≤ _ := by
      rw [div_le_div_iff₀ h2 (by linarith), div_add' _ _ _ h1.ne', div_mul_eq_mul_div,
        div_le_iff₀ h1]
      nlinarith [mul_nonneg hu ht]

/-- The diagonal entries: `A j j` is the sum of the squares of the column, with relative
perturbations at most `(n + 1) u / (1 - (n + 1) u)`. -/
theorem IsFloatCholesky.exists_diag {A R : Matrix (Fin n) (Fin n) ℝ} {m : ℕ}
    (h : IsFloatCholesky u A R m) (hu : 0 ≤ u) (hn : (n + 1) * u < 1) {j : Fin n} (hj : j < m) :
    R j j ≠ 0 ∧ ∃ θ : Fin n → ℝ, (∀ k, |θ k| ≤ (n + 1) * u / (1 - (n + 1) * u)) ∧
      ∑ k with k < j, R k j * (1 + θ k) * R k j + R j j * R j j * (1 + θ j) = A j j := by
  obtain ⟨ε, δ, η, hε, hδ, hη, hp, hR⟩ := h.diag j hj
  have ht : 0 ≤ n * u := by positivity
  have hn1 : n * u + u < 1 := by linarith
  have hη0 : 0 < 1 + η := by linarith [(abs_le.mp hη).1]
  obtain ⟨θ, hθ, h1⟩ := IsRoundedQuotient.exists_eq (u := u) (c := A j j) (x := (R · j))
    (y := (R · j)) (d := 1) (m := j) (z := floatPivot A R ε δ j * (1 + η))
    ⟨ε, δ, η, hε, hδ, hη, by rw [div_one]; rfl⟩ hu (by linarith) one_ne_zero
  have hle : n * u / (1 - n * u) ≤ (n + 1) * u / (1 - (n + 1) * u) := by
    have h2 : 0 < 1 - (n + 1) * u := by linarith
    gcongr <;> linarith
  refine ⟨by rw [hR]; exact (mul_pos (Real.sqrt_pos.mpr hp) hη0).ne',
    fun k => if k = j then (1 + θ j) / (1 + η) - 1 else θ k, fun k => ?_, ?_⟩
  · beta_reduce
    split_ifs
    · refine (abs_one_add_div_sub_one_le hu ht hn1 (hθ j) hη).trans_eq ?_
      ring
    · exact (hθ k).trans hle
  · rw [← h1]
    congr 1
    · refine sum_congr rfl fun k hk => ?_
      beta_reduce
      rw [ite_eq_right (mem_filter.mp hk).2.ne]
    · have h2 := Real.mul_self_sqrt hp.le
      beta_reduce
      rw [ite_eq_left rfl, hR]
      field_simp
      linear_combination (1 + θ j) * h2

/-- **Backward error of the computed factor**: `|Rᵀ R - A| ≤ γ |Rᵀ| |R|`. -/
theorem IsFloatCholesky.abs_sub_le {A R : Matrix (Fin n) (Fin n) ℝ} {m : ℕ}
    (h : IsFloatCholesky u A R m) (hA : A.IsSymm) (hu : 0 ≤ u) (hn : (n + 1) * u < 1) {i j : Fin n}
    (hi : i < m) (hj : j < m) :
    |(Rᵀ * R) i j - A i j| ≤ (n + 1) * u / (1 - (n + 1) * u) * ∑ k, |R k i| * |R k j| := by
  have hle : n * u / (1 - n * u) ≤ (n + 1) * u / (1 - (n + 1) * u) := by
    have h2 : 0 < 1 - (n + 1) * u := by linarith
    gcongr <;> linarith
  -- above the diagonal, and then by symmetry below it
  have key : ∀ {i j : Fin n}, i < m → j < m → i < j →
      |(Rᵀ * R) i j - A i j| ≤ (n + 1) * u / (1 - (n + 1) * u) * ∑ k, |R k i| * |R k j| :=
    fun {i j} hi hj hij => by
      obtain ⟨θ, hθ, h1⟩ := (h.eq_of_lt i j hij hj).exists_eq hu (by linarith)
        (h.exists_diag hu hn hi).1
      exact abs_mul_apply_sub_le (L := Rᵀ) (m := i)
        (fun k hk => by rw [transpose_apply, h.upper hk, zero_mul]) (fun k => (hθ k).trans hle)
        (by rw [← h1]; simp only [transpose_apply]; ring)
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact key hi hj hij
  · obtain ⟨-, θ, hθ, h1⟩ := h.exists_diag hu hn hi
    exact abs_mul_apply_sub_le (L := Rᵀ) (m := i)
      (fun k hk => by rw [transpose_apply, h.upper hk, zero_mul]) hθ h1
  · have h1 := key hj hi hij
    have h2 : (Rᵀ * R) j i = (Rᵀ * R) i j := by
      simp only [Matrix.mul_apply, transpose_apply]
      exact sum_congr rfl fun k _ => mul_comm _ _
    rw [h2, hA.apply i j] at h1
    simpa only [mul_comm] using h1

/-- **No growth**: the sum of the squares of the entries of a column. -/
theorem IsFloatCholesky.sum_sq_le {A R : Matrix (Fin n) (Fin n) ℝ} {m : ℕ}
    (h : IsFloatCholesky u A R m) (hA : A.IsSymm) (hu : 0 ≤ u) (hn : 2 * ((n + 1) * u) < 1)
    {j : Fin n} (hj : j < m) :
    ∑ k, R k j ^ 2 ≤ (1 - (n + 1) * u) / (1 - 2 * ((n + 1) * u)) * A j j := by
  have ht : 0 ≤ (n + 1) * u := by positivity
  have h1 := h.abs_sub_le hA hu (by linarith) hj hj
  simp only [Matrix.mul_apply, transpose_apply, ← sq, sq_abs] at h1
  generalize (n + 1) * u = t at *
  have h2 : 0 < 1 - t := by linarith
  have h3 : 0 < 1 - 2 * t := by linarith
  have h4 := (le_abs_self _).trans h1
  rw [div_mul_eq_mul_div, le_div_iff₀ h3]
  rw [div_mul_eq_mul_div, le_div_iff₀ h2] at h4
  linarith

theorem IsFloatCholesky.sum_abs_mul_abs_le {A R : Matrix (Fin n) (Fin n) ℝ} {m : ℕ}
    (h : IsFloatCholesky u A R m) (hA : A.IsSymm) (hu : 0 ≤ u) (hn : 2 * ((n + 1) * u) < 1)
    {i j : Fin n} (hi : i < m) (hj : j < m) : ∑ k, |R k i| * |R k j| ≤
      (1 - (n + 1) * u) / (1 - 2 * ((n + 1) * u)) * (√(A i i) * √(A j j)) := by
  have ht : 0 ≤ (n + 1) * u := by positivity
  have h2 := Real.sum_mul_le_sqrt_mul_sqrt univ (fun k => |R k i|) fun k => |R k j|
  simp only [sq_abs] at h2
  have h3 : 0 ≤ (1 - (n + 1) * u) / (1 - 2 * ((n + 1) * u)) :=
    div_nonneg (by linarith) (by linarith)
  refine h2.trans ((mul_le_mul (Real.sqrt_le_sqrt (h.sum_sq_le hA hu hn hi))
    (Real.sqrt_le_sqrt (h.sum_sq_le hA hu hn hj)) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)).trans_eq ?_)
  rw [Real.sqrt_mul h3, Real.sqrt_mul h3, mul_mul_mul_comm, Real.mul_self_sqrt h3]

/-- **Theorem of Demmel**: the backward error of the computed factor depends only on the diagonal of
the matrix. -/
theorem IsFloatCholesky.abs_sub_le_sqrt {A R : Matrix (Fin n) (Fin n) ℝ} {m : ℕ}
    (h : IsFloatCholesky u A R m) (hA : A.IsSymm) (hu : 0 ≤ u) (hn : 2 * ((n + 1) * u) < 1)
    {i j : Fin n} (hi : i < m) (hj : j < m) :
    |(Rᵀ * R) i j - A i j| ≤
      (n + 1) * u / (1 - 2 * ((n + 1) * u)) * (√(A i i) * √(A j j)) := by
  have ht : 0 ≤ (n + 1) * u := by positivity
  refine (h.abs_sub_le hA hu (by linarith) hi hj).trans ?_
  refine (mul_le_mul_of_nonneg_left (h.sum_abs_mul_abs_le hA hu hn hi hj)
    (div_nonneg ht (by linarith))).trans_eq ?_
  generalize (n + 1) * u = t at *
  have h2 : 1 - t ≠ 0 := by linarith
  have h3 : 1 - 2 * t ≠ 0 := by linarith
  field_simp

theorem IsFloatCholesky.diag_pos {A R : Matrix (Fin n) (Fin n) ℝ} {m : ℕ}
    (h : IsFloatCholesky u A R m) (hA : A.IsSymm) (hu : 0 ≤ u) (hn : 2 * ((n + 1) * u) < 1)
    {j : Fin n} (hj : j < m) : 0 < A j j := by
  have h0 : 0 ≤ (n + 1) * u := by positivity
  have h1 := h.sum_sq_le hA hu hn hj
  have h2 : 0 < R j j ^ 2 := by
    have := (h.exists_diag hu (by linarith) hj).1
    positivity
  have h3 : R j j ^ 2 ≤ ∑ k, R k j ^ 2 :=
    single_le_sum (f := fun k => R k j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j)
  exact pos_of_mul_pos_right (h2.trans_le (h3.trans h1))
    (div_nonneg (by linarith) (by linarith))

/-- **The method as a test of positivity**: if it reaches the end, the matrix is positive
semidefinite up to a multiple of its diagonal. -/
theorem IsFloatCholesky.neg_le_dotProduct_mulVec {A R : Matrix (Fin n) (Fin n) ℝ}
    (h : IsFloatCholesky u A R n) (hA : A.IsSymm) (hu : 0 ≤ u) (hn : 2 * ((n + 1) * u) < 1)
    (x : Fin n → ℝ) :
    -((n + 1) * u / (1 - 2 * ((n + 1) * u)) * n * ∑ i, A i i * x i ^ 2) ≤ x ⬝ᵥ A *ᵥ x := by
  have hA0 : ∀ i, 0 ≤ A i i := fun i => (h.diag_pos hA hu hn i.isLt).le
  have hcard : ∀ p : Fin n → Prop, ∀ [DecidablePred p], #{j | p j} ≤ n := fun p _ =>
    (card_le_univ _).trans_eq (Fintype.card_fin n)
  have h1 := abs_dotProduct_mulVec_le (M := Rᵀ * R - A) hA0
    (div_nonneg (by positivity) (by linarith))
    (fun i j => h.abs_sub_le_sqrt hA hu hn i.isLt j.isLt) (fun _ => hcard _) (fun _ => hcard _) x x
  rw [← sq, diagNorm_sq hA0, sub_mulVec, dotProduct_sub] at h1
  have h2 : x ⬝ᵥ (Rᵀ * R) *ᵥ x = (R *ᵥ x) ⬝ᵥ (R *ᵥ x) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have h3 : 0 ≤ x ⬝ᵥ (Rᵀ * R) *ᵥ x := by
    rw [h2]
    exact sum_nonneg fun i _ => mul_self_nonneg _
  linarith [(abs_le.mp h1).2]

/-! ### Breakdown -/

/-- A triangular system with the leading block of order `m`. -/
theorem exists_mulVec_eq_of_lt {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsUpperTriangular ∨ M.IsLowerTriangular) {m : Fin n} (h0 : ∀ i < m, M i i ≠ 0)
    (b : Fin n → ℝ) : ∃ y : Fin n → ℝ, (∀ i, m ≤ i → y i = 0) ∧ ∀ i < m, (M *ᵥ y) i = b i := by
  let M' : Matrix (Fin n) (Fin n) ℝ :=
    of fun i j => if i < m ∧ j < m then M i j else if i = j then 1 else 0
  have h1 : ∀ i j, i ≠ j → M i j = 0 → M' i j = 0 := fun i j hij h => by
    simp only [M', of_apply]
    split_ifs <;> first | exact h | rfl
  have h2 : ∀ i, M' i i ≠ 0 := fun i => by
    simp only [M', of_apply, and_self, ite_true]
    split_ifs with h
    · exact h0 i h
    · exact one_ne_zero
  have h3 : IsUnit M' := by
    rw [isUnit_iff_isUnit_det]
    rcases hM with hM | hM
    · rw [det_of_isUpperTriangular fun i j (hij : j < i) => h1 i j hij.ne' (hM hij)]
      exact (prod_ne_zero_iff.mpr fun i _ => h2 i).isUnit
    · rw [det_of_isLowerTriangular _ fun i j (hij : i < j) => h1 i j hij.ne (hM hij)]
      exact (prod_ne_zero_iff.mpr fun i _ => h2 i).isUnit
  obtain ⟨y, hy⟩ := (mulVec_surjective_iff_isUnit.mpr h3) fun i => if i < m then b i else 0
  have h4 : ∀ i, m ≤ i → y i = 0 := fun i hi => by
    have h5 := congrFun hy i
    rw [ite_eq_right (not_lt.mpr hi)] at h5
    rw [← h5]
    symm
    change ∑ j, M' i j * y j = y i
    rw [sum_eq_single i (fun j _ hj => ?_) (by simp)]
    · simp [M', not_lt.mpr hi]
    · simp [M', not_lt.mpr hi, hj.symm]
  refine ⟨y, h4, fun i hi => ?_⟩
  have h5 := congrFun hy i
  rw [ite_eq_left hi] at h5
  rw [← h5]
  change ∑ j, M i j * y j = ∑ j, M' i j * y j
  refine sum_congr rfl fun j _ => ?_
  by_cases h6 : j < m
  · simp [M', hi, h6]
  · rw [h4 j (not_lt.mp h6), mul_zero, mul_zero]

/-- The combination of the previous columns which gives the part of the column `m` above the
diagonal. -/
theorem exists_mulVec_eq_column {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.IsUpperTriangular)
    {m : Fin n} (h0 : ∀ i < m, R i i ≠ 0) : ∃ y : Fin n → ℝ, (∀ i, m ≤ i → y i = 0) ∧
      R *ᵥ y = fun i => if i < m then R i m else 0 := by
  obtain ⟨y, hy, h1⟩ := exists_mulVec_eq_of_lt (.inl hR) h0 (R · m)
  refine ⟨y, hy, funext fun i => ?_⟩
  split_ifs with hi
  · exact h1 i hi
  · change ∑ j, R i j * y j = 0
    refine sum_eq_zero fun j _ => ?_
    rcases lt_or_ge j i with hj | hj
    · rw [hR hj, zero_mul]
    · rw [hy j ((not_lt.mp hi).trans hj), mul_zero]

/-- **The method of Cholesky does not break down** (Demmel): if `A` is at least `lam` times its
diagonal, with `lam > n (n + 1) u / (1 - 2 (n + 1) u)`, all the computed pivots are positive, for
any rounding errors. -/
theorem IsFloatCholesky.floatPivot_pos {A R : Matrix (Fin n) (Fin n) ℝ} {m : Fin n}
    (h : IsFloatCholesky u A R m) (hA : A.IsSymm) (hA0 : ∀ i, 0 < A i i) (hu : 0 ≤ u)
    (hn : 2 * ((n + 1) * u) < 1) {lam : ℝ}
    (hlam : ∀ x : Fin n → ℝ, lam * ∑ i, A i i * x i ^ 2 ≤ x ⬝ᵥ A *ᵥ x)
    (hlam1 : n * ((n + 1) * u / (1 - 2 * ((n + 1) * u))) < lam)
    (hm : ∀ i < m, IsRoundedQuotient u (A i m) (R · i) (R · m) (R i i) i (R i m))
    {ε δ : ℕ → ℝ} (hε : ∀ k, |ε k| ≤ u) (hδ : ∀ k, |δ k| ≤ u) : 0 < floatPivot A R ε δ m := by
  have ht : 0 ≤ (n + 1) * u := by positivity
  have hdiag : ∀ i < m, R i i ≠ 0 := fun i hi => (h.exists_diag hu (by linarith) hi).1
  obtain ⟨y, hy0, hy⟩ := exists_mulVec_eq_column h.upper hdiag
  set r : Fin n → ℝ := fun i => if i < m then R i m else 0 with hr
  set t := (n + 1) * u with htdef
  have h1t : 0 < 1 - t := by linarith
  have h2t : 0 < 1 - 2 * t := by linarith
  set γ := t / (1 - t) with hγ
  set c := t / (1 - 2 * t) with hc
  set κ := √((1 - t) / (1 - 2 * t)) with hκ
  have hγ0 : 0 ≤ γ := div_nonneg ht h1t.le
  have hγ1 : γ < 1 := by rw [hγ, div_lt_one h1t]; linarith
  have hκ2 : κ ^ 2 = (1 - t) / (1 - 2 * t) := Real.sq_sqrt (div_nonneg h1t.le h2t.le)
  have hcγ : c = γ * κ ^ 2 := by rw [hκ2, hc, hγ]; field_simp
  have hc0 : 0 ≤ c := div_nonneg ht h2t.le
  have hγc : γ ≤ c := by
    rw [hγ, hc]
    gcongr
    linarith
  have hle : n * u / (1 - n * u) ≤ γ := by
    have h3 : n * u ≤ t := by rw [htdef]; nlinarith
    rw [hγ]
    gcongr
  have hnu : n * u < 1 := by rw [htdef] at h1t; nlinarith
  set q := diagNorm A y with hq
  have hA0' : ∀ i, 0 ≤ A i i := fun i => (hA0 i).le
  set ρ := √(∑ k, r k ^ 2) with hρ
  have hρ2 : ρ ^ 2 = ∑ k, r k ^ 2 := Real.sq_sqrt (sum_nonneg fun k _ => sq_nonneg _)
  have hRy : ∀ k, ∑ i, R k i * y i = r k := fun k => congrFun hy k
  have hcard : #{j : Fin n | j < m} = (m : ℕ) := by
    rw [← Fin.card_Iio]
    congr 1
    ext j
    simp
  -- the errors in the previous columns
  have he1 : |y ⬝ᵥ A *ᵥ y - ρ ^ 2| ≤ c * m * q ^ 2 := by
    let M : Matrix (Fin n) (Fin n) ℝ :=
      of fun i j => if i < m ∧ j < m then A i j - (Rᵀ * R) i j else 0
    have h3 : y ⬝ᵥ A *ᵥ y = y ⬝ᵥ (Rᵀ * R) *ᵥ y + y ⬝ᵥ M *ᵥ y := by
      rw [← dotProduct_add, ← add_mulVec]
      change ∑ i, y i * (A *ᵥ y) i = ∑ i, y i * ((Rᵀ * R + M) *ᵥ y) i
      refine sum_congr rfl fun i _ => ?_
      rcases lt_or_ge i m with hi | hi
      · congr 1
        change ∑ j, A i j * y j = ∑ j, (Rᵀ * R + M) i j * y j
        refine sum_congr rfl fun j _ => ?_
        rcases lt_or_ge j m with hj | hj
        · simp [M, hi, hj]
        · rw [hy0 j hj, mul_zero, mul_zero]
      · rw [hy0 i hi, zero_mul, zero_mul]
    have h4 : y ⬝ᵥ (Rᵀ * R) *ᵥ y = ρ ^ 2 := by
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, hy, hρ2]
      simp only [dotProduct, sq]
    rw [h3, h4, add_sub_cancel_left]
    refine (abs_dotProduct_mulVec_le (A := A) hA0' hc0 (fun i j => ?_) (N := m)
      (fun i => le_trans (card_le_card fun j hj => ?_) hcard.le)
      (fun j => le_trans (card_le_card fun i hi => ?_) hcard.le) y y).trans_eq (by rw [← sq])
    · simp only [M, of_apply]
      split_ifs with h6
      · rw [abs_sub_comm]
        exact h.abs_sub_le_sqrt hA hu hn h6.1 h6.2
      · rw [abs_zero]
        positivity
    · refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      by_contra h6
      refine (mem_filter.mp hj).2 ?_
      simp only [M, of_apply, h6, and_false, ite_false]
    · refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      by_contra h6
      refine (mem_filter.mp hi).2 ?_
      simp only [M, of_apply, h6, false_and, ite_false]
  -- the errors in the new column
  have he2 : 2 * |∑ i, y i * A i m - ρ ^ 2| ≤ c * q ^ 2 + γ * m * ρ ^ 2 := by
    have h3 : ∑ i, y i * ∑ k, R k i * r k = ρ ^ 2 := by
      simp only [hρ2, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      rw [sq, ← hRy k, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [hRy k]
      ring
    have h4 : ∀ i < m, |A i m - ∑ k, R k i * r k| ≤ γ * (κ * √(A i i) * ρ) := fun i hi => by
      obtain ⟨θ, hθ, h6⟩ := (hm i hi).exists_eq hu hnu (hdiag i hi)
      have h7 := abs_mul_apply_sub_le (L := Rᵀ) (U := of fun k _ => r k) (a := A i m) (i := i)
        (j := m) (m := i) (fun k hk => by rw [transpose_apply, h.upper hk, zero_mul])
        (fun k => (hθ k).trans hle) (by
          rw [← h6]
          simp only [transpose_apply, of_apply]
          congr 1
          · refine sum_congr rfl fun k hk => ?_
            simp only [hr, ite_eq_left ((mem_filter.mp hk).2.trans hi)]
          · simp only [hr, ite_eq_left hi]
            ring)
      simp only [Matrix.mul_apply, transpose_apply, of_apply] at h7
      rw [abs_sub_comm]
      refine h7.trans (mul_le_mul_of_nonneg_left ?_ hγ0)
      have h8 := Real.sum_mul_le_sqrt_mul_sqrt univ (fun k => |R k i|) fun k => |r k|
      simp only [sq_abs] at h8
      refine h8.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
      rw [hκ, ← Real.sqrt_mul (div_nonneg h1t.le h2t.le)]
      exact Real.sqrt_le_sqrt (h.sum_sq_le hA hu hn hi)
    have h5 : ∑ i with i < m, √(A i i) * |y i| ≤ √m * q := by
      have h6 := Real.sum_mul_le_sqrt_mul_sqrt (univ.filter fun i : Fin n => i < m) (fun _ => 1)
        fun i => √(A i i) * |y i|
      simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, hcard] at h6
      refine h6.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _))
      refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => sq_nonneg _).trans_eq
        (sum_congr rfl fun i _ => ?_)
      rw [mul_pow, Real.sq_sqrt (hA0' i), sq_abs]
    have h6 : |∑ i, y i * A i m - ρ ^ 2| ≤ γ * κ * ρ * (√m * q) := by
      rw [← h3, ← sum_sub_distrib]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h5 (by positivity))
      rw [mul_sum, sum_filter]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
      split_ifs with hi
      · rw [← mul_sub, abs_mul]
        exact (mul_le_mul_of_nonneg_left (h4 i hi) (abs_nonneg _)).trans_eq (by ring)
      · rw [hy0 i (not_lt.mp hi)]
        simp
    have h7 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (m : ℕ))
    have h8 := mul_nonneg hγ0 (sq_nonneg (κ * q - √m * ρ))
    have h9 : γ * (κ * q - √m * ρ) ^ 2 =
        c * q ^ 2 + γ * (√m ^ 2) * ρ ^ 2 - 2 * (γ * κ * ρ * (√m * q)) := by
      rw [hcγ]
      ring
    rw [h7] at h9
    linarith
  -- the quadratic form in `e_m - y`
  have h5 : lam * (q ^ 2 + A m m) ≤ A m m - 2 * ∑ i, y i * A i m + y ⬝ᵥ A *ᵥ y := by
    have h6 := hlam (Pi.single m 1 - y)
    have h7 : ∑ i, A i i * (Pi.single m (1 : ℝ) - y : Fin n → ℝ) i ^ 2 = q ^ 2 + A m m := by
      have h8 : ∀ i, A i i * (Pi.single m (1 : ℝ) - y : Fin n → ℝ) i ^ 2 =
          A i i * y i ^ 2 + if i = m then A m m else 0 := fun i => by
        rcases eq_or_ne i m with rfl | hi
        · simp [hy0 i le_rfl]
        · simp [hi]
      rw [sum_congr rfl fun i _ => h8 i, sum_add_distrib, hq, diagNorm_sq hA0']
      simp
    have h8 : (A *ᵥ y) m = ∑ i, y i * A i m := by
      change ∑ i, A m i * y i = _
      exact sum_congr rfl fun i _ => by rw [hA.apply i m, mul_comm]
    have h9 : y ⬝ᵥ A *ᵥ Pi.single m 1 = ∑ i, y i * A i m := by
      rw [mulVec_single_one]
      rfl
    rw [h7, mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, single_one_dotProduct,
      single_one_dotProduct, h8, h9, mulVec_single_one] at h6
    refine h6.trans_eq ?_
    rw [col_apply]
    ring
  have hlam2 : lam ≤ 1 := by
    have h6 := hlam (Pi.single m 1)
    have h7 : ∑ i, A i i * (Pi.single m (1 : ℝ) : Fin n → ℝ) i ^ 2 = A m m := by
      rw [sum_eq_single m (fun i _ hi => by simp [hi]) (by simp)]
      simp
    rw [h7, mulVec_single_one, single_one_dotProduct, col_apply] at h6
    exact le_of_mul_le_mul_right (by linarith) (hA0 m)
  have hpivot : floatPivot A R ε δ m ≤ 0 → A m m ≤ (1 + γ) * ρ ^ 2 := fun h6 => by
    obtain ⟨θ, hθ, h7⟩ := IsRoundedQuotient.exists_eq (u := u) (c := A m m) (x := (R · m))
      (y := (R · m)) (d := 1) (m := m) (z := floatPivot A R ε δ m)
      ⟨ε, δ, 0, hε, hδ, by simpa using hu, by rw [div_one, add_zero, mul_one]; rfl⟩ hu hnu
      one_ne_zero
    have h8 : ∀ k, |θ k| ≤ γ := fun k => (hθ k).trans hle
    have h9 : 1 * (1 + θ m) * floatPivot A R ε δ m ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith [(abs_le.mp (h8 m)).1]) h6
    have h10 : ∑ k with k < m, R k m * (1 + θ k) * R k m ≤ (1 + γ) * ρ ^ 2 := by
      rw [hρ2, mul_sum, sum_filter]
      refine sum_le_sum fun k _ => ?_
      simp only [hr]
      split_ifs
      · have h11 := mul_le_mul_of_nonneg_right (abs_le.mp (h8 k)).2 (sq_nonneg (R k m))
        linarith
      · simp
    linarith
  by_contra! h6
  have h7 := hpivot h6
  have h8 : (m : ℝ) + 1 ≤ n := by exact_mod_cast m.isLt
  have h9 : c * (m + 1) < lam := lt_of_le_of_lt (by rw [mul_comm]; gcongr) hlam1
  have h10 : γ * (m + 1) < lam := lt_of_le_of_lt (by gcongr) h9
  have h11 : 0 < ρ ^ 2 := by
    by_contra! h12
    nlinarith [hA0 m, sq_nonneg ρ]
  have h12 := abs_le.mp he1
  have h13 := neg_abs_le (∑ i, y i * A i m - ρ ^ 2)
  have h14 : 0 ≤ (lam - c * (m + 1)) * q ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have h15 : (1 - lam) * A m m ≤ (1 - lam) * ((1 + γ) * ρ ^ 2) :=
    mul_le_mul_of_nonneg_left h7 (by linarith)
  have h16 : 0 < (lam - γ * (m + 1)) * ρ ^ 2 := mul_pos (by linarith) h11
  have h17 : 0 ≤ lam * γ * ρ ^ 2 := by
    have : 0 ≤ lam := le_trans (by positivity) h10.le
    positivity
  nlinarith

/-- **Low precision**: the matrix `A`, positive semidefinite, is rounded to `C` with relative errors
at most `u` out of the diagonal, and the diagonal is increased. Then the method of Cholesky for `C`
does not break down, also if `C` is not positive definite without the increase of the diagonal. -/
theorem IsFloatCholesky.floatPivot_pos_of_rounded {A C R : Matrix (Fin n) (Fin n) ℝ} {m : Fin n}
    (h : IsFloatCholesky u C R m) (hA : A.PosSemidef) (hC : C.IsSymm) (hC0 : ∀ i, 0 < C i i)
    (hu : 0 ≤ u) (hn : 2 * ((n + 1) * u) < 1) {N : ℕ} (hN : ∀ i, #{j | j ≠ i ∧ A i j ≠ 0} ≤ N)
    {lam μ : ℝ} (hlam : ∀ x : Fin n → ℝ, lam * ∑ i, A i i * x i ^ 2 ≤ x ⬝ᵥ A *ᵥ x)
    (hoff : ∀ i j, i ≠ j → |C i j - A i j| ≤ u * |A i j|)
    (hdiag : ∀ i, (1 - lam + u * N) * A i i ≤ (1 - μ) * C i i)
    (hμ : n * ((n + 1) * u / (1 - 2 * ((n + 1) * u))) < μ)
    (hm : ∀ i < m, IsRoundedQuotient u (C i m) (R · i) (R · m) (R i i) i (R i m))
    {ε δ : ℕ → ℝ} (hε : ∀ k, |ε k| ≤ u) (hδ : ∀ k, |δ k| ≤ u) : 0 < floatPivot C R ε δ m :=
  h.floatPivot_pos hC hC0 hu hn
    (le_dotProduct_mulVec_of_abs_sub_le hA hN hu hlam hoff hdiag) hμ hm hε hδ

/-- The sum over a column of an upper triangular matrix. -/
theorem sum_col_mul_eq {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.IsUpperTriangular) (i : Fin n)
    (r : Fin n → ℝ) : ∑ k, R k i * r k = ∑ k with k < i, R k i * r k + R i i * r i := by
  rw [← sum_filter_add_sum_filter_not univ (· < i)]
  congr 1
  refine sum_eq_single i (fun k hk hki => ?_) (by simp)
  rw [hR (lt_of_le_of_ne (not_lt.mp (mem_filter.mp hk).2) hki.symm), zero_mul]

/-- A rounding error only in the first product and in the first sum, where they cancel in the
product. -/
theorem floatDot_single (c : ℝ) (x y : ℕ → ℝ) {a b : ℝ} (hab : (1 + a) * (1 + b) = 1) (k : ℕ) :
    floatDot c x y (Pi.single 0 a) (Pi.single 0 b) (k + 1) =
      c * (1 + b) + ∑ i ∈ range (k + 1), x i * y i := by
  induction k with
  | zero =>
    simp only [floatDot, Pi.single_eq_same, zero_add, sum_range_one]
    linear_combination x 0 * y 0 * hab
  | succ k ih =>
    rw [floatDot, ih, sum_range_succ _ (k + 1)]
    simp
    ring

/-- The pivot with a rounding error in the first subtraction. -/
theorem floatPivot_single (A R : Matrix (Fin n) (Fin n) ℝ) (hu : 0 ≤ u) {j : Fin n}
    (hj : 0 < j.val) : floatPivot A R (Pi.single 0 u) (Pi.single 0 (-(u / (1 + u)))) j =
      A j j / (1 + u) - ∑ k with k < j, R k j ^ 2 := by
  have h0 : 1 + u ≠ 0 := by linarith
  have h1 := sum_range_extend (-(R · j)) (R · j) 1 j
  simp only [Pi.one_apply, mul_one, Pi.neg_apply, neg_mul, sum_neg_distrib, ← sq] at h1
  have h2 : j.val = (j.val - 1) + 1 := by omega
  rw [floatPivot, h2, floatDot_single _ _ _ (by field_simp; ring), ← h2, h1]
  field_simp
  ring

/-- **The condition is sharp, up to the factor `n (n + 1)`** (Demmel): if for some vector the
quadratic form is at most `u / (1 + u)` times the one of the diagonal, there are rounding errors for
which the method breaks down. They give the exact factor of the matrix with the diagonal divided by
`1 + u`, which is not positive definite. -/
theorem exists_floatPivot_nonpos {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (hA0 : ∀ i, 0 < A i i) (hu : 0 ≤ u) {x : Fin n → ℝ} (hx : x ≠ 0)
    (h : x ⬝ᵥ A *ᵥ x ≤ u / (1 + u) * ∑ i, A i i * x i ^ 2) :
    ∃ (m : Fin n) (R : Matrix (Fin n) (Fin n) ℝ) (ε δ : ℕ → ℝ), IsFloatCholesky u A R m ∧
      (∀ i < m, IsRoundedQuotient u (A i m) (R · i) (R · m) (R i i) i (R i m)) ∧
      (∀ k, |ε k| ≤ u) ∧ (∀ k, |δ k| ≤ u) ∧ floatPivot A R ε δ m ≤ 0 := by
  have hu1 : 0 < 1 + u := by linarith
  let C : Matrix (Fin n) (Fin n) ℝ := of fun i j => if i = j then A i i / (1 + u) else A i j
  have hCd : ∀ i, C i i = A i i / (1 + u) := fun i => by simp [C]
  have hCo : ∀ i j, i ≠ j → C i j = A i j := fun i j hij => by simp [C, hij]
  -- the exact factor of the first `m` columns of `C`
  let Q : ℕ → Prop := fun m => ∃ R : Matrix (Fin n) (Fin n) ℝ, R.IsUpperTriangular ∧
    (∀ j : Fin n, j.val < m → 0 < R j j) ∧ ∀ i j : Fin n, i ≤ j → j.val < m →
      ∑ k with k < i, R k i * R k j + R i i * R i j = C i j
  have hQn : ¬Q n := by
    rintro ⟨R, hR, hR0, hRC⟩
    have h1 : ∀ i j, i ≤ j → (Rᵀ * R) i j = C i j := fun i j hij => by
      rw [← hRC i j hij j.isLt, ← sum_col_mul_eq hR i]
      rfl
    have h2 : IsCholesky C R := ⟨hR, fun i => hR0 i i.isLt, by
      ext i j
      rw [conjTranspose_eq_transpose_of_trivial]
      rcases le_total i j with hij | hij
      · exact h1 i j hij
      · have h3 : (Rᵀ * R) i j = (Rᵀ * R) j i := by
          simp only [Matrix.mul_apply, transpose_apply, mul_comm]
        rcases hij.eq_or_lt with rfl | hij'
        · exact h1 _ _ le_rfl
        · rw [h3, h1 j i hij, hCo _ _ hij'.ne, hCo _ _ hij'.ne', hA.apply i j]⟩
    have h3 := h2.posDef.dotProduct_mulVec_pos hx
    have h4 : C = A - diagonal fun i => u / (1 + u) * A i i := by
      ext i j
      by_cases hij : i = j
      · subst hij
        rw [hCd, Matrix.sub_apply, diagonal_apply_eq]
        field_simp
        ring
      · rw [hCo i j hij, Matrix.sub_apply, diagonal_apply_ne _ hij, sub_zero]
    have h5 : x ⬝ᵥ (diagonal fun i => u / (1 + u) * A i i) *ᵥ x =
        u / (1 + u) * ∑ i, A i i * x i ^ 2 := by
      simp only [dotProduct, mulVec_diagonal, mul_sum]
      exact sum_congr rfl fun i _ => by ring
    rw [star_trivial, h4, sub_mulVec, dotProduct_sub, h5] at h3
    linarith
  obtain ⟨m, ⟨R, hR, hR0, hRC⟩, hm⟩ : ∃ m, Q m ∧ ¬Q (m + 1) := by
    by_contra! h1
    exact hQn (Nat.rec ⟨0, fun _ _ _ => rfl, by simp, by simp⟩ (fun m => h1 m) n)
  have hmn : m < n := by
    by_contra! h1
    exact hQn ⟨R, hR, fun j _ => hR0 j (j.isLt.trans_le h1),
      fun i j hij _ => hRC i j hij (j.isLt.trans_le h1)⟩
  lift m to Fin n using hmn
  -- the next column, with the entry `s` on the diagonal
  obtain ⟨r, -, hr⟩ := exists_mulVec_eq_of_lt (.inr hR.transpose) (m := m)
    (fun i hi => (hR0 i hi).ne') (C · m)
  have hr' : ∀ i < m, ∑ k with k < i, R k i * r k + R i i * r i = C i m := fun i hi => by
    rw [← hr i hi, ← sum_col_mul_eq hR i]
    rfl
  let S : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s =>
    R.updateCol m fun i => if i < m then r i else if i = m then s else 0
  have hS1 : ∀ s i j, j ≠ m → S s i j = R i j := fun s i j hj => updateCol_ne hj
  have hS2 : ∀ s, ∀ i < m, S s i m = r i := fun s i hi => by simp [S, hi]
  have hS3 : ∀ s, S s m m = s := fun s => by simp [S]
  have hS4 : ∀ s, (S s).IsUpperTriangular := fun s i j (hij : j < i) => by
    by_cases hj : j = m
    · subst hj
      simp [S, hij.not_gt, hij.ne']
    · rw [hS1 s i j hj, hR hij]
  have hp : C m m - ∑ k with k < m, r k ^ 2 ≤ 0 := by
    by_contra! hp
    refine hm ⟨S √(C m m - ∑ k with k < m, r k ^ 2), hS4 _, fun j hj => ?_, fun i j hij hj => ?_⟩
    · rcases (Nat.lt_succ_iff.mp hj).lt_or_eq with h1 | h1
      · rw [hS1 _ _ _ (Fin.ne_of_lt h1)]
        exact hR0 j h1
      · obtain rfl : j = m := Fin.ext h1
        rw [hS3]
        exact Real.sqrt_pos.mpr hp
    · rcases (Nat.lt_succ_iff.mp hj).lt_or_eq with h1 | h1
      · have hjm : j ≠ m := Fin.ne_of_lt h1
        have him : i ≠ m := Fin.ne_of_lt (lt_of_le_of_lt hij h1)
        simp only [hS1 _ _ _ him, hS1 _ _ _ hjm]
        exact hRC i j hij h1
      · obtain rfl : j = m := Fin.ext h1
        rcases hij.lt_or_eq with h2 | rfl
        · rw [← hr' i h2, hS1 _ _ _ h2.ne, hS2 _ _ h2]
          congr 1
          exact sum_congr rfl fun k hk => by
            rw [hS1 _ _ _ h2.ne, hS2 _ _ ((mem_filter.mp hk).2.trans h2)]
        · rw [hS3, Real.mul_self_sqrt hp.le,
            sum_congr rfl fun k hk => by rw [hS2 _ _ (mem_filter.mp hk).2, ← sq]]
          ring
  have hfirst : ∀ j : Fin n, j.val = 0 → ∀ f : Fin n → ℝ, ∑ k with k < j, f k = 0 :=
    fun j hj f => sum_eq_zero fun k hk => absurd (Fin.lt_def.mp (mem_filter.mp hk).2) (by omega)
  have hm0 : 0 < m.val := by
    by_contra! h1
    rw [hfirst m (Nat.le_zero.mp h1), sub_zero, hCd] at hp
    exact absurd (div_pos (hA0 m) hu1) hp.not_gt
  have hab : u / (1 + u) ≤ u := div_le_self hu (by linarith)
  have hε : ∀ k, |(Pi.single 0 u : ℕ → ℝ) k| ≤ u := fun k => by
    rcases eq_or_ne k 0 with rfl | hk
    · rw [Pi.single_eq_same, abs_of_nonneg hu]
    · rwa [Pi.single_eq_of_ne hk, abs_zero]
  have hδ : ∀ k, |(Pi.single 0 (-(u / (1 + u))) : ℕ → ℝ) k| ≤ u := fun k => by
    rcases eq_or_ne k 0 with rfl | hk
    · rwa [Pi.single_eq_same, abs_neg, abs_of_nonneg (by positivity)]
    · rwa [Pi.single_eq_of_ne hk, abs_zero]
  refine ⟨m, S 0, Pi.single 0 u, Pi.single 0 (-(u / (1 + u))), ⟨hS4 0, fun i j hij hj => ?_,
    fun j hj => ?_⟩, fun i hi => ?_, hε, hδ, ?_⟩
  · have hjm : j ≠ m := Fin.ne_of_lt hj
    have him : i ≠ m := (hij.trans (Fin.lt_def.mpr hj)).ne
    convert isRoundedQuotient_exact hu _ _ _ _ _ using 1
    simp only [hS1 _ _ _ him, hS1 _ _ _ hjm]
    rw [← hCo i j hij.ne, ← hRC i j hij.le hj, add_sub_cancel_left,
      mul_div_cancel_left₀ _ (hR0 i (hij.trans (Fin.lt_def.mpr hj))).ne']
  · have hjm : j ≠ m := Fin.ne_of_lt hj
    have h1 := hRC j j le_rfl hj
    have h2 := hR0 j hj
    simp only [← sq] at h1
    rw [hS1 _ _ _ hjm]
    rcases j.val.eq_zero_or_pos with hj0 | hj0
    · -- the first column
      rw [hfirst j hj0, zero_add, hCd] at h1
      have h3 : ∀ ε δ, floatPivot A (S 0) ε δ j = A j j := fun ε δ => by rw [floatPivot, hj0]; rfl
      have h4 : 1 ≤ √(1 + u) := Real.one_le_sqrt.mpr (by linarith)
      have h5 : √(1 + u) ≤ 1 + u := by
        nlinarith [Real.mul_self_sqrt hu1.le]
      refine ⟨0, 0, (√(1 + u))⁻¹ - 1, by simpa using hu, by simpa using hu, ?_, ?_, ?_⟩
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ h4))]
        have h6 : (1 + u)⁻¹ ≤ (√(1 + u))⁻¹ := inv_anti₀ (by linarith) h5
        have h7 : 1 - u ≤ (1 + u)⁻¹ := by
          rw [← one_div, le_div_iff₀ hu1]
          nlinarith [sq_nonneg u]
        linarith
      · rw [h3]
        exact hA0 j
      · rw [h3, add_sub_cancel, ← div_eq_mul_inv, ← Real.sqrt_div (hA0 j).le, ← h1,
          Real.sqrt_sq h2.le]
    · refine ⟨_, _, 0, hε, hδ, by simpa using hu, ?_⟩
      rw [floatPivot_single _ _ hu hj0, ← hCd, ← h1]
      simp only [hS1 _ _ _ hjm, add_sub_cancel_left, Real.sqrt_sq h2.le, add_zero, mul_one]
      exact ⟨pow_pos h2 2, trivial⟩
  · convert isRoundedQuotient_exact hu _ _ _ _ _ using 1
    have h1 : ∑ k with k < i, S 0 k i * S 0 k m = ∑ k with k < i, R k i * r k :=
      sum_congr rfl fun k hk => by rw [hS1 _ _ _ hi.ne, hS2 _ _ ((mem_filter.mp hk).2.trans hi)]
    rw [h1, hS2 _ _ hi, hS1 _ _ _ hi.ne, ← hCo i m hi.ne, ← hr' i hi, add_sub_cancel_left,
      mul_div_cancel_left₀ _ (hR0 i hi).ne']
  · rw [floatPivot_single _ _ hu hm0, ← hCd,
      sum_congr rfl fun k hk => by rw [hS2 _ _ (mem_filter.mp hk).2]]
    exact hp

/-! ### Linear systems -/

/-- **Backward error of the computed solution** of `A x = b`, with the two triangular systems: it
depends only on the diagonal of the matrix. -/
theorem IsFloatCholesky.exists_solve {A R : Matrix (Fin n) (Fin n) ℝ} {b x y : Fin n → ℝ}
    (h : IsFloatCholesky u A R n) (hA : A.IsSymm) (hy : IsForwardSubstitution u Rᵀ b y)
    (hx : IsBackwardSubstitution u R y x) (hu : 0 ≤ u) (hn : (4 * n + 2) * u < 1) :
    ∃ E : Matrix (Fin n) (Fin n) ℝ, (∀ i j, |E i j| ≤
      (3 * n + 1) * u / (1 - (4 * n + 2) * u) * (√(A i i) * √(A j j))) ∧ (A + E) *ᵥ x = b := by
  have hnu : 0 ≤ n * u := by positivity
  have ht : 0 ≤ (n + 1) * u := by positivity
  have hR0 : ∀ i, R i i ≠ 0 := fun i => (h.exists_diag hu (by linarith) i.isLt).1
  obtain ⟨E, hE, h1⟩ := exists_solve_of_abs_sub_le (A := A) (L := Rᵀ) (U := R) h.upper.transpose
    hR0 h.upper hR0 ht (fun i j => h.abs_sub_le hA hu (by linarith) i.isLt j.isLt) hy hx hu
      (by linarith)
  refine ⟨E, fun i j => (hE i j).trans ?_, h1⟩
  refine (mul_le_mul_of_nonneg_left (h.sum_abs_mul_abs_le hA hu (by linarith) i.isLt j.isLt)
    (div_nonneg (by linarith) (by linarith))).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [show (n + 1) * u + 2 * (n * u) = (3 * n + 1) * u by ring,
    show (4 * n + 2) * u = (3 * n + 1) * u + (n + 1) * u by ring]
  have h2 : (n + 1) * u ≤ (3 * n + 1) * u := by nlinarith
  have h3 : (3 * n + 1) * u + (n + 1) * u < 1 := by linarith
  generalize (n + 1) * u = t at *
  generalize (3 * n + 1) * u = s at *
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
  have h4 : 0 ≤ s * (t * (s - t)) := mul_nonneg (by linarith) (mul_nonneg ht (by linarith))
  nlinarith

/-- **Error of the computed solution**, scaled by the diagonal: the condition number of the matrix
with ones on the diagonal matters, and not the one of `A`. -/
theorem IsFloatCholesky.diagNorm_sub_le {A R : Matrix (Fin n) (Fin n) ℝ} {b x y z : Fin n → ℝ}
    (h : IsFloatCholesky u A R n) (hA : A.IsSymm) (hy : IsForwardSubstitution u Rᵀ b y)
    (hx : IsBackwardSubstitution u R y x) (hu : 0 ≤ u) (hn : (4 * n + 2) * u < 1) {lam θ : ℝ}
    (hlam0 : 0 < lam)
    (hlam : ∀ x : Fin n → ℝ, lam * ∑ i, A i i * x i ^ 2 ≤ x ⬝ᵥ A *ᵥ x) (hz : A *ᵥ z = b)
    (hθ : θ = (3 * n + 1) * u / (1 - (4 * n + 2) * u) * n / lam) (hθ1 : θ < 1) :
    diagNorm A (x - z) ≤ θ / (1 - θ) * diagNorm A z := by
  obtain ⟨E, hE, h1⟩ := h.exists_solve hA hy hx hu hn
  have hcard : ∀ p : Fin n → Prop, ∀ [DecidablePred p], #{j | p j} ≤ n := fun p _ =>
    (card_le_univ _).trans_eq (Fintype.card_fin n)
  have hn' : 2 * ((n + 1) * u) < 1 := by nlinarith [mul_nonneg n.cast_nonneg hu]
  exact NumericalAnalysis.diagNorm_sub_le (fun i => (h.diag_pos hA hu hn' i.isLt).le)
    (div_nonneg (by positivity) (by linarith)) hE
    (fun _ => hcard _) (fun _ => hcard _) hlam0 hlam hz h1 hθ hθ1

end NumericalAnalysis
