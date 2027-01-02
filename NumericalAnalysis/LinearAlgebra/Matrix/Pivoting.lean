/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.LinearAlgebra.Matrix.LU

/-!
# LU factorization with partial pivoting

At every step the pivot is the largest entry of the column, for any absolute value `v` of the field.

## Main results

* `exists_perm_isLU`: for every square matrix, also singular, there is a permutation of the rows
  after which the LU factorization exists, with the entries of `L` bounded by one.
* `exists_perm_det_toBlock_ne_zero`: if the matrix is invertible, after the same permutation no
  leading principal minor vanishes.
-/

@[expose] public section

open Matrix Finset

namespace NumericalAnalysis

/-- **LU factorization with partial pivoting**: `P A = L U` for every square matrix, and no
multiplier is larger than one. -/
theorem exists_perm_isLU {K : Type*} [Field K] (v : AbsoluteValue K ℝ) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) :
    ∃ (σ : Equiv.Perm (Fin n)) (L U : Matrix (Fin n) (Fin n) K),
      IsLU (A.submatrix σ id) L U ∧ ∀ i j, v (L i j) ≤ 1 := by
  induction n with
  | zero => exact ⟨1, 1, 1, ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      by ext i; exact i.elim0⟩, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨r, hr⟩ := Finite.exists_max fun i => v (A i 0)
    -- multipliers, which vanish if the whole column does
    let B : Matrix (Fin (n + 1)) (Fin (n + 1)) K := A.submatrix (Equiv.swap 0 r) id
    let m : Fin n → K := fun i => B i.succ 0 / A r 0
    have hm : ∀ i, m i * A r 0 = B i.succ 0 := fun i => by
      by_cases h : A r 0 = 0
      · have h1 : v (B i.succ 0) ≤ 0 := (hr _).trans (by rw [h, map_zero])
        rw [h, mul_zero, (v.nonpos_iff).mp h1]
      · exact div_mul_cancel₀ _ h
    have hm1 : ∀ i, v (m i) ≤ 1 := fun i => by
      rw [map_div₀]
      exact div_le_one_of_le₀ (hr _) (v.nonneg _)
    obtain ⟨τ, L, U, h, hL⟩ := ih (of fun i j => B i.succ j.succ - m i * A r j.succ)
    refine ⟨Equiv.Perm.decomposeFin.symm (r, τ),
      of (Fin.cons (Fin.cons 1 0) fun i => Fin.cons (m (τ i)) (L i)),
      of (Fin.cons (A r) fun i => Fin.cons 0 (U i)), ⟨fun i j hij => ?_, fun i => ?_,
        fun i j hij => ?_, ?_⟩, fun i j => ?_⟩
    · have hij' : i < j := hij
      induction j using Fin.cases with
      | zero => exact absurd hij' (Fin.not_lt_zero i)
      | succ j =>
        induction i using Fin.cases with
        | zero => simp
        | succ i => simpa using h.lower (Fin.succ_lt_succ_iff.mp hij')
    · induction i using Fin.cases with
      | zero => simp
      | succ i => simpa using h.lower_diag i
    · have hij' : j < i := hij
      induction i using Fin.cases with
      | zero => exact absurd hij' (Fin.not_lt_zero j)
      | succ i =>
        induction j using Fin.cases with
        | zero => simp
        | succ j => simpa using h.upper (Fin.succ_lt_succ_iff.mp hij')
    · ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      induction i using Fin.cases with
      | zero => simp
      | succ i =>
        induction j using Fin.cases with
        | zero => simpa [B] using hm (τ i)
        | succ j =>
          have h2 := congrFun (congrFun h.mul_eq i) j
          rw [Matrix.mul_apply] at h2
          simp [B, h2]
    · induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => simp
        | succ j => simp
      | succ i =>
        induction j using Fin.cases with
        | zero => simpa using hm1 (τ i)
        | succ j => simpa using hL i j

/-- The rows of an invertible matrix can be permuted so that no leading principal minor vanishes. -/
theorem exists_perm_det_toBlock_ne_zero {K : Type*} [Field K] {n : ℕ} {A : Matrix (Fin n) (Fin n) K}
    (hA : A.det ≠ 0) : ∃ σ : Equiv.Perm (Fin n), ∀ (p : Fin n → Prop) [DecidablePred p],
      IsLowerSet {i | p i} → ((A.submatrix σ id).toBlock p p).det ≠ 0 := by
  classical
  obtain ⟨σ, L, U, h, -⟩ := exists_perm_isLU .trivial A
  refine ⟨σ, fun p _ hp => ?_⟩
  have h1 : (A.submatrix σ id).det ≠ 0 := by
    rw [det_permute]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h' | h' <;> simp [h', hA]
  rw [← h.mul_eq, det_mul, det_of_isUpperTriangular h.upper] at h1
  rw [h.det_toBlock hp]
  exact prod_ne_zero_iff.mpr fun i _ => prod_ne_zero_iff.mp (right_ne_zero_of_mul h1) i (mem_univ _)

end NumericalAnalysis
