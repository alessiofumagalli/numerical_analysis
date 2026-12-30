/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.LinearAlgebra.Matrix.LU

/-!
# LU factorization with row exchanges

## Main results

* `exists_perm_isLU`: for every invertible matrix over a field there is a permutation of the rows
  after which the LU factorization exists.
-/

@[expose] public section

open Matrix

namespace NumericalAnalysis

variable {K : Type*} [Field K]

/-- The rows of an invertible matrix can be permuted so that no leading principal minor vanishes. -/
theorem exists_perm_det_castLE_ne_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) K} (hA : A.det ≠ 0) :
    ∃ σ : Equiv.Perm (Fin n), ∀ k, ∀ hk : k ≤ n,
      (A.submatrix (fun i => σ (Fin.castLE hk i)) (Fin.castLE hk)).det ≠ 0 := by
  induction n with
  | zero => exact ⟨1, fun k hk => by obtain rfl := Nat.le_zero.mp hk; simp⟩
  | succ n ih =>
    -- expansion along the last column: some minor of the first `n` columns is not zero
    obtain ⟨r, hr⟩ : ∃ r : Fin (n + 1), (A.submatrix r.succAbove Fin.castSucc).det ≠ 0 := by
      by_contra! h
      refine hA ?_
      rw [det_succ_column A (Fin.last n)]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Fin.succAbove_last, h i, mul_zero]
    obtain ⟨τ, hτ⟩ := ih hr
    let σ : Equiv.Perm (Fin (n + 1)) :=
      (finSuccEquiv' (Fin.last n)).trans ((Equiv.optionCongr τ).trans (finSuccEquiv' r).symm)
    have hσ : ∀ i : Fin n, σ i.castSucc = r.succAbove (τ i) := fun i => by
      simp [σ, finSuccEquiv'_last_apply_castSucc]
    refine ⟨σ, fun k hk => ?_⟩
    rcases Nat.lt_or_ge n k with h | h
    · obtain rfl : k = n + 1 := by omega
      change (A.submatrix σ id).det ≠ 0
      rw [det_permute]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h' | h' <;> simp [h', hA]
    · have h1 : A.submatrix (fun i => σ (Fin.castLE hk i)) (Fin.castLE hk) =
          (A.submatrix r.succAbove Fin.castSucc).submatrix (fun i => τ (Fin.castLE h i))
            (Fin.castLE h) := by
        ext i j
        exact congrArg (A · _) (hσ (Fin.castLE h i))
      rw [h1]
      exact hτ k h

/-- **LU factorization with row exchanges**: `P A = L U` for every invertible `A`. -/
theorem exists_perm_isLU {n : ℕ} {A : Matrix (Fin n) (Fin n) K} (hA : A.det ≠ 0) :
    ∃ (σ : Equiv.Perm (Fin n)) (L U : Matrix (Fin n) (Fin n) K), IsLU (A.submatrix σ id) L U := by
  obtain ⟨σ, hσ⟩ := exists_perm_det_castLE_ne_zero hA
  refine ⟨σ, isLU_exists fun i => isUnit_iff_ne_zero.mpr ?_⟩
  let e : Fin i ≃ {k : Fin n // k < i} :=
    { toFun a := ⟨Fin.castLE i.isLt.le a, a.isLt⟩
      invFun b := ⟨b, b.property⟩ }
  rw [← det_submatrix_equiv_self e]
  exact hσ i i.isLt.le

end NumericalAnalysis
