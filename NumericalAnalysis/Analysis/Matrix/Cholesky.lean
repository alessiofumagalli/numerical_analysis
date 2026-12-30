/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.LinearAlgebra.Matrix.LU

/-!
# Cholesky factorization

mathlib has the factorization `S = L D Lᴴ` of a positive definite matrix (`LDL.lower_conj_diag`),
without uniqueness. Here the factor `H` is upper triangular with positive diagonal and `A = Hᴴ H`,
which makes it unique.

## Main results

* `existsUnique_isCholesky`: existence and uniqueness for positive definite matrices.
* `IsCholesky.sum_norm_sq`: the columns of `H` have squared norm `A j j`, so that the entries of the
  factor cannot grow.
-/

@[expose] public section

open Matrix Finset
open scoped ComplexOrder

namespace NumericalAnalysis

variable {n 𝕜 : Type*} [LinearOrder n] [Fintype n] [RCLike 𝕜]

/-- `A = Hᴴ H` with `H` upper triangular with positive diagonal. -/
structure IsCholesky (A H : Matrix n n 𝕜) : Prop where
  upper : H.IsUpperTriangular
  diag_pos (i : n) : 0 < H i i
  mul_eq : Hᴴ * H = A

omit [Fintype n] in
/-- The conjugate transpose of an upper triangular matrix is lower triangular. -/
theorem conjTranspose_isLowerTriangular {H : Matrix n n 𝕜} (h : H.IsUpperTriangular) :
    Hᴴ.IsLowerTriangular := fun i j (hij : i < j) => by
  rw [conjTranspose_apply, h hij, star_zero]

omit [Fintype n] in
/-- The conjugate transpose of a lower triangular matrix is upper triangular. -/
theorem conjTranspose_isUpperTriangular {H : Matrix n n 𝕜} (h : H.IsLowerTriangular) :
    Hᴴ.IsUpperTriangular := fun i j (hij : j < i) => by
  rw [conjTranspose_apply, h hij, star_zero]

/-- A Cholesky factor is invertible. -/
theorem IsCholesky.isUnit {A H : Matrix n n 𝕜} (h : IsCholesky A H) : IsUnit H := by
  rw [isUnit_iff_isUnit_det, det_of_isUpperTriangular h.upper]
  exact (prod_ne_zero_iff.mpr fun i _ => (h.diag_pos i).ne').isUnit

/-- A matrix with a Cholesky factor is positive definite. -/
theorem IsCholesky.posDef {A H : Matrix n n 𝕜} (h : IsCholesky A H) : A.PosDef :=
  h.mul_eq ▸ PosDef.conjTranspose_mul_self H (mulVec_injective_of_isUnit h.isUnit)

/-- The columns of the factor have squared norm `A j j`. -/
theorem IsCholesky.sum_norm_sq {A H : Matrix n n 𝕜} (h : IsCholesky A H) (j : n) :
    ((∑ i, ‖H i j‖ ^ 2 : ℝ) : 𝕜) = A j j := by
  rw [← h.mul_eq, Matrix.mul_apply]
  push_cast
  exact sum_congr rfl fun i _ => by
    rw [conjTranspose_apply, RCLike.star_def, RCLike.conj_mul]

/-- No growth: every entry of the factor is bounded by the square root of a diagonal entry. -/
theorem IsCholesky.norm_apply_le {A H : Matrix n n 𝕜} (h : IsCholesky A H) (i j : n) :
    ‖H i j‖ ≤ √(RCLike.re (A j j)) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [← h.sum_norm_sq j, RCLike.ofReal_re]
  exact single_le_sum (f := fun i => ‖H i j‖ ^ 2) (fun _ _ => by positivity) (mem_univ i)

/-- A positive definite matrix has an LU factorization, with positive pivots. -/
theorem exists_isLU_of_posDef {A : Matrix n n 𝕜} (hA : A.PosDef) :
    ∃ L U, IsLU A L U ∧ ∀ i, 0 < U i i := by
  have hdet : ∀ (p : n → Prop) [DecidablePred p], 0 < (A.toBlock p p).det := fun p _ =>
    (hA.submatrix (e := ((↑) : {i // p i} → n)) Subtype.val_injective).det_pos
  obtain ⟨L, U, h⟩ := isLU_exists fun i => (hdet (· < i)).ne'.isUnit
  refine ⟨L, U, h, fun i => ?_⟩
  exact pos_of_mul_pos_left (h.pivot_mul_det i ▸ hdet (· ≤ i)) (hdet (· < i)).le

/-- Existence of the Cholesky factor. -/
theorem exists_isCholesky {A : Matrix n n 𝕜} (hA : A.PosDef) : ∃ H, IsCholesky A H := by
  obtain ⟨L, U, h, hU⟩ := exists_isLU_of_posDef hA
  obtain ⟨hinv, hinv1⟩ := inv_isLowerTriangular h.lower h.lower_diag
  have hL := isUnit_of_isLowerTriangular h.lower h.lower_diag
  have hLdet := (isUnit_iff_isUnit_det _).mp hL
  -- `D = U L⁻ᴴ = L⁻¹ A L⁻ᴴ` is upper triangular and Hermitian, hence diagonal
  let D := U * (L⁻¹)ᴴ
  have hD : D = L⁻¹ * A * (L⁻¹)ᴴ := by
    rw [← h.mul_eq, ← Matrix.mul_assoc L⁻¹, nonsing_inv_mul _ hLdet, Matrix.one_mul]
  have hDH : D.IsHermitian := by
    rw [hD]
    exact isHermitian_mul_mul_conjTranspose _ hA.isHermitian
  have hDU : D.IsUpperTriangular := h.upper.mul (conjTranspose_isUpperTriangular hinv)
  have hdiag : D = diagonal fun i => U i i := by
    ext i j
    rcases lt_trichotomy i j with hij | rfl | hij
    · rw [diagonal_apply_ne _ hij.ne, ← hDH.apply, hDU hij, star_zero]
    · have := congrFun (h.upper.diag_mul (conjTranspose_isUpperTriangular hinv)) i
      simpa [D, hinv1] using this
    · rw [diagonal_apply_ne _ hij.ne', hDU hij]
  have hUD : U = D * Lᴴ := by
    rw [Matrix.mul_assoc, ← conjTranspose_mul, mul_nonsing_inv _ hLdet, conjTranspose_one,
      Matrix.mul_one]
  let s : n → 𝕜 := fun i => (√(RCLike.re (U i i)) : ℝ)
  have hs : ∀ i, star (s i) * s i = U i i := fun i => by
    obtain ⟨h1, h2⟩ := RCLike.pos_iff.mp (hU i)
    simp only [s, RCLike.star_def, RCLike.conj_ofReal]
    rw [← RCLike.ofReal_mul, Real.mul_self_sqrt h1.le]
    exact RCLike.ext (by simp) (by simp [h2])
  refine ⟨diagonal s * Lᴴ, ?_, fun i => ?_, ?_⟩
  · exact (blockTriangular_diagonal s).mul (conjTranspose_isUpperTriangular h.lower)
  · rw [diagonal_mul, conjTranspose_apply, h.lower_diag, star_one, mul_one]
    exact RCLike.ofReal_pos.mpr (Real.sqrt_pos.mpr (RCLike.pos_iff.mp (hU i)).1)
  · have h1 : (diagonal s)ᴴ * diagonal s = D := by
      rw [diagonal_conjTranspose, diagonal_mul_diagonal, hdiag]
      exact congrArg diagonal (funext hs)
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc _ _ Lᴴ, h1, ← hUD, h.mul_eq]

/-- Uniqueness of the Cholesky factor. -/
theorem IsCholesky.unique {A H K : Matrix n n 𝕜} (h : IsCholesky A H) (k : IsCholesky A K) :
    H = K := by
  have hdet := (isUnit_iff_isUnit_det _).mp h.isUnit
  have := h.isUnit.invertible
  -- `Q = K H⁻¹` is upper triangular and unitary, hence diagonal
  let Q := K * H⁻¹
  have hinv : H⁻¹.IsUpperTriangular := blockTriangular_inv_of_blockTriangular h.upper
  have hQ : Q.IsUpperTriangular := k.upper.mul hinv
  have hQQ : Qᴴ * Q = 1 := by
    simp only [Q]
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Kᴴ, k.mul_eq, ← h.mul_eq,
      Matrix.mul_assoc, mul_nonsing_inv _ hdet, Matrix.mul_one, ← conjTranspose_mul,
      mul_nonsing_inv _ hdet, conjTranspose_one]
  have hK : K = Q * H := by
    simp only [Q]
    rw [Matrix.mul_assoc, nonsing_inv_mul _ hdet, Matrix.mul_one]
  have hQL : Q.IsLowerTriangular := by
    have hQinv : Qᴴ = Q⁻¹ := (inv_eq_left_inv hQQ).symm
    have := invertibleOfLeftInverse _ _ hQQ
    have h1 : Q⁻¹.IsUpperTriangular := blockTriangular_inv_of_blockTriangular hQ
    rw [← conjTranspose_conjTranspose Q, hQinv]
    exact conjTranspose_isLowerTriangular h1
  have hdiag : ∀ i, 0 < Q i i := fun i => by
    have h1 := congrFun (hQ.diag_mul h.upper) i
    rw [← hK] at h1
    have h2 : K i i = Q i i * H i i := h1
    exact pos_of_mul_pos_left (h2 ▸ k.diag_pos i) (h.diag_pos i).le
  have hQ1 : Q = 1 := by
    ext i j
    rcases lt_trichotomy i j with hij | rfl | hij
    · rw [hQL hij, one_apply_ne hij.ne]
    · have h1 := congrFun ((conjTranspose_isUpperTriangular hQL).diag_mul hQ) i
      rw [hQQ] at h1
      have h2 : (1 : 𝕜) = star (Q i i) * Q i i := by simpa using h1
      rw [(hdiag i).le.isSelfAdjoint.star_eq] at h2
      rw [one_apply_eq]
      rcases mul_self_eq_one_iff.mp h2.symm with h3 | h3
      · exact h3
      · have := hdiag i
        rw [h3] at this
        exact absurd (neg_pos.mp this) zero_le_one.not_gt
    · rw [hQ hij, one_apply_ne hij.ne']
  rw [hK, hQ1, Matrix.one_mul]

/-- **Cholesky factorization**. A positive definite matrix is `Hᴴ H` for exactly one upper
triangular `H` with positive diagonal. -/
theorem existsUnique_isCholesky {A : Matrix n n 𝕜} (hA : A.PosDef) : ∃! H, IsCholesky A H := by
  obtain ⟨H, h⟩ := exists_isCholesky hA
  exact ⟨H, h, fun K k => k.unique h⟩

end NumericalAnalysis
