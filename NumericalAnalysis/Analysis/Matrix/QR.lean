/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Analysis.Matrix.Cholesky

/-!
# QR factorization and least squares

The reduced factorization `A = Q R` of a rectangular matrix with full column rank. `R` is the
Cholesky factor of `Aᴴ A`: this gives existence and uniqueness together.

## Main results

* `existsUnique_isQR`: existence and uniqueness.
* `norm_sub_le_iff_inner_eq_zero`: least squares solutions are characterized by the normal
  equations.
* `IsQR.normal_equations_iff`: with a QR factorization they become a triangular system.
-/

@[expose] public section

open Matrix Finset
open scoped ComplexOrder InnerProductSpace

namespace NumericalAnalysis

variable {m n 𝕜 : Type*} [Fintype m] [LinearOrder n] [Fintype n] [RCLike 𝕜]

/-- `A = Q R` where `Q` has orthonormal columns and `R` is upper triangular with positive
diagonal. -/
structure IsQR (A Q : Matrix m n 𝕜) (R : Matrix n n 𝕜) : Prop where
  orthonormal : Qᴴ * Q = 1
  upper : R.IsUpperTriangular
  diag_pos (i : n) : 0 < R i i
  mul_eq : Q * R = A

/-- The triangular factor is the Cholesky factor of `Aᴴ A`. -/
theorem IsQR.isCholesky {A Q : Matrix m n 𝕜} {R : Matrix n n 𝕜} (h : IsQR A Q R) :
    IsCholesky (Aᴴ * A) R where
  upper := h.upper
  diag_pos := h.diag_pos
  mul_eq := by
    rw [← h.mul_eq, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᴴ, h.orthonormal,
      Matrix.one_mul]

/-- A Cholesky factor of `Aᴴ A` gives a QR factorization of `A`. -/
theorem IsCholesky.isQR {A : Matrix m n 𝕜} {R : Matrix n n 𝕜} (h : IsCholesky (Aᴴ * A) R) :
    IsQR A (A * R⁻¹) R := by
  have hdet := (isUnit_iff_isUnit_det _).mp h.isUnit
  refine ⟨?_, h.upper, h.diag_pos, ?_⟩
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ, ← h.mul_eq,
      Matrix.mul_assoc, mul_nonsing_inv _ hdet, Matrix.mul_one, ← conjTranspose_mul,
      mul_nonsing_inv _ hdet, conjTranspose_one]
  · rw [Matrix.mul_assoc, nonsing_inv_mul _ hdet, Matrix.mul_one]

/-- Uniqueness of the QR factorization. -/
theorem IsQR.unique {A Q Q' : Matrix m n 𝕜} {R R' : Matrix n n 𝕜} (h : IsQR A Q R)
    (h' : IsQR A Q' R') : Q = Q' ∧ R = R' := by
  have hR : R = R' := h.isCholesky.unique h'.isCholesky
  have hdet := (isUnit_iff_isUnit_det _).mp h'.isCholesky.isUnit
  have hQ : Q * R' = Q' * R' := by rw [← hR, h.mul_eq, hR, h'.mul_eq]
  refine ⟨?_, hR⟩
  rw [← Matrix.mul_one Q, ← mul_nonsing_inv _ hdet, ← Matrix.mul_assoc, hQ, Matrix.mul_assoc,
    mul_nonsing_inv _ hdet, Matrix.mul_one]

/-- **QR factorization**. A matrix with full column rank is `Q R`, for exactly one `Q` with
orthonormal columns and one upper triangular `R` with positive diagonal. -/
theorem existsUnique_isQR {A : Matrix m n 𝕜} (hA : Function.Injective A.mulVec) :
    ∃! QR : Matrix m n 𝕜 × Matrix n n 𝕜, IsQR A QR.1 QR.2 := by
  obtain ⟨R, hR⟩ := exists_isCholesky (PosDef.conjTranspose_mul_self A hA)
  exact ⟨(A * R⁻¹, R), hR.isQR, fun _ h' => Prod.ext (h'.unique hR.isQR).1 (h'.unique hR.isQR).2⟩

/-- With a QR factorization the normal equations are a triangular system. -/
theorem IsQR.normal_equations_iff {A Q : Matrix m n 𝕜} {R : Matrix n n 𝕜} (h : IsQR A Q R)
    (x : n → 𝕜) (b : m → 𝕜) : Aᴴ *ᵥ (A *ᵥ x) = Aᴴ *ᵥ b ↔ R *ᵥ x = Qᴴ *ᵥ b := by
  have hR := h.isCholesky.isUnit
  have hRH : IsUnit Rᴴ := hR.star
  have h1 : Aᴴ *ᵥ (A *ᵥ x) = Rᴴ *ᵥ (R *ᵥ x) := by
    rw [mulVec_mulVec, mulVec_mulVec, h.isCholesky.mul_eq]
  have h2 : Aᴴ *ᵥ b = Rᴴ *ᵥ (Qᴴ *ᵥ b) := by
    rw [mulVec_mulVec, ← conjTranspose_mul, h.mul_eq]
  rw [h1, h2]
  exact (mulVec_injective_of_isUnit hRH).eq_iff

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- If the residual is orthogonal to the range, the error functional splits. -/
theorem norm_sub_sq_eq_of_inner_eq_zero (A : E →ₗ[ℝ] F) {b : F} {x : E}
    (h : ∀ v, ⟪A x - b, A v⟫_ℝ = 0) (y : E) :
    ‖A y - b‖ ^ 2 = ‖A x - b‖ ^ 2 + ‖A (y - x)‖ ^ 2 := by
  have h1 : A y - b = (A x - b) + A (y - x) := by rw [map_sub]; abel
  rw [h1, norm_add_sq_real, h, mul_zero, add_zero]

/-- **Normal equations**: `x` minimizes `‖A x - b‖` if and only if the residual is orthogonal to the
range of `A`. -/
theorem norm_sub_le_iff_inner_eq_zero (A : E →ₗ[ℝ] F) {b : F} {x : E} :
    (∀ y, ‖A x - b‖ ≤ ‖A y - b‖) ↔ ∀ v, ⟪A x - b, A v⟫_ℝ = 0 := by
  constructor
  · intro h v
    -- the square of the residual along `x + t v` is a parabola with minimum at `t = 0`
    have hq : ∀ t : ℝ, 0 ≤ ‖A v‖ ^ 2 * (t * t) + 2 * ⟪A x - b, A v⟫_ℝ * t + 0 := fun t => by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (h (x + t • v)) 2
      have h2 : A (x + t • v) - b = (A x - b) + t • A v := by rw [map_add, map_smul]; abel
      rw [h2, norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
        at h1
      linarith
    have := discrim_le_zero hq
    rw [discrim] at this
    nlinarith [sq_nonneg ⟪A x - b, A v⟫_ℝ]
  · intro h y
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [norm_sub_sq_eq_of_inner_eq_zero A h y]
    exact le_add_of_nonneg_right (sq_nonneg _)

end NumericalAnalysis
