/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Analysis.Matrix.QR

/-!
# QR iteration

One step of the iteration with the shift `μ` factorizes `T - μ = Q R` and returns `R Q + μ`. After
`k` steps the product of the factors is the QR factorization of `(A - μ₀) ⋯ (A - μₖ₋₁)`, and the
unitary factor `V` of this matrix gives `T = Vᴴ A V`. The iteration without shifts is the case
`μ = 0`, where the matrix is `A ^ k`.

## Main results

* `IsQRIteration.exists_isQR`: the factorization above.
* `exists_isQRIteration`, `IsQRIteration.unique`: the iteration is well defined if no shift is an
  eigenvalue.
* `IsQRIteration.isUpperHessenberg`: the Hessenberg form is preserved.
-/

@[expose] public section

open Matrix Finset Polynomial
open scoped ComplexOrder

namespace NumericalAnalysis

variable {n 𝕜 : Type*} [LinearOrder n] [Fintype n] [RCLike 𝕜]

/-- **QR iteration** with the shifts `μ`: `T k - μ k = Q k * R k` and `T (k + 1) = R k * Q k + μ k`.
-/
structure IsQRIteration (A : Matrix n n 𝕜) (μ : ℕ → 𝕜) (T Q R : ℕ → Matrix n n 𝕜) : Prop where
  zero : T 0 = A
  isQR (k : ℕ) : IsQR (T k - μ k • 1) (Q k) (R k)
  succ (k : ℕ) : T (k + 1) = R k * Q k + μ k • 1

/-- The polynomial with the first `k` shifts as roots. -/
noncomputable def shiftPoly (μ : ℕ → 𝕜) (k : ℕ) : 𝕜[X] := ∏ m ∈ range k, (X - C (μ m))

theorem aeval_shiftPoly_succ (A : Matrix n n 𝕜) (μ : ℕ → 𝕜) (k : ℕ) :
    aeval A (shiftPoly μ (k + 1)) = (A - μ k • 1) * aeval A (shiftPoly μ k) := by
  rw [shiftPoly, prod_range_succ_comm, map_mul, map_sub, aeval_X, aeval_C,
    Algebra.algebraMap_eq_smul_one, shiftPoly]

/-- A product of upper triangular matrices with positive diagonal. -/
theorem mul_diag_pos {R W : Matrix n n 𝕜} (hR : R.IsUpperTriangular) (hW : W.IsUpperTriangular)
    (hR0 : ∀ i, 0 < R i i) (hW0 : ∀ i, 0 < W i i) (i : n) : 0 < (R * W) i i := by
  have h := congrFun (hR.diag_mul hW) i
  simp only [diag_apply, Pi.mul_apply] at h
  rw [h]
  exact mul_pos (hR0 i) (hW0 i)

/-- The inverse of an upper triangular matrix with positive diagonal. -/
theorem inv_diag_pos {R : Matrix n n 𝕜} (hR : R.IsUpperTriangular) (hR0 : ∀ i, 0 < R i i) :
    IsUnit R ∧ R⁻¹.IsUpperTriangular ∧ ∀ i, 0 < R⁻¹ i i := by
  have hu : IsUnit R := by
    rw [isUnit_iff_isUnit_det, det_of_isUpperTriangular hR]
    exact (prod_ne_zero_iff.mpr fun i _ => (hR0 i).ne').isUnit
  have := hu.invertible
  have hinv : R⁻¹.IsUpperTriangular := blockTriangular_inv_of_blockTriangular hR
  refine ⟨hu, hinv, fun i => ?_⟩
  have h := congrFun (hR.diag_mul hinv) i
  rw [mul_inv_of_invertible] at h
  simp only [diag_apply, Pi.mul_apply, one_apply_eq] at h
  rw [eq_inv_of_mul_eq_one_right h.symm]
  exact RCLike.inv_pos_of_pos (hR0 i)

/-- **The iteration is a QR factorization of a polynomial in `A`**, and `T k` is unitarily similar
to `A`. -/
theorem IsQRIteration.exists_isQR {A : Matrix n n 𝕜} {μ : ℕ → 𝕜} {T Q R : ℕ → Matrix n n 𝕜}
    (h : IsQRIteration A μ T Q R) (k : ℕ) :
    ∃ V W, IsQR (aeval A (shiftPoly μ k)) V W ∧ T k = Vᴴ * A * V := by
  induction k with
  | zero =>
    exact ⟨1, 1, ⟨by simp, blockTriangular_one, fun i => by simp, by simp [shiftPoly]⟩,
      by simp [h.zero]⟩
  | succ k ih =>
    obtain ⟨V, W, hVW, hT⟩ := ih
    have hV : V * Vᴴ = 1 := mul_eq_one_comm.mp hVW.orthonormal
    have hq := h.isQR k
    have h1 : (A - μ k • 1) * V = V * (Q k * R k) := by
      rw [hq.mul_eq, hT, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hV,
        Matrix.one_mul, smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
    refine ⟨V * Q k, R k * W, ⟨?_, hq.upper.mul hVW.upper,
      mul_diag_pos hq.upper hVW.upper hq.diag_pos hVW.diag_pos, ?_⟩, ?_⟩
    · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hVW.orthonormal,
        Matrix.one_mul, hq.orthonormal]
    · rw [aeval_shiftPoly_succ, ← hVW.mul_eq, ← Matrix.mul_assoc (A - μ k • 1), h1]
      simp only [Matrix.mul_assoc]
    · have h2 : R k = (Q k)ᴴ * (T k - μ k • 1) := by
        rw [← hq.mul_eq, ← Matrix.mul_assoc, hq.orthonormal, Matrix.one_mul]
      rw [h.succ, h2, hT, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, smul_mul,
        hq.orthonormal, sub_add_cancel, conjTranspose_mul]
      simp only [Matrix.mul_assoc]

/-- The iteration exists if no shift is an eigenvalue. -/
theorem exists_isQRIteration {A : Matrix n n 𝕜} {μ : ℕ → 𝕜} (h : ∀ k, IsUnit (A - μ k • 1)) :
    ∃ T Q R, IsQRIteration A μ T Q R := by
  have hu : ∀ k, IsUnit (aeval A (shiftPoly μ k)) := fun k => by
    induction k with
    | zero => simp [shiftPoly]
    | succ k ih =>
      rw [aeval_shiftPoly_succ]
      exact (h k).mul ih
  have hVW : ∀ k, ∃ V W, IsQR (aeval A (shiftPoly μ k)) V W := fun k => by
    obtain ⟨⟨V, W⟩, h1, -⟩ := existsUnique_isQR (mulVec_injective_of_isUnit (hu k))
    exact ⟨V, W, h1⟩
  choose V W hVW using hVW
  have hV : ∀ k, V k * (V k)ᴴ = 1 := fun k => mul_eq_one_comm.mp (hVW k).orthonormal
  have hW := fun k => inv_diag_pos (hVW k).upper (hVW k).diag_pos
  have hWW : ∀ k, W k * (W k)⁻¹ = 1 := fun k =>
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (hW k).1)
  -- one step in terms of the factors of the polynomials
  have hstep : ∀ k, (A - μ k • 1) * V k = V (k + 1) * (W (k + 1) * (W k)⁻¹) := fun k => by
    rw [← Matrix.mul_assoc, (hVW (k + 1)).mul_eq, aeval_shiftPoly_succ, ← (hVW k).mul_eq,
      Matrix.mul_assoc, Matrix.mul_assoc, hWW, Matrix.mul_one]
  have hstep' : ∀ k, A - μ k • 1 = V (k + 1) * (W (k + 1) * (W k)⁻¹) * (V k)ᴴ := fun k => by
    rw [← hstep, Matrix.mul_assoc, hV, Matrix.mul_one]
  have hsub : ∀ k (U : Matrix n n 𝕜), Uᴴ * U = 1 →
      Uᴴ * A * U = Uᴴ * (A - μ k • 1) * U + μ k • 1 := fun k U hU => by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, smul_mul, hU,
      sub_add_cancel]
  refine ⟨fun k => (V k)ᴴ * A * V k, fun k => (V k)ᴴ * V (k + 1),
    fun k => W (k + 1) * (W k)⁻¹, ?_, fun k => ⟨?_, (hVW (k + 1)).upper.mul (hW k).2.1,
      mul_diag_pos (hVW (k + 1)).upper (hW k).2.1 (hVW (k + 1)).diag_pos (hW k).2.2, ?_⟩,
    fun k => ?_⟩
  · have h1 : IsQR (aeval A (shiftPoly μ 0)) 1 1 :=
      ⟨by simp, blockTriangular_one, fun i => by simp, by simp [shiftPoly]⟩
    have h2 : V 0 = 1 := ((hVW 0).unique h1).1
    simp [h2]
  · rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc (V k),
      hV, Matrix.one_mul, (hVW (k + 1)).orthonormal]
  · rw [hsub k _ (hVW k).orthonormal, add_sub_cancel_right, Matrix.mul_assoc _ (A - μ k • 1), hstep,
      Matrix.mul_assoc]
  · rw [hsub k _ (hVW (k + 1)).orthonormal, hstep' k]
    simp only [← Matrix.mul_assoc, (hVW (k + 1)).orthonormal, Matrix.one_mul]

/-- The iteration is unique. -/
theorem IsQRIteration.unique {A : Matrix n n 𝕜} {μ : ℕ → 𝕜} {T Q R T' Q' R' : ℕ → Matrix n n 𝕜}
    (h : IsQRIteration A μ T Q R) (h' : IsQRIteration A μ T' Q' R') :
    T = T' ∧ Q = Q' ∧ R = R' := by
  have hT : ∀ k, T k = T' k := fun k => by
    induction k with
    | zero => rw [h.zero, h'.zero]
    | succ k ih =>
      obtain ⟨hQ, hR⟩ := (h.isQR k).unique (ih ▸ h'.isQR k)
      rw [h.succ, h'.succ, hQ, hR]
  have hQR := fun k => (h.isQR k).unique (hT k ▸ h'.isQR k)
  exact ⟨funext hT, funext fun k => (hQR k).1, funext fun k => (hQR k).2⟩

/-- The iteration preserves the Hermitian matrices. -/
theorem IsQRIteration.isHermitian {A : Matrix n n 𝕜} {μ : ℕ → 𝕜} {T Q R : ℕ → Matrix n n 𝕜}
    (h : IsQRIteration A μ T Q R) (hA : A.IsHermitian) (k : ℕ) : (T k).IsHermitian := by
  obtain ⟨V, W, -, hT⟩ := h.exists_isQR k
  rw [hT]
  exact isHermitian_conjTranspose_mul_mul V hA

/-! ### Hessenberg form -/

section Hessenberg

variable [SuccOrder n] {K : Type*} [Semiring K]

theorem isUpperHessenberg_mul_left {H R : Matrix n n K} (hR : R.IsUpperTriangular)
    (hH : H.IsUpperHessenberg) : (R * H).IsUpperHessenberg := by
  rw [isUpperHessenberg_iff] at hH ⊢
  intro i j hij
  rw [Matrix.mul_apply]
  refine sum_eq_zero fun m _ => ?_
  rcases lt_or_ge m i with hm | hm
  · rw [hR hm, zero_mul]
  · rw [hH (hij.trans_le hm), mul_zero]

theorem isUpperHessenberg_mul_right {H R : Matrix n n K} (hH : H.IsUpperHessenberg)
    (hR : R.IsUpperTriangular) : (H * R).IsUpperHessenberg := by
  rw [isUpperHessenberg_iff] at hH ⊢
  intro i j hij
  rw [Matrix.mul_apply]
  refine sum_eq_zero fun m _ => ?_
  rcases lt_or_ge j m with hm | hm
  · rw [hR hm, mul_zero]
  · rw [hH ((Order.succ_le_succ hm).trans_lt hij), zero_mul]

/-- **The iteration preserves the Hessenberg form**, so each step costs `O(n ^ 2)` operations; for a
Hermitian matrix the iterates are tridiagonal. -/
theorem IsQRIteration.isUpperHessenberg {A : Matrix n n 𝕜} {μ : ℕ → 𝕜}
    {T Q R : ℕ → Matrix n n 𝕜} (h : IsQRIteration A μ T Q R) (hA : A.IsUpperHessenberg) (k : ℕ) :
    (T k).IsUpperHessenberg := by
  have h1 : ∀ c : 𝕜, (c • (1 : Matrix n n 𝕜)).IsUpperHessenberg := fun c =>
    IsUpperTriangular.isUpperHessenberg fun i j (hij : j < i) => by
      rw [Matrix.smul_apply, one_apply_ne hij.ne', smul_zero]
  induction k with
  | zero => rwa [h.zero]
  | succ k ih =>
    have hq := h.isQR k
    obtain ⟨hu, hinv, -⟩ := inv_diag_pos hq.upper hq.diag_pos
    have hQ : Q k = (T k - μ k • 1) * (R k)⁻¹ := by
      rw [← hq.mul_eq, Matrix.mul_assoc, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hu),
        Matrix.mul_one]
    have h2 : (T k - μ k • 1).IsUpperHessenberg := isUpperHessenberg_iff.mpr fun i j hij => by
      rw [Matrix.sub_apply, isUpperHessenberg_iff.mp ih hij, isUpperHessenberg_iff.mp (h1 _) hij,
        sub_zero]
    have h3 := isUpperHessenberg_mul_left hq.upper (hQ ▸ isUpperHessenberg_mul_right h2 hinv)
    rw [h.succ]
    exact isUpperHessenberg_iff.mpr fun i j hij => by
      rw [Matrix.add_apply, isUpperHessenberg_iff.mp h3 hij, isUpperHessenberg_iff.mp (h1 _) hij,
        add_zero]

end Hessenberg

end NumericalAnalysis
