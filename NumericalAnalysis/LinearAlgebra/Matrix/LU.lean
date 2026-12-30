/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import Mathlib

/-!
# LU factorization without pivoting

`A.toBlock (· < i) (· < i)` is the leading principal submatrix of `A` that stops before
`i`. The index type is any finite linear order, so that no induction on the size is needed: each row
of `L⁻¹` solves a linear system with a leading principal submatrix.

## Main results

* `isLU_exists`: `A = L U` exists if all the leading principal minors that stop before some index
  are units.
* `existsUnique_isLU_iff`: over a field this condition is equivalent to existence and uniqueness.
* `IsLU.det_toBlock`: the leading principal minors are the products of the pivots.
-/

@[expose] public section

open Matrix Finset

namespace NumericalAnalysis

variable {n R K : Type*} [LinearOrder n] [Fintype n] [CommRing R] [Field K]

/-- `A = L U` with `L` lower triangular with unit diagonal and `U` upper triangular. The diagonal
entries of `U` are the pivots of Gaussian elimination. -/
structure IsLU (A L U : Matrix n n R) : Prop where
  lower : L.IsLowerTriangular
  lower_diag (i : n) : L i i = 1
  upper : U.IsUpperTriangular
  mul_eq : L * U = A

/-- On a leading block, the product of a lower and an upper triangular matrix is the product of the
leading blocks. -/
theorem toBlock_mul_of_isLowerTriangular {L U : Matrix n n R} (hL : L.IsLowerTriangular)
    {p : n → Prop} [DecidablePred p] (hp : IsLowerSet {i | p i}) :
    (L * U).toBlock p p = L.toBlock p p * U.toBlock p p := by
  ext i j
  rw [toBlock_apply, Matrix.mul_apply, Matrix.mul_apply]
  rw [← Fintype.sum_subtype_add_sum_subtype p]
  refine (add_eq_left.mpr (sum_eq_zero fun k _ => ?_)).trans rfl
  have hik : (i : n) < k := not_le.mp fun h => k.property (hp h i.property)
  rw [hL hik, zero_mul]

/-- A leading principal minor is the product of its pivots. -/
theorem IsLU.det_toBlock {A L U : Matrix n n R} (h : IsLU A L U) {p : n → Prop}
    [DecidablePred p] (hp : IsLowerSet {i | p i}) :
    (A.toBlock p p).det = ∏ i : {i // p i}, U i i := by
  have hL : (L.toBlock p p).IsLowerTriangular := fun i j hij => h.lower hij
  have hU : (U.toBlock p p).IsUpperTriangular := fun i j hij => h.upper hij
  rw [← h.mul_eq, toBlock_mul_of_isLowerTriangular h.lower hp, det_mul,
    det_of_isLowerTriangular _ hL, det_of_isUpperTriangular hU]
  simp [h.lower_diag]

/-- The pivot is the ratio of two consecutive leading principal minors. -/
theorem IsLU.pivot_mul_det {A L U : Matrix n n R} (h : IsLU A L U) (i : n) :
    U i i * (A.toBlock (· < i) (· < i)).det = (A.toBlock (· ≤ i) (· ≤ i)).det := by
  rw [h.det_toBlock (IsLowerSet.Iio i), h.det_toBlock (IsLowerSet.Iic i),
    ← prod_subtype {j | j < i} (by simp) fun j => U j j,
    ← prod_subtype {j | j ≤ i} (by simp) fun j => U j j,
    ← prod_insert (f := fun j => U j j) (by simp)]
  congr 1
  ext j
  simp [le_iff_eq_or_lt]

/-- A unit lower triangular matrix is invertible. -/
theorem isUnit_of_isLowerTriangular {L : Matrix n n R} (hL : L.IsLowerTriangular)
    (h1 : ∀ i, L i i = 1) : IsUnit L := by
  rw [isUnit_iff_isUnit_det, det_of_isLowerTriangular _ hL]
  simp [h1]

/-- The inverse of a unit lower triangular matrix is unit lower triangular. -/
theorem inv_isLowerTriangular {L : Matrix n n R} (hL : L.IsLowerTriangular)
    (h1 : ∀ i, L i i = 1) : L⁻¹.IsLowerTriangular ∧ ∀ i, L⁻¹ i i = 1 := by
  have := (isUnit_of_isLowerTriangular hL h1).invertible
  have hinv : L⁻¹.IsLowerTriangular := blockTriangular_inv_of_blockTriangular hL
  refine ⟨hinv, fun i => ?_⟩
  have h := congrFun (hL.diag_mul hinv) i
  rw [mul_inv_of_invertible] at h
  simpa [h1] using h.symm

/-- Uniqueness of the LU factorization. -/
theorem IsLU.unique {A L U L' U' : Matrix n n R} (h : IsLU A L U) (h' : IsLU A L' U')
    (hA : ∀ i, IsUnit (A.toBlock (· < i) (· < i)).det) : L = L' ∧ U = U' := by
  have hL' := isUnit_of_isLowerTriangular h'.lower h'.lower_diag
  obtain ⟨hinv, hinv1⟩ := inv_isLowerTriangular h'.lower h'.lower_diag
  have hdet' := (isUnit_iff_isUnit_det _).mp hL'
  -- `M = L'⁻¹ L` is unit lower triangular and `M U = U'`
  have hM : (L'⁻¹ * L).IsLowerTriangular := hinv.mul h.lower
  have hM1 : ∀ i, (L'⁻¹ * L) i i = 1 := fun i => by
    have := congrFun (hinv.diag_mul h.lower) i
    simpa [hinv1, h.lower_diag] using this
  have hMU : L'⁻¹ * L * U = U' := by
    rw [Matrix.mul_assoc, h.mul_eq, ← h'.mul_eq, ← Matrix.mul_assoc, nonsing_inv_mul _ hdet',
      Matrix.one_mul]
  have hone : L'⁻¹ * L = 1 := by
    ext i j
    rcases lt_trichotomy i j with hij | rfl | hij
    · rw [hM hij, one_apply_ne hij.ne]
    · rw [hM1, one_apply_eq]
    · rw [one_apply_ne hij.ne']
      -- the part of row `i` before the diagonal is in the left kernel of a leading block of `U`
      have hU : IsUnit (U.toBlock (· < i) (· < i)).det := by
        have hU' : (U.toBlock (· < i) (· < i)).IsUpperTriangular := fun a b hab => h.upper hab
        rw [det_of_isUpperTriangular hU']
        exact h.det_toBlock (IsLowerSet.Iio i) ▸ hA i
      have hz : (fun k : {k // k < i} => (L'⁻¹ * L) i k) ᵥ* U.toBlock (· < i) (· < i) = 0 := by
        ext k
        have h0 : (L'⁻¹ * L * U) i k = 0 := by rw [hMU]; exact h'.upper k.property
        rw [Matrix.mul_apply, ← Fintype.sum_subtype_add_sum_subtype (· < i)] at h0
        rw [sum_eq_zero (s := (univ : Finset {l // ¬ l < i})) fun l _ => by
          rw [h.upper (lt_of_lt_of_le k.property (not_lt.mp l.property)), mul_zero],
          add_zero] at h0
        exact h0
      have hz' := congrArg (· ᵥ* (U.toBlock (· < i) (· < i))⁻¹) hz
      simp only [vecMul_vecMul, mul_nonsing_inv _ hU, vecMul_one, zero_vecMul] at hz'
      exact congrFun hz' ⟨j, hij⟩
  constructor
  · rw [← Matrix.one_mul L, ← mul_nonsing_inv _ hdet', Matrix.mul_assoc, hone, Matrix.mul_one]
  · rw [← hMU, hone, Matrix.one_mul]

/-- Existence of the LU factorization. The minors are those of the leading blocks that stop before
some index: the determinant of `A` itself is not among them. -/
theorem isLU_exists {A : Matrix n n R} (hA : ∀ i, IsUnit (A.toBlock (· < i) (· < i)).det) :
    ∃ L U, IsLU A L U := by
  -- `N` is the inverse of `L`: row `i` of `N A` vanishes before the diagonal
  let c (i : n) : {k // k < i} → R :=
    (fun k : {k // k < i} => A i k) ᵥ* (A.toBlock (· < i) (· < i))⁻¹
  let N : Matrix n n R := of fun i k => if h : k < i then -c i ⟨k, h⟩ else if k = i then 1 else 0
  have hN : N.IsLowerTriangular := fun i k (hik : i < k) => by
    simp [N, hik.not_gt, hik.ne']
  have hN1 : ∀ i, N i i = 1 := fun i => by simp [N]
  have hNA : (N * A).IsUpperTriangular := fun i k (hki : k < i) => by
    have hc : c i ᵥ* A.toBlock (· < i) (· < i) = fun k : {k // k < i} => A i k := by
      simp only [c, vecMul_vecMul, nonsing_inv_mul _ (hA i), vecMul_one]
    have hck : ∑ l : {l // l < i}, c i l * A l k = A i k := congrFun hc ⟨k, hki⟩
    rw [Matrix.mul_apply, ← Fintype.sum_subtype_add_sum_subtype (· < i),
      Fintype.sum_eq_single (⟨i, lt_irrefl i⟩ : {l // ¬ l < i})]
    · have h1 : ∀ l : {l // l < i}, N i l * A l k = -(c i l * A l k) := fun l => by
        simp [N, l.property]
      simp only [h1, sum_neg_distrib, hck, hN1, one_mul, neg_add_cancel]
    · intro l hl
      have : (l : n) ≠ i := fun h => hl (Subtype.ext h)
      simp [N, l.property, this]
  obtain ⟨hL, hL1⟩ := inv_isLowerTriangular hN hN1
  refine ⟨N⁻¹, N * A, hL, hL1, hNA, ?_⟩
  rw [← Matrix.mul_assoc, nonsing_inv_mul _
    ((isUnit_iff_isUnit_det _).mp (isUnit_of_isLowerTriangular hN hN1)), Matrix.one_mul]

/-- The LU factorization exists and is unique if and only if the leading principal minors that stop
before some index do not vanish. -/
theorem existsUnique_isLU_iff {A : Matrix n n K} :
    (∃! LU : Matrix n n K × Matrix n n K, IsLU A LU.1 LU.2) ↔
      ∀ i, (A.toBlock (· < i) (· < i)).det ≠ 0 := by
  constructor
  · rintro ⟨⟨L, U⟩, h, huniq⟩ i hdet
    replace h : IsLU A L U := h
    -- a vector in the left kernel of a leading block of `U` gives a second factorization
    have hU : (U.toBlock (· < i) (· < i)).det = 0 := by
      have hU' : (U.toBlock (· < i) (· < i)).IsUpperTriangular := fun a b hab => h.upper hab
      rw [det_of_isUpperTriangular hU']
      exact h.det_toBlock (IsLowerSet.Iio i) ▸ hdet
    obtain ⟨v, hv0, hv⟩ := exists_vecMul_eq_zero_iff.mpr hU
    let E : Matrix n n K := of fun a k => if h : a = i ∧ k < i then v ⟨k, h.2⟩ else 0
    have hE : ∀ a k, a ≤ k → E a k = 0 := fun a k hak => by
      simp only [E, of_apply]
      exact dite_eq_right fun h => (h.2.trans_le (h.1 ▸ hak)).false
    have hEE : E * E = 0 := by
      ext a k
      rw [Matrix.mul_apply, Matrix.zero_apply]
      refine sum_eq_zero fun l _ => ?_
      by_cases hl : l = i
      · by_cases ha : a = i
        · rw [hE a l (by rw [ha, hl]), zero_mul]
        · simp [E, ha]
      · simp [E, hl]
    have hEU : (E * U).IsUpperTriangular := fun a k (hka : k < a) => by
      rw [Matrix.mul_apply]
      by_cases ha : a = i
      · subst ha
        rw [← Fintype.sum_subtype_add_sum_subtype (· < a)]
        rw [sum_eq_zero (s := (univ : Finset {l // ¬ l < a})) fun l _ => by
          rw [hE a l (not_lt.mp l.property), zero_mul], add_zero]
        have h1 : ∀ l : {l // l < a}, E a l * U l k = v l * U l k := fun l => by
          simp [E, l.property]
        simp only [h1]
        exact congrFun hv ⟨k, hka⟩
      · exact sum_eq_zero fun l _ => by simp [E, ha]
    have h2 : IsLU A (L * (1 - E)) (U + E * U) := by
      have h1E : (1 - E).IsLowerTriangular := fun a k (hak : a < k) => by
        simp [hE a k hak.le, hak.ne]
      refine ⟨h.lower.mul h1E, fun a => ?_, h.upper.add hEU, ?_⟩
      · have := congrFun (h.lower.diag_mul h1E) a
        simpa [h.lower_diag, hE a a le_rfl] using this
      · have : (1 - E) * (U + E * U) = U := by
          rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, ← Matrix.mul_assoc E E, hEE,
            Matrix.zero_mul]
          abel
        rw [Matrix.mul_assoc, this, h.mul_eq]
    have h3 : L * (1 - E) = L := congrArg Prod.fst (huniq (_, _) h2)
    have h4 : 1 - E = 1 := (isUnit_of_isLowerTriangular h.lower h.lower_diag).mul_left_cancel
      (h3.trans (Matrix.mul_one L).symm)
    have h5 : E = 0 := by simpa using h4
    refine hv0 (funext fun k => ?_)
    have := congrFun (congrFun h5 i) k
    simpa [E, k.property] using this
  · intro hA
    have hA' : ∀ i, IsUnit (A.toBlock (· < i) (· < i)).det := fun i => (hA i).isUnit
    obtain ⟨L, U, h⟩ := isLU_exists hA'
    refine ⟨(L, U), h, fun ⟨L', U'⟩ h' => ?_⟩
    obtain ⟨h1, h2⟩ := IsLU.unique h' h hA'
    exact Prod.ext h1 h2

/-- A matrix that is strictly diagonally dominant by rows has a unique LU factorization. -/
theorem existsUnique_isLU_of_sum_row_lt_diag {A : Matrix n n ℝ}
    (hA : ∀ i, ∑ j ∈ univ.erase i, ‖A i j‖ < ‖A i i‖) :
    ∃! LU : Matrix n n ℝ × Matrix n n ℝ, IsLU A LU.1 LU.2 := by
  refine existsUnique_isLU_iff.mpr fun i => det_ne_zero_of_sum_row_lt_diag fun k => ?_
  refine lt_of_le_of_lt ?_ (hA k)
  calc _ = ∑ j ∈ (univ.erase k).map (Function.Embedding.subtype (· < i)), ‖A k j‖ :=
        (sum_map _ _ fun j => ‖A k j‖).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun j => by
        simp only [mem_map, mem_erase, mem_univ, and_true]
        rintro ⟨l, hl, rfl⟩
        exact fun h => hl (Subtype.ext h)) fun _ _ _ => norm_nonneg _

end NumericalAnalysis
