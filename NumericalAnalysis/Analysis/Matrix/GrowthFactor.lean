/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Analysis.Matrix.Cholesky

/-!
# Growth of the entries in Gaussian elimination

If `A = X Y` with `X` lower and `Y` upper triangular, the matrix which is left after `k` steps of
the elimination is `∑ l ≥ k, X i l * Y l j`. The growth factor is the ratio between the largest
entry of all these matrices and the largest entry of `A`.

## Main results

* `IsLU.norm_activeMatrix_le`: the factor `(1 + g) ^ k` if the multipliers are bounded by `g`, hence
  `2 ^ k` with partial pivoting. It is attained, see `exists_isLU_growth`.
* `sum_norm_activeMatrix_le`: no growth of the sums of the columns, if `X` is dominated by its
  diagonal. This holds if `A` is dominated by its diagonal, `sum_norm_le_of_dominant`.
* `IsLU.norm_activeMatrix_le_of_posDef`: no growth for a positive definite matrix.
-/

@[expose] public section

open Matrix Finset
open scoped ComplexOrder

namespace NumericalAnalysis

variable {n : ℕ}

/-- The matrix left after `k` steps of elimination, for the product `X * Y`. Its entries matter in
the rows and columns from `k` on. -/
def activeMatrix {R : Type*} [CommRing R] (X Y : Matrix (Fin n) (Fin n) R) (k : ℕ) :
    Matrix (Fin n) (Fin n) R :=
  of fun i j => ∑ l with k ≤ l.val, X i l * Y l j

section Ring

variable {R : Type*} [CommRing R] {X Y : Matrix (Fin n) (Fin n) R}

theorem activeMatrix_zero : activeMatrix X Y 0 = X * Y := by
  ext i j
  simp [activeMatrix, Matrix.mul_apply]

/-- One step of the elimination. -/
theorem activeMatrix_succ (k i j : Fin n) :
    activeMatrix X Y (k + 1) i j = activeMatrix X Y k i j - X i k * Y k j := by
  have h : univ.filter (fun l : Fin n => k.val ≤ l.val) =
      insert k (univ.filter fun l : Fin n => k.val + 1 ≤ l.val) := by
    ext l
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
    omega
  simp only [activeMatrix, of_apply]
  rw [h, sum_insert (by simp), add_sub_cancel_left]

/-- The pivotal row. -/
theorem activeMatrix_row (hX : X.IsLowerTriangular) (i j : Fin n) :
    activeMatrix X Y i i j = X i i * Y i j := by
  simp only [activeMatrix, of_apply]
  refine sum_eq_single i (fun l hl hli => ?_) (by simp)
  have h : i < l := lt_of_le_of_ne (by simpa using hl) hli.symm
  rw [hX h, zero_mul]

/-- The pivotal column. -/
theorem activeMatrix_col (hY : Y.IsUpperTriangular) (i j : Fin n) :
    activeMatrix X Y j i j = X i j * Y j j := by
  simp only [activeMatrix, of_apply]
  refine sum_eq_single j (fun l hl hlj => ?_) (by simp)
  have h : j < l := lt_of_le_of_ne (by simpa using hl) hlj.symm
  rw [hY h, mul_zero]

theorem activeMatrix_transpose (k : ℕ) : activeMatrix Yᵀ Xᵀ k = (activeMatrix X Y k)ᵀ := by
  ext i j
  simp [activeMatrix, mul_comm]

end Ring

variable {K : Type*} [NormedField K] {A L U X Y : Matrix (Fin n) (Fin n) K}

/-- **Growth with bounded multipliers.** With partial pivoting `g = 1` and the factor is `2 ^ k`. -/
theorem IsLU.norm_activeMatrix_le (h : IsLU A L U) {g M : ℝ} (hg : 0 ≤ g)
    (hL : ∀ i j, j < i → ‖L i j‖ ≤ g) {j : Fin n} (hA : ∀ i, ‖A i j‖ ≤ M) {k : ℕ} {i : Fin n}
    (hk : k ≤ i) : ‖activeMatrix L U k i j‖ ≤ (1 + g) ^ k * M := by
  induction k generalizing i with
  | zero => simpa [activeMatrix_zero, h.mul_eq] using hA i
  | succ k ih =>
    let l : Fin n := ⟨k, by omega⟩
    have h1 := activeMatrix_row (Y := U) h.lower l j
    rw [h.lower_diag, one_mul] at h1
    have h2 : ‖U l j‖ ≤ (1 + g) ^ k * M := h1 ▸ ih (i := l) le_rfl
    calc ‖activeMatrix L U (k + 1) i j‖
        = ‖activeMatrix L U k i j - L i l * U l j‖ := by rw [← activeMatrix_succ l i j]
      _ ≤ (1 + g) ^ k * M + g * ((1 + g) ^ k * M) := by
        refine (norm_sub_le _ _).trans (add_le_add (ih (by omega)) ?_)
        rw [norm_mul]
        exact mul_le_mul (hL i l (Fin.lt_def.mpr (by simpa [l] using hk))) h2 (norm_nonneg _) hg
      _ = (1 + g) ^ (k + 1) * M := by ring

/-- **The matrix of Wilkinson**: the factor of `IsLU.norm_activeMatrix_le` is attained in all the
entries of the last column, for every bound `g` of the multipliers. -/
theorem exists_isLU_growth (n : ℕ) {g : ℝ} (hg : 0 ≤ g) :
    ∃ A L U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ, IsLU A L U ∧ (∀ i j, j < i → L i j = -g) ∧
      (∀ i j, |A i j| ≤ max 1 g) ∧ (∀ i, A i (Fin.last n) = 1) ∧
        ∀ i, U i (Fin.last n) = (1 + g) ^ (i : ℕ) := by
  let L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    of fun i j => if j < i then -g else if i = j then 1 else 0
  let U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    of fun i j => if j = Fin.last n then (1 + g) ^ (i : ℕ) else if i = j then 1 else 0
  have hL : L.IsLowerTriangular := fun i j (hij : i < j) => by simp [L, hij.not_gt, hij.ne]
  have hU : U.IsUpperTriangular := fun i j (hij : j < i) => by
    simp [U, hij.ne', (hij.trans_le (Fin.le_last i)).ne]
  have hlast : ∀ i, (L * U) i (Fin.last n) = 1 := fun i => by
    have h1 : ∀ m : ℕ, (1 + g) ^ m - g * ∑ l ∈ range m, (1 + g) ^ l = 1 := fun m => by
      induction m with
      | zero => simp
      | succ m ih => rw [sum_range_succ, pow_succ]; linarith
    have h2 : ∀ j, L i j * U j (Fin.last n) = (if (j : ℕ) < i then -g * (1 + g) ^ (j : ℕ) else 0) +
        if (j : ℕ) = i then (1 + g) ^ (j : ℕ) else 0 := fun j => by
      rcases lt_trichotomy j i with h | rfl | h
      · simp [L, U, h, (Fin.lt_def.mp h).ne]
      · simp [L, U]
      · simp [L, U, h.not_gt, h.ne, (Fin.lt_def.mp h).ne']
    have h3 : (range (n + 1)).filter (· < (i : ℕ)) = range i := by
      ext l
      simp only [mem_filter, mem_range]
      omega
    rw [Matrix.mul_apply, sum_congr rfl fun j _ => h2 j, sum_add_distrib,
      Fin.sum_univ_eq_sum_range (fun l => if l < (i : ℕ) then -g * (1 + g) ^ l else 0),
      Fin.sum_univ_eq_sum_range (fun l => if l = (i : ℕ) then (1 + g) ^ l else 0), ← sum_filter, h3,
      sum_ite_eq', ite_eq_left (mem_range.mpr i.isLt), ← mul_sum]
    linarith [h1 i]
  have hother : ∀ i j, j ≠ Fin.last n → (L * U) i j = L i j := fun i j hj => by
    simp [Matrix.mul_apply, U, hj]
  refine ⟨L * U, L, U, ⟨hL, fun i => by simp [L], hU, rfl⟩, fun i j hij => by simp [L, hij],
    fun i j => ?_, hlast, fun i => by simp [U]⟩
  by_cases hj : j = Fin.last n
  · rw [hj, hlast, abs_one]
    exact le_max_left _ _
  · rw [hother i j hj]
    simp only [L, of_apply]
    split_ifs
    · rw [abs_neg, abs_of_nonneg hg]
      exact le_max_right _ _
    · rw [abs_one]
      exact le_max_left _ _
    · rw [abs_zero]
      exact zero_le_one.trans (le_max_left _ _)

/-- **No growth of the sums of the columns**, if `X` is dominated by its diagonal by columns. -/
theorem sum_norm_activeMatrix_le (hX : X.IsLowerTriangular)
    (hd : ∀ k, ∑ i with k < i, ‖X i k‖ ≤ ‖X k k‖) {k : ℕ} (hk : k ≤ n) (j : Fin n) :
    ∑ i : Fin n with k ≤ i.val, ‖activeMatrix X Y k i j‖ ≤ ∑ i, ‖(X * Y) i j‖ := by
  induction k with
  | zero => simp [activeMatrix_zero]
  | succ k ih =>
    refine le_trans ?_ (ih (by omega))
    let l : Fin n := ⟨k, hk⟩
    have h1 : univ.filter (fun i : Fin n => k ≤ i.val) =
        insert l (univ.filter fun i : Fin n => l < i) := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, Fin.lt_def, l]
      omega
    have h2 : univ.filter (fun i : Fin n => k + 1 ≤ i.val) =
        univ.filter fun i : Fin n => l < i := by
      ext i
      simp only [mem_filter, mem_univ, true_and, Fin.lt_def, l]
      omega
    rw [h1, h2, sum_insert (by simp), ← show (l : ℕ) = k from rfl, activeMatrix_row hX l j,
      norm_mul]
    calc ∑ i with l < i, ‖activeMatrix X Y (k + 1) i j‖
        ≤ ∑ i with l < i, (‖activeMatrix X Y k i j‖ + ‖X i l‖ * ‖Y l j‖) := by
          refine sum_le_sum fun i _ => ?_
          rw [← norm_mul]
          exact (congrArg norm (activeMatrix_succ l i j)).trans_le (norm_sub_le _ _)
      _ ≤ _ := by
          rw [sum_add_distrib, ← sum_mul, add_comm]
          gcongr
          exact hd l

/-- **Diagonal dominance is inherited** by all the matrices of the elimination, hence by the
factors: in the product `X * Y`, if it is dominated by its diagonal by columns and the pivots do not
vanish, `X` is dominated by its diagonal. -/
theorem sum_norm_le_of_dominant (hX : X.IsLowerTriangular) (hY : Y.IsUpperTriangular)
    (hY0 : ∀ k, Y k k ≠ 0) (hd : ∀ j, ∑ i with i ≠ j, ‖(X * Y) i j‖ ≤ ‖(X * Y) j j‖)
    (k : Fin n) :
    ∑ i with k < i, ‖X i k‖ ≤ ‖X k k‖ := by
  -- on the diagonal the property of the matrices gives the one of `X`
  have col : ∀ k : Fin n, ∑ i : Fin n with k.val ≤ i.val ∧ i ≠ k, ‖activeMatrix X Y k i k‖ ≤
      ‖activeMatrix X Y k k k‖ → ∑ i with k < i, ‖X i k‖ ≤ ‖X k k‖ := fun k h1 => by
    have h2 : univ.filter (fun i : Fin n => k.val ≤ i.val ∧ i ≠ k) =
        univ.filter fun i => k < i := by
      ext i
      simp only [mem_filter, mem_univ, true_and, Fin.lt_def, Ne, Fin.ext_iff]
      omega
    simp only [activeMatrix_col hY, norm_mul] at h1
    rw [h2, ← sum_mul] at h1
    exact le_of_mul_le_mul_right h1 (norm_pos_iff.mpr (hY0 k))
  have key : ∀ m : ℕ, m < n → ∀ j : Fin n, m ≤ j →
      ∑ i : Fin n with m ≤ i.val ∧ i ≠ j, ‖activeMatrix X Y m i j‖ ≤ ‖activeMatrix X Y m j j‖ := by
    intro m
    induction m with
    | zero => exact fun _ j _ => by simpa [activeMatrix_zero] using hd j
    | succ m ih =>
      intro hm j hj
      let l : Fin n := ⟨m, by omega⟩
      let s := univ.filter fun i : Fin n => m + 1 ≤ i.val ∧ i ≠ j
      have hlj : l ≠ j := fun h => by simp [← h, l] at hj
      have h1 := ih l.isLt j (by omega)
      have h2 := col l (ih l.isLt l le_rfl)
      have e1 : univ.filter (fun i : Fin n => m ≤ i.val ∧ i ≠ j) = insert l s := by
        ext i
        simp only [s, mem_filter, mem_univ, true_and, mem_insert, Ne, Fin.ext_iff, l]
        have := Fin.val_ne_of_ne hlj
        simp only [l] at this
        omega
      have e2 : univ.filter (fun i : Fin n => l < i) = insert j s := by
        ext i
        simp only [s, mem_filter, mem_univ, true_and, mem_insert, Ne, Fin.ext_iff, Fin.lt_def, l]
        omega
      rw [e1, sum_insert (by simp [s, l]), ← show (l : ℕ) = m from rfl, activeMatrix_row hX,
        norm_mul] at h1
      rw [e2, sum_insert (by simp [s])] at h2
      have h3 : ∑ i ∈ s, ‖activeMatrix X Y (l + 1) i j‖ ≤
          ∑ i ∈ s, ‖activeMatrix X Y l i j‖ + (∑ i ∈ s, ‖X i l‖) * ‖Y l j‖ := by
        rw [sum_mul, ← sum_add_distrib]
        refine sum_le_sum fun i _ => ?_
        rw [activeMatrix_succ, ← norm_mul]
        exact norm_sub_le _ _
      have h4 : ‖activeMatrix X Y l j j‖ - ‖X j l‖ * ‖Y l j‖ ≤ ‖activeMatrix X Y (l + 1) j j‖ := by
        rw [activeMatrix_succ, ← norm_mul]
        exact norm_sub_norm_le _ _
      have h5 := mul_le_mul_of_nonneg_right h2 (norm_nonneg (Y l j))
      change ∑ i ∈ s, ‖activeMatrix X Y (l + 1) i j‖ ≤ ‖activeMatrix X Y (l + 1) j j‖
      linarith
  exact col k (key k k.isLt k le_rfl)

/-- A matrix dominated by its diagonal by columns has growth factor at most two, without
pivoting. -/
theorem IsLU.norm_activeMatrix_le_of_col_dominant (h : IsLU A L U) (hU : ∀ k, U k k ≠ 0)
    (hd : ∀ j, ∑ i with i ≠ j, ‖A i j‖ ≤ ‖A j j‖) {k : ℕ} {i : Fin n} (hk : k ≤ i) (j : Fin n) :
    ‖activeMatrix L U k i j‖ ≤ 2 * ‖A j j‖ := by
  have h1 := sum_norm_activeMatrix_le (Y := U) h.lower
    (sum_norm_le_of_dominant h.lower h.upper hU (by simpa only [h.mul_eq] using hd))
    (hk.trans i.isLt.le) j
  rw [h.mul_eq, ← add_sum_erase _ _ (mem_univ j), ← filter_ne'] at h1
  have h2 := single_le_sum (s := univ.filter fun i : Fin n => k ≤ i.val)
    (f := fun i => ‖activeMatrix L U k i j‖) (fun _ _ => norm_nonneg _) (by simpa using hk)
  linarith [hd j]

/-- A matrix dominated by its diagonal by rows has growth factor at most two, without pivoting. -/
theorem IsLU.norm_activeMatrix_le_of_row_dominant (h : IsLU A L U)
    (hd : ∀ i, ∑ j with j ≠ i, ‖A i j‖ ≤ ‖A i i‖) {k : ℕ} (i : Fin n) {j : Fin n} (hk : k ≤ j) :
    ‖activeMatrix L U k i j‖ ≤ 2 * ‖A i i‖ := by
  have h0 : Uᵀ * Lᵀ = Aᵀ := by rw [← transpose_mul, h.mul_eq]
  have hl : Uᵀ.IsLowerTriangular := fun i j hij => h.upper hij
  have hu : Lᵀ.IsUpperTriangular := fun i j hij => h.lower hij
  have h1 := sum_norm_activeMatrix_le (Y := Lᵀ) hl
    (sum_norm_le_of_dominant hl hu (fun k => by simp [h.lower_diag]) (by simpa [h0] using hd))
    (hk.trans j.isLt.le) i
  simp only [h0, activeMatrix_transpose, transpose_apply] at h1
  rw [← add_sum_erase _ _ (mem_univ i), ← filter_ne'] at h1
  have h2 := single_le_sum (s := univ.filter fun j : Fin n => k ≤ j.val)
    (f := fun j => ‖activeMatrix L U k i j‖) (fun _ _ => norm_nonneg _) (by simpa using hk)
  linarith [hd i]

/-- **No growth for a positive definite matrix**, without pivoting: every matrix of the elimination
satisfies the same bound as `A`. -/
theorem IsLU.norm_activeMatrix_le_of_posDef {𝕜 : Type*} [RCLike 𝕜]
    {A L U : Matrix (Fin n) (Fin n) 𝕜} (h : IsLU A L U) (hA : A.PosDef) (k : ℕ) (i j : Fin n) :
    ‖activeMatrix L U k i j‖ ≤ √(RCLike.re (A i i)) * √(RCLike.re (A j j)) := by
  obtain ⟨H, hH⟩ := exists_isCholesky hA
  have h0 : ∀ l, H l l ≠ 0 := fun l => (hH.diag_pos l).ne'
  have hst : ∀ l, star (H l l) = H l l := fun l => (hH.diag_pos l).le.isSelfAdjoint
  -- the factors written with the one of Cholesky
  have h' : IsLU A (of fun i l => star (H l i) * (H l l)⁻¹) (of fun l j => H l l * H l j) := by
    refine ⟨fun i l (hil : i < l) => ?_, fun i => ?_, fun l j (hjl : j < l) => ?_, ?_⟩
    · simp [hH.upper hil]
    · rw [of_apply, hst, mul_inv_cancel₀ (h0 i)]
    · simp [hH.upper hjl]
    · rw [← hH.mul_eq]
      ext i j
      simp only [Matrix.mul_apply, of_apply, conjTranspose_apply]
      exact sum_congr rfl fun l _ => by field_simp [h0 l]
  obtain ⟨rfl, rfl⟩ := h.unique h' fun i =>
    ((hA.submatrix (e := ((↑) : {l // l < i} → Fin n)) Subtype.val_injective).det_pos).ne'.isUnit
  have hcol : ∀ i, √(∑ l : Fin n with k ≤ l.val, ‖H l i‖ ^ 2) ≤ √(RCLike.re (A i i)) := fun i => by
    rw [← hH.sum_norm_sq i, RCLike.ofReal_re]
    exact Real.sqrt_le_sqrt (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun _ _ _ => by positivity)
  calc ‖∑ l : Fin n with k ≤ l.val, star (H l i) * (H l l)⁻¹ * (H l l * H l j)‖
      ≤ ∑ l : Fin n with k ≤ l.val, ‖H l i‖ * ‖H l j‖ := by
        refine (norm_sum_le _ _).trans_eq (sum_congr rfl fun l _ => ?_)
        rw [← mul_assoc, inv_mul_cancel_right₀ (h0 l), norm_mul, norm_star]
    _ ≤ _ := (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans
        (mul_le_mul (hcol i) (hcol j) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

end NumericalAnalysis
