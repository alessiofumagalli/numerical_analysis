/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Analysis.Matrix.QRIteration

/-!
# Convergence of the QR iteration

Let `A = X D Y` with `Y = X⁻¹` and `D` the diagonal of the eigenvalues `lam`. For a leading block of
indices `p` let `G = Y₂₁ Y₁₁⁻¹`. The polynomial of the shifts has the values `δ i` at the
eigenvalues.

## Main results

* `IsQRIteration.norm_apply_le`: the entries below the block `p` are at most
  `‖X‖ ‖Y‖ ‖D G - G D‖ ρ`, where `ρ` is the largest ratio `|δ i / δ l|` with `i` after the block and
  `l` in the block.
* `IsQRIteration.norm_diag_sub_le`: the same kind of bound for the error of a diagonal entry.
* `IsQRIteration.tendsto_diagonal`: convergence, if the eigenvalues have moduli in strictly
  decreasing order and `Y` has an LU factorization.

The LU factorization of `Y` is needed: `diag(1, 2)` is a fixed point of the iteration.
-/

@[expose] public section

open Matrix Finset Polynomial Filter Topology
open scoped ComplexOrder

namespace NumericalAnalysis

variable {n 𝕜 : Type*} [LinearOrder n] [Fintype n] [RCLike 𝕜]

/-- `G = Y₂₁ Y₁₁⁻¹`, extended by zero, where `Y₁₁` is the block of the indices in `p`: the
multipliers of the elimination of the block. -/
structure IsBlockMultiplier (p : n → Prop) (Y G : Matrix n n 𝕜) : Prop where
  left (i l : n) : p i → G i l = 0
  right (i l : n) : ¬ p l → G i l = 0
  eq (i j : n) : ¬ p i → p j → Y i j = (G * Y) i j

/-- The projection on the indices in `p`. -/
def blockProj (𝕜 : Type*) [RCLike 𝕜] (p : n → Prop) [DecidablePred p] : Matrix n n 𝕜 :=
  diagonal fun i => if p i then 1 else 0

section Projection

variable {p : n → Prop} [DecidablePred p]

theorem mul_blockProj_apply (M : Matrix n n 𝕜) (i j : n) :
    (M * blockProj 𝕜 p) i j = if p j then M i j else 0 := by
  simp [blockProj, mul_diagonal]

theorem blockProj_mul_apply (M : Matrix n n 𝕜) (i j : n) :
    (blockProj 𝕜 p * M) i j = if p i then M i j else 0 := by
  simp [blockProj, diagonal_mul]

theorem blockProj_mul_self : blockProj 𝕜 p * blockProj 𝕜 p = blockProj 𝕜 p := by
  ext i j
  rw [blockProj_mul_apply]
  by_cases h : p i <;> by_cases hij : i = j <;> simp [blockProj, h, hij]

/-- The columns of a leading block of an upper triangular matrix are zero below the block. -/
theorem blockProj_mul_mul_blockProj {W : Matrix n n 𝕜} (hW : W.IsUpperTriangular)
    (hp : IsLowerSet {i | p i}) : blockProj 𝕜 p * (W * blockProj 𝕜 p) = W * blockProj 𝕜 p := by
  ext i j
  rw [blockProj_mul_apply, mul_blockProj_apply]
  by_cases hi : p i
  · rw [ite_eq_left hi]
  · by_cases hj : p j
    · rw [ite_eq_right hi, ite_eq_left hj, hW (not_le.mp fun h => hi (hp h hj))]
    · rw [ite_eq_right hi, ite_eq_right hj]

end Projection

/-- The multipliers exist for every leading block if there is an LU factorization. -/
theorem IsLU.exists_isBlockMultiplier {Y L U : Matrix n n 𝕜} (h : IsLU Y L U) {p : n → Prop}
    (hp : IsLowerSet {i | p i}) : ∃ G, IsBlockMultiplier p Y G := by
  classical
  obtain ⟨hinv, -⟩ := inv_isLowerTriangular h.lower h.lower_diag
  have hdet := (isUnit_iff_isUnit_det _).mp (isUnit_of_isLowerTriangular h.lower h.lower_diag)
  let P := blockProj 𝕜 p
  refine ⟨of fun i l => if p i then 0 else (L * P * L⁻¹) i l, fun i l hi => by simp [hi],
    fun i l hl => ?_, fun i j hi hj => ?_⟩
  · by_cases hi : p i
    · simp [hi]
    · rw [of_apply, ite_eq_right hi, Matrix.mul_apply]
      refine sum_eq_zero fun m _ => ?_
      rw [mul_blockProj_apply]
      by_cases hm : p m
      · rw [hinv (not_le.mp fun h => hl (hp h hm) : m < l), mul_zero]
      · rw [ite_eq_right hm, zero_mul]
  · have h1 : ((of fun i l => if p i then 0 else (L * P * L⁻¹) i l) * Y : Matrix n n 𝕜) i j =
        (L * P * L⁻¹ * Y) i j := by
      simp only [Matrix.mul_apply, of_apply, ite_eq_right hi]
    rw [h1, ← h.mul_eq, Matrix.mul_assoc _ L⁻¹, ← Matrix.mul_assoc L⁻¹, nonsing_inv_mul _ hdet,
      Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply]
    refine sum_congr rfl fun m _ => ?_
    rw [blockProj_mul_apply]
    by_cases hm : p m
    · rw [ite_eq_left hm]
    · rw [ite_eq_right hm, h.upper (not_le.mp fun h => hm (hp h hj) : j < m)]

section Conjugation

variable {p : n → Prop} [DecidablePred p] {V W X Y G : Matrix n n 𝕜} {δ lam : n → 𝕜}

/-- Let `V W = X δ Y` be a QR factorization, and `N = δ G δ⁻¹`. In the coordinates of the
eigenvectors the first columns of `V` are in the range of `P + N`, where `P` is the projection on
the block, and the other columns are orthogonal to it. -/
theorem IsBlockMultiplier.conj_eq (hG : IsBlockMultiplier p Y G) (hp : IsLowerSet {i | p i})
    (hXY : X * Y = 1) (hV : Vᴴ * V = 1) (hW : W.IsUpperTriangular) (hWu : IsUnit W)
    (hδ : ∀ i, δ i ≠ 0) (hVW : V * W = X * diagonal δ * Y) :
    let P := blockProj 𝕜 p
    let N := diagonal δ * G * diagonal δ⁻¹
    Y * V * P = (P + N) * (Y * V * P) ∧ Vᴴ * X * (P + N) = P * (Vᴴ * X * (P + N)) := by
  intro P N
  have hPP : P * P = P := blockProj_mul_self
  have hYX : Y * X = 1 := mul_eq_one_comm.mp hXY
  have hGP : G * P = G := by
    ext i l
    rw [mul_blockProj_apply]
    by_cases hl : p l
    · rw [ite_eq_left hl]
    · rw [ite_eq_right hl, hG.right i l hl]
  have hPD : P * diagonal δ = diagonal δ * P := by
    simp only [P, blockProj, diagonal_mul_diagonal, mul_comm]
  have hPD' : P * diagonal δ⁻¹ = diagonal δ⁻¹ * P := by
    simp only [P, blockProj, diagonal_mul_diagonal, mul_comm]
  have hNP : N * P = N := by
    simp only [N, Matrix.mul_assoc]
    rw [← hPD', ← Matrix.mul_assoc G, hGP]
  have hYP : Y * P = P * (Y * P) + G * (Y * P) := by
    ext i j
    rw [Matrix.add_apply, blockProj_mul_apply, ← Matrix.mul_assoc, mul_blockProj_apply,
      mul_blockProj_apply]
    by_cases hj : p j
    · rw [ite_eq_left hj, ite_eq_left hj]
      by_cases hi : p i
      · rw [ite_eq_left hi, Matrix.mul_apply,
          sum_eq_zero fun l _ => by rw [hG.left i l hi, zero_mul], add_zero]
      · rw [ite_eq_right hi, zero_add, hG.eq i j hi hj]
    · simp [hj]
  have hWdet := (isUnit_iff_isUnit_det _).mp hWu
  have hWinv : W⁻¹.IsUpperTriangular := by
    have := hWu.invertible
    exact blockTriangular_inv_of_blockTriangular hW
  have hδδ : diagonal δ⁻¹ * diagonal δ = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    ext i
    simp [hδ i]
  -- the columns in `p`
  have hYV : Y * V = diagonal δ * (Y * W⁻¹) := by
    have h1 : V = X * diagonal δ * Y * W⁻¹ := by
      rw [← hVW, Matrix.mul_assoc, mul_nonsing_inv _ hWdet, Matrix.mul_one]
    rw [h1]
    simp only [← Matrix.mul_assoc, hYX, Matrix.one_mul]
  have hYVP : Y * V * P = diagonal δ * (Y * P * (W⁻¹ * P)) := by
    rw [hYV, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
      blockProj_mul_mul_blockProj hWinv hp]
  have hF1 : Y * V * P = (P + N) * (Y * V * P) := by
    have h1 : P * (Y * V * P) = diagonal δ * (P * (Y * P) * (W⁻¹ * P)) := by
      rw [hYVP, ← Matrix.mul_assoc, hPD, Matrix.mul_assoc, ← Matrix.mul_assoc P]
    have h2 : N * (Y * V * P) = diagonal δ * (G * (Y * P) * (W⁻¹ * P)) := by
      rw [hYVP]
      simp only [N, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (diagonal δ⁻¹), hδδ, Matrix.one_mul]
    rw [Matrix.add_mul, h1, h2, ← Matrix.mul_add, ← Matrix.add_mul, ← hYP, hYVP]
  refine ⟨hF1, ?_⟩
  -- the square block `M` is invertible, and its inverse is `M'`
  let M := P * (Y * V * P)
  let M' := P * (Vᴴ * X * (P + N))
  have hPNP : (P + N) * P = P + N := by rw [Matrix.add_mul, hPP, hNP]
  have hMP : M * P = M := by simp only [M, Matrix.mul_assoc, hPP]
  have hPM : P * M = M := by simp only [M, ← Matrix.mul_assoc, hPP]
  have hMP' : M' * P = M' := by simp only [M', Matrix.mul_assoc, hPNP]
  have hPM' : P * M' = M' := by simp only [M', ← Matrix.mul_assoc, hPP]
  have hPNM : (P + N) * M = Y * V * P := by rw [← Matrix.mul_assoc, hPNP, ← hF1]
  have hVV : Vᴴ * X * (Y * V * P) = P := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc X, ← Matrix.mul_assoc X, hXY, Matrix.one_mul,
      ← Matrix.mul_assoc, hV, Matrix.one_mul]
  have hM'M : M' * M = P := by rw [Matrix.mul_assoc, Matrix.mul_assoc, hPNM, hVV, hPP]
  have hMM' : M * M' = P := by
    have e1 : ∀ {Z : Matrix n n 𝕜}, Z * P = Z → Z * (1 - P) = 0 := fun h => by
      rw [Matrix.mul_sub, Matrix.mul_one, h, sub_self]
    have e2 : ∀ {Z : Matrix n n 𝕜}, P * Z = Z → (1 - P) * Z = 0 := fun h => by
      rw [Matrix.sub_mul, Matrix.one_mul, h, sub_self]
    have e3 : (1 - P) * (1 - P) = 1 - P := by
      rw [Matrix.sub_mul, e1 hPP, Matrix.one_mul, sub_zero]
    have h1 : (M' + (1 - P)) * (M + (1 - P)) = 1 := by
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hM'M, e1 hMP', e2 hPM, e3, add_zero,
        zero_add, add_sub_cancel]
    have h2 := mul_eq_one_comm.mp h1
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, e1 hMP, e2 hPM', e3, add_zero, zero_add]
      at h2
    have h3 : M * M' = 1 - (1 - P) := eq_sub_of_add_eq h2
    rwa [sub_sub_cancel] at h3
  have hM' : Vᴴ * X * (P + N) = P * M' := by
    calc Vᴴ * X * (P + N) = Vᴴ * X * ((P + N) * P) := by rw [hPNP]
      _ = Vᴴ * X * ((P + N) * M * M') := by rw [Matrix.mul_assoc (P + N) M, hMM']
      _ = P * M' := by rw [hPNM, ← Matrix.mul_assoc, hVV]
  rw [hM', hPM', hPM']

omit [DecidablePred p] in
/-- The entries below a leading block. -/
theorem IsBlockMultiplier.conj_apply (hG : IsBlockMultiplier p Y G) (hp : IsLowerSet {i | p i})
    (hXY : X * Y = 1) (hV : Vᴴ * V = 1) (hW : W.IsUpperTriangular) (hWu : IsUnit W)
    (hδ : ∀ i, δ i ≠ 0) (hVW : V * W = X * diagonal δ * Y) {i j : n} (hi : ¬ p i) (hj : p j) :
    (Vᴴ * (X * diagonal lam * Y) * V) i j =
      (Vᴴ * (X * (diagonal lam * (diagonal δ * G * diagonal δ⁻¹) -
        diagonal δ * G * diagonal δ⁻¹ * diagonal lam) * Y) * V) i j := by
  classical
  obtain ⟨h1, h2⟩ := hG.conj_eq hp hXY hV hW hWu hδ hVW
  set P := blockProj 𝕜 p
  set N := diagonal δ * G * diagonal δ⁻¹
  have hPD : diagonal lam * P = P * diagonal lam := by
    simp only [P, blockProj, diagonal_mul_diagonal, mul_comm]
  have h3 : Vᴴ * (X * diagonal lam * Y) * V * P =
      P * (Vᴴ * X * (P + N)) * (diagonal lam * (Y * V * P)) +
        Vᴴ * (X * (diagonal lam * N - N * diagonal lam) * Y) * V * P := by
    calc _ = Vᴴ * X * diagonal lam * (Y * V * P) := by simp only [Matrix.mul_assoc]
      _ = Vᴴ * X * diagonal lam * ((P + N) * (Y * V * P)) := by rw [← h1]
      _ = Vᴴ * X * (P + N) * (diagonal lam * (Y * V * P)) +
          Vᴴ * (X * (diagonal lam * N - N * diagonal lam) * Y) * V * P := by
        have h4 : diagonal lam * (P + N) =
            (P + N) * diagonal lam + (diagonal lam * N - N * diagonal lam) := by
          rw [Matrix.mul_add, Matrix.add_mul, hPD]
          abel
        rw [Matrix.mul_assoc (Vᴴ * X), ← Matrix.mul_assoc (diagonal lam), h4, Matrix.add_mul,
          Matrix.mul_add]
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [← h2]
  have h4 := congrFun (congrFun h3 i) j
  rwa [Matrix.add_apply, mul_blockProj_apply, mul_blockProj_apply, ite_eq_left hj, ite_eq_left hj,
    Matrix.mul_assoc P, blockProj_mul_apply, ite_eq_right hi, zero_add] at h4

/-- The diagonal entries, with the blocks that stop after `j` and before `j`. -/
theorem IsBlockMultiplier.conj_diag {j : n} {G' : Matrix n n 𝕜}
    (hG : IsBlockMultiplier (· ≤ j) Y G) (hG' : IsBlockMultiplier (· < j) Y G')
    (hXY : X * Y = 1) (hV : Vᴴ * V = 1) (hW : W.IsUpperTriangular) (hWu : IsUnit W)
    (hδ : ∀ i, δ i ≠ 0) (hVW : V * W = X * diagonal δ * Y) :
    (Vᴴ * (X * diagonal lam * Y) * V) j j - lam j =
      (Vᴴ * (X * (diagonal (fun i => lam i - lam j) * (diagonal δ * G * diagonal δ⁻¹) -
        diagonal δ * G' * diagonal δ⁻¹ * diagonal fun i => lam i - lam j) * Y) * V) j j := by
  obtain ⟨h1, -⟩ := hG.conj_eq (IsLowerSet.Iic j) hXY hV hW hWu hδ hVW
  obtain ⟨-, h2⟩ := hG'.conj_eq (IsLowerSet.Iio j) hXY hV hW hWu hδ hVW
  set P := blockProj 𝕜 (· ≤ j)
  set P' := blockProj 𝕜 (· < j)
  set N := diagonal δ * G * diagonal δ⁻¹
  set N' := diagonal δ * G' * diagonal δ⁻¹
  set E := diagonal fun i => lam i - lam j with hE
  have hEP : E * P = P' * E := by
    simp only [hE, P, P', blockProj, diagonal_mul_diagonal]
    congr 1
    ext i
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.le]
    · simp
    · simp [h.not_gt, h.not_ge]
  have h3 : Vᴴ * (X * diagonal lam * Y) * V - lam j • 1 = Vᴴ * (X * E * Y) * V := by
    have h4 : E = diagonal lam - lam j • 1 := by
      rw [hE, smul_one_eq_diagonal, diagonal_sub]
    rw [h4, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.mul_one, smul_mul, hXY, Matrix.mul_smul, Matrix.mul_one, smul_mul, hV]
  have h5 : Vᴴ * (X * E * Y) * V * P =
      P' * (Vᴴ * X * (P' + N')) * (E * (Y * V * P)) +
        Vᴴ * (X * (E * N - N' * E) * Y) * V * P := by
    calc _ = Vᴴ * X * (E * (Y * V * P)) := by simp only [Matrix.mul_assoc]
      _ = Vᴴ * X * (E * ((P + N) * (Y * V * P))) := by rw [← h1]
      _ = Vᴴ * X * (P' + N') * (E * (Y * V * P)) +
          Vᴴ * (X * (E * N - N' * E) * Y) * V * P := by
        have h4 : E * (P + N) = (P' + N') * E + (E * N - N' * E) := by
          rw [Matrix.mul_add, Matrix.add_mul, hEP]
          abel
        rw [← Matrix.mul_assoc E, h4, Matrix.add_mul, Matrix.mul_add]
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [← h2]
  have h6 := congrFun (congrFun h5 j) j
  rw [Matrix.add_apply, mul_blockProj_apply, mul_blockProj_apply, ite_eq_left le_rfl,
    ite_eq_left le_rfl, Matrix.mul_assoc P', blockProj_mul_apply, ite_eq_right (lt_irrefl j),
    zero_add, ← h3] at h6
  rw [← h6, Matrix.sub_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one]

end Conjugation

/-! ### Bounds -/

section Bounds

open scoped Matrix.Norms.L2Operator

/-- The spectral norm is at most the norm of Frobenius. -/
theorem l2_opNorm_le_of_norm_apply_le {Z B : Matrix n n 𝕜} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h : ∀ i l, ‖Z i l‖ ≤ ρ * ‖B i l‖) : ‖Z‖ ≤ √(∑ i, ∑ l, ‖B i l‖ ^ 2) * ρ := by
  refine (l2_opNorm_le_frobenius_norm Z).trans ?_
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow, ← Real.sqrt_sq hρ, ← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  simp only [sum_mul, Real.rpow_two]
  refine sum_le_sum fun i _ => sum_le_sum fun l _ => ?_
  calc ‖Z i l‖ ^ 2 ≤ (ρ * ‖B i l‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (h i l) 2
    _ = _ := by ring

variable {A X Y : Matrix n n 𝕜} {μ : ℕ → 𝕜} {T Q R : ℕ → Matrix n n 𝕜} {lam : n → 𝕜}

/-- The polynomial of the shifts for a diagonalizable matrix. -/
theorem aeval_shiftPoly_eq (hXY : X * Y = 1) (hA : A = X * diagonal lam * Y) (k : ℕ) :
    aeval A (shiftPoly μ k) = X * diagonal (fun i => ∏ m ∈ range k, (lam i - μ m)) * Y := by
  have hYX : Y * X = 1 := mul_eq_one_comm.mp hXY
  induction k with
  | zero => simp [shiftPoly, hXY]
  | succ k ih =>
    have h1 : A - μ k • 1 = X * diagonal (fun i => lam i - μ k) * Y := by
      rw [← diagonal_sub, ← smul_one_eq_diagonal, Matrix.mul_sub, Matrix.sub_mul, hA,
        Matrix.mul_smul, Matrix.mul_one, smul_mul, hXY]
    rw [aeval_shiftPoly_succ, ih, h1]
    calc _ = X * diagonal (fun i => lam i - μ k) * (Y * X) *
          diagonal (fun i => ∏ m ∈ range k, (lam i - μ m)) * Y := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [hYX, Matrix.mul_one, Matrix.mul_assoc X, diagonal_mul_diagonal]
        simp only [prod_range_succ, mul_comm]

/-- The factors of the `k`-th iterate, in the form needed for the bounds. -/
theorem IsQRIteration.exists_conj (h : IsQRIteration A μ T Q R) (hXY : X * Y = 1)
    (hA : A = X * diagonal lam * Y) (k : ℕ) :
    ∃ V W, Vᴴ * V = 1 ∧ W.IsUpperTriangular ∧ IsUnit W ∧
      V * W = X * diagonal (fun i => ∏ m ∈ range k, (lam i - μ m)) * Y ∧
        (∀ i, ∏ m ∈ range k, (lam i - μ m) ≠ 0) ∧ T k = Vᴴ * (X * diagonal lam * Y) * V := by
  obtain ⟨V, W, hVW, hT⟩ := h.exists_isQR k
  have h1 := hVW.mul_eq.trans (aeval_shiftPoly_eq hXY hA k)
  have hWu := (inv_diag_pos hVW.upper hVW.diag_pos).1
  refine ⟨V, W, hVW.orthonormal, hVW.upper, hWu, h1, fun i => ?_, hA ▸ hT⟩
  have hVu : IsUnit V := IsUnit.of_mul_eq_one _ (mul_eq_one_comm.mp hVW.orthonormal)
  have hu : IsUnit (diagonal fun i => ∏ m ∈ range k, (lam i - μ m)) := by
    have h2 : (diagonal fun i => ∏ m ∈ range k, (lam i - μ m)) = Y * (V * W) * X := by
      have hYX : Y * X = 1 := mul_eq_one_comm.mp hXY
      rw [h1]
      simp only [← Matrix.mul_assoc, hYX, Matrix.one_mul]
      rw [Matrix.mul_assoc, hYX, Matrix.mul_one]
    rw [h2]
    exact ((IsUnit.of_mul_eq_one _ (mul_eq_one_comm.mp hXY)).mul (hVu.mul hWu)).mul
      (IsUnit.of_mul_eq_one _ hXY)
  rw [isUnit_iff_isUnit_det, det_diagonal, isUnit_iff_ne_zero, prod_ne_zero_iff] at hu
  exact hu i (mem_univ i)

/-- The spectral norm of a product with unitary factors, for one entry. -/
theorem norm_conj_apply_le {V Z : Matrix n n 𝕜} (hV : Vᴴ * V = 1) (i j : n) :
    ‖(Vᴴ * (X * Z * Y) * V) i j‖ ≤ ‖X‖ * ‖Y‖ * ‖Z‖ := by
  have hVu : V ∈ unitary (Matrix n n 𝕜) :=
    Unitary.mem_iff.mpr ⟨hV, mul_eq_one_comm.mp hV⟩
  refine (norm_apply_le_l2_opNorm _ i j).trans ?_
  rw [CStarRing.norm_mul_mem_unitary _ hVu, ← star_eq_conjTranspose,
    CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hVu)]
  calc ‖X * Z * Y‖ ≤ ‖X‖ * ‖Z‖ * ‖Y‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ = _ := by ring

/-- **Entries below a leading block**: they are small as soon as the polynomial of the shifts is
smaller at the eigenvalues after the block than at the ones in the block. -/
theorem IsQRIteration.norm_apply_le (h : IsQRIteration A μ T Q R) (hXY : X * Y = 1)
    (hA : A = X * diagonal lam * Y) {p : n → Prop} (hp : IsLowerSet {i | p i})
    {G : Matrix n n 𝕜} (hG : IsBlockMultiplier p Y G) {k : ℕ} {ρ : ℝ}
    (hρ : ∀ i l, ¬ p i → p l →
      ∏ m ∈ range k, ‖lam i - μ m‖ ≤ ρ * ∏ m ∈ range k, ‖lam l - μ m‖)
    {i j : n} (hi : ¬ p i) (hj : p j) :
    ‖T k i j‖ ≤ ‖X‖ * ‖Y‖ * √(∑ i, ∑ l, ‖(lam i - lam l) * G i l‖ ^ 2) * ρ := by
  obtain ⟨V, W, hV, hW, hWu, hVW, hδ, hT⟩ := h.exists_conj hXY hA k
  have hpos : ∀ l, 0 < ∏ m ∈ range k, ‖lam l - μ m‖ := fun l => by
    rw [← norm_prod]
    exact norm_pos_iff.mpr (hδ l)
  have hρ0 : 0 ≤ ρ := by
    have h1 := (hpos i).le.trans (hρ i j hi hj)
    exact le_of_mul_le_mul_right (by rwa [zero_mul]) (hpos j)
  rw [hT, hG.conj_apply hp hXY hV hW hWu hδ hVW hi hj]
  refine (norm_conj_apply_le hV i j).trans ?_
  rw [mul_assoc (‖X‖ * ‖Y‖)]
  gcongr
  refine l2_opNorm_le_of_norm_apply_le (B := of fun i l => (lam i - lam l) * G i l) hρ0
    fun i l => ?_
  simp only [Matrix.sub_apply, diagonal_mul, mul_diagonal, of_apply]
  by_cases hil : ¬ p i ∧ p l
  · have h1 : lam i * ((∏ m ∈ range k, (lam i - μ m)) * G i l *
        (fun i => ∏ m ∈ range k, (lam i - μ m))⁻¹ l) -
          (∏ m ∈ range k, (lam i - μ m)) * G i l *
            (fun i => ∏ m ∈ range k, (lam i - μ m))⁻¹ l * lam l =
        (∏ m ∈ range k, (lam i - μ m)) / (∏ m ∈ range k, (lam l - μ m)) *
          ((lam i - lam l) * G i l) := by
      rw [Pi.inv_apply]
      ring
    rw [h1, norm_mul, norm_div, norm_prod, norm_prod]
    gcongr
    exact (div_le_iff₀ (hpos l)).mpr (hρ i l hil.1 hil.2)
  · have h1 : G i l = 0 := by
      by_cases h2 : p i
      · exact hG.left i l h2
      · exact hG.right i l fun h3 => hil ⟨h2, h3⟩
    simp [h1]

/-- **Error of the diagonal entries**. -/
theorem IsQRIteration.norm_diag_sub_le (h : IsQRIteration A μ T Q R) (hXY : X * Y = 1)
    (hA : A = X * diagonal lam * Y) {j : n} {G G' : Matrix n n 𝕜}
    (hG : IsBlockMultiplier (· ≤ j) Y G) (hG' : IsBlockMultiplier (· < j) Y G') {k : ℕ} {ρ ρ' : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ0' : 0 ≤ ρ')
    (hρ : ∀ i l, j < i → l ≤ j →
      ∏ m ∈ range k, ‖lam i - μ m‖ ≤ ρ * ∏ m ∈ range k, ‖lam l - μ m‖)
    (hρ' : ∀ i l, j ≤ i → l < j →
      ∏ m ∈ range k, ‖lam i - μ m‖ ≤ ρ' * ∏ m ∈ range k, ‖lam l - μ m‖) :
    ‖T k j j - lam j‖ ≤ ‖X‖ * ‖Y‖ * (√(∑ i, ∑ l, ‖(lam i - lam j) * G i l‖ ^ 2) * ρ +
      √(∑ i, ∑ l, ‖G' i l * (lam l - lam j)‖ ^ 2) * ρ') := by
  obtain ⟨V, W, hV, hW, hWu, hVW, hδ, hT⟩ := h.exists_conj hXY hA k
  have hpos : ∀ l, 0 < ∏ m ∈ range k, ‖lam l - μ m‖ := fun l => by
    rw [← norm_prod]
    exact norm_pos_iff.mpr (hδ l)
  rw [hT, hG.conj_diag hG' hXY hV hW hWu hδ hVW]
  refine (norm_conj_apply_le hV j j).trans ?_
  gcongr
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · refine l2_opNorm_le_of_norm_apply_le (B := of fun i l => (lam i - lam j) * G i l) hρ0
      fun i l => ?_
    rw [diagonal_mul, mul_diagonal, diagonal_mul, of_apply]
    by_cases hil : ¬ i ≤ j ∧ l ≤ j
    · have h1 : (lam i - lam j) * ((∏ m ∈ range k, (lam i - μ m)) * G i l *
          (fun i => ∏ m ∈ range k, (lam i - μ m))⁻¹ l) =
          (∏ m ∈ range k, (lam i - μ m)) / (∏ m ∈ range k, (lam l - μ m)) *
            ((lam i - lam j) * G i l) := by
        rw [Pi.inv_apply]
        ring
      rw [h1, norm_mul, norm_div, norm_prod, norm_prod]
      gcongr
      exact (div_le_iff₀ (hpos l)).mpr (hρ i l (not_le.mp hil.1) hil.2)
    · have h1 : G i l = 0 := by
        by_cases h2 : i ≤ j
        · exact hG.left i l h2
        · exact hG.right i l fun h3 => hil ⟨h2, h3⟩
      simp [h1]
  · refine l2_opNorm_le_of_norm_apply_le (B := of fun i l => G' i l * (lam l - lam j)) hρ0'
      fun i l => ?_
    rw [mul_diagonal, mul_diagonal, diagonal_mul, of_apply]
    by_cases hil : ¬ i < j ∧ l < j
    · have h1 : (∏ m ∈ range k, (lam i - μ m)) * G' i l *
          (fun i => ∏ m ∈ range k, (lam i - μ m))⁻¹ l * (lam l - lam j) =
          (∏ m ∈ range k, (lam i - μ m)) / (∏ m ∈ range k, (lam l - μ m)) *
            (G' i l * (lam l - lam j)) := by
        rw [Pi.inv_apply]
        ring
      rw [h1, norm_mul, norm_div, norm_prod, norm_prod]
      gcongr
      exact (div_le_iff₀ (hpos l)).mpr (hρ' i l (not_lt.mp hil.1) hil.2)
    · have h1 : G' i l = 0 := by
        by_cases h2 : i < j
        · exact hG'.left i l h2
        · exact hG'.right i l fun h3 => hil ⟨h2, h3⟩
      simp [h1]

end Bounds

/-! ### Convergence -/

section Convergence

variable {A X Y L U : Matrix n n 𝕜} {σ : 𝕜} {T Q R : ℕ → Matrix n n 𝕜} {lam : n → 𝕜}

omit [Fintype n] in
/-- The ratio between the eigenvalues after a leading block and the ones in the block. -/
theorem exists_ratio_lt_one [Finite n] {a : n → ℝ} (ha : StrictAnti a) (ha0 : ∀ i, 0 ≤ a i)
    {p : n → Prop} (hp : IsLowerSet {i | p i}) :
    ∃ r, 0 ≤ r ∧ r < 1 ∧ ∀ i l, ¬ p i → p l → a i ≤ r * a l := by
  classical
  have := Fintype.ofFinite n
  rcases (univ.filter p).eq_empty_or_nonempty with h1 | h1
  · exact ⟨0, le_rfl, one_pos, fun i l _ hl => absurd (mem_filter.mpr ⟨mem_univ l, hl⟩)
      (h1 ▸ notMem_empty l)⟩
  rcases (univ.filter fun i => ¬ p i).eq_empty_or_nonempty with h2 | h2
  · exact ⟨0, le_rfl, one_pos, fun i l hi _ => absurd (mem_filter.mpr ⟨mem_univ i, hi⟩)
      (h2 ▸ notMem_empty i)⟩
  obtain ⟨l₀, hl₀, hmin⟩ := exists_min_image _ a h1
  obtain ⟨i₀, hi₀, hmax⟩ := exists_max_image _ a h2
  have h3 : a i₀ < a l₀ := ha (not_le.mp fun h =>
    (mem_filter.mp hi₀).2 (hp h (mem_filter.mp hl₀).2))
  have h4 : 0 < a l₀ := (ha0 i₀).trans_lt h3
  refine ⟨a i₀ / a l₀, div_nonneg (ha0 _) h4.le, (div_lt_one h4).mpr h3, fun i l hi hl => ?_⟩
  calc a i ≤ a i₀ := hmax i (mem_filter.mpr ⟨mem_univ i, hi⟩)
    _ = a i₀ / a l₀ * a l₀ := (div_mul_cancel₀ _ h4.ne').symm
    _ ≤ _ := by
      have := hmin l (mem_filter.mpr ⟨mem_univ l, hl⟩)
      have := ha0 i₀
      gcongr

/-- **The entries below the diagonal converge to zero**, if the distances of the eigenvalues from
the shift are strictly decreasing. -/
theorem IsQRIteration.tendsto_apply_zero (h : IsQRIteration A (fun _ => σ) T Q R)
    (hXY : X * Y = 1) (hA : A = X * diagonal lam * Y) (hY : IsLU Y L U)
    (hlam : StrictAnti fun i => ‖lam i - σ‖) {i j : n} (hij : j < i) :
    Tendsto (fun k => T k i j) atTop (𝓝 0) := by
  have hp : IsLowerSet {i | i ≤ j} := IsLowerSet.Iic j
  obtain ⟨G, hG⟩ := hY.exists_isBlockMultiplier hp
  obtain ⟨r, hr0, hr1, hr⟩ := exists_ratio_lt_one hlam (fun _ => norm_nonneg _) hp
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul
    ((open scoped Matrix.Norms.L2Operator in ‖X‖ * ‖Y‖) *
      √(∑ i, ∑ l, ‖(lam i - lam l) * G i l‖ ^ 2))
  rw [mul_zero] at hlim
  refine squeeze_zero_norm (fun k => ?_) hlim
  refine h.norm_apply_le hXY hA hp hG (fun i l hi hl => ?_) (not_le.mpr hij) le_rfl
  rw [prod_const, prod_const, card_range, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hr i l hi hl) k

/-- **The diagonal entries converge to the eigenvalues**. -/
theorem IsQRIteration.tendsto_diag (h : IsQRIteration A (fun _ => σ) T Q R)
    (hXY : X * Y = 1) (hA : A = X * diagonal lam * Y) (hY : IsLU Y L U)
    (hlam : StrictAnti fun i => ‖lam i - σ‖) (j : n) :
    Tendsto (fun k => T k j j) atTop (𝓝 (lam j)) := by
  have hp : IsLowerSet {i | i ≤ j} := IsLowerSet.Iic j
  have hp' : IsLowerSet {i | i < j} := IsLowerSet.Iio j
  obtain ⟨G, hG⟩ := hY.exists_isBlockMultiplier hp
  obtain ⟨G', hG'⟩ := hY.exists_isBlockMultiplier hp'
  obtain ⟨r, hr0, hr1, hr⟩ := exists_ratio_lt_one hlam (fun _ => norm_nonneg _) hp
  obtain ⟨r', hr0', hr1', hr'⟩ := exists_ratio_lt_one hlam (fun _ => norm_nonneg _) hp'
  have hlim := (((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul
    (√(∑ i, ∑ l, ‖(lam i - lam j) * G i l‖ ^ 2))).add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0' hr1').const_mul
        (√(∑ i, ∑ l, ‖G' i l * (lam l - lam j)‖ ^ 2)))).const_mul
          (open scoped Matrix.Norms.L2Operator in ‖X‖ * ‖Y‖)
  rw [mul_zero, mul_zero, add_zero, mul_zero] at hlim
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
    (fun k => ?_) hlim)
  refine h.norm_diag_sub_le hXY hA hG hG' (pow_nonneg hr0 k) (pow_nonneg hr0' k)
    (fun i l hi hl => ?_) fun i l hi hl => ?_
  · rw [prod_const, prod_const, card_range, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hr i l (not_le.mpr hi) hl) k
  · rw [prod_const, prod_const, card_range, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hr' i l (not_lt.mpr hi) hl) k

/-- **Convergence for a Hermitian matrix**: the limit is the diagonal matrix of the eigenvalues. -/
theorem IsQRIteration.tendsto_diagonal (h : IsQRIteration A (fun _ => σ) T Q R)
    (hH : A.IsHermitian) (hXY : X * Y = 1) (hA : A = X * diagonal lam * Y) (hY : IsLU Y L U)
    (hlam : StrictAnti fun i => ‖lam i - σ‖) : Tendsto T atTop (𝓝 (diagonal lam)) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [diagonal_apply_ne _ hij.ne]
    have h1 := (h.tendsto_apply_zero hXY hA hY hlam hij).star
    rw [star_zero] at h1
    exact h1.congr fun k => (h.isHermitian hH k).apply i j
  · rw [diagonal_apply_eq]
    exact h.tendsto_diag hXY hA hY hlam i
  · rw [diagonal_apply_ne _ hij.ne']
    exact h.tendsto_apply_zero hXY hA hY hlam hij

end Convergence

end NumericalAnalysis
