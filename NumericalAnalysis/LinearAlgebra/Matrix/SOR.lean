/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.LinearAlgebra.EnergyMethods

/-!
# Convergent splittings and successive over-relaxation

## Main results

* `splitting_energy_le`: for a splitting `A = P - (P - A)` with `P + Pᵀ - A` positive definite, an
  explicit contraction factor in the energy norm.
* `IsSORStep.energy_eq`: exact decrease of the energy in one step of SOR.
* `exists_sor_energy_le`: SOR converges for every positive definite matrix if `0 < ω < 2`.
* `exists_eigenvalue_sor`: the iteration matrix has an eigenvalue of modulus at least `|1 - ω|`, so
  that `|1 - ω| < 1` is necessary.
-/

@[expose] public section

open Matrix Finset
open scoped InnerProductSpace

namespace NumericalAnalysis

section Splitting

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- One step of the iteration of a splitting, with correction `z` given by `P z = A e`. If
`P + Pᵀ - A ≥ δ`, `A ≥ m` and `‖P‖ ≤ Γ`, the energy of the error is multiplied by at most
`1 - δ m / Γ²`. -/
theorem splitting_energy_le {A P : H →ₗ[ℝ] H} (hA : A.IsSymmetric) {m δ Γ : ℝ} (hm0 : 0 < m)
    (hδ0 : 0 ≤ δ) (hΓ0 : 0 < Γ) (hm : ∀ x, m * ‖x‖ ^ 2 ≤ ⟪A x, x⟫_ℝ)
    (hδ : ∀ z, δ * ‖z‖ ^ 2 ≤ 2 * ⟪P z, z⟫_ℝ - ⟪A z, z⟫_ℝ) (hΓ : ∀ z, ‖P z‖ ≤ Γ * ‖z‖) {e z : H}
    (hz : P z = A e) :
    ⟪A (e - z), e - z⟫_ℝ ≤ (1 - δ * m / Γ ^ 2) * ⟪A e, e⟫_ℝ := by
  have h1 : m * ⟪A e, e⟫_ℝ ≤ ‖A e‖ ^ 2 := by
    have h2 : 0 ≤ ‖A e - m • e‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hm0.le, mul_pow] at h2
    nlinarith [mul_le_mul_of_nonneg_left (hm e) hm0.le]
  have h2 : ‖A e‖ ^ 2 ≤ Γ ^ 2 * ‖z‖ ^ 2 := by
    rw [← hz, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hΓ z) 2
  have h3 : δ * m / Γ ^ 2 * ⟪A e, e⟫_ℝ ≤ δ * ‖z‖ ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    calc δ * m * ⟪A e, e⟫_ℝ = δ * (m * ⟪A e, e⟫_ℝ) := by ring
      _ ≤ δ * (Γ ^ 2 * ‖z‖ ^ 2) := by exact mul_le_mul_of_nonneg_left (h1.trans h2) hδ0
      _ = _ := by ring
  rw [energy_step_eq hA hz]
  linarith [hδ z]

/-- In finite dimension a positive operator is bounded below. -/
theorem exists_pos_mul_norm_sq_le [FiniteDimensional ℝ H] {A : H →ₗ[ℝ] H}
    (hpos : ∀ v ≠ 0, 0 < ⟪A v, v⟫_ℝ) : ∃ m > 0, ∀ x, m * ‖x‖ ^ 2 ≤ ⟪A x, x⟫_ℝ := by
  rcases subsingleton_or_nontrivial H with h | h
  · exact ⟨1, one_pos, fun x => by simp [Subsingleton.elim x 0]⟩
  have hc : Continuous fun x => ⟪A x, x⟫_ℝ :=
    (LinearMap.continuous_of_finiteDimensional A).inner continuous_id
  obtain ⟨x₀, hx₀, hmin⟩ := (isCompact_sphere (0 : H) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) hc.continuousOn
  have hx₀' : ‖x₀‖ = 1 := by simpa using hx₀
  refine ⟨⟪A x₀, x₀⟫_ℝ, hpos x₀ (norm_pos_iff.mp (hx₀' ▸ one_pos)), fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have h1 : ⟪A x₀, x₀⟫_ℝ ≤ ⟪A (‖x‖⁻¹ • x), ‖x‖⁻¹ • x⟫_ℝ :=
    hmin (by simp [norm_smul, hn])
  rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real] at h1
  calc _ ≤ ‖x‖⁻¹ * (‖x‖⁻¹ * ⟪A x, x⟫_ℝ) * ‖x‖ ^ 2 := by gcongr
    _ = _ := by field_simp

end Splitting

variable {n : Type*} [LinearOrder n] [Fintype n]

/-- The strictly lower triangular part. -/
def strictLower {R : Type*} [Zero R] (A : Matrix n n R) : Matrix n n R :=
  of fun i j => if j < i then A i j else 0

/-- The strictly upper triangular part. -/
def strictUpper {R : Type*} [Zero R] (A : Matrix n n R) : Matrix n n R :=
  of fun i j => if i < j then A i j else 0

/-- `y` follows from `x` by one step of successive over-relaxation for `A s = b`. For `ω = 1` this
is the Gauss-Seidel step. -/
def IsSORStep (A : Matrix n n ℝ) (b : n → ℝ) (ω : ℝ) (x y : n → ℝ) : Prop :=
  ∀ i, A i i * y i = (1 - ω) * (A i i * x i) +
    ω * (b i - ∑ j ∈ univ.erase i, A i j * (if j < i then y j else x j))

/-- The matrix that is inverted by SOR. -/
noncomputable def sorSplitting (A : Matrix n n ℝ) (ω : ℝ) : Matrix n n ℝ :=
  diagonal (fun i => A i i / ω) + strictLower A

/-- The correction of SOR solves a lower triangular system with the residual on the right. -/
theorem IsSORStep.correction_eq {A : Matrix n n ℝ} {b s x y : n → ℝ} {ω : ℝ} (hω : ω ≠ 0)
    (hs : A *ᵥ s = b) (h : IsSORStep A b ω x y) :
    sorSplitting A ω *ᵥ (x - y) = A *ᵥ (x - s) := by
  ext i
  have h1 : (A *ᵥ (x - s)) i = A i i * x i + ∑ j ∈ univ.erase i, A i j * x j - b i := by
    rw [mulVec_sub, hs, Pi.sub_apply, mulVec, dotProduct,
      add_sum_erase _ (fun j => A i j * x j) (mem_univ i)]
  have h2 : (strictLower A *ᵥ (x - y)) i = ∑ j ∈ univ.erase i, A i j * x j
      - ∑ j ∈ univ.erase i, A i j * (if j < i then y j else x j) := by
    rw [mulVec, dotProduct, ← add_sum_erase _ _ (mem_univ i), ← sum_sub_distrib]
    simp only [strictLower, of_apply, lt_irrefl, ite_false, zero_mul, zero_add, Pi.sub_apply]
    refine sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  have h3 := h i
  rw [sorSplitting, add_mulVec, Pi.add_apply, mulVec_diagonal, h1, h2, Pi.sub_apply]
  field_simp
  linear_combination -h3

/-- For a symmetric matrix `P + Pᵀ - A` is diagonal. -/
theorem two_mul_dotProduct_sorSplitting {A : Matrix n n ℝ} (hA : A.IsSymm) {ω : ℝ} (z : n → ℝ) :
    2 * (z ⬝ᵥ sorSplitting A ω *ᵥ z) - z ⬝ᵥ A *ᵥ z = (2 / ω - 1) * ∑ i, A i i * z i ^ 2 := by
  have hdec : A = diagonal (fun i => A i i) + strictLower A + (strictLower A)ᵀ := by
    ext i j
    simp only [Matrix.add_apply, Matrix.transpose_apply, strictLower, of_apply, diagonal_apply]
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.ne, h.not_gt, hA.apply]
    · simp
    · simp [h, h.ne', h.not_gt]
  have h1 : z ⬝ᵥ (strictLower A)ᵀ *ᵥ z = z ⬝ᵥ strictLower A *ᵥ z := by
    rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]
  have h2 : ∀ d : n → ℝ, z ⬝ᵥ diagonal d *ᵥ z = ∑ i, d i * z i ^ 2 := fun d =>
    sum_congr rfl fun i _ => by rw [mulVec_diagonal]; ring
  have h3 : ∑ i, A i i / ω * z i ^ 2 = (∑ i, A i i * z i ^ 2) / ω := by
    rw [sum_div]; exact sum_congr rfl fun i _ => by ring
  have h4 : z ⬝ᵥ A *ᵥ z = ∑ i, A i i * z i ^ 2 + 2 * (z ⬝ᵥ strictLower A *ᵥ z) := by
    calc z ⬝ᵥ A *ᵥ z
        = z ⬝ᵥ (diagonal (fun i => A i i) + strictLower A + (strictLower A)ᵀ) *ᵥ z := by
          rw [← hdec]
      _ = _ := by rw [add_mulVec, add_mulVec, dotProduct_add, dotProduct_add, h1, h2]; ring
  rw [h4, sorSplitting, add_mulVec, dotProduct_add, h2, h3]
  ring

/-- Exact decrease of the energy of the error in one step of SOR, for a symmetric matrix. -/
theorem IsSORStep.energy_eq {A : Matrix n n ℝ} (hA : A.IsSymm) {b s x y : n → ℝ} {ω : ℝ}
    (hω : ω ≠ 0) (hs : A *ᵥ s = b) (h : IsSORStep A b ω x y) :
    (y - s) ⬝ᵥ A *ᵥ (y - s) =
      (x - s) ⬝ᵥ A *ᵥ (x - s) - (2 / ω - 1) * ∑ i, A i i * (y i - x i) ^ 2 := by
  have h1 := h.correction_eq hω hs
  have h2 := two_mul_dotProduct_sorSplitting hA (ω := ω) (x - y)
  rw [h1] at h2
  have h3 : y - s = (x - s) - (x - y) := by abel
  have h4 : (x - s) ⬝ᵥ A *ᵥ (x - y) = (x - y) ⬝ᵥ A *ᵥ (x - s) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hA.eq, dotProduct_comm]
  have h5 : ∑ i, A i i * (y i - x i) ^ 2 = ∑ i, A i i * (x - y) i ^ 2 :=
    sum_congr rfl fun i _ => by rw [Pi.sub_apply]; ring
  rw [h5, ← h2, h3, mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, h4]
  ring

/-- **Ostrowski-Reich**: for a symmetric positive definite matrix and `0 < ω < 2`, SOR reduces the
energy of the error by a factor `q < 1` that depends only on `A` and `ω`. -/
theorem exists_sor_energy_le {A : Matrix n n ℝ} (hA : A.PosDef) {ω : ℝ} (h0 : 0 < ω) (h2 : ω < 2) :
    ∃ q < 1, 0 ≤ q ∧ ∀ b s x y, A *ᵥ s = b → IsSORStep A b ω x y →
      (y - s) ⬝ᵥ A *ᵥ (y - s) ≤ q * ((x - s) ⬝ᵥ A *ᵥ (x - s)) := by
  let op (M : Matrix n n ℝ) : EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n := toEuclideanLin M
  have hop : ∀ M (u v : n → ℝ), ⟪op M (WithLp.toLp 2 u), WithLp.toLp 2 v⟫_ℝ = v ⬝ᵥ M *ᵥ u :=
    fun M u v => by simp [op, EuclideanSpace.inner_toLp_toLp]
  have hsymm : A.IsSymm := by simpa using hA.isHermitian
  have hAs : (op A).IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian
  have hpos : ∀ v ≠ 0, 0 < ⟪op A v, v⟫_ℝ := fun v hv => by
    have h1 := hA.dotProduct_mulVec_pos (x := v.ofLp) (by simpa using hv)
    have h3 := hop A v.ofLp v.ofLp
    simp only [star_trivial] at h1
    exact h3 ▸ h1
  obtain ⟨m, hm0, hm⟩ := exists_pos_mul_norm_sq_le hpos
  -- lower bound of the diagonal
  obtain ⟨d, hd0, hd⟩ : ∃ d > 0, ∀ i, d ≤ A i i := by
    rcases isEmpty_or_nonempty n with h | h
    · exact ⟨1, one_pos, fun i => h.elim i⟩
    · obtain ⟨i, hi⟩ := Finite.exists_min fun i => A i i
      exact ⟨A i i, hA.diag_pos, hi⟩
  let P := op (sorSplitting A ω)
  let Γ := ‖LinearMap.toContinuousLinearMap P‖ + 1
  have hΓ : ∀ z, ‖P z‖ ≤ Γ * ‖z‖ := fun z =>
    ((LinearMap.toContinuousLinearMap P).le_opNorm z).trans (by gcongr; simp [Γ])
  have hω' : 0 < 2 / ω - 1 := by rw [sub_pos, one_lt_div h0]; exact h2
  have hδ : ∀ z, (2 / ω - 1) * d * ‖z‖ ^ 2 ≤ 2 * ⟪P z, z⟫_ℝ - ⟪op A z, z⟫_ℝ := fun z => by
    have h3 := two_mul_dotProduct_sorSplitting hsymm (ω := ω) z.ofLp
    have h4 := hop (sorSplitting A ω) z.ofLp z.ofLp
    have h5 := hop A z.ofLp z.ofLp
    simp only [WithLp.toLp_ofLp] at h4 h5
    rw [h4, h5, h3, mul_assoc, EuclideanSpace.real_norm_sq_eq, mul_sum]
    gcongr with i
    exact hd i
  have hΓ0 : 0 < Γ := by positivity
  let q := 1 - (2 / ω - 1) * d * m / Γ ^ 2
  have hq : q < 1 := sub_lt_self _ (by positivity)
  have hstep : ∀ b s x y, A *ᵥ s = b → IsSORStep A b ω x y →
      (y - s) ⬝ᵥ A *ᵥ (y - s) ≤ q * ((x - s) ⬝ᵥ A *ᵥ (x - s)) := fun b s x y hs h => by
    have h3 := splitting_energy_le hAs hm0 (by positivity) hΓ0 hm hδ hΓ
      (e := WithLp.toLp 2 (x - s)) (z := WithLp.toLp 2 (x - y)) (by
        change WithLp.toLp 2 (sorSplitting A ω *ᵥ (x - y)) = WithLp.toLp 2 (A *ᵥ (x - s))
        rw [h.correction_eq h0.ne' hs])
    rw [← WithLp.toLp_sub, hop, hop, show x - s - (x - y) = y - s by abel] at h3
    exact h3
  refine ⟨max q 0, max_lt hq one_pos, le_max_right _ _, fun b s x y hs h => ?_⟩
  refine (hstep b s x y hs h).trans ?_
  gcongr
  · have h3 := hA.posSemidef.dotProduct_mulVec_nonneg (x - s)
    simpa using h3
  · exact le_max_left _ _

/-- **Kahan**: the iteration matrix of SOR has an eigenvalue of modulus at least `|1 - ω|`. -/
theorem exists_eigenvalue_sor [Nonempty n] {A B : Matrix n n ℂ} (hA : ∀ i, A i i ≠ 0) {ω : ℂ}
    (hB : (diagonal (fun i => A i i) + ω • strictLower A) * B =
      (1 - ω) • diagonal (fun i => A i i) - ω • strictUpper A) :
    ∃ μ ∈ spectrum ℂ B, ‖1 - ω‖ ≤ ‖μ‖ := by
  have hL : (diagonal (fun i => A i i) + ω • strictLower A).IsLowerTriangular :=
    fun i j (hij : i < j) => by simp [strictLower, hij.ne, hij.not_gt]
  have hU : ((1 - ω) • diagonal (fun i => A i i) - ω • strictUpper A).IsUpperTriangular :=
    fun i j (hij : j < i) => by simp [strictUpper, hij.ne', hij.not_gt]
  have hdet : B.det = (1 - ω) ^ Fintype.card n := by
    have h1 := congrArg det hB
    rw [det_mul, det_of_isLowerTriangular _ hL, det_of_isUpperTriangular hU] at h1
    have h3 : ∏ i, A i i ≠ 0 := prod_ne_zero_iff.mpr fun i _ => hA i
    simp only [strictLower, strictUpper, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      of_apply, lt_irrefl,
      ite_false, diagonal_apply_eq, smul_eq_mul, mul_zero, add_zero, sub_zero, prod_mul_distrib,
      prod_const, card_univ] at h1
    exact mul_left_cancel₀ h3 (h1.trans (mul_comm _ _))
  by_contra! hlt
  have hlt' : ∀ s : Multiset ℂ, (∀ μ ∈ s, ‖μ‖ < ‖1 - ω‖) → ‖s.prod‖ ≤ ‖1 - ω‖ ^ s.card ∧
      (s ≠ 0 → ‖s.prod‖ < ‖1 - ω‖ ^ s.card) := fun s => by
    induction s using Multiset.induction_on with
    | zero => simp
    | cons a s ih =>
      intro h
      have ha := h a (Multiset.mem_cons_self a s)
      have hs := (ih fun μ hμ => h μ (Multiset.mem_cons_of_mem hμ)).1
      have hc := (norm_nonneg a).trans_lt ha
      have h3 : ‖(a ::ₘ s).prod‖ < ‖1 - ω‖ ^ (a ::ₘ s).card := by
        rw [Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ']
        exact (mul_le_mul_of_nonneg_left hs (norm_nonneg a)).trans_lt
          (mul_lt_mul_of_pos_right ha (pow_pos hc _))
      exact ⟨h3.le, fun _ => h3⟩
  have hroots : ∀ μ ∈ B.charpoly.roots, ‖μ‖ < ‖1 - ω‖ := fun μ hμ =>
    hlt μ (mem_spectrum_of_isRoot_charpoly (Polynomial.isRoot_of_mem_roots hμ))
  have hcard : B.charpoly.roots.card = Fintype.card n := by
    rw [← (IsAlgClosed.splits B.charpoly).natDegree_eq_card_roots, charpoly_natDegree_eq_dim]
  have h3 := (hlt' _ hroots).2 fun h => Fintype.card_ne_zero (hcard ▸ h ▸ Multiset.card_zero)
  rw [← det_eq_prod_roots_charpoly, hdet, hcard, norm_pow] at h3
  exact h3.false

end NumericalAnalysis
