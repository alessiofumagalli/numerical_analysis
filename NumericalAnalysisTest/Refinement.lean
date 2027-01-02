/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FloatingPoint.IterativeRefinement
public import NumericalAnalysis.LinearAlgebra.BackwardError

/-!
# Perturbations by components and iterative refinement with numbers

Condition numbers of small matrices, residuals computed with two decimal digits, iterations with
the exact factor of convergence, iterations which stop at the level of the roundoff.
-/

@[expose] public section

open Finset Matrix Filter Topology
open scoped Matrix.Norms.Operator

namespace NumericalAnalysis.Test

/-! ### Recursions -/

/-- `a (k + 1) = a k / 2 + 1` from zero stays below its limit. -/
theorem recursion_half {a : ℕ → ℝ} (h0 : a 0 = 0) (h : ∀ k, a (k + 1) = a k / 2 + 1) (k : ℕ) :
    a k ≤ 2 := by
  have h1 := le_pow_mul_add_div (a := a) (ρ := 1 / 2) (c := 1) (by norm_num) (by norm_num)
    zero_le_one (fun k => by rw [h]; linarith) k
  norm_num [h0] at h1
  exact h1

/-- One digit more at each step, until the level. -/
theorem recursion_tenth {a : ℕ → ℝ} (h0 : a 0 ≤ 100)
    (h : ∀ k, a (k + 1) ≤ 1 / 10 * a k + 9 / 10) : a 2 ≤ 2 := by
  have h1 := le_pow_mul_add_div (by norm_num) (by norm_num) (by norm_num) h 2
  norm_num at h1
  linarith

/-- With `ρ = 1` the errors accumulate without bounds. -/
theorem recursion_one : ∃ a : ℕ → ℝ, (∀ k, a (k + 1) ≤ 1 * a k + 1) ∧ ¬ BddAbove (Set.range a) :=
  ⟨fun k => k, fun k => by simp, fun ⟨C, hC⟩ => by
    obtain ⟨k, hk⟩ := exists_nat_gt C
    exact absurd (hC ⟨k, rfl⟩) (not_le.mpr hk)⟩

/-! ### Perturbations by components -/

theorem norm_matrix_two (a b c d : ℝ) :
    ‖!![a, b; c, d]‖ = max (|a| + |b|) (|c| + |d|) := by
  rw [linfty_opNorm_def]
  simp [Fin.univ_succ, NNReal.coe_max]

theorem skeelCond_one {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] :
    skeelCond (1 : Matrix n n ℝ) = 1 := by
  rw [skeelCond, inv_one, Matrix.map_one abs abs_zero abs_one, one_mul, ← diagonal_one,
    linfty_opNorm_diagonal]
  exact norm_one

/-- Bad scaling of the equations: the condition number in norm is `1000`, the one by components is
one. -/
theorem skeelCond_scaled : skeelCond !![1, 0; 0, 1 / 1000] = 1 ∧
    ‖(!![1, 0; 0, 1 / 1000] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹‖ *
      ‖(!![1, 0; 0, 1 / 1000] : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1000 := by
  have h1 : (!![1, 0; 0, 1 / 1000] : Matrix (Fin 2) (Fin 2) ℝ) = diagonal ![1, 1 / 1000] * 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have h2 : (!![1, 0; 0, 1 / 1000] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = !![1, 0; 0, 1000] := by
    refine inv_eq_left_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨?_, ?_⟩
  · rw [h1, skeelCond_diagonal_mul (Fin.forall_fin_two.mpr ⟨one_ne_zero, by norm_num⟩),
      skeelCond_one]
  · rw [h2, norm_matrix_two, norm_matrix_two]
    norm_num [abs_of_pos]

/-- A triangular matrix: three by components, four in norm. -/
theorem skeelCond_triangular : skeelCond !![1, 1; 0, 1] = 3 ∧
    skeelCond !![1, 1; 0, 1] < ‖(!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹‖ *
      ‖(!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ)‖ := by
  have h1 : (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = !![1, -1; 0, 1] := by
    refine inv_eq_left_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have h2 : skeelCond !![1, 1; 0, 1] = 3 := by
    have h3 : (!![1, -1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).map abs *
        (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).map abs = !![1, 2; 0, 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
    rw [skeelCond, h1, h3, norm_matrix_two]
    norm_num [abs_of_pos]
  refine ⟨h2, ?_⟩
  rw [h2, h1, norm_matrix_two, norm_matrix_two]
  norm_num

/-- The condition number is at least one and at most the one in norm, for every invertible
matrix. -/
theorem skeelCond_mem_Icc {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hA : IsUnit A.det) :
    skeelCond A ∈ Set.Icc 1 (‖A⁻¹‖ * ‖A‖) :=
  ⟨one_le_skeelCond hA, skeelCond_le A⟩

/-- A permutation has condition number one: the two bounds are equal. -/
theorem skeelCond_swap : skeelCond !![0, 1; 1, 0] = 1 := by
  have h1 : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = !![0, 1; 1, 0] := by
    refine inv_eq_left_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  refine le_antisymm ((skeelCond_le _).trans_eq ?_) (one_le_skeelCond (by simp [det_fin_two]))
  rw [h1, norm_matrix_two]
  norm_num

/-- The absolute values do not change the norm, but they change the norm of a product. -/
theorem norm_abs_product : ‖(!![1, -1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ).map abs‖ = 2 ∧
    ‖(!![1, -1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ) * !![1, 1; 1, 1]‖ = 4 := by
  refine ⟨?_, ?_⟩
  · rw [norm_map_abs, norm_matrix_two]
    norm_num
  · have h1 : (!![1, -1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ) * !![1, 1; 1, 1] = !![0, 0; 2, 2] := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
    rw [h1, norm_matrix_two]
    norm_num

/-- **The bound by components is attained**: the equation `3 x = 3` with the coefficient ten
percent smaller. -/
theorem perturbation_attained : ∃ (A E : Matrix (Fin 1) (Fin 1) ℝ) (b x y : Fin 1 → ℝ),
    (∀ i j, |E i j| ≤ 1 / 10 * |A i j|) ∧ A *ᵥ x = b ∧ (A + E) *ᵥ y = b ∧
      ‖y - x‖ = 1 / 10 / (1 - 1 / 10 * ‖A⁻¹.map abs * A.map abs‖) *
        ‖A⁻¹.map abs *ᵥ (A.map abs *ᵥ |x| + 0)‖ := by
  have h1 : (!![3] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = !![1 / 3] := by
    refine inv_eq_left_inv ?_
    ext i j
    fin_cases i; fin_cases j; simp
  refine ⟨!![3], !![-3 / 10], ![3], ![1], ![10 / 9], ?_, ?_, ?_, ?_⟩
  · simp; norm_num [abs_of_neg]
  · ext i; fin_cases i; simp [mulVec, dotProduct]
  · ext i; fin_cases i; simp [mulVec, dotProduct]; norm_num
  · rw [h1]
    norm_num [linfty_opNorm_def, mulVec, dotProduct, Pi.norm_def, Matrix.mul_apply, abs_of_pos]

/-- Data with relative errors at most one percent, condition number three: the error is at most
`6 / 97`. -/
theorem perturbation_triangular {E : Matrix (Fin 2) (Fin 2) ℝ} {b e x y : Fin 2 → ℝ}
    (hE : ∀ i j, |E i j| ≤ 1 / 100 * |!![1, 1; 0, 1] i j|) (he : ∀ i, |e i| ≤ 1 / 100 * |b i|)
    (hx : !![1, 1; 0, 1] *ᵥ x = b) (hy : (!![1, 1; 0, 1] + E) *ᵥ y = b + e) :
    ‖y - x‖ ≤ 6 / 97 * ‖x‖ := by
  have h1 := norm_sub_le_skeelCond (by simp [det_fin_two]) (by norm_num) hE he
    (by rw [skeelCond_triangular.1]; norm_num) hx hy
  rw [skeelCond_triangular.1] at h1
  norm_num at h1
  exact h1

/-- The same bound for the system scaled by rows, whose condition number in norm is large. -/
theorem perturbation_scaled {E : Matrix (Fin 2) (Fin 2) ℝ} {b e x y : Fin 2 → ℝ}
    (hE : ∀ i j, |E i j| ≤ 1 / 100 * |!![1, 0; 0, 1 / 1000] i j|)
    (he : ∀ i, |e i| ≤ 1 / 100 * |b i|) (hx : !![1, 0; 0, 1 / 1000] *ᵥ x = b)
    (hy : (!![1, 0; 0, 1 / 1000] + E) *ᵥ y = b + e) : ‖y - x‖ ≤ 2 / 99 * ‖x‖ := by
  have h1 := norm_sub_le_skeelCond (by simp [det_fin_two]) (by norm_num) hE he
    (by rw [skeelCond_scaled.1]; norm_num) hx hy
  rw [skeelCond_scaled.1] at h1
  norm_num at h1
  exact h1

/-- **Two equations for one unknown**: the mean value is a left inverse, and the error of the data
goes to the solution. -/
theorem perturbation_mean {e : Fin 2 → ℝ} {y : Fin 1 → ℝ} (he : ∀ i, |e i| ≤ 1 / 10)
    (hy : !![1; 1] *ᵥ y = ![1, 1] + e) : |y 0 - 1| ≤ 1 / 10 := by
  have h1 := norm_sub_le_of_abs_le (A := !![1; 1]) (E := 0) (G := 0) (B := !![1 / 2, 1 / 2])
    (g := 1) (x := ![1]) (y := y) (ε := 1 / 10) (by ext i j; fin_cases i; fin_cases j; norm_num)
    (by norm_num) (by simp) (by simpa using he) (by simp)
    (b := ![1, 1]) (by ext i; fin_cases i <;> simp [mulVec, dotProduct]) ?_
  · have h2 := (norm_le_pi_norm (y - ![1]) 0).trans h1
    norm_num [mulVec, dotProduct, Pi.norm_def, Fin.sum_univ_two] at h2
    simpa using h2
  · rw [add_zero, hy]

/-! ### Residuals with two digits -/

theorem isFloatResidual_one {a b x r ε δ η ur us : ℝ} (hε : |ε| ≤ ur) (hδ : |δ| ≤ ur)
    (hη : |η| ≤ us) (h : r = (b - a * x * (1 + ε)) * (1 + δ) * (1 + η)) :
    IsFloatResidual ur us !![a] ![b] ![x] ![r] := fun i => by
  obtain rfl := Subsingleton.elim i 0
  refine ⟨fun _ => ε, fun _ => δ, η, fun _ => hε, fun _ => hδ, hη, ?_⟩
  have h1 : ∀ f : Fin 1 → ℝ, Function.extend Fin.val f 0 0 = f 0 := fun f =>
    Fin.val_injective.extend_apply f 0 0
  simp only [floatDot, h1]
  simp [h, sub_eq_add_neg]

/-- `1 - 0.37 * 0.29` with two digits is `0.89`, since the product is rounded to `0.11`. Rounded to
one digit it is `0.9`. -/
theorem residual_two_digits : IsFloatResidual (1 / 20) 0 !![0.37] ![1] ![0.29] ![0.89] ∧
    IsFloatResidual (1 / 20) (1 / 20) !![0.37] ![1] ![0.29] ![0.9] :=
  ⟨isFloatResidual_one (ε := 27 / 1073) (δ := 0) (η := 0) (by norm_num [abs_of_pos]) (by norm_num)
    (by norm_num) (by norm_num),
  isFloatResidual_one (ε := 27 / 1073) (δ := 0) (η := 1 / 89) (by norm_num [abs_of_pos])
    (by norm_num) (by norm_num [abs_of_pos]) (by norm_num)⟩

/-- **Cancellation**: `0.33` is not the solution of `3 x = 1`, but its residual computed with two
digits is zero. -/
theorem residual_cancellation : IsFloatResidual (1 / 50) 0 !![3] ![1] ![0.33] ![0] ∧
    (![1] - !![3] *ᵥ ![0.33] : Fin 1 → ℝ) 0 ≠ 0 :=
  ⟨isFloatResidual_one (ε := 1 / 99) (δ := 0) (η := 0) (by norm_num [abs_of_pos]) (by norm_num)
    (by norm_num) (by norm_num), by norm_num [mulVec, dotProduct]⟩

/-- The error of a residual of order `9` in double precision. -/
theorem residual_double {A : Matrix (Fin 9) (Fin 9) ℝ} {b x r : Fin 9 → ℝ}
    (h : IsFloatResidual (2⁻¹ ^ 53) 0 A b x r) (i : Fin 9) :
    |r i - (b - A *ᵥ x) i| ≤ 11 * 2⁻¹ ^ 53 * (|b i| + ∑ j, |A i j| * |x j|) := by
  refine (h.abs_sub_le (by positivity) (by norm_num) i).trans ?_
  rw [zero_mul, zero_add]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

/-- **Forward error of a sum of products** in single precision, with one hundred terms. -/
theorem floatDot_single (c : ℝ) (x y : ℕ → ℝ) {ε δ : ℕ → ℝ} (hε : ∀ k, |ε k| ≤ 2⁻¹ ^ 24)
    (hδ : ∀ k, |δ k| ≤ 2⁻¹ ^ 24) :
    |floatDot c x y ε δ 100 - (c + ∑ i ∈ range 100, x i * y i)| ≤
      102 * 2⁻¹ ^ 24 * (|c| + ∑ i ∈ range 100, |x i * y i|) := by
  refine (abs_floatDot_sub_le c x y (by positivity) (by norm_num) hε hδ).trans ?_
  gcongr
  norm_num

/-! ### Refinement -/

/-- **The factor is attained**: a solver with relative error `1 / 10` for the equation `x = 1`. -/
theorem refinement_attained {x : ℕ → ℝ} (h : ∀ i, x (i + 1) = x i + 9 / 10 * (1 - x i)) (i : ℕ) :
    |x i - 1| = (1 / 10) ^ i * |x 0 - 1| ∧ |x i - 1| ≤ (1 / 10) ^ i * |x 0 - 1| := by
  refine ⟨?_, ?_⟩
  · have h1 : x i - 1 = (1 / 10) ^ i * (x 0 - 1) := by
      induction i with
      | zero => simp
      | succ i ih => rw [h, pow_succ, mul_right_comm, ← ih]; ring
    rw [h1, abs_mul, abs_of_pos (by positivity)]
  · have h1 := refinement_norm_sub_le (𝕜 := ℝ) (A := .id) (B := .id) (b := (1 : ℝ)) (z := 1)
      (x := x) (d := fun i => 9 / 10 * (1 - x i)) (r := fun i => 1 - x i) (α := 0) (β := 0)
      (φ := 1 / 10) (u := 0) (ρ := 1 / 10) (fun _ => rfl) rfl le_rfl le_rfl (by norm_num) le_rfl
      (by simp) (fun i => ?_) (fun i => by simp [h]) (by norm_num) (by norm_num) i
    · simpa using h1
    · rw [LinearMap.id_apply, show 9 / 10 * (1 - x i) - (1 - x i) = -(1 / 10 * (1 - x i)) by ring,
        norm_neg, norm_mul, Real.norm_of_nonneg (by norm_num)]

/-- **A solver which is too inaccurate**: with the relative error two the refinement diverges. -/
theorem refinement_diverges {x : ℕ → ℝ} (h0 : x 0 = 0) (h : ∀ i, x (i + 1) = x i + 3 * (1 - x i))
    (i : ℕ) : |3 * (1 - x i) - (1 - x i)| = 2 * |1 - x i| ∧ |x i - 1| = 2 ^ i := by
  refine ⟨?_, ?_⟩
  · rw [show 3 * (1 - x i) - (1 - x i) = 2 * (1 - x i) by ring, abs_mul, abs_two]
  · have h1 : x i - 1 = -(-2) ^ i := by
      induction i with
      | zero => simp [h0]
      | succ i ih => rw [h, pow_succ, ← neg_mul, ← ih]; ring
    rw [h1, abs_neg, abs_pow, abs_neg, abs_two]

/-- **The level of the update is attained**: exact residuals and corrections, but `x i + d i = 1` is
rounded to `1 + u`. -/
theorem refinement_level {u : ℝ} (hu : 0 ≤ u) (i : ℕ) :
    |(1 + u) - 1| = u ∧ |(1 + u) - 1| ≤ 0 ^ i * u + u := by
  have h0 : |(1 + u) - 1| = u := by rw [add_sub_cancel_left, abs_of_nonneg hu]
  refine ⟨h0, ?_⟩
  have h1 := refinement_norm_sub_le (𝕜 := ℝ) (A := .id) (B := .id) (b := (1 : ℝ)) (z := 1)
    (x := fun _ => 1 + u) (d := fun _ => -u) (r := fun _ => -u) (α := 0) (β := 0) (φ := 0) (u := u)
    (ρ := 0) (fun _ => rfl) rfl le_rfl le_rfl le_rfl hu (by simp) (by simp)
    (fun _ => by simp [abs_of_nonneg hu]) (by simp) zero_lt_one i
  simpa [abs_of_nonneg hu] using h1

/-- **The residual decreases for every operator**, also if it is not invertible. -/
theorem refinement_residual_exact {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (A : V →L[ℝ] W) {b : W} {x d : ℕ → V} {X : ℝ}
    (hd : ∀ i, ‖b - A (x i) - A (d i)‖ ≤ 1 / 10 * ‖b - A (x i)‖)
    (hx : ∀ i, x (i + 1) = x i + d i) (hX : ∀ i, ‖x i‖ ≤ X) (i : ℕ) :
    ‖b - A (x i)‖ ≤ (1 / 10) ^ i * ‖b - A (x 0)‖ := by
  have h1 := refinement_residual_le A (b := b) (x := x) (d := d) (r := fun i => b - A (x i))
    (α := 0) (β := 0) (u := 0) (φ := 1 / 10) (ρ := 1 / 10) le_rfl le_rfl (by norm_num) le_rfl
    zero_lt_one (by simp) hd (fun i => by simp [hx]) hX (by norm_num) (by norm_num) i
  simpa using h1

/-- **Backward stability after the refinement**: with `u = 1 / 101` and a solver with factor
`1 / 2`, every limit of the iteration solves a system with perturbations of two percent of `A`. -/
theorem refinement_backward_stable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (A : V →L[ℝ] W) {b : W} {x d : ℕ → V} {y : V}
    (hd : ∀ i, ‖b - A (x i) - A (d i)‖ ≤ 1 / 2 * ‖b - A (x i)‖)
    (hx : ∀ i, ‖x (i + 1) - (x i + d i)‖ ≤ 1 / 101 * ‖x i + d i‖) (hX : ∀ i, ‖x i‖ ≤ ‖y‖)
    (hy : Tendsto x atTop (𝓝 y)) : ∃ E : V →L[ℝ] W, ‖E‖ ≤ 1 / 50 * ‖A‖ ∧ (A + E) y = b := by
  have h1 := fun i => refinement_residual_le A (b := b) (x := x) (d := d)
    (r := fun i => b - A (x i)) (α := 0) (β := 0) (u := 1 / 101) (φ := 1 / 2) (ρ := 1 / 2) le_rfl
    le_rfl (by norm_num) (by norm_num) (by norm_num) (by simp) hd hx hX (by norm_num)
    (by norm_num) i
  have h2 : ‖b - A y‖ ≤ 1 / 50 * (‖A‖ * ‖y‖ + 0) := by
    have h3 : Tendsto (fun i => (1 / 2 : ℝ) ^ i * ‖b - A (x 0)‖ + 1 / 50 * (‖A‖ * ‖y‖ + 0)) atTop
        (𝓝 (0 * ‖b - A (x 0)‖ + 1 / 50 * (‖A‖ * ‖y‖ + 0))) :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const _).add_const _
    rw [zero_mul, zero_add] at h3
    refine le_of_tendsto_of_tendsto' ((tendsto_const_nhds.sub
      ((A.continuous.tendsto y).comp hy)).norm) h3 fun i => (h1 i).trans_eq ?_
    norm_num
    ring
  obtain ⟨E, e, hE, he, h4⟩ := (exists_perturbation_iff_norm_le A b y (ε := 1 / 50)
    (by norm_num) (norm_nonneg A) le_rfl).mpr h2
  have h5 : e = 0 := norm_le_zero_iff.mp (by simpa using he)
  exact ⟨E, hE, by rw [h4, h5, add_zero]⟩

/-! ### Factorization in low precision -/

/-- The factorization of a number, with a rounding error. -/
theorem isFloatLU_one {a η u : ℝ} (hη : |η| ≤ u) :
    IsFloatLU u !![a] !![1] !![a * (1 + η)] where
  lower i j (hij : i < j) := absurd (Subsingleton.elim i j) hij.ne
  lower_diag i := by fin_cases i; rfl
  upper i j (hij : j < i) := absurd (Subsingleton.elim i j) hij.ne'
  upper_eq i j _ := by
    obtain rfl := Subsingleton.elim i 0
    obtain rfl := Subsingleton.elim j 0
    have hu := (abs_nonneg _).trans hη
    exact ⟨0, 0, η, fun _ => by simpa using hu, fun _ => by simpa using hu, hη, by simp [floatDot]⟩
  lower_eq i j hij := absurd (Subsingleton.elim i j) hij.ne'

theorem forward_scalar {u r : ℝ} (hu : 0 ≤ u) : IsForwardSubstitution u !![1] ![r] ![r] := fun i =>
  by
    obtain rfl := Subsingleton.elim i 0
    exact ⟨0, 0, 0, fun _ => by simpa using hu, fun _ => by simpa using hu, by simpa using hu,
      by simp [floatDot]⟩

theorem backward_scalar {u r w : ℝ} (hu : 0 ≤ u) :
    IsBackwardSubstitution u !![w] ![r] ![r / w] := fun i => by
  obtain rfl := Subsingleton.elim i 0
  exact ⟨0, 0, 0, fun _ => by simpa using hu, fun _ => by simpa using hu, by simpa using hu,
    by simp [floatDot]⟩

theorem skeelCond_scalar {a : ℝ} (ha : a ≠ 0) : skeelCond !![a] = 1 := by
  rw [show !![a] = diagonal ![a] * 1 by ext i j; fin_cases i; fin_cases j; simp,
    skeelCond_diagonal_mul (by simpa using ha), skeelCond_one]

theorem inv_scalar {a : ℝ} (ha : a ≠ 0) : (!![a] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = !![a⁻¹] := by
  refine inv_eq_left_inv ?_
  ext i j
  fin_cases i; fin_cases j; simp [ha]

/-- **The equation `3 x = 1` solved with the factor `3.03`**, with exact residuals: every step gains
more than one digit. -/
theorem refinement_lu_converges {x : ℕ → ℝ}
    (h : ∀ i, x (i + 1) = x i + (1 - 3 * x i) / (3 * (1 + 1 / 100))) (i : ℕ) :
    |x i - 1 / 3| ≤ (303 / 9397) ^ i * |x 0 - 1 / 3| := by
  have h1 := refinement_lu_norm_sub_le (A := !![3]) (L := !![1]) (U := !![3 * (1 + 1 / 100)])
    (uf := 1 / 100) (ur := 0) (us := 0) (u := 0) (b := ![1]) (z := ![1 / 3]) (x := fun i => ![x i])
    (d := fun i => ![(1 - 3 * x i) / (3 * (1 + 1 / 100))]) (r := fun i => ![1 - 3 * x i])
    (y := fun i => ![1 - 3 * x i]) (θ := 303 / 9700) (φ := 303 / 9397) (γ := 0) (ρ := 303 / 9397)
    (by simp) (isFloatLU_one (by norm_num [abs_of_pos])) (by simp; norm_num)
    (by ext i; fin_cases i; norm_num [mulVec, dotProduct])
    (fun i => isFloatResidual_one (ε := 0) (δ := 0) (η := 0) (by simp) (by simp) (by simp)
      (by ring)) (fun i => forward_scalar (by norm_num)) (fun i => backward_scalar (by norm_num))
    (fun i j => by fin_cases j; simp [h]) (by norm_num) le_rfl le_rfl le_rfl (by norm_num)
    (by norm_num) (by
      rw [inv_scalar three_ne_zero]
      norm_num [linfty_opNorm_def, Matrix.mul_apply, abs_of_pos]) (by norm_num) (by norm_num)
    (by norm_num) (by rw [skeelCond_scalar three_ne_zero]; norm_num) (by norm_num) i
  simpa [Pi.norm_def] using h1

/-- **Refinement stops when the computed residual vanishes**: with residuals of two digits `0.33` is
not improved, and the theorem bounds its error. -/
theorem refinement_lu_stops (i : ℕ) : |(0.33 : ℝ) - 1 / 3| ≤
    (1 / 24) ^ i * |(0.33 : ℝ) - 1 / 3| + 2 / 69 := by
  have h1 := refinement_lu_norm_sub_le (A := !![3]) (L := !![1]) (U := !![3 * (1 + 0)])
    (uf := 0) (ur := 1 / 50) (us := 0) (u := 0) (b := ![1]) (z := ![1 / 3]) (x := fun _ => ![0.33])
    (d := fun _ => ![0 / (3 * (1 + 0))]) (r := fun _ => ![0]) (y := fun _ => ![0]) (θ := 0) (φ := 0)
    (γ := 1 / 24) (ρ := 1 / 24) (by simp) (isFloatLU_one (by simp)) (by simp)
    (by ext i; fin_cases i; norm_num [mulVec, dotProduct]) (fun _ => residual_cancellation.1)
    (fun _ => forward_scalar le_rfl) (fun _ => backward_scalar le_rfl)
    (fun i j => by fin_cases j; simp) le_rfl (by norm_num) le_rfl le_rfl (by norm_num)
    (by norm_num) (by simp) (by norm_num) (by norm_num) (by norm_num)
    (by rw [skeelCond_scalar three_ne_zero]; norm_num) (by norm_num) i
  rw [inv_scalar three_ne_zero] at h1
  refine (le_of_eq_of_le ?_ h1).trans_eq ?_
  · simp [Pi.norm_def]
  · norm_num [Pi.norm_def, mulVec, dotProduct, Matrix.mul_apply, abs_of_pos]

end NumericalAnalysis.Test
