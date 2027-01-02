/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FloatingPoint.LinearSystem
public import NumericalAnalysis.LinearAlgebra.BackwardError

/-!
# Rounding errors and backward errors with numbers

The definitions without rounding errors give the exact algorithms; small systems with errors; the
smallest perturbations of some systems.
-/

@[expose] public section

open Finset Matrix

namespace NumericalAnalysis.Test

variable {n : ℕ} {u : ℝ}

/-! ### Sums and quotients -/

/-- Without errors the sum starts from `c`. -/
theorem floatDot_start (c : ℝ) (x y : ℕ → ℝ) (m : ℕ) :
    floatDot c x y 0 0 m = c + ∑ k ∈ range m, x k * y k := by
  induction m with
  | zero => simp [floatDot]
  | succ m ih => simp [floatDot, ih, sum_range_succ, add_assoc]

/-- One product and one sum: three errors, and the perturbations are at most `3 / 97`. -/
theorem floatDot_one (c x y : ℝ) {ε δ η : ℝ} (hε : |ε| ≤ 1 / 100) (hδ : |δ| ≤ 1 / 100)
    (hη : |η| ≤ 1 / 100) : ∃ a b : ℝ, |a| ≤ 3 / 97 ∧ |b| ≤ 3 / 97 ∧
      (c + x * y * (1 + ε)) * (1 + δ) * (1 + η) * (1 + a) = c + x * y * (1 + b) := by
  obtain ⟨θ, hθ, h⟩ := exists_floatDot_mul_eq c (fun _ => x) (fun _ => y) (ε := fun _ => ε)
    (δ := fun _ => δ) (n := 3) (m := 1) (by norm_num) (by norm_num) (by norm_num) (fun _ => hε)
    (fun _ => hδ) hη
  norm_num at hθ
  exact ⟨θ 1, θ 0, hθ 1, hθ 0, by simpa [floatDot] using h⟩

/-- The exact quotient is a computed quotient, for every unit roundoff. -/
theorem isRoundedQuotient_exact (hu : 0 ≤ u) (c : ℝ) (x y : Fin n → ℝ) (d : ℝ) (m : Fin n) :
    IsRoundedQuotient u c x y d m ((c - ∑ k with k < m, x k * y k) / d) := by
  refine ⟨0, 0, 0, fun _ => by simpa using hu, fun _ => by simpa using hu, by simpa using hu, ?_⟩
  rw [floatDot_start, add_zero, mul_one, sub_eq_add_neg, ← sum_neg_distrib]
  congr 2
  refine sum_bij (fun k _ => k.val) (fun k hk => ?_) (fun _ _ _ _ h => Fin.ext h)
    (fun i hi => ?_) fun k _ => ?_
  · simpa using hk
  · exact ⟨⟨i, (mem_range.mp hi).trans m.isLt⟩,
      mem_filter.mpr ⟨mem_univ _, Fin.lt_def.mpr (mem_range.mp hi)⟩, rfl⟩
  · rw [Fin.val_injective.extend_apply, Fin.val_injective.extend_apply, Pi.neg_apply, neg_mul]

/-- With `u = 0` only the exact quotient is possible. -/
theorem isRoundedQuotient_zero {c : ℝ} {x y : Fin n → ℝ} {d z : ℝ} {m : Fin n}
    (h : IsRoundedQuotient 0 c x y d m z) (hd : d ≠ 0) :
    ∑ k with k < m, x k * y k + d * z = c := by
  obtain ⟨θ, hθ, h1⟩ := h.exists_eq le_rfl (by simp) hd
  have h0 : ∀ k, θ k = 0 := fun k => by simpa using hθ k
  simpa [h0] using h1

/-- A quotient with the relative error `1 / 10`, without any sum. -/
theorem isRoundedQuotient_division : IsRoundedQuotient (1 / 10) 6 ![0, 0] ![0, 0] 2 0 (33 / 10) :=
  ⟨0, 0, 1 / 10, by norm_num, by norm_num, by norm_num [abs_of_pos], by norm_num [floatDot]⟩

/-! ### Triangular systems -/

/-- Forward substitution without errors solves the system. -/
theorem forward_exact {L : Matrix (Fin n) (Fin n) ℝ} {b y : Fin n → ℝ}
    (h : IsForwardSubstitution 0 L b y) (hL : L.IsLowerTriangular) (hL0 : ∀ i, L i i ≠ 0) :
    L *ᵥ y = b := by
  obtain ⟨E, hE, h1⟩ := h.exists_eq hL hL0 le_rfl (by simp)
  have h0 : E = 0 := by
    ext i j
    simpa using hE i j
  simpa [h0] using h1

/-- Backward substitution without errors solves the system. -/
theorem backward_exact {U : Matrix (Fin n) (Fin n) ℝ} {x y : Fin n → ℝ}
    (h : IsBackwardSubstitution 0 U y x) (hU : U.IsUpperTriangular) (hU0 : ∀ i, U i i ≠ 0) :
    U *ᵥ x = y := by
  obtain ⟨E, hE, h1⟩ := h.exists_eq hU hU0 le_rfl (by simp)
  have h0 : E = 0 := by
    ext i j
    simpa using hE i j
  simpa [h0] using h1

/-- The solution of `[2, 0; 1, 4] y = (2, 9)` is a result of forward substitution. -/
theorem forward_two (hu : 0 ≤ u) : IsForwardSubstitution u !![2, 0; 1, 4] ![2, 9] ![1, 2] := by
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · convert isRoundedQuotient_exact hu _ _ _ _ _ using 1
    simp
  · convert isRoundedQuotient_exact hu _ _ _ _ _ using 1
    norm_num [sum_filter, Fin.sum_univ_two]

/-- The solution of `[4, 1; 0, 2] x = (9, 2)` is a result of backward substitution, which starts
from the last unknown. -/
theorem backward_two (hu : 0 ≤ u) : IsBackwardSubstitution u !![4, 1; 0, 2] ![9, 2] ![2, 1] := by
  have h1 : (!![4, 1; 0, 2] : Matrix (Fin 2) (Fin 2) ℝ).submatrix Fin.rev Fin.rev =
      !![2, 0; 1, 4] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have h2 : ∀ a b : ℝ, ![a, b] ∘ Fin.rev = ![b, a] := fun a b => by
    ext i
    fin_cases i <;> rfl
  rw [IsBackwardSubstitution, h1, h2, h2]
  exact forward_two hu

/-- **The residual of the computed solution of a triangular system**, two unknowns and
`u = 1 / 100`. -/
theorem forward_residual {l b₀ b₁ : ℝ} {y : Fin 2 → ℝ}
    (h : IsForwardSubstitution (1 / 100) !![1, 0; l, 1] ![b₀, b₁] y) :
    |b₁ - (l * y 0 + y 1)| ≤ 1 / 49 * (|l| * |y 0| + |y 1|) := by
  obtain ⟨E, hE, h1⟩ := h.exists_eq
    (fun i j (hij : i < j) => by fin_cases i <;> fin_cases j <;> simp_all)
    (Fin.forall_fin_two.mpr ⟨by simp, by simp⟩) (by norm_num) (by norm_num)
  have h2 := congrFun h1 1
  have h3 := hE 1 0
  have h4 := hE 1 1
  simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.add_apply] at h2
  norm_num at h2 h3 h4
  rw [← h2, show (l + E 1 0) * y 0 + (1 + E 1 1) * y 1 - (l * y 0 + y 1) =
    E 1 0 * y 0 + E 1 1 * y 1 by ring]
  calc _ ≤ |E 1 0| * |y 0| + |E 1 1| * |y 1| := by
        rw [← abs_mul, ← abs_mul]
        exact abs_add_le _ _
    _ ≤ 1 / 49 * |l| * |y 0| + 1 / 49 * |y 1| := by gcongr
    _ = _ := by ring

/-! ### Factors and solution -/

/-- Without errors the method of Doolittle gives the LU factorization. -/
theorem isFloatLU_zero {A L U : Matrix (Fin n) (Fin n) ℝ} (h : IsFloatLU 0 A L U) :
    IsLU A L U := by
  refine ⟨h.lower, h.lower_diag, h.upper, ?_⟩
  ext i j
  simpa [sub_eq_zero] using h.abs_sub_le le_rfl (by simp) i j

/-- The exact factors are among those that can be computed. -/
theorem isFloatLU_two (hu : 0 ≤ u) :
    IsFloatLU u !![2, 1; 4, 5] !![1, 0; 2, 1] !![2, 1; 0, 3] where
  lower i j (hij : i < j) := by fin_cases i <;> fin_cases j <;> simp_all
  lower_diag := Fin.forall_fin_two.mpr ⟨rfl, rfl⟩
  upper i j (hij : j < i) := by fin_cases i <;> fin_cases j <;> simp_all
  upper_eq i j _ := by
    convert isRoundedQuotient_exact hu _ _ _ _ _ using 1
    fin_cases i <;> fin_cases j <;> simp_all [sum_filter]
    norm_num
  lower_eq i j hij := by
    obtain ⟨rfl, rfl⟩ : i = 1 ∧ j = 0 := by
      revert i j
      decide
    refine ⟨two_ne_zero, ?_⟩
    convert isRoundedQuotient_exact hu _ _ _ _ _ using 1
    norm_num [sum_filter, Fin.sum_univ_two]

/-- **Backward stability of the elimination with a bounded growth**: if the multipliers are at most
one and the entries of `U` at most `M`, the perturbation of `A` is at most `3 n² u M` up to a
factor near one. -/
theorem solve_bounded {A L U : Matrix (Fin n) (Fin n) ℝ} {b x y : Fin n → ℝ} {M : ℝ}
    (h : IsFloatLU u A L U) (hU0 : ∀ i, U i i ≠ 0) (hy : IsForwardSubstitution u L b y)
    (hx : IsBackwardSubstitution u U y x) (hu : 0 ≤ u) (hn : 3 * (n * u) < 1)
    (hL : ∀ i j, |L i j| ≤ 1) (hU : ∀ i j, |U i j| ≤ M) : ∃ E : Matrix (Fin n) (Fin n) ℝ,
      (∀ i j, |E i j| ≤ 3 * n ^ 2 * u / (1 - 3 * (n * u)) * M) ∧ (A + E) *ᵥ x = b := by
  obtain ⟨E, hE, h1⟩ := h.exists_solve hU0 hy hx hu hn
  refine ⟨E, fun i j => (hE i j).trans ?_, h1⟩
  have h2 : ∑ k, |L i k| * |U k j| ≤ n * M := by
    calc _ ≤ ∑ _k : Fin n, 1 * M := by gcongr with k; exacts [hL i k, hU k j]
      _ = n * M := by simp
  have h3 : 0 ≤ 3 * (n * u) / (1 - 3 * (n * u)) := div_nonneg (by positivity) (by linarith)
  calc _ ≤ 3 * (n * u) / (1 - 3 * (n * u)) * (n * M) := by gcongr
    _ = _ := by ring

/-- **The residual of the computed solution**, by the theorem of Oettli and Prager. -/
theorem solve_residual {A L U : Matrix (Fin n) (Fin n) ℝ} {b x y : Fin n → ℝ}
    (h : IsFloatLU u A L U) (hU0 : ∀ i, U i i ≠ 0) (hy : IsForwardSubstitution u L b y)
    (hx : IsBackwardSubstitution u U y x) (hu : 0 ≤ u) (hn : 3 * (n * u) < 1) (i : Fin n) :
    |b i - (A *ᵥ x) i| ≤
      3 * (n * u) / (1 - 3 * (n * u)) * ∑ j, (∑ k, |L i k| * |U k j|) * |x j| := by
  obtain ⟨E, hE, h1⟩ := h.exists_solve hU0 hy hx hu hn
  have h2 := (exists_perturbation_iff_forall_norm_le A b x (g := 0)
    (div_nonneg (by positivity) (by linarith)) (fun _ _ => by positivity) fun _ => le_rfl).mp
      ⟨E, 0, hE, by simp, by simpa using h1⟩ i
  simpa using h2

/-! ### Backward errors -/

/-- **A computed quotient**: `y` is the exact quotient of numbers near `b` and `a` if and only if
the residual is small. -/
theorem backward_error_division (a b y : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    (∃ E e : ℝ, |E| ≤ ε * |a| ∧ |e| ≤ ε * |b| ∧ (a + E) * y = b + e) ↔
      |b - a * y| ≤ ε * (|a| * |y| + |b|) := by
  have h := exists_perturbation_iff_norm_le (.toSpanSingleton ℝ a) b y hε (abs_nonneg a)
    (abs_nonneg b)
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, Real.norm_eq_abs,
    _root_.add_apply] at h
  rw [mul_comm a y, ← h]
  constructor
  · rintro ⟨E, e, hE, he, h1⟩
    refine ⟨.toSpanSingleton ℝ E, e, by simpa using hE, he, ?_⟩
    simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    linarith
  · rintro ⟨E, e, hE, he, h1⟩
    refine ⟨E 1, e, le_trans (by simpa using E.le_opNorm 1) hE, he, ?_⟩
    rw [show E y = y * E 1 by rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]] at h1
    linarith

/-- The distance of `[1, 1; 1, 1]` from a matrix with the vector `(1, -1 + t)` in the kernel, by
components. -/
theorem backward_error_kernel {t ε : ℝ} (hε : 0 ≤ ε) :
    (∃ E : Matrix (Fin 2) (Fin 2) ℝ, (∀ i j, |E i j| ≤ ε) ∧
      (!![1, 1; 1, 1] + E) *ᵥ ![1, -1 + t] = 0) ↔ |t| ≤ ε * (1 + |-1 + t|) := by
  have h := exists_perturbation_iff_forall_norm_le (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ) 0
    ![1, -1 + t] (G := fun _ _ => 1) (g := 0) hε (by simp) (by simp)
  simp only [mul_one, Pi.zero_apply, mul_zero, Fin.forall_fin_two,
    Real.norm_eq_abs, Fin.sum_univ_two, mulVec, dotProduct, one_mul, add_zero, zero_sub,
    abs_neg] at h
  constructor
  · rintro ⟨E, hE, h1⟩
    have h2 := (h.mp ⟨E, 0, by simpa [Fin.forall_fin_two] using hE, by simp, by simpa using h1⟩).1
    simpa using h2
  · intro ht
    have ht' : |1 * (1 : ℝ) + 1 * (-1 + t)| ≤ ε * (1 * |1| + 1 * |-1 + t|) := by simpa using ht
    obtain ⟨E, e, hE, he, h1⟩ := h.mpr (by simpa using ht)
    refine ⟨E, by simpa [Fin.forall_fin_two] using hE, ?_⟩
    have h2 : e = 0 := by
      ext i
      fin_cases i
      · exact abs_nonpos_iff.mp he.1
      · exact abs_nonpos_iff.mp he.2
    simpa [h2] using h1

/-- The relative residual in norm is the smallest relative perturbation of the operator alone. -/
theorem backward_error_operator {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : V →L[ℝ] V) (b : V) {y : V} (hy : y ≠ 0) : ∃ E : V →L[ℝ] V,
      ‖E‖ ≤ ‖b - A y‖ / ‖y‖ ∧ (A + E) y = b := by
  have hy0 : 0 < ‖y‖ := norm_pos_iff.mpr hy
  obtain ⟨E, e, hE, he, h⟩ := (exists_perturbation_iff_norm_le A b y (ε := ‖b - A y‖ / ‖y‖)
    (by positivity) zero_le_one le_rfl).mpr (by rw [one_mul, add_zero, div_mul_cancel₀ _ hy0.ne'])
  rw [mul_zero, norm_le_zero_iff] at he
  exact ⟨E, by simpa using hE, by simpa [he] using h⟩

end NumericalAnalysis.Test
