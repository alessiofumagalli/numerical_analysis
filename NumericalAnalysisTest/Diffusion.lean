/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FiniteDifference.Heat
public import NumericalAnalysis.FiniteDifference.Poisson
public import NumericalAnalysis.FiniteDifference.PoissonGrid

/-!
# Finite differences for the Poisson and heat equations with numbers

Solutions that are polynomials: the scheme is exact up to degree three, and for `x ^ 4` the error
is known.
-/

@[expose] public section

open Finset

namespace NumericalAnalysis.Test

/-- The derivatives of `x ^ 4`. -/
theorem hasDerivAt_pow_four (c t : ℝ) : HasDerivAt (fun t => (c + t) ^ 4) (4 * (c + t) ^ 3) t ∧
    HasDerivAt (fun t => 4 * (c + t) ^ 3) (12 * (c + t) ^ 2) t ∧
      HasDerivAt (fun t => 12 * (c + t) ^ 2) (24 * (c + t)) t := by
  have h (n : ℕ) (a : ℝ) := (((hasDerivAt_id' t).const_add c).fun_pow n).const_mul a
  exact ⟨((h 4 1).congr_deriv (by norm_num)).congr_of_eventuallyEq (.of_forall fun x => by simp),
    (h 3 4).congr_deriv (by norm_num; ring), (h 2 12).congr_deriv (by norm_num; ring)⟩

/-! ### One dimension -/

/-- **The constant `1 / 96` is attained** for `u = x ^ 4` on `[0, 1]`: the discrete solution is
`x ^ 4 + h ^ 2 x (1 - x)` and the error at the middle point is `h ^ 2 / 4`. -/
theorem poisson_pow_four {n : ℕ} {h : ℝ} (hh : 0 ≤ h) (hn : n * h = 1) {j : ℕ} (hj : j ≤ n) :
    let U : ℕ → ℝ := fun j => (j * h) ^ 4 + h ^ 2 * (j * h * (1 - j * h))
    |(0 + j * h) ^ 4 - U j| ≤ 24 * (n * h) ^ 2 * h ^ 2 / 96 ∧
      (j * h = 1 / 2 → |(0 + j * h) ^ 4 - U j| = 24 * (n * h) ^ 2 * h ^ 2 / 96) := by
  intro U
  constructor
  · refine abs_poisson_sub_le (u := fun t => t ^ 4) (u₁ := fun t => 4 * t ^ 3)
      (u₂ := fun t => 12 * t ^ 2) (u₃ := fun t => 24 * t) (f := fun t => -(12 * t ^ 2)) (a := 0)
      (n := n) hh (by norm_num) (fun t _ => by simpa using (hasDerivAt_pow_four 0 t).1)
      (fun t _ => by simpa using (hasDerivAt_pow_four 0 t).2.1)
      (fun t _ => by simpa using (hasDerivAt_pow_four 0 t).2.2)
      (fun s _ t _ => by rw [← mul_sub, norm_mul, Real.norm_ofNat, Real.norm_eq_abs])
      (fun t _ => rfl) (fun i hi _ => ?_) (by simp [U]) (by simp [U, hn]) j hj
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hi
    simp only [U, zero_add, Nat.add_sub_cancel]
    push_cast
    ring
  · intro h2
    simp only [U]
    rw [zero_add, h2, hn, show (1 / 2 : ℝ) ^ 4 - ((1 / 2) ^ 4 + h ^ 2 * (1 / 2 * (1 - 1 / 2))) =
      -(h ^ 2 / 4) by ring, abs_neg, abs_of_nonneg (by positivity)]
    ring

/-- **The scheme is exact for the cubics**, and its solution is unique. -/
theorem poisson_cubic {n : ℕ} {h : ℝ} (hh : 0 ≤ h) {U : ℕ → ℝ} (h0 : U 0 = 0)
    (hn : U n = (n * h) ^ 3)
    (hU : ∀ j, 0 < j → j < n → -(U (j + 1) - 2 * U j + U (j - 1)) = h ^ 2 * (-(6 * (j * h))))
    {j : ℕ} (hj : j ≤ n) : U j = (j * h) ^ 3 := by
  have h1 := abs_poisson_sub_le (u := fun t => t ^ 3) (u₁ := fun t => 3 * t ^ 2)
    (u₂ := fun t => 6 * t) (u₃ := fun _ => 6) (f := fun t => -(6 * t)) (a := 0) (M := 0) (n := n)
    (U := U) hh le_rfl (fun t _ => by simpa using hasDerivAt_pow 3 t)
    (fun t _ => ((hasDerivAt_pow 2 t).const_mul 3).congr_deriv (by norm_num; ring))
    (fun t _ => by simpa using (hasDerivAt_id' t).const_mul 6) (fun s _ t _ => by simp)
    (fun t _ => rfl) (fun i hi hi2 => by simpa using hU i hi hi2) (by simp [h0]) (by simp [hn]) j hj
  rw [zero_mul, zero_mul, zero_div] at h1
  simpa using (sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm h1 (abs_nonneg _)))).symm

/-! ### Grids -/

/-- The five points formula for `x ^ 2 + 3 y ^ 2`: the Laplacian is `8`. -/
theorem gridLaplacian_sq (h : Fin 2 → ℝ) (hh : ∀ i, h i ≠ 0) (j : Fin 2 → ℤ) :
    gridLaplacian h (fun j => (j 0 * h 0) ^ 2 + 3 * (j 1 * h 1) ^ 2) j = 8 := by
  have h0 := hh 0
  have h1 := hh 1
  rw [gridLaplacian, Fin.sum_univ_two]
  simp
  field_simp
  ring

/-- A point with value one and the others zero. -/
theorem gridLaplacian_point (i : Fin 3) : gridLaplacian (fun _ : Fin 3 => 1)
    (fun j => if j = 0 then 1 else 0) (Pi.single i 1) = 1 ∧
      gridLaplacian (fun _ : Fin 3 => 1) (fun j => if j = 0 then 1 else 0) 0 = -6 := by
  constructor
  · rw [gridLaplacian, Fin.sum_univ_three]
    fin_cases i <;> simp [funext_iff, Fin.forall_fin_succ, Pi.single_apply]
  · rw [gridLaplacian, Fin.sum_univ_three]
    norm_num [funext_iff, Fin.forall_fin_succ, Pi.single_apply]

/-- The parabola between two lines: it is zero on them, and its maximum is `(N h) ^ 2 / 8`. -/
theorem slabParabola_numbers (h : Fin 2 → ℝ) : slabParabola h 0 4 ![0, 7] = 0 ∧
    slabParabola h 0 4 ![4, 7] = 0 ∧ slabParabola h 0 4 ![2, 7] = (4 * h 0) ^ 2 / 8 := by
  refine ⟨by simp [slabParabola], by simp [slabParabola], ?_⟩
  simp [slabParabola]
  ring

/-- The parabola does not depend on the other directions. -/
theorem slabParabola_direction (h : Fin 2 → ℝ) (N : ℕ) (j k : ℤ) :
    slabParabola h 0 N ![j, k] = slabParabola h 0 N ![j, 0] := rfl

/-- The internal points of a square grid. -/
def square (N : ℕ) : Finset (Fin 2 → ℤ) := Fintype.piFinset fun _ => Ioo 0 (N : ℤ)

theorem mem_square {N : ℕ} {j : Fin 2 → ℤ} : j ∈ square N ↔ ∀ i, 0 < j i ∧ j i < N := by
  simp [square]

/-- **The five points scheme for `x ^ 4 + y ^ 4`** on the unit square: the error is at most
`h ^ 2 / 2`. -/
theorem poisson_grid_pow_four {N : ℕ} {h : ℝ} (hh : 0 < h) (hN : N * h = 1)
    {U : (Fin 2 → ℤ) → ℝ}
    (hU : ∀ j ∈ square N, -gridLaplacian (fun _ => h) U j =
      -(12 * (j 0 * h) ^ 2 + 12 * (j 1 * h) ^ 2))
    (hb : ∀ j ∉ square N, U j = (j 0 * h) ^ 4 + (j 1 * h) ^ 4) (j : Fin 2 → ℤ) :
    |(j 0 * h) ^ 4 + (j 1 * h) ^ 4 - U j| ≤ h ^ 2 / 2 := by
  refine (abs_poisson_grid_sub_le (h := fun _ => h) (M := fun _ => 24) (i₀ := 0)
    (u := fun x => x 0 ^ 4 + x 1 ^ 4) (f := fun x => -(12 * x 0 ^ 2 + 12 * x 1 ^ 2))
    (u₁ := fun i x => 4 * x i ^ 3) (u₂ := fun i x => 12 * x i ^ 2) (u₃ := fun i x => 24 * x i)
    (x := fun j i => j i * h) (fun _ => hh) (fun _ => by norm_num) (N := N) (Ω := square N)
    (fun j hj => mem_square.1 hj 0) (fun _ _ => rfl) (fun j _ i t _ => ?_)
    (fun j _ i s _ t _ => ?_) (fun j _ => ?_) hU hb j).trans_eq ?_
  · fin_cases i
    · obtain ⟨d1, d2, d3⟩ := hasDerivAt_pow_four (j 0 * h) t
      simpa using ⟨d1, d2, d3⟩
    · obtain ⟨d1, d2, d3⟩ := hasDerivAt_pow_four (j 1 * h) t
      simpa using ⟨d1, d2, d3⟩
  · simp only [Pi.add_apply, Pi.single_eq_same]
    rw [← mul_sub, add_sub_add_left_eq_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 24)]
  · rw [Fin.sum_univ_two]
  · rw [hN, Fin.sum_univ_two]
    ring

/-- **The scheme is exact for the harmonic function `x y`**: the solution with these values on the
boundary is unique. -/
theorem poisson_grid_harmonic {N : ℕ} {h : ℝ} (hh : 0 < h) {U : (Fin 2 → ℤ) → ℝ}
    (hU : ∀ j ∈ square N, -gridLaplacian (fun _ => h) U j = 0)
    (hb : ∀ j ∉ square N, U j = (j 0 * h) * (j 1 * h)) (j : Fin 2 → ℤ) :
    U j = (j 0 * h) * (j 1 * h) := by
  have h1 := abs_poisson_grid_sub_le (h := fun _ => h) (M := fun _ => 0) (i₀ := 0)
    (u := fun x => x 0 * x 1) (f := fun _ => 0) (u₁ := fun i x => x (1 - i)) (u₂ := fun _ _ => 0)
    (u₃ := fun _ _ => 0) (x := fun j i => j i * h) (fun _ => hh) (fun _ => le_rfl) (N := N)
    (Ω := square N) (fun j hj => mem_square.1 hj 0) (fun _ _ => rfl) (fun j _ i t _ => ?_)
    (fun j _ i s _ t _ => by simp) (fun j _ => by simp) hU hb j
  · simp only [zero_mul, sum_const_zero, mul_zero] at h1
    exact (sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm h1 (abs_nonneg _)))).symm
  · refine ⟨?_, ?_, hasDerivAt_const _ _⟩
    · fin_cases i
      · simpa using ((hasDerivAt_id' t).const_add (j 0 * h)).mul_const (j 1 * h)
      · simpa using ((hasDerivAt_id' t).const_add (j 1 * h)).const_mul (j 0 * h)
    · fin_cases i <;> simpa using hasDerivAt_const t _

/-! ### Heat equation -/

/-- The internal points of an interval. -/
def segmentGrid (N : ℕ) : Finset (Fin 1 → ℤ) := Fintype.piFinset fun _ => Ioo 0 (N : ℤ)

/-- **The explicit scheme is exact for `t x ^ 2`** under the condition `2 k ≤ h ^ 2`. -/
theorem heat_exact {h k : ℝ} (hh : 0 < h) (hk : 0 ≤ k) (hcfl : 2 * k ≤ h ^ 2) {m : ℕ}
    {U : ℕ → (Fin 1 → ℤ) → ℝ} (h0 : ∀ j, U 0 j = 0) {N : ℕ}
    (hb : ∀ n ≤ N, ∀ j ∉ segmentGrid m, U n j = n * k * (j 0 * h) ^ 2)
    (hU : ∀ n < N, ∀ j ∈ segmentGrid m, U (n + 1) j - U n j =
      k * (gridLaplacian (fun _ => h) (U n) j + ((j 0 * h) ^ 2 - 2 * (n * k)))) (j : Fin 1 → ℤ) :
    U N j = N * k * (j 0 * h) ^ 2 := by
  have h1 := abs_heat_sub_le (h := fun _ : Fin 1 => h) (M := fun _ => 0) (θ := 0) (k := k) (T := 0)
    (fun _ => hh) (fun _ => le_rfl) (Ω := segmentGrid m) (by simp) hk le_rfl
    (by
      rw [sub_zero, mul_one, Fin.sum_univ_one, mul_one_div, div_le_one (by positivity)]
      exact hcfl)
    (u := fun t x => t * x 0 ^ 2) (u' := fun _ x => x 0 ^ 2) (f := fun t x => x 0 ^ 2 - 2 * t)
    (u₁ := fun t _ x => t * (2 * x 0)) (u₂ := fun t _ _ => t * 2) (u₃ := fun _ _ _ => 0)
    (x := fun j i => j i * h) (fun _ _ => rfl) (N := N) (fun n _ j _ i t _ => ?_)
    (fun n _ j _ i s _ t _ => by simp) (fun n _ j _ => by rw [Fin.sum_univ_one]; ring)
    (fun n _ j _ => by rw [zero_mul, zero_add]; ring_nf; simp) (U := U) (fun j => by simp [h0]) hb
    (fun n hn j hj => by rw [hU n hn j hj]; ring) j
  · simp only [zero_mul, zero_div, sum_const_zero, add_zero, mul_zero] at h1
    exact (sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm h1 (abs_nonneg _)))).symm
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    simp only [Pi.add_apply, Pi.single_eq_same]
    have h2 := (hasDerivAt_id' t).const_add (j 0 * h)
    exact ⟨((h2.fun_pow 2).const_mul (n * k)).congr_deriv (by norm_num),
      ((h2.const_mul 2).const_mul (n * k)).congr_deriv (by ring), hasDerivAt_const _ _⟩

/-- **The implicit scheme for `x ^ 4 + t ^ 2`**, without conditions on the step: the two parts of
the error are `k` and `2 h ^ 2`. -/
theorem heat_implicit {h k : ℝ} (hh : 0 < h) (hk : 0 ≤ k) {m : ℕ} {U : ℕ → (Fin 1 → ℤ) → ℝ}
    (h0 : ∀ j, U 0 j = (j 0 * h) ^ 4) {N : ℕ}
    (hb : ∀ n ≤ N, ∀ j ∉ segmentGrid m, U n j = (j 0 * h) ^ 4 + (n * k) ^ 2)
    (hU : ∀ n < N, ∀ j ∈ segmentGrid m, U (n + 1) j - U n j =
      k * (gridLaplacian (fun _ => h) (U (n + 1)) j +
        (2 * (n * k + k) - 12 * (j 0 * h) ^ 2))) (j : Fin 1 → ℤ) :
    |(j 0 * h) ^ 4 + (N * k) ^ 2 - U N j| ≤ N * k * (k + 2 * h ^ 2) := by
  refine (abs_heat_sub_le (h := fun _ : Fin 1 => h) (M := fun _ => 24) (θ := 1) (k := k) (T := k)
    (fun _ => hh) (fun _ => by norm_num) (Ω := segmentGrid m) (by simp) hk hk (by simp)
    (u := fun t x => x 0 ^ 4 + t ^ 2) (u' := fun t _ => 2 * t)
    (f := fun t x => 2 * t - 12 * x 0 ^ 2)
    (u₁ := fun _ _ x => 4 * x 0 ^ 3) (u₂ := fun _ _ x => 12 * x 0 ^ 2)
    (u₃ := fun _ _ x => 24 * x 0) (x := fun j i => j i * h) (fun _ _ => rfl) (N := N)
    (fun n _ j _ i t _ => ?_) (fun n _ j _ i s _ t _ => ?_)
    (fun n _ j _ => by rw [Fin.sum_univ_one]; ring) (fun n _ j _ => ?_) (U := U)
    (fun j => by simp [h0]) hb (fun n hn j hj => by rw [hU n hn j hj]; ring) j).trans_eq ?_
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    simp only [Pi.add_apply, Pi.single_eq_same]
    obtain ⟨d1, d2, d3⟩ := hasDerivAt_pow_four (j 0 * h) t
    exact ⟨d1.add_const _, d2, d3⟩
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    simp only [Pi.add_apply, Pi.single_eq_same]
    rw [← mul_sub, add_sub_add_left_eq_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 24)]
  · rw [show ((j 0 * h) ^ 4 + (n * k + k) ^ 2 - ((j 0 * h) ^ 4 + (n * k) ^ 2) -
      k * (1 * (2 * (n * k + k)) + (1 - 1) * (2 * (n * k)))) = -(k * k) by ring, abs_neg,
        abs_of_nonneg (by positivity)]
  · rw [Fin.sum_univ_one]
    ring

end NumericalAnalysis.Test
