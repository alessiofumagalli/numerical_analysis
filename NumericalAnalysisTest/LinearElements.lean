/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FiniteElement.OneDimensional

/-!
# Tests of the linear elements on an interval

The solutions `t (N - t)`, on a uniform mesh, and `t ^ 3`, on a mesh with elements of increasing
length: nodal values, error in the energy and in `L²` computed exactly, and compared with the
estimates.
-/

@[expose] public section

open Finset MeasureTheory

namespace NumericalAnalysis.Test

/-! ## The inequalities on one element -/

theorem sq_integral_id : (1 / 2 : ℝ) ^ 2 ≤ (1 - 0) * (1 / 3) := by
  have h := sq_integral_le (g := fun t => t) zero_le_one continuousOn_id
  rw [integral_id, integral_pow] at h
  norm_num at h ⊢

/-- For `t (1 - t)` the first member is `1 / 3`, the second is `2`. -/
theorem integral_deriv_parabola : ∫ t in (0 : ℝ)..1, (1 - 2 * t) ^ 2 ≤ 2 := by
  have h := integral_deriv_sq_le (w := fun t => t * (1 - t)) (w' := fun t => 1 - 2 * t)
    (g := fun _ => -2) one_pos (fun t _ => ?_) (fun t _ => ?_) continuousOn_const (by simp)
    (by simp)
  · refine h.trans_eq ?_
    norm_num
  · exact ((hasDerivAt_id t).mul ((hasDerivAt_id t).const_sub 1)).congr_deriv (by simp; ring)
  · exact (((hasDerivAt_id t).const_mul 2).const_sub 1).congr_deriv (by simp)

/-- For the function `t` the estimate is `1 / 3 ≤ 1 / 2`. -/
theorem integral_sq_id : ∫ t in (0 : ℝ)..1, t ^ 2 = 1 / 3 ∧ ∫ t in (0 : ℝ)..1, t ^ 2 ≤ 1 / 2 := by
  refine ⟨by norm_num [integral_pow], ?_⟩
  refine (integral_sq_le_integral_deriv_sq (w := fun t => t) (w' := fun _ => 1) zero_le_one
    (fun t _ => hasDerivAt_id t) continuousOn_const rfl).trans_eq ?_
  norm_num

/-! ## The parabola on a uniform mesh -/

section Parabola

variable (N : ℕ)

/-- The nodes `0, 1, ..., N`. -/
abbrev node (i : ℕ) : ℝ := i

/-- The nodal values of `t (N - t)`. -/
abbrev parabola (i : ℕ) : ℝ := i * (N - i)

theorem strictMono_node : StrictMono node := Nat.strictMono_cast

theorem hasDerivAt_parabola (t : ℝ) :
    HasDerivAt (fun t : ℝ => t * ((N : ℝ) - t)) ((N : ℝ) - 2 * t) t :=
  ((hasDerivAt_id t).mul ((hasDerivAt_id t).const_sub (N : ℝ))).congr_deriv (by simp; ring)

theorem hasDerivAt_parabola' (t : ℝ) : HasDerivAt (fun t : ℝ => (N : ℝ) - 2 * t) (-2 : ℝ) t :=
  (((hasDerivAt_id t).const_mul 2).const_sub (N : ℝ)).congr_deriv (by simp)

theorem slope_parabola (i : ℕ) : slope₁ node (parabola N) i = N - 1 - 2 * i := by
  simp only [slope₁, node, parabola]
  push_cast
  ring

/-- **The nodal values are the exact ones.** -/
theorem isP1Solution_parabola :
    IsP1Solution node N (fun _ => 2) 0 0 (parabola N) where
  left := by simp
  right := by simp
  galerkin V h0 hN := sum_slope_mul_slope_eq (x := node) (u := fun t : ℝ => t * ((N : ℝ) - t))
    strictMono_node (fun t _ => hasDerivAt_parabola N t) (fun t _ => hasDerivAt_parabola' N t)
    continuousOn_const h0 hN

/-- The boundary values are the ones of the function. -/
theorem parabola_boundary {U : ℕ → ℝ} (h : IsP1Solution node N (fun _ => 2) 0 0 U) :
    IsP1Solution node N (fun _ => 2) ((fun t : ℝ => t * ((N : ℝ) - t)) (node 0))
      ((fun t : ℝ => t * ((N : ℝ) - t)) (node N)) U := by
  simpa using h

/-- There is no other solution. -/
theorem eq_parabola {U : ℕ → ℝ} (h : IsP1Solution node N (fun _ => 2) 0 0 U) {i : ℕ}
    (hi : i ≤ N) : U i = i * (N - i) :=
  IsP1Solution.eq_nodal (u := fun t : ℝ => t * ((N : ℝ) - t)) strictMono_node
    (fun t _ => hasDerivAt_parabola N t) (fun t _ => hasDerivAt_parabola' N t) continuousOn_const
    (parabola_boundary N h) i hi

/-- **The error in the energy** is `1 / 3` on each element, for the estimate `2`. -/
theorem energy_parabola :
    ∑ i ∈ range N, ∫ t in node i..node (i + 1),
      ((N : ℝ) - 2 * t - slope₁ node (parabola N) i) ^ 2 =
        (N : ℝ) / 3 ∧ (N / 3 : ℝ) ≤ 2 * N := by
  have h (i : ℕ) : ∫ t in node i..node (i + 1),
      ((N : ℝ) - 2 * t - slope₁ node (parabola N) i) ^ 2 = 1 / 3 := by
    rw [slope_parabola]
    have h1 (t : ℝ) : ((N : ℝ) - 2 * t - (N - 1 - 2 * i)) ^ 2 =
        (fun s => (1 - 2 * s) ^ 2) (t - i) := by ring
    simp only [h1, node]
    rw [intervalIntegral.integral_comp_sub_right (fun s : ℝ => (1 - 2 * s) ^ 2)]
    have h2 (s : ℝ) : (1 - 2 * s) ^ 2 = 1 - 4 * s + 4 * s ^ 2 := by ring
    push_cast
    rw [sub_self, add_sub_cancel_left]
    simp only [h2]
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_pow, integral_id]
    norm_num
  have h3 := (isP1Solution_parabola N)
  have h4 := IsP1Solution.energy_error_le (u := fun t : ℝ => t * ((N : ℝ) - t)) (η := 1)
    strictMono_node
    (fun t _ => hasDerivAt_parabola N t) (fun t _ => hasDerivAt_parabola' N t) continuousOn_const
    (parabola_boundary N h3) fun i _ => by simp [node]
  simp only [h, sum_const, card_range, nsmul_eq_mul, intervalIntegral.integral_const] at h4 ⊢
  refine ⟨by ring, ?_⟩
  simp [node] at h4
  linarith

/-- **The error in `L²`** is at most `N`: the error on an element is `s (1 - s)`, with integral of
the square `1 / 30`. -/
theorem l2_parabola :
    ∑ i ∈ range N, ∫ t in node i..node (i + 1), (t * (N - t) -
      (parabola N i + slope₁ node (parabola N) i * (t - node i))) ^ 2 ≤ N := by
  have h3 := (isP1Solution_parabola N)
  refine (IsP1Solution.l2_error_le (u := fun t : ℝ => t * ((N : ℝ) - t)) (η := 1)
    strictMono_node
    (fun t _ => hasDerivAt_parabola N t) (fun t _ => hasDerivAt_parabola' N t) continuousOn_const
    (parabola_boundary N h3) fun i _ => by simp [node]).trans_eq ?_
  simp [node]
  ring

end Parabola

/-! ## A cubic on a mesh that is not uniform -/

section Cubic

variable (N : ℕ)

/-- The nodes `0, 1, 4, 9, ...`. -/
abbrev squareNode (i : ℕ) : ℝ := (i : ℝ) ^ 2

theorem strictMono_squareNode : StrictMono squareNode := fun i _ h =>
  pow_lt_pow_left₀ (Nat.cast_lt.2 h) (Nat.cast_nonneg i) two_ne_zero

theorem hasDerivAt_cube (t : ℝ) : HasDerivAt (fun t : ℝ => t ^ 3) (3 * t ^ 2) t := by
  simpa using hasDerivAt_pow 3 t

theorem hasDerivAt_cube' (t : ℝ) : HasDerivAt (fun t : ℝ => 3 * t ^ 2) (-(-6 * t)) t :=
  ((hasDerivAt_pow 2 t).const_mul 3).congr_deriv (by simp; ring)

/-- The problem `-u'' = -6 t` with boundary values `0` and `N ^ 6`. -/
theorem isP1Solution_cube :
    IsP1Solution squareNode N (fun t => -6 * t) 0 (N ^ 6) (fun i => (i : ℝ) ^ 6) where
  left := by simp
  right := rfl
  galerkin V h0 hN := by
    have h := sum_slope_mul_slope_eq (x := squareNode) (u := fun t => t ^ 3) strictMono_squareNode
      (fun t _ => hasDerivAt_cube t) (fun t _ => hasDerivAt_cube' t) (by fun_prop) h0 hN
    simpa only [squareNode, ← pow_mul] using h

theorem cube_boundary {U : ℕ → ℝ} (h : IsP1Solution squareNode N (fun t => -6 * t) 0 (N ^ 6) U) :
    IsP1Solution squareNode N (fun t => -6 * t) ((fun t : ℝ => t ^ 3) (squareNode 0))
      ((fun t : ℝ => t ^ 3) (squareNode N)) U := by
  have h1 : (fun t : ℝ => t ^ 3) (squareNode 0) = 0 := by simp
  have h2 : (fun t : ℝ => t ^ 3) (squareNode N) = (N : ℝ) ^ 6 := by
    simp only [squareNode, ← pow_mul]
  rwa [h1, h2]

theorem slope_cube (i : ℕ) : slope₁ squareNode (fun i => (i : ℝ) ^ 6) i =
    ((i : ℝ) + 1) ^ 4 + ((i : ℝ) + 1) ^ 2 * i ^ 2 + i ^ 4 := by
  have h : ((i : ℝ) + 1) ^ 2 - i ^ 2 ≠ 0 := by
    have h1 := (Nat.cast_nonneg i : (0 : ℝ) ≤ i)
    nlinarith
  rw [slope₁, squareNode, squareNode]
  push_cast
  rw [div_eq_iff h]
  ring

theorem eq_cube {U : ℕ → ℝ} (h : IsP1Solution squareNode N (fun t => -6 * t) 0 (N ^ 6) U) {i : ℕ}
    (hi : i ≤ N) : U i = (i : ℝ) ^ 6 := by
  have h1 := IsP1Solution.eq_nodal (x := squareNode) (u := fun t => t ^ 3) strictMono_squareNode
    (fun t _ => hasDerivAt_cube t) (fun t _ => hasDerivAt_cube' t) (by fun_prop)
    (cube_boundary N h) i hi
  rw [h1, ← pow_mul]

/-- The two estimates on two elements, of length one and three. -/
theorem errors_cube :
    (∑ i ∈ range 2, ∫ t in squareNode i..squareNode (i + 1),
      (3 * t ^ 2 - slope₁ squareNode (fun i => (i : ℝ) ^ 6) i) ^ 2 ≤ 3456) ∧
    ∑ i ∈ range 2, ∫ t in squareNode i..squareNode (i + 1),
      (t ^ 3 - ((i : ℝ) ^ 6 + slope₁ squareNode (fun i => (i : ℝ) ^ 6) i *
        (t - squareNode i))) ^ 2 ≤ 15552 := by
  have h := isP1Solution_cube 2
  have h1 : ∀ i < 2, squareNode (i + 1) - squareNode i ≤ 3 := by
    intro i hi
    interval_cases i <;> norm_num [squareNode]
  have h2 : ∫ t in squareNode 0..squareNode 2, (-6 * t) ^ 2 = 768 := by
    have h3 (t : ℝ) : (-6 * t) ^ 2 = 36 * t ^ 2 := by ring
    simp only [h3]
    rw [intervalIntegral.integral_const_mul, integral_pow]
    norm_num [squareNode]
  constructor
  · refine (IsP1Solution.energy_error_le (x := squareNode) (u := fun t => t ^ 3)
      (f := fun t => -6 * t) strictMono_squareNode (fun t _ => hasDerivAt_cube t)
      (fun t _ => hasDerivAt_cube' t) (by fun_prop) (cube_boundary 2 h)
      h1).trans_eq ?_
    rw [h2]
    norm_num
  · refine (IsP1Solution.l2_error_le (x := squareNode) (u := fun t => t ^ 3)
      (f := fun t => -6 * t) strictMono_squareNode (fun t _ => hasDerivAt_cube t)
      (fun t _ => hasDerivAt_cube' t) (by fun_prop) (cube_boundary 2 h)
      h1).trans_eq ?_
    rw [h2]
    norm_num

end Cubic

end NumericalAnalysis.Test
