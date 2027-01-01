/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Variational.Brezzi
public import NumericalAnalysis.Variational.Fortin
public import NumericalAnalysis.Variational.MixedApproximation
public import NumericalAnalysis.Variational.NavierStokes
public import NumericalAnalysis.Variational.PerturbedSaddlePoint
public import NumericalAnalysis.Variational.SaddlePoint
public import NumericalAnalysis.Variational.StabilizedSaddlePoint
public import NumericalAnalysis.Variational.Uzawa
public import NumericalAnalysisTest.Galerkin

/-!
# Saddle point problems with numbers

The smallest problem: the unknown is a vector of the plane, the constraint is on its second
component, and the multiplier is a number.
-/

@[expose] public section

open scoped InnerProductSpace

namespace NumericalAnalysis.Test

/-- The constraint `c v₁ q`. -/
noncomputable def constr (c : ℝ) : Plane →L[ℝ] ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.mul ℝ ℝ).comp (c • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))

@[simp] theorem constr_apply (c : ℝ) (v : Plane) (q : ℝ) : constr c v q = c * v 1 * q := rfl

theorem constr_flip (c q : ℝ) : (constr c).flip q = innerSL ℝ !₂[0, c * q] := by
  ext v
  change constr c v q = ⟪!₂[0, c * q], v⟫_ℝ
  rw [constr_apply, inner_plane]
  simp
  ring

theorem norm_constr_flip {c : ℝ} (hc : 0 ≤ c) (q : ℝ) : ‖(constr c).flip q‖ = c * ‖q‖ := by
  rw [constr_flip, innerSL_apply_norm, norm_plane]
  simp [Real.sqrt_sq_eq_abs, abs_mul, abs_of_nonneg hc]

/-- The inf-sup constant is the coefficient of the constraint. -/
theorem constr_infsup {c : ℝ} (hc : 0 ≤ c) (q : ℝ) : c * ‖q‖ ≤ ‖(constr c).flip q‖ :=
  (norm_constr_flip hc q).ge

theorem norm_constr {c : ℝ} (hc : 0 ≤ c) : ‖constr c‖ = c := by
  rw [← ContinuousLinearMap.opNorm_flip]
  refine ContinuousLinearMap.opNorm_eq_of_bounds hc (fun q => (norm_constr_flip hc q).le)
    fun N _ h => ?_
  simpa [norm_constr_flip hc] using h 1

theorem mem_ker_constr {c : ℝ} (hc : c ≠ 0) {v : Plane} : (∀ q, constr c v q = 0) ↔ v 1 = 0 := by
  refine ⟨fun h => ?_, fun h q => by rw [constr_apply, h, mul_zero, zero_mul]⟩
  have h1 := h 1
  rw [constr_apply, mul_one] at h1
  exact (mul_eq_zero.1 h1).resolve_left hc

/-- The datum `s q` of the constraint. -/
noncomputable def num (s : ℝ) : ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ s

@[simp] theorem num_apply (s q : ℝ) : num s q = s * q := rfl

theorem norm_num' (s : ℝ) : ‖num s‖ = |s| := by
  refine ContinuousLinearMap.opNorm_eq_of_bounds (abs_nonneg s) (fun q => (norm_mul s q).le)
    fun N _ h => ?_
  simpa using h 1

/-! ### Brezzi's theorem -/

/-- **The solution of a saddle point problem with numbers**: the matrix `2 1; 1 2`, the load
`(3, 0)` and the constraint `v₁ = 0` give `u = (3 / 2, 0)` and the multiplier `-3 / 2`. -/
theorem saddle_full : IsSaddlePoint (bil (mat 2 1 1 2)) (constr 1) (innerSL ℝ !₂[3, 0]) (num 0)
    !₂[3 / 2, 0] (-3 / 2) := by
  refine ⟨fun v => ?_, fun q => by simp⟩
  change ⟪mat 2 1 1 2 !₂[3 / 2, 0], v⟫_ℝ + _ = ⟪!₂[3, 0], v⟫_ℝ
  rw [inner_mat, constr_apply, inner_plane]
  simp
  ring

/-- It is the only one. -/
theorem saddle_full_unique {u : Plane} {p : ℝ}
    (h : IsSaddlePoint (bil (mat 2 1 1 2)) (constr 1) (innerSL ℝ !₂[3, 0]) (num 0) u p) :
    u = !₂[3 / 2, 0] ∧ p = -3 / 2 := by
  obtain ⟨u', p', -, -, -, hu⟩ := brezzi (bil (mat 2 1 1 2)) (constr 1) (innerSL ℝ !₂[3, 0])
    (num 0) one_pos one_pos (fun v _ => full_coercive v) (constr_infsup zero_le_one)
  obtain ⟨h1, h2⟩ := hu _ _ h
  obtain ⟨h3, h4⟩ := hu _ _ saddle_full
  exact ⟨h1.trans h3.symm, h2.trans h4.symm⟩

/-- **The form can be negative outside the kernel**: with `1 0; 0 -5` every problem has one
solution. -/
theorem brezzi_indefinite (f : Plane →L[ℝ] ℝ) (g : ℝ →L[ℝ] ℝ) :
    ∃! x : Plane × ℝ, IsSaddlePoint (bil (diag 1 (-5))) (constr 1) f g x.1 x.2 := by
  refine (brezzi_iff _ _).2 ⟨⟨1, one_pos, fun v hv => ?_⟩, fun w hw h => ?_, 1, one_pos,
    constr_infsup zero_le_one⟩ f g
  · have h1 := (mem_ker_constr one_ne_zero).1 (mem_ker_iff_forall.1 hv)
    have h2 := ((bil (diag 1 (-5)) v).comp (constr 1).ker.subtypeL).le_opNorm ⟨v, hv⟩
    have h3 : ((bil (diag 1 (-5)) v).comp (constr 1).ker.subtypeL) ⟨v, hv⟩ = ‖v‖ ^ 2 := by
      change ⟪diag 1 (-5) v, v⟫_ℝ = _
      rw [inner_plane, norm_sq_plane, diag_zero, diag_one, h1]
      ring
    rw [h3, Real.norm_of_nonneg (sq_nonneg _)] at h2
    change ‖v‖ ^ 2 ≤ _ * ‖v‖ at h2
    rcases (norm_nonneg v).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero]
      exact norm_nonneg _
    · rw [one_mul]
      nlinarith
  · have h1 := (mem_ker_constr one_ne_zero).1 (mem_ker_iff_forall.1 hw)
    have h2 := h !₂[1, 0] (mem_ker_iff_forall.2 ((mem_ker_constr one_ne_zero).2 (by simp)))
    rw [bil_apply, inner_plane, diag_zero, diag_one] at h2
    exact ext_plane (by simpa using h2) (by simpa using h1)

/-- **Without the inf-sup condition the problem is not well-posed**: here the constraint is zero. -/
theorem brezzi_no_infsup : ¬ ∀ f g,
    ∃! x : Plane × ℝ, IsSaddlePoint (bil (diag 1 1)) (constr 0) f g x.1 x.2 := fun h => by
  obtain ⟨-, -, β, hβ, hb⟩ := (brezzi_iff _ _).1 h
  have h1 := hb 1
  rw [norm_constr_flip le_rfl, norm_one] at h1
  linarith

theorem mem_ker_numbers :
    (!₂[1, 0] : Plane) ∈ (constr 1).ker ∧ (!₂[0, 1] : Plane) ∉ (constr 1).ker :=
  ⟨mem_ker_iff_forall.2 fun q => by simp, fun h => by
    simpa using mem_ker_iff_forall.1 h 1⟩

/-! ### Minimization and Lagrangian -/

theorem energy_full (v : Plane) : energy (bil (mat 2 1 1 2)) (innerSL ℝ !₂[3, 0]) v =
    v 0 ^ 2 + v 0 * v 1 + v 1 ^ 2 - 3 * v 0 := by
  change ⟪mat 2 1 1 2 v, v⟫_ℝ / 2 - ⟪!₂[3, 0], v⟫_ℝ = _
  rw [inner_mat, inner_plane]
  simp
  ring

theorem bil_full_symm (v w : Plane) : bil (mat 2 1 1 2) v w = bil (mat 2 1 1 2) w v := by
  rw [bil_apply, bil_apply, inner_mat, inner_mat]
  ring

theorem bil_full_nonneg (v : Plane) : 0 ≤ bil (mat 2 1 1 2) v v :=
  (full_coercive v).trans' (by positivity)

/-- **The solution minimizes the energy with the constraint**: the minimum is `-9 / 4`, while the
minimum without constraint is `-3`. -/
theorem energy_min {v : Plane} (hv : v 1 = 0) :
    -9 / 4 ≤ energy (bil (mat 2 1 1 2)) (innerSL ℝ !₂[3, 0]) v := by
  have h := ((exists_isSaddlePoint_iff_minimizer (bil (mat 2 1 1 2)) bil_full_symm
    bil_full_nonneg (constr 1) one_pos (constr_infsup zero_le_one) (innerSL ℝ !₂[3, 0])
    (num 0) !₂[3 / 2, 0]).1 ⟨_, saddle_full⟩).2 v (by ext; simp [hv])
  refine h.trans_eq' ?_
  rw [energy_full]
  norm_num

theorem energy_free : energy (bil (mat 2 1 1 2)) (innerSL ℝ !₂[3, 0]) !₂[2, -1] = -3 := by
  rw [energy_full]
  norm_num

/-- A point that is not the minimum is not a solution, for any multiplier. -/
theorem not_saddle (p : ℝ) : ¬ IsSaddlePoint (bil (mat 2 1 1 2)) (constr 1) (innerSL ℝ !₂[3, 0])
    (num 0) !₂[1, 0] p := fun h => by
  have h1 := ((exists_isSaddlePoint_iff_minimizer (bil (mat 2 1 1 2)) bil_full_symm
    bil_full_nonneg (constr 1) one_pos (constr_infsup zero_le_one) (innerSL ℝ !₂[3, 0])
    (num 0) !₂[1, 0]).1 ⟨p, h⟩).2 !₂[3 / 2, 0] (by ext; simp)
  rw [energy_full, energy_full] at h1
  norm_num at h1

theorem lagrangian_full (v : Plane) (q : ℝ) :
    lagrangian (bil (mat 2 1 1 2)) (constr 1) (innerSL ℝ !₂[3, 0]) (num 0) v q =
      v 0 ^ 2 + v 0 * v 1 + v 1 ^ 2 - 3 * v 0 + v 1 * q := by
  rw [lagrangian, energy_full]
  simp

/-- **The solution is a saddle point of the Lagrangian**: an inequality for every vector. -/
theorem lagrangian_min (v : Plane) :
    -9 / 4 ≤ v 0 ^ 2 + v 0 * v 1 + v 1 ^ 2 - 3 * v 0 + v 1 * (-3 / 2) := by
  have h := ((isSaddlePoint_iff_lagrangian (bil (mat 2 1 1 2)) bil_full_symm bil_full_nonneg
    (constr 1) (innerSL ℝ !₂[3, 0]) (num 0) !₂[3 / 2, 0] (-3 / 2)).1 saddle_full).2 v
  rw [lagrangian_full, lagrangian_full] at h
  refine h.trans_eq' ?_
  norm_num

/-- With another multiplier the Lagrangian has smaller values. -/
theorem lagrangian_not_min : ¬ IsSaddlePoint (bil (mat 2 1 1 2)) (constr 1) (innerSL ℝ !₂[3, 0])
    (num 0) !₂[3 / 2, 0] 0 := fun h => by
  have h1 := ((isSaddlePoint_iff_lagrangian (bil (mat 2 1 1 2)) bil_full_symm bil_full_nonneg
    (constr 1) (innerSL ℝ !₂[3, 0]) (num 0) !₂[3 / 2, 0] 0).1 h).2 !₂[2, -1]
  rw [lagrangian_full, lagrangian_full] at h1
  norm_num at h1

theorem saddleMap_numbers : saddleMap (bil (mat 2 1 1 2)) (constr 1) (!₂[3 / 2, 0], -3 / 2) =
    (innerSL ℝ !₂[3, 0], num 0) :=
  saddleMap_eq_iff.2 saddle_full

/-- The map of the problem is not injective when the constraint is zero. -/
theorem saddleMap_zero (p : ℝ) : saddleMap (bil (diag 1 1)) (constr 0) (0, p) = (0, 0) :=
  saddleMap_eq_iff.2 ⟨fun v => by simp, fun q => by simp⟩

end NumericalAnalysis.Test
