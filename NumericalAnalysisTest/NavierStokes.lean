/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Variational.NavierStokes
public import NumericalAnalysisTest.SaddlePoint

/-!
# A model of the Navier-Stokes equations with numbers

The convection of the plane is `w₀ (u₀ v₁ - u₁ v₀)`: the system is `x - x y = f₀`, `y + x² = f₁`.
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace

namespace NumericalAnalysis.Test

/-! ### The model of convection -/

/-- The convection `w₀ (u₀ v₁ - u₁ v₀)`. -/
noncomputable def conv : Plane →L[ℝ] Plane →L[ℝ] Plane →L[ℝ] ℝ :=
  (ContinuousLinearMap.toSpanSingleton ℝ (bil (mat 0 (-1) 1 0))).comp
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))

theorem conv_apply (w u v : Plane) : conv w u v = w 0 * (u 0 * v 1 - u 1 * v 0) := by
  change w 0 * ⟪mat 0 (-1) 1 0 u, v⟫_ℝ = _
  rw [inner_mat]
  ring

theorem conv_self (w v : Plane) : conv w v v = 0 := by
  rw [conv_apply]
  ring

theorem norm_conv : ‖conv‖ = 1 := by
  have hJ : ‖bil (mat 0 (-1) 1 0)‖ ≤ 1 := by
    rw [norm_bil]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => le_of_sq_le_sq ?_ ?_
    · rw [one_mul, norm_sq_plane, norm_sq_plane, mat_zero, mat_one]
      exact le_of_eq (by ring)
    · positivity
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => ?_) ?_
  · change ‖w 0 • bil (mat 0 (-1) 1 0)‖ ≤ _
    rw [norm_smul, mul_comm]
    exact mul_le_mul hJ (PiLp.norm_apply_le w 0) (norm_nonneg _) zero_le_one
  · have h := abs_trilinear_le (c := conv) !₂[1, 0] !₂[1, 0] !₂[0, 1]
    have h0 : ‖(!₂[1, 0] : Plane)‖ = 1 := by rw [norm_plane]; simp
    have h1 : ‖(!₂[0, 1] : Plane)‖ = 1 := by rw [norm_plane]; simp
    rw [conv_apply, h0, h1] at h
    simpa using h

theorem norm_load (x y : ℝ) : ‖innerSL ℝ (!₂[x, y] : Plane)‖ = √(x ^ 2 + y ^ 2) := by
  rw [innerSL_apply_norm, norm_plane]
  rfl

theorem id_coercive (v : Plane) : 1 * ‖v‖ ^ 2 ≤ bil (diag 1 1) v v := by
  rw [bil_apply, inner_plane, norm_sq_plane, diag_zero, diag_one]
  exact le_of_eq (by ring)

/-- The load `(3 / 8, 1 / 2)` has norm `5 / 8`: the datum is small. -/
theorem norm_small_load : ‖conv‖ * ‖innerSL ℝ (!₂[3 / 8, 1 / 2] : Plane)‖ / 1 ^ 2 = 5 / 8 := by
  rw [norm_conv, norm_load, show ((3 / 8 : ℝ) ^ 2 + (1 / 2) ^ 2) = (5 / 8) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  norm_num

/-- The solution for this load is `(1 / 2, 1 / 4)`. -/
theorem conv_solution (v : Plane) : bil (diag 1 1) !₂[1 / 2, 1 / 4] v +
    conv !₂[1 / 2, 1 / 4] !₂[1 / 2, 1 / 4] v = innerSL ℝ !₂[3 / 8, 1 / 2] v := by
  change ⟪diag 1 1 !₂[1 / 2, 1 / 4], v⟫_ℝ + _ = ⟪!₂[3 / 8, 1 / 2], v⟫_ℝ
  rw [conv_apply, inner_plane, inner_plane]
  simp
  ring

/-- **Picard's iterations**: the error is multiplied by `5 / 8` at each step. -/
theorem picard_rate {U : ℕ → Plane} (h0 : U 0 = 0) (hU : ∀ k v, bil (diag 1 1) (U (k + 1)) v +
    conv (U k) (U (k + 1)) v = innerSL ℝ !₂[3 / 8, 1 / 2] v) (k : ℕ) :
    ‖U k - !₂[1 / 2, 1 / 4]‖ ≤ (5 / 8) ^ k * ‖(!₂[1 / 2, 1 / 4] : Plane)‖ := by
  have h := navierStokes_picard one_pos id_coercive conv_self conv_solution hU k
  rwa [norm_small_load, h0, zero_sub, norm_neg] at h

/-- They converge from every initial value. -/
theorem picard_tendsto {U : ℕ → Plane} (hU : ∀ k v, bil (diag 1 1) (U (k + 1)) v +
    conv (U k) (U (k + 1)) v = innerSL ℝ !₂[3 / 8, 1 / 2] v) :
    Tendsto U atTop (𝓝 !₂[1 / 2, 1 / 4]) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun k => norm_nonneg _)
    (navierStokes_picard one_pos id_coercive conv_self conv_solution hU) ?_
  rw [norm_small_load, ← zero_mul ‖U 0 - !₂[1 / 2, 1 / 4]‖]
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const _

theorem norm_solution_le : ‖(!₂[1 / 2, 1 / 4] : Plane)‖ ≤
    ‖innerSL ℝ (!₂[3 / 8, 1 / 2] : Plane)‖ / 1 :=
  navierStokes_norm_le one_pos id_coercive conv_self conv_solution

/-- **The Galerkin error for the nonlinear problem**: on the axis the discrete solution is
`(3 / 8, 0)`; the square of the error is `5 / 64` and the bound is `7 / 4`. -/
theorem conv_galerkin : ‖(!₂[1 / 2, 1 / 4] - !₂[3 / 8, 0] : Plane)‖ ≤ 7 / 4 ∧
    ‖(!₂[1 / 2, 1 / 4] - !₂[3 / 8, 0] : Plane)‖ ^ 2 = 5 / 64 := by
  constructor
  · have h := navierStokes_galerkin_error (a := bil (diag 1 1)) (c := conv) (Vh := axis)
      (u := !₂[1 / 2, 1 / 4]) (uh := !₂[3 / 8, 0]) (vh := !₂[1 / 2, 0]) (R := 0)
      (f := innerSL ℝ !₂[3 / 8, 1 / 2]) one_pos id_coercive (by rw [norm_small_load]; norm_num)
      (fun w _ v _ => conv_self w v) le_rfl (fun v _ => by rw [conv_solution v]; simp)
      norm_solution_le (by simp) (fun v hv => by
        change ⟪diag 1 1 !₂[3 / 8, 0], v⟫_ℝ + _ = ⟪!₂[3 / 8, 1 / 2], v⟫_ℝ
        rw [conv_apply, inner_plane, inner_plane, mem_axis.1 hv]
        simp) (by simp)
    have h1 : ‖(!₂[1 / 2, 1 / 4] - !₂[1 / 2, 0] : Plane)‖ = 1 / 4 := by
      rw [norm_plane]
      norm_num [show (16 : ℝ) = 4 ^ 2 by norm_num]
    rw [norm_small_load, norm_bil, norm_diag zero_le_one le_rfl, h1] at h
    exact h.trans (by norm_num)
  · rw [norm_sq_plane]
    norm_num

/-- **If the solution is in the discrete space the method is exact**: the solution `(1 / 2, 0)`. -/
theorem conv_galerkin_exact {uh : Plane} (huh : uh ∈ axis) (hh : ∀ v ∈ axis,
    bil (diag 1 1) uh v + conv uh uh v = innerSL ℝ !₂[1 / 2, 1 / 4] v) : uh = !₂[1 / 2, 0] := by
  have hs : ∀ v, bil (diag 1 1) !₂[1 / 2, 0] v + conv !₂[1 / 2, 0] !₂[1 / 2, 0] v =
      innerSL ℝ !₂[1 / 2, 1 / 4] v := fun v => by
    change ⟪diag 1 1 !₂[1 / 2, 0], v⟫_ℝ + _ = ⟪!₂[1 / 2, 1 / 4], v⟫_ℝ
    rw [conv_apply, inner_plane, inner_plane]
    simp
    ring
  have hsmall : ‖conv‖ * ‖innerSL ℝ (!₂[1 / 2, 1 / 4] : Plane)‖ / 1 ^ 2 < 1 := by
    rw [norm_conv, norm_load, one_mul, one_pow, div_one, Real.sqrt_lt' one_pos]
    norm_num
  have h := navierStokes_galerkin_error (Vh := axis) (vh := !₂[1 / 2, 0]) (R := 0) one_pos
    id_coercive hsmall (fun w _ v _ => conv_self w v) le_rfl (fun v _ => by rw [hs v]; simp)
    (navierStokes_norm_le one_pos id_coercive conv_self hs) huh hh (by simp)
  rw [sub_self, norm_zero, mul_zero, zero_div, add_zero] at h
  exact (sub_eq_zero.1 (norm_le_zero_iff.1 h)).symm

/-- **The pressure with convection**: with the constraint `u₁ = 0` the only solution is
`u = (f, 0)` with `p = h - f²`, as in Bernoulli's law. -/
theorem conv_pressure {f h : ℝ} (hsmall : √(f ^ 2 + h ^ 2) < 1) {u : Plane} {p : ℝ}
    (hu : ∀ v, bil (diag 1 1) u v + conv u u v + constr 1 v p = innerSL ℝ !₂[f, h] v)
    (hp : ∀ q, constr 1 u q = 0) : u = !₂[f, 0] ∧ p = h - f ^ 2 := by
  have h1 := (navierStokes_mixed (a := bil (diag 1 1)) (b := constr 1) (c := conv)
    (f := innerSL ℝ !₂[f, h]) one_pos one_pos (constr_infsup zero_le_one)
    (fun v _ => id_coercive v) (fun w _ v _ => conv_self w v)
    (by rwa [norm_conv, norm_load, one_mul, one_pow, div_one])).unique
    (y₁ := (u, p)) (y₂ := (!₂[f, 0], h - f ^ 2)) ⟨hu, hp⟩ ⟨fun v => ?_, fun q => by simp⟩
  · exact Prod.ext_iff.1 h1
  · change ⟪diag 1 1 !₂[f, 0], v⟫_ℝ + _ + _ = ⟪!₂[f, h], v⟫_ℝ
    rw [conv_apply, inner_plane, inner_plane, constr_apply]
    simp
    ring

/-- The convection can be active only outside the kernel: the problem has always one solution. -/
theorem conv_exists {f h : ℝ} (hsmall : √(f ^ 2 + h ^ 2) < 1) : ∃! x : Plane × ℝ,
    (∀ v, bil (diag 1 1) x.1 v + conv x.1 x.1 v + constr 3 v x.2 = innerSL ℝ !₂[f, h] v) ∧
      ∀ q, constr 3 x.1 q = 0 :=
  navierStokes_mixed one_pos three_pos (constr_infsup zero_le_three) (fun v _ => id_coercive v)
    (fun w _ v _ => conv_self w v)
    (by rwa [norm_conv, norm_load, one_mul, one_pow, div_one])

end NumericalAnalysis.Test
