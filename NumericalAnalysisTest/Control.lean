/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Variational.OptimalControl
public import Mathlib.Analysis.Complex.Basic

/-!
# Regularization and optimal control with numbers

One unknown, where the constants are reached, and a control problem in the plane with a discrete
space of dimension one, where all the errors are computed.
-/

@[expose] public section

namespace NumericalAnalysis.Test

open Filter Topology
open scoped InnerProductSpace

/-- The product with `σ`. -/
noncomputable def gain (σ : ℝ) : ℝ →L[ℝ] ℝ := σ • ContinuousLinearMap.id ℝ ℝ

@[simp] theorem gain_apply (σ v : ℝ) : gain σ v = σ * v := rfl

/-- One unknown without constraints: `(σ d + β u₀) / (σ² + β)`. -/
theorem tikhonov_line {σ β : ℝ} (d u₀ : ℝ) (hβ : 0 ≤ β) (h : 0 < σ ^ 2 + β) :
    IsTikhonov (gain σ) d β Set.univ u₀ ((σ * d + β * u₀) / (σ ^ 2 + β)) := by
  refine (isTikhonov_iff hβ convex_univ).2 ⟨trivial, fun v _ => le_of_eq ?_⟩
  simp
  field_simp
  ring

/-- The solution with data `2`, gain and parameter one is `1`; `2` is not a solution. -/
theorem tikhonov_line_unique {u : ℝ} : IsTikhonov (gain 1) 2 1 Set.univ 0 u ↔ u = 1 := by
  have h1 : IsTikhonov (gain 1) 2 1 Set.univ 0 1 := by
    have h := tikhonov_line (σ := 1) 2 0 zero_le_one (by norm_num)
    norm_num at h
    exact h
  refine ⟨fun h => ?_, fun h => h ▸ h1⟩
  exact (existsUnique_tikhonov (gain 1) 2 0 one_pos Set.univ_nonempty convex_univ
    isClosed_univ).unique h h1

/-- With the constraint `u ≤ 1` and large data the solution is on the boundary. -/
theorem tikhonov_box : IsTikhonov (gain 1) 5 1 (Set.Icc 0 1) 0 1 :=
  (isTikhonov_iff zero_le_one (convex_Icc 0 1)).2 ⟨by simp, fun v hv => by
    simp; nlinarith [hv.2]⟩

theorem tikhonov_box_unique {u : ℝ} (hu : IsTikhonov (gain 1) 5 1 (Set.Icc 0 1) 0 u) : u = 1 :=
  (existsUnique_tikhonov (gain 1) 5 0 one_pos ⟨0, by simp⟩ (convex_Icc 0 1)
    isClosed_Icc).unique hu tikhonov_box

theorem tikhonovForm_numbers :
    tikhonovForm (gain 3) 2 1 1 = 11 ∧ tikhonovForm (gain 0) 2 1 3 = 6 := by
  constructor <;> rw [tikhonovForm_apply] <;> norm_num

/-- Without regularization the form sees only the real part: it is not coercive. -/
theorem tikhonovForm_degenerate : tikhonovForm Complex.reCLM 0 Complex.I Complex.I = 0 ∧
    tikhonovForm Complex.reCLM 1 Complex.I Complex.I = 1 := by
  constructor <;> rw [tikhonovForm_apply] <;> simp

/-- **The constant `1 / (2 √β)` is reached**, with gain and parameter one. -/
theorem tikhonov_stability : ‖(1 : ℝ) - 0‖ ≤ ‖(2 : ℝ) - 0‖ / (2 * √1) ∧
    ‖(1 : ℝ) - 0‖ = ‖(2 : ℝ) - 0‖ / (2 * √1) := by
  have h0 : IsTikhonov (gain 1) 0 1 Set.univ 0 0 := by
    have h := tikhonov_line (σ := 1) 0 0 zero_le_one (by norm_num)
    simpa using h
  exact ⟨((tikhonov_line_unique.2 rfl).sub_le h0 zero_le_one convex_univ).2 one_pos, by norm_num⟩

/-- Without constraints the estimate of the energy is an equality. -/
theorem tikhonov_energy : ‖gain 1 (1 - 0)‖ ^ 2 + 1 * ‖(1 : ℝ) - 0‖ ^ 2 ≤
      ⟪(2 : ℝ) - 0, gain 1 (1 - 0)⟫_ℝ ∧
    ‖gain 1 (1 - 0)‖ ^ 2 + 1 * ‖(1 : ℝ) - 0‖ ^ 2 = ⟪(2 : ℝ) - 0, gain 1 (1 - 0)⟫_ℝ := by
  have h0 : IsTikhonov (gain 1) 0 1 Set.univ 0 0 := by
    have h := tikhonov_line (σ := 1) 0 0 zero_le_one (by norm_num)
    simpa using h
  exact ⟨(tikhonov_line_unique.2 rfl).energy_sub_le h0 zero_le_one convex_univ, by norm_num⟩

/-- Without regularization and with no gain nothing is controlled: `0` and `7` are both solutions,
and only the images are close. -/
theorem tikhonov_no_gain : IsTikhonov (gain 0) 1 0 Set.univ 0 0 ∧
    IsTikhonov (gain 0) 1 0 Set.univ 0 7 ∧ ‖gain 0 (0 - 7)‖ ≤ ‖(1 : ℝ) - 1‖ := by
  have h : ∀ u : ℝ, IsTikhonov (gain 0) 1 0 Set.univ 0 u := fun u =>
    (isTikhonov_iff le_rfl convex_univ).2 ⟨trivial, fun v _ => by simp⟩
  exact ⟨h 0, h 7, ((h 0).sub_le (h 7) le_rfl convex_univ).1⟩

/-- **The error with noise is reached**: exact solution one, data `1 - δ`. -/
theorem tikhonov_noise {δ : ℝ} (hδ : 0 ≤ δ) :
    ‖(1 - δ) / 2 - 1‖ ≤ δ / (2 * √1) + √1 / 2 * ‖(1 : ℝ)‖ ∧
    ‖(1 - δ) / 2 - 1‖ = δ / (2 * √1) + √1 / 2 * ‖(1 : ℝ)‖ := by
  have hw : IsTikhonov (gain 1) (1 - δ) 1 Set.univ 0 ((1 - δ) / 2) := by
    have h := tikhonov_line (σ := 1) (1 - δ) 0 zero_le_one (by norm_num)
    norm_num at h
    exact h
  refine ⟨(hw.error_le (u := 1) (s := 1) one_pos convex_univ trivial (fun v _ => by simp)
    (by simp [abs_of_nonneg hδ])).1, ?_⟩
  rw [Real.norm_eq_abs, abs_of_nonpos (by linarith)]
  norm_num
  ring

/-- With the best parameter, `δ = 1` and `β = 1`, the error is exactly `√(δ ‖s‖) = 1`. -/
theorem tikhonov_best : ‖(0 : ℝ) - 1‖ ≤ √(1 * ‖(1 : ℝ)‖) ∧ ‖(0 : ℝ) - 1‖ = √(1 * ‖(1 : ℝ)‖) := by
  have hw : IsTikhonov (gain 1) 0 (1 / ‖(1 : ℝ)‖) Set.univ 0 0 := by
    have h := tikhonov_line (σ := 1) 0 0 zero_le_one (by norm_num)
    simpa using h
  exact ⟨hw.error_optimal one_pos one_ne_zero convex_univ trivial (fun v _ => by simp) (by simp),
    by simp⟩

/-- With the constraint `1 ≤ u`, active in the exact solution, the source condition holds also with
the smaller element `s = 1 / 2`. -/
theorem tikhonov_best_box {w : ℝ} (hw : IsTikhonov (gain 1) (1 / 2) (1 / 2 / ‖(1 / 2 : ℝ)‖)
    (Set.Ici 1) 0 w) : ‖w - 1‖ ≤ 1 / 2 := by
  have h := hw.error_optimal (u := 1) (s := 1 / 2) (by norm_num) (by norm_num) (convex_Ici 1)
    (by simp) (fun v (hv : 1 ≤ v) => by simp; linarith) (by norm_num)
  rwa [Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), Real.sqrt_mul_self (by norm_num)] at h

/-- The bounds of the error and of the image with any parameter, for the same constraint. -/
theorem tikhonov_error_box {w : ℝ} (hw : IsTikhonov (gain 1) (1 / 2) 4 (Set.Ici 1) 0 w) :
    ‖w - 1‖ ≤ 1 / 2 / (2 * √4) + √4 / 2 * ‖(1 / 2 : ℝ)‖ ∧
      ‖gain 1 (w - 1)‖ ≤ 1 / 2 + 4 * ‖(1 / 2 : ℝ)‖ :=
  hw.error_le (by norm_num) (convex_Ici 1) (by simp)
    (fun v (hv : 1 ≤ v) => by simp; linarith) (by norm_num)

/-- From `β = 1` to `β = 0`: the solutions are `1` and `2`. -/
theorem tikhonov_less : ‖(2 : ℝ) - 1‖ ^ 2 ≤ ‖(2 : ℝ) - 0‖ ^ 2 - ‖(1 : ℝ) - 0‖ ^ 2 := by
  have h0 : IsTikhonov (gain 1) 2 0 Set.univ 0 2 := by
    have h := tikhonov_line (σ := 1) (β := 0) 2 0 le_rfl (by norm_num)
    norm_num at h
    exact h
  exact (tikhonov_line_unique.2 rfl).sq_sub_le h0 le_rfl one_pos convex_univ

/-- Without the order of the parameters the estimate is false. -/
theorem not_tikhonov_more : ¬ ‖(1 : ℝ) - 2‖ ^ 2 ≤ ‖(1 : ℝ) - 0‖ ^ 2 - ‖(2 : ℝ) - 0‖ ^ 2 := by
  norm_num

/-! ### Two unknowns and one datum -/

/-- The real part is given, the a priori guess is `3 i`. -/
theorem tikhonov_plane {β : ℝ} (hβ : 0 ≤ β) : IsTikhonov Complex.reCLM 1 β Set.univ
    (3 * Complex.I) ((1 / (1 + β) : ℝ) + 3 * Complex.I) := by
  have hr : 1 / (1 + β) + β * (1 / (1 + β)) = 1 := by field_simp
  generalize 1 / (1 + β) = r at hr
  refine (isTikhonov_iff hβ convex_univ).2 ⟨trivial, fun v _ => le_of_eq ?_⟩
  simp [Complex.inner]
  linear_combination (r - v.re) * hr

/-- **The limit is the solution nearest to the guess**, `1 + 3 i`. -/
theorem tikhonov_plane_limit {w : ℂ} (hw : w.re = 1) : ‖(1 : ℂ) + 3 * Complex.I - 3 * Complex.I‖ ≤
    ‖w - 3 * Complex.I‖ := by
  have hx : ∀ β > (0 : ℝ), IsTikhonov Complex.reCLM 1 β Set.univ (3 * Complex.I)
      ((1 / (1 + β) : ℝ) + 3 * Complex.I) := fun β hβ => tikhonov_plane hβ.le
  obtain ⟨u, hu, -, h⟩ := IsTikhonov.tendsto hx (R := 1) (fun β hβ => by
    rw [add_sub_cancel_right, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact (div_le_one (by linarith)).2 (by linarith)) convex_univ isClosed_univ
  have h1 : Tendsto (fun β : ℝ => ((1 / (1 + β) : ℝ) : ℂ) + 3 * Complex.I) (𝓝[>] 0)
      (𝓝 (((1 / (1 + 0) : ℝ) : ℂ) + 3 * Complex.I)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds (ContinuousAt.tendsto (f := fun β : ℝ =>
      ((1 / (1 + β) : ℝ) : ℂ) + 3 * Complex.I) ?_)
    have : ContinuousAt (fun β : ℝ => 1 / (1 + β)) 0 :=
      continuousAt_const.div (by fun_prop) (by norm_num)
    exact (Complex.continuous_ofReal.continuousAt.comp this).add continuousAt_const
  have h2 : u = 1 + 3 * Complex.I := by simpa using tendsto_nhds_unique hu h1
  rw [← h2]
  refine h w ((isTikhonov_iff le_rfl convex_univ).2 ⟨trivial, fun v _ => ?_⟩)
  simp [hw]

/-- On the unit disk, with data outside: the solution exists without regularization. -/
theorem tikhonov_disk : ∃ u, IsTikhonov Complex.reCLM 5 0 (Metric.closedBall 0 1) 0 u ∧
    ‖u - 0‖ ≤ ‖(1 : ℂ) - 0‖ := by
  obtain ⟨u, hu, h⟩ := exists_isTikhonov_zero Complex.reCLM 5 0
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩ (convex_closedBall (0 : ℂ) 1)
    Metric.isClosed_closedBall Metric.isBounded_closedBall
  refine ⟨u, hu, h 1 ((isTikhonov_iff le_rfl (convex_closedBall 0 1)).2 ⟨by simp, fun v hv => ?_⟩)⟩
  have h1 : v.re ≤ 1 := (Complex.re_le_norm v).trans (by simpa using hv)
  simp
  nlinarith

/-- On an interval with no gain the solution nearest to the guess is its projection. -/
theorem tikhonov_projection {u : ℝ} (h : ∀ w, IsTikhonov (gain 0) 1 0 (Set.Icc 1 2) 0 w →
    ‖u - 0‖ ≤ ‖w - 0‖) (hu : u ∈ Set.Icc (1 : ℝ) 2) : u = 1 := by
  have h1 := h 1 ((isTikhonov_iff le_rfl (convex_Icc 1 2)).2 ⟨by simp, fun v _ => by simp⟩)
  rw [sub_zero, sub_zero, norm_one, Real.norm_of_nonneg (by linarith [hu.1])] at h1
  exact le_antisymm h1 hu.1

theorem exists_tikhonov_projection : ∃ u, IsTikhonov (gain 0) 1 0 (Set.Icc 1 2) 0 u ∧ u = 1 := by
  obtain ⟨u, hu, h⟩ := exists_isTikhonov_zero (gain 0) 1 0 (K := Set.Icc 1 2) ⟨1, by simp⟩
    (convex_Icc 1 2) isClosed_Icc (Metric.isBounded_Icc 1 2)
  exact ⟨u, hu, tikhonov_projection h hu.mem⟩

/-! ### Optimal control -/

/-- One unknown: the state is the control, and the target is two. -/
theorem control_line : IsOptimalitySystem (ContinuousLinearMap.mul ℝ ℝ)
    (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ) 0 2 1 Set.univ 0 ⊤ 1 1 (-1) where
  mem := trivial
  state_mem := trivial
  adjoint_mem := trivial
  state v _ := by simp
  adjoint v _ := by simp; ring
  le w _ := by simp

/-- With the constraint `u ≤ 1 / 2` the gradient is not zero. -/
theorem control_line_box : IsOptimalitySystem (ContinuousLinearMap.mul ℝ ℝ)
    (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ) 0 2 1 (Set.Icc 0 (1 / 2)) 0 ⊤
    (1 / 2) (1 / 2) (-(3 / 2)) where
  mem := by norm_num
  state_mem := trivial
  adjoint_mem := trivial
  state v _ := by simp
  adjoint v _ := by simp; ring
  le w hw := by have := hw.2; simp; linarith

/-- And without the constraint this control is not optimal. -/
theorem not_control_line : ¬ IsOptimalitySystem (ContinuousLinearMap.mul ℝ ℝ)
    (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ) 0 2 1 Set.univ 0 ⊤
    (1 / 2) (1 / 2) (-(3 / 2)) := fun h => by
  have := h.le 1 trivial
  norm_num at this

theorem mul_coercive (v : ℝ) : 1 * ‖v‖ ^ 2 ≤ ContinuousLinearMap.mul ℝ ℝ v v := by
  simp [sq]

/-- The cost for every other control `w`, with state `w`. -/
theorem control_cost (w : ℝ) : ‖(1 : ℝ) - 2‖ ^ 2 / 2 + 1 / 2 * ‖(1 : ℝ) - 0‖ ^ 2 ≤
    ‖w - 2‖ ^ 2 / 2 + 1 / 2 * ‖w - 0‖ ^ 2 :=
  (controlOptimal_iff one_pos (fun v _ => mul_coercive v) zero_le_one convex_univ trivial trivial
    control_line.state).2 ⟨_, control_line⟩ w trivial w trivial fun v _ => by simp

/-- From the least cost to the adjoint state, with the constraint. -/
theorem control_adjoint : ∃ p, IsOptimalitySystem (ContinuousLinearMap.mul ℝ ℝ)
    (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ) 0 2 1 (Set.Icc 0 (1 / 2)) 0 ⊤
    (1 / 2) (1 / 2) p := by
  refine (controlOptimal_iff one_pos (fun v _ => mul_coercive v) zero_le_one (convex_Icc _ _)
    (by norm_num) trivial control_line_box.state).1 fun w hw x _ hx => ?_
  have h1 : x = w := by simpa using hx 1 trivial
  subst h1
  have := hw.2
  simp only [ContinuousLinearMap.id_apply, Real.norm_eq_abs, sq_abs]
  nlinarith

/-- The evaluation at one solves the problem with the product. -/
noncomputable def atOne : (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ 1

theorem atOne_solves (g : ℝ →L[ℝ] ℝ) (v : ℝ) : ContinuousLinearMap.mul ℝ ℝ (atOne g) v = g v := by
  change g 1 * v = g v
  rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]

theorem atOne_unique (g : ℝ →L[ℝ] ℝ) (x : ℝ) (h : ∀ v, ContinuousLinearMap.mul ℝ ℝ x v = g v) :
    x = atOne g := by
  change x = g 1
  simpa using h 1

/-- The reduced problem of the two cases. -/
theorem control_reduced : IsTikhonov ((ContinuousLinearMap.id ℝ ℝ).comp
    (atOne.comp (ContinuousLinearMap.mul ℝ ℝ))) (2 - ContinuousLinearMap.id ℝ ℝ (atOne 0)) 1
    Set.univ 0 1 :=
  (isTikhonov_iff_cost (Vh := ⊤) (a := ContinuousLinearMap.mul ℝ ℝ) (y := 1) (fun _ => trivial)
    (fun g v _ => atOne_solves g v) (fun g x _ h => atOne_unique g x fun v => h v trivial) trivial
    trivial (fun v _ => by simp)).2 fun w _ x _ hx => by
      have h1 : x = w := by simpa using hx 1 trivial
      subst h1
      exact control_cost x

theorem control_reduced_box : IsTikhonov ((ContinuousLinearMap.id ℝ ℝ).comp
    (atOne.comp (ContinuousLinearMap.mul ℝ ℝ))) (2 - ContinuousLinearMap.id ℝ ℝ (atOne 0)) 1
    (Set.Icc 0 (1 / 2)) 0 (1 / 2) :=
  (isTikhonov_iff_cost (Vh := ⊤) (a := ContinuousLinearMap.mul ℝ ℝ) (y := 1 / 2)
    (fun _ => trivial) (fun g v _ => atOne_solves g v)
    (fun g x _ h => atOne_unique g x fun v => h v trivial) (by norm_num) trivial
    (fun v _ => by simp)).2 <| (controlOptimal_iff one_pos (fun v _ => mul_coercive v) zero_le_one
      (convex_Icc _ _) (by norm_num) trivial control_line_box.state).2 ⟨_, control_line_box⟩

/-- The optimal control with the constraint is the only one. -/
theorem control_line_unique {u y p : ℝ} (h : IsOptimalitySystem (ContinuousLinearMap.mul ℝ ℝ)
    (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ) 0 2 1 (Set.Icc 0 (1 / 2)) 0 ⊤
    u y p) : (u, y, p) = (1 / 2, 1 / 2, -(3 / 2)) := by
  have : CompleteSpace (⊤ : Submodule ℝ ℝ) := FiniteDimensional.completeSpace ℝ _
  exact (existsUnique_optimalControl _ _ _ _ _ _ one_pos (fun v _ => mul_coercive v) one_pos
    ⟨0, by norm_num⟩ (convex_Icc _ _) isClosed_Icc).unique h control_line_box

/-! ### A discrete problem: the plane, with states on the real line -/

/-- The control `u` acts as the load `u (1 + i)`. -/
noncomputable def diagonalLoad : ℝ →L[ℝ] ℂ →L[ℝ] ℝ :=
  (innerSL ℝ).comp (ContinuousLinearMap.toSpanSingleton ℝ (1 + Complex.I))

theorem diagonalLoad_apply (u : ℝ) (v : ℂ) : diagonalLoad u v = u * (v.re + v.im) := by
  change ⟪u • (1 + Complex.I), v⟫_ℝ = _
  simp [Complex.inner]; ring

/-- The real line in the plane. -/
def realLine : Submodule ℝ ℂ := Complex.imLm.ker

theorem mem_realLine {v : ℂ} : v ∈ realLine ↔ v.im = 0 := Iff.rfl

theorem ofReal_mem_realLine (r : ℝ) : (r : ℂ) ∈ realLine := Complex.ofReal_im r

theorem inner_coercive (v : ℂ) : 1 * ‖v‖ ^ 2 ≤ innerSL ℝ v v := by
  rw [one_mul, innerSL_apply_apply, real_inner_self_eq_norm_sq]

theorem inner_ofReal (r : ℝ) (v : ℂ) : ⟪(r : ℂ), v⟫_ℝ = r * v.re := by
  simp [Complex.inner, mul_comm]

theorem inner_target (v : ℂ) : ⟪2 + 2 * Complex.I, v⟫_ℝ = 2 * v.re + 2 * v.im := by
  simp [Complex.inner, mul_comm]

/-- The exact problem: control one, state `1 + i`, adjoint state `-1 - i`. -/
theorem control_exact : IsOptimalitySystem (innerSL ℝ) diagonalLoad (ContinuousLinearMap.id ℝ ℂ) 0
    (2 + 2 * Complex.I) 2 Set.univ 0 ⊤ 1 (1 + Complex.I) (-1 - Complex.I) where
  mem := trivial
  state_mem := trivial
  adjoint_mem := trivial
  state v _ := by rw [diagonalLoad_apply, innerSL_apply_apply]; simp [Complex.inner]
  adjoint v _ := by rw [innerSL_apply_apply]; simp [Complex.inner]; ring
  le w _ := by rw [diagonalLoad_apply]; simp; ring_nf; rfl

/-- The discrete problem: control and state `2 / 3`, adjoint state `-4 / 3`. -/
theorem control_discrete : IsOptimalitySystem (innerSL ℝ) diagonalLoad
    (ContinuousLinearMap.id ℝ ℂ) 0 (2 + 2 * Complex.I) 2 Set.univ 0 realLine (2 / 3)
    ((2 / 3 : ℝ) : ℂ) ((-(4 / 3) : ℝ) : ℂ) where
  mem := trivial
  state_mem := ofReal_mem_realLine _
  adjoint_mem := ofReal_mem_realLine _
  state v hv := by
    rw [diagonalLoad_apply, innerSL_apply_apply, inner_ofReal, mem_realLine.1 hv]; simp
  adjoint v hv := by
    rw [innerSL_apply_apply, real_inner_comm, inner_ofReal, inner_sub_left,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply, inner_ofReal, inner_target,
      mem_realLine.1 hv]
    ring
  le w _ := by rw [diagonalLoad_apply]; simp; ring_nf; rfl

/-- The discrete problem with the only control `1 / 2`. -/
theorem control_single : IsOptimalitySystem (innerSL ℝ) diagonalLoad
    (ContinuousLinearMap.id ℝ ℂ) 0 (2 + 2 * Complex.I) 2 {1 / 2} 0 realLine (1 / 2)
    ((1 / 2 : ℝ) : ℂ) ((-(3 / 2) : ℝ) : ℂ) where
  mem := rfl
  state_mem := ofReal_mem_realLine _
  adjoint_mem := ofReal_mem_realLine _
  state v hv := by
    rw [diagonalLoad_apply, innerSL_apply_apply, inner_ofReal, mem_realLine.1 hv]; simp
  adjoint v hv := by
    rw [innerSL_apply_apply, real_inner_comm, inner_ofReal, inner_sub_left,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply, inner_ofReal, inner_target,
      mem_realLine.1 hv]
    ring
  le w hw := by rw [Set.mem_singleton_iff.1 hw]; simp

/-- The discrete state and adjoint state for the exact control. -/
theorem auxiliary_states : (∀ v ∈ realLine, innerSL ℝ (1 : ℂ) v = (0 : ℂ →L[ℝ] ℝ) v +
      diagonalLoad 1 v) ∧
    (∀ v ∈ realLine, innerSL ℝ v (-1 : ℂ) = ⟪ContinuousLinearMap.id ℝ ℂ 1 - (2 + 2 * Complex.I),
      ContinuousLinearMap.id ℝ ℂ v⟫_ℝ) ∧
    ∀ w, |diagonalLoad w (-1 - Complex.I - -1)| ≤ 1 * ‖w‖ := by
  refine ⟨fun v hv => ?_, fun v hv => ?_, fun w => ?_⟩
  · rw [diagonalLoad_apply, innerSL_apply_apply, mem_realLine.1 hv]; simp [Complex.inner]
  · rw [innerSL_apply_apply]; simp [Complex.inner, mem_realLine.1 hv]; ring
  · rw [diagonalLoad_apply]; simp

theorem one_mem_realLine : (1 : ℂ) ∈ realLine ∧ (-1 : ℂ) ∈ realLine := by
  constructor <;> simp [mem_realLine]

/-- **The errors of the discrete problem**: `1 / 3` both for the control and for the state, with the
bounds `1 / 2` and `1 / (2 √2)`. -/
theorem control_error : ‖(1 : ℝ) - 2 / 3‖ ≤ 1 / 2 ∧
    ‖ContinuousLinearMap.id ℝ ℂ (1 - ((2 / 3 : ℝ) : ℂ))‖ ≤ 1 / (2 * √2) ∧
    ‖ContinuousLinearMap.id ℝ ℂ (1 - ((2 / 3 : ℝ) : ℂ))‖ = 1 / 3 := by
  obtain ⟨h1, h2, h3⟩ := auxiliary_states
  have h := control_exact.error_variational control_discrete one_pos two_pos
    (fun v _ => inner_coercive v) one_mem_realLine.1 one_mem_realLine.2 h1 h2 zero_le_one h3
  refine ⟨h.1, h.2, ?_⟩
  rw [ContinuousLinearMap.id_apply, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real]
  norm_num

/-- With one control only, far from the exact one. -/
theorem control_single_error : 2 * ‖(1 : ℝ) - 1 / 2‖ ^ 2 +
    ‖ContinuousLinearMap.id ℝ ℂ (1 - ((1 / 2 : ℝ) : ℂ))‖ ^ 2 ≤
    1 / 2 + ‖diagonalLoad‖ * ‖ContinuousLinearMap.id ℝ ℂ‖ / 1 *
      ‖ContinuousLinearMap.id ℝ ℂ (1 - ((1 / 2 : ℝ) : ℂ))‖ * (1 / 2) := by
  obtain ⟨h1, h2, h3⟩ := auxiliary_states
  have h := control_exact.error_le control_single one_pos (fun v _ => inner_coercive v)
    one_mem_realLine.1 one_mem_realLine.2 h1 h2 h3 (v := 1 / 2) (wh := 1 / 2) trivial rfl
  refine h.trans (le_of_eq ?_)
  rw [diagonalLoad_apply, diagonalLoad_apply]
  norm_num

theorem control_single_error_sq : 2 * ‖(1 : ℝ) - 1 / 2‖ ^ 2 +
    ‖ContinuousLinearMap.id ℝ ℂ (1 - ((1 / 2 : ℝ) : ℂ))‖ ^ 2 ≤
    3 / 2 + (6 + (‖diagonalLoad‖ * ‖ContinuousLinearMap.id ℝ ℂ‖ / 1) ^ 2) * (1 / 4) := by
  obtain ⟨h1, h2, h3⟩ := auxiliary_states
  have h := control_exact.error_sq_le control_single one_pos two_pos (fun v _ => inner_coercive v)
    one_mem_realLine.1 one_mem_realLine.2 h1 h2 zero_le_one h3 (v := 1 / 2) (wh := 1 / 2) trivial
    rfl
  refine h.trans (le_of_eq ?_)
  rw [diagonalLoad_apply, diagonalLoad_apply]
  norm_num

/-- The estimates hold also for the discrete control taken as a set with one element. -/
theorem control_error_two_thirds {uh : ℝ} {yh ph : ℂ} (h : IsOptimalitySystem (innerSL ℝ)
    diagonalLoad (ContinuousLinearMap.id ℝ ℂ) 0 (2 + 2 * Complex.I) 2 Set.univ 0 realLine uh yh
    ph) :
    2 * ‖(1 : ℝ) - uh‖ ^ 2 + ‖ContinuousLinearMap.id ℝ ℂ (1 - yh)‖ ^ 2 ≤ 3 / 2 := by
  obtain ⟨h1, h2, h3⟩ := auxiliary_states
  have h := control_exact.error_sq_le h one_pos two_pos (fun v _ => inner_coercive v)
    one_mem_realLine.1 one_mem_realLine.2 h1 h2 zero_le_one h3 (v := uh) (wh := 1) trivial trivial
  simpa using h

theorem control_error_uniform {uh : ℝ} {yh ph : ℂ} (h : IsOptimalitySystem (innerSL ℝ)
    diagonalLoad (ContinuousLinearMap.id ℝ ℂ) 0 (2 + 2 * Complex.I) 2 Set.univ 0 realLine uh yh
    ph) :
    2 * ‖(1 : ℝ) - uh‖ ^ 2 + ‖ContinuousLinearMap.id ℝ ℂ (1 - yh)‖ ^ 2 ≤ ‖uh - 1‖ := by
  obtain ⟨h1, h2, h3⟩ := auxiliary_states
  have h := control_exact.error_le h one_pos (fun v _ => inner_coercive v)
    one_mem_realLine.1 one_mem_realLine.2 h1 h2 h3 (v := uh) (wh := 1) trivial trivial
  simpa using h

instance : CompleteSpace realLine := FiniteDimensional.completeSpace ℝ _

/-- The bounds with the best approximations in the real line, one and minus one. -/
theorem control_galerkin : ‖(1 : ℝ) - 2 / 3‖ ≤ ‖diagonalLoad‖ * ‖(innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ)‖ /
      (1 * 2) * (‖-1 - Complex.I - -1‖ + ‖ContinuousLinearMap.id ℝ ℂ‖ ^ 2 / 1 *
        ‖1 + Complex.I - 1‖) ∧
    ‖1 + Complex.I - ((2 / 3 : ℝ) : ℂ)‖ ≤ ‖(innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ)‖ / 1 *
      ‖1 + Complex.I - 1‖ + ‖diagonalLoad‖ / 1 * ‖(1 : ℝ) - 2 / 3‖ :=
  control_galerkin_error control_exact control_discrete one_pos two_pos inner_coercive
    one_mem_realLine.1 one_mem_realLine.2

/-- If the exact state and adjoint state are in the discrete space, there is no error. -/
theorem control_galerkin_exact {uh : ℝ} {yh ph : ℂ} (h : IsOptimalitySystem (innerSL ℝ)
    diagonalLoad (ContinuousLinearMap.id ℝ ℂ) 0 (2 + 2 * Complex.I) 2 Set.univ 0 ⊤ uh yh ph) :
    uh = 1 ∧ yh = 1 + Complex.I := by
  have : CompleteSpace (⊤ : Submodule ℝ ℂ) := FiniteDimensional.completeSpace ℝ _
  have h := control_galerkin_error control_exact h one_pos two_pos inner_coercive
    (x := 1 + Complex.I) (q := -1 - Complex.I) trivial trivial
  have h1 : ‖(1 : ℝ) - uh‖ ≤ 0 := by simpa using h.1
  have h2 : uh = 1 := (sub_eq_zero.1 (norm_le_zero_iff.1 h1)).symm
  refine ⟨h2, ?_⟩
  have h3 := h.2
  rw [h2, sub_self, sub_self, norm_zero, norm_zero, mul_zero, mul_zero, add_zero] at h3
  exact (sub_eq_zero.1 (norm_le_zero_iff.1 h3)).symm

/-- The discrete optimal control is the only one. -/
theorem control_discrete_unique {u : ℝ} {y p : ℂ} (h : IsOptimalitySystem (innerSL ℝ)
    diagonalLoad (ContinuousLinearMap.id ℝ ℂ) 0 (2 + 2 * Complex.I) 2 Set.univ 0 realLine u y p) :
    u = 2 / 3 :=
  congrArg Prod.fst ((existsUnique_optimalControl _ _ _ _ _ _ one_pos (fun v _ => inner_coercive v)
    two_pos Set.univ_nonempty convex_univ isClosed_univ).unique (y₁ := (u, y, p))
    (y₂ := (2 / 3, _, _)) h control_discrete)

/-- The operator that solves the problem on the real line gives the value in one. -/
theorem solution_realLine : ∃ S : (ℂ →L[ℝ] ℝ) →L[ℝ] ℂ,
    ∀ g, S g = ((g 1 : ℝ) : ℂ) := by
  obtain ⟨S, -, -, h, -⟩ := exists_solutionOperator (innerSL ℝ) realLine one_pos
    fun v _ => inner_coercive v
  refine ⟨S, fun g => (h g ((g 1 : ℝ) : ℂ) (ofReal_mem_realLine _) fun v hv => ?_).symm⟩
  have h1 : v = v.re • (1 : ℂ) := by
    apply Complex.ext <;> simp [mem_realLine.1 hv]
  rw [innerSL_apply_apply, inner_ofReal]
  conv_rhs => rw [h1, map_smul, smul_eq_mul, mul_comm]

/-- On the whole plane its norm is at most one. -/
theorem solution_plane : ∃ S : (ℂ →L[ℝ] ℝ) →L[ℝ] ℂ, (∀ g v, ⟪S g, v⟫_ℝ = g v) ∧
    ∀ g, ‖S g‖ ≤ ‖g‖ := by
  have : CompleteSpace (⊤ : Submodule ℝ ℂ) := FiniteDimensional.completeSpace ℝ _
  obtain ⟨S, -, h, -, hn⟩ := exists_solutionOperator (innerSL ℝ) (⊤ : Submodule ℝ ℂ) one_pos
    fun v _ => inner_coercive v
  exact ⟨S, fun g v => h g v trivial, fun g => by simpa using hn g⟩

end NumericalAnalysis.Test
