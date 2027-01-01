/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Variational.VariationalInequality
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Variational inequalities with solutions by hand

On the line: a spring over an obstacle, a block with dry friction, a nonlinear spring. In the plane:
a form that is not symmetric on a half plane. Also cases without solutions, or with too many.
-/

@[expose] public section

namespace NumericalAnalysis.Test

open scoped InnerProductSpace

/-- The form `c u v` on the line. -/
noncomputable def hooke (c : ℝ) (u : ℝ) : ℝ →L[ℝ] ℝ := (c * u) • ContinuousLinearMap.id ℝ ℝ

/-- The load `F v` on the line. -/
noncomputable def load (F : ℝ) : ℝ →L[ℝ] ℝ := F • ContinuousLinearMap.id ℝ ℝ

@[simp] theorem spring_apply (c u v : ℝ) : hooke c u v = c * u * v := rfl
@[simp] theorem load_apply (F v : ℝ) : load F v = F * v := rfl

theorem norm_hookeLoad (F : ℝ) : ‖load F‖ = |F| := by simp [load, norm_smul]

theorem load_sub (F G : ℝ) : load F - load G = load (F - G) := by ext; simp [load]

theorem spring_mono (c v w : ℝ) : c * ‖v - w‖ ^ 2 ≤ (hooke c v - hooke c w) (v - w) := by
  simp only [sub_apply, spring_apply, Real.norm_eq_abs, sq_abs]
  exact le_of_eq (by ring)

theorem spring_lip {c : ℝ} (hc : 0 ≤ c) (v w : ℝ) :
    ‖hooke c v - hooke c w‖ ≤ c * ‖v - w‖ := by
  have : hooke c v - hooke c w = load (c * (v - w)) := by ext; simp [hooke, load]; ring
  rw [this, norm_hookeLoad, abs_mul, abs_of_nonneg hc, Real.norm_eq_abs]

/-- A spring over an obstacle: `max 0 (F / c)`. -/
theorem spring_obstacle {c : ℝ} (hc : 0 < c) (F : ℝ) :
    IsVISolution (hooke c) (load F) (Set.Ici 0) 0 (max 0 (F / c)) := by
  refine ⟨le_max_left _ _, fun v (hv : 0 ≤ v) => ?_⟩
  simp only [load_apply, spring_apply, Pi.zero_apply, add_zero]
  rcases le_total F 0 with h | h
  · rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg h hc.le)]
    nlinarith
  · rw [max_eq_right (by positivity), mul_div_cancel₀ _ hc.ne']

theorem spring_obstacle_zero : IsVISolution (hooke 2) (load (-3)) (Set.Ici 0) 0 0 := by
  have h := spring_obstacle two_pos (-3)
  rwa [max_eq_left (by norm_num)] at h

/-- With the load on the obstacle, zero is the only solution. -/
theorem spring_obstacle_unique {u : ℝ} (hu : IsVISolution (hooke 2) (load (-3)) (Set.Ici 0) 0 u) :
    u = 0 := by
  have h := hu.norm_sub_le spring_obstacle_zero two_pos (spring_mono 2)
  rw [sub_self, norm_zero, zero_div, sub_zero] at h
  exact norm_le_zero_iff.1 h

/-- The constant `1 / α` is reached: two loads on a free spring. -/
theorem spring_stability : ‖(3 / 2 : ℝ) - 1 / 2‖ = ‖load 3 - load 1‖ / 2 := by
  rw [load_sub, norm_hookeLoad]; norm_num

theorem spring_free (F : ℝ) : IsVISolution (hooke 2) (load F) Set.univ 0 (F / 2) :=
  isVISolution_univ_iff.2 fun v => by simp [mul_div_cancel₀]

/-- On the whole line zero does not solve the problem with a load. -/
theorem not_spring_free : ¬ IsVISolution (hooke 2) (load 1) Set.univ 0 0 := fun h => by
  simpa using isVISolution_univ_iff.1 h 1

/-- On an open half line there is no solution: the set has to be closed. -/
theorem not_exists_open : ¬ ∃ u, IsVISolution (hooke 1) (load (-1)) (Set.Ioi 0) 0 u := by
  rintro ⟨u, hu, h⟩
  have hu : 0 < u := hu
  have := h (u / 2) (half_pos hu)
  simp only [load_apply, spring_apply, Pi.zero_apply] at this
  nlinarith

/-- Without coercivity there can be no solution. -/
theorem not_exists_noncoercive : ¬ ∃ u, IsVISolution (hooke 0) (load 1) (Set.Ici 0) 0 u := by
  rintro ⟨u, hu, h⟩
  have := h (u + 1) (by have : 0 ≤ u := hu; change 0 ≤ u + 1; linarith)
  simp at this
  norm_num at this

/-- Without coercivity there can be many solutions. -/
theorem many_noncoercive {u : ℝ} (hu : 0 ≤ u) :
    IsVISolution (hooke 0) (load 0) (Set.Ici 0) 0 u := ⟨hu, fun v _ => by simp⟩

/-! ### Friction -/

/-- A block with dry friction does not move with a small load. -/
theorem friction_stick : IsVISolution (hooke 1) (load (1 / 2)) Set.univ (fun v => |v|) 0 := by
  refine ⟨trivial, fun v _ => ?_⟩
  simp only [load_apply, spring_apply, abs_zero]
  have := le_abs_self v
  have := abs_nonneg v
  linarith

/-- With a larger load it moves, and the friction is subtracted. -/
theorem friction_slip : IsVISolution (hooke 1) (load 3) Set.univ (fun v => |v|) 2 := by
  refine ⟨trivial, fun v _ => ?_⟩
  simp only [load_apply, spring_apply, abs_two]
  have := le_abs_self v
  linarith

theorem isClosed_abs_epigraph : IsClosed {p : ℝ × ℝ | p.1 ∈ Set.univ ∧ |p.1| ≤ p.2} := by
  simpa using isClosed_le (continuous_abs.comp continuous_fst) continuous_snd

/-- Existence with friction, for every load. -/
theorem friction_existsUnique (F : ℝ) :
    ∃! u, IsVISolution (hooke 1) (load F) Set.univ (fun v => |v|) u :=
  existsUnique_isVISolution one_pos (spring_mono 1) (spring_lip zero_le_one) _
    Set.univ_nonempty (convexOn_norm convex_univ) isClosed_abs_epigraph

/-- The block is at the minimum of `u² / 2 - 3 u + |u|`. -/
theorem friction_min (v : ℝ) : (2 : ℝ) * 2 / 2 - 3 * 2 + |(2 : ℝ)| ≤ v * v / 2 - 3 * v + |v| := by
  have h := (isVISolution_iff_isMinOn (f := load 3) (ContinuousLinearMap.mul ℝ ℝ)
    (fun v w => mul_comm v w) mul_self_nonneg (convexOn_norm convex_univ) (u := (2 : ℝ))
    trivial).1 ?_
  · exact h (Set.mem_univ v)
  · convert friction_slip using 1
    ext u
    simp

/-- The other direction: from the minimum to the inequality, on an interval. -/
theorem min_to_inequality : IsVISolution (fun v => ContinuousLinearMap.mul ℝ ℝ v) (load 5)
    (Set.Icc 0 1) 0 1 := by
  refine (isVISolution_iff_isMinOn _ (fun v w => mul_comm v w) mul_self_nonneg
    (convexOn_const 0 (convex_Icc 0 1)) (by simp)).2 fun v hv => ?_
  change (1 : ℝ) * 1 / 2 - 5 * 1 + 0 ≤ v * v / 2 - 5 * v + 0
  nlinarith [hv.1, hv.2]

/-- A concave term is not bounded by a linear one: convexity is needed. -/
theorem not_exists_concave : ¬ ∃ C, ∀ v ∈ Set.univ, -(0 : ℝ) ^ 2 - 1 - C * ‖v - 0‖ ≤ -v ^ 2 := by
  rintro ⟨C, hC⟩
  have h := hC (|C| + 2) trivial
  rw [sub_zero, Real.norm_of_nonneg (by positivity)] at h
  nlinarith [le_abs_self C, abs_nonneg C, mul_nonneg (abs_nonneg C) (abs_nonneg C)]

/-- The constant for the absolute value with a slope: from `|v|`, at the point one. -/
theorem exists_bound_abs : ∃ C, ∀ v ∈ Set.univ, |(1 : ℝ)| - 1 - C * ‖v - 1‖ ≤ |v| :=
  exists_sub_mul_norm_le (convexOn_norm convex_univ) isClosed_abs_epigraph trivial

theorem exists_bound_zero : ∃ C, ∀ v ∈ Set.Ici (0 : ℝ), (0 : ℝ) - 1 - C * ‖v - 2‖ ≤ 0 :=
  exists_sub_mul_norm_le (j := 0) (convexOn_const 0 (convex_Ici 0))
    ((isClosed_Ici.preimage continuous_fst).inter (isClosed_le continuous_const continuous_snd))
    (by norm_num : (2 : ℝ) ∈ Set.Ici 0)

/-! ### Gradient method with projection -/

/-- Steps of length `1 / 4` for the spring with constant two over an obstacle with load `-1`, from
one: `1, 1/4, 0, 0, …`. -/
theorem projection_steps : IsVISolution (fun v => (4 : ℝ) • innerSL ℝ v)
      ((4 : ℝ) • innerSL ℝ (1 : ℝ) - hooke 2 1 + load (-1)) (Set.Ici 0) 0 (1 / 4) ∧
    IsVISolution (fun v => (4 : ℝ) • innerSL ℝ v)
      ((4 : ℝ) • innerSL ℝ (1 / 4 : ℝ) - hooke 2 (1 / 4) + load (-1)) (Set.Ici 0) 0 0 := by
  constructor
  · refine ⟨by norm_num, fun v _ => le_of_eq ?_⟩
    simp; ring
  · refine ⟨by simp, fun v (hv : 0 ≤ v) => ?_⟩
    simp; linarith

/-- The factor of these steps is `1 / 2`. -/
theorem projection_factor : √(1 - 2 * 2 / 4 + (2 / 4) ^ 2) = (1 / 2 : ℝ) := by
  rw [show (1 : ℝ) - 2 * 2 / 4 + (2 / 4) ^ 2 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem projection_contracts : ‖(1 / 4 : ℝ) - 0‖ ≤ 1 / 2 * ‖(1 : ℝ) - 1 / 4‖ := by
  have h := projection_steps.1.step_sub_le four_pos (spring_mono 2) (spring_lip zero_le_two)
    projection_steps.2
  rwa [projection_factor] at h

/-- On a free spring the error is exactly halved at every step: the factor is reached. -/
theorem free_iteration (n : ℕ) :
    ‖(1 / 2 : ℝ) ^ n - 0‖ ≤ √(1 - 2 * 2 / 4 + (2 / 4) ^ 2) ^ n * ‖(1 / 2 : ℝ) ^ 0 - 0‖ ∧
    ‖(1 / 2 : ℝ) ^ n - 0‖ = (1 / 2) ^ n := by
  refine ⟨IsVISolution.iterate_error (x := fun n => (1 / 2 : ℝ) ^ n) (f := load 0)
    (K := Set.univ) (j := 0) (by simpa using spring_free 0) four_pos (spring_mono 2)
    (spring_lip zero_le_two) (fun n => ?_) n, by rw [sub_zero, Real.norm_of_nonneg (by positivity)]⟩
  refine isVISolution_univ_iff.2 fun v => ?_
  simp [pow_succ]; ring

/-- The iteration over the obstacle, with the step that solves the problem at once. -/
theorem obstacle_iteration (n : ℕ) :
    ‖(if n = 0 then (5 : ℝ) else 0) - 0‖ ≤ √(1 - 2 * 2 / 2 + (2 / 2) ^ 2) ^ n * ‖(5 : ℝ) - 0‖ := by
  have h := IsVISolution.iterate_error (x := fun n => if n = 0 then (5 : ℝ) else 0)
    (f := load (-3)) (K := Set.Ici 0) (j := 0) (c := 2) (u := 0)
    spring_obstacle_zero two_pos (spring_mono 2) (spring_lip zero_le_two)
    (fun n => ⟨by simp, fun v (hv : 0 ≤ v) => ?_⟩) n
  · simpa using h
  · have : ∀ x : ℝ, ((2 : ℝ) • innerSL ℝ x - hooke 2 x + load (-3)) = load (-3) := fun x => by
      ext; simp
    rw [this]
    simp; linarith

/-- The solution over the obstacle is a fixed point of every step. -/
theorem obstacle_fixed (c : ℝ) : IsVISolution (fun v => c • innerSL ℝ v)
    (c • innerSL ℝ (0 : ℝ) - hooke 2 0 + load (-3)) (Set.Ici 0) 0 0 :=
  isVISolution_step_iff.2 spring_obstacle_zero

/-- And one is not. -/
theorem not_obstacle_fixed : ¬ IsVISolution (fun v => (4 : ℝ) • innerSL ℝ v)
    ((4 : ℝ) • innerSL ℝ (1 : ℝ) - hooke 2 1 + load (-3)) (Set.Ici 0) 0 1 := fun h => by
  have := spring_obstacle_unique (isVISolution_step_iff.1 h)
  norm_num at this

/-- The proximal point of the absolute value: soft thresholding. -/
theorem prox_abs : ∃ z, IsVISolution (fun v => (1 : ℝ) • innerSL ℝ v) ((1 : ℝ) • innerSL ℝ (3 : ℝ))
    Set.univ (fun v => |v|) z ∧ z = 2 := by
  obtain ⟨z, hz⟩ := exists_isVISolution_inner one_pos (3 : ℝ) Set.univ_nonempty
    (convexOn_norm convex_univ) isClosed_abs_epigraph
  refine ⟨z, hz, ?_⟩
  have h1 : IsVISolution (hooke 1) (load 3) Set.univ (fun v => |v|) z := by
    convert hz using 1
    · ext; simp [mul_comm]
    · ext; simp
  have h2 := h1.norm_sub_le friction_slip one_pos (spring_mono 1)
  rw [sub_self, norm_zero, zero_div] at h2
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h2)

/-- The projection on a closed convex set is the proximal point of zero. -/
theorem prox_projection {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {K : Set V} (hK : K.Nonempty) (hconv : Convex ℝ K) (hclosed : IsClosed K) (w : V) :
    ∃ z ∈ K, ∀ v ∈ K, ⟪w - z, v - z⟫_ℝ ≤ 0 := by
  obtain ⟨z, hz⟩ := exists_isVISolution_inner one_pos w hK (j := 0) (convexOn_const 0 hconv)
    ((hclosed.preimage continuous_fst).inter (isClosed_le continuous_const continuous_snd))
  refine ⟨z, hz.mem, fun v hv => ?_⟩
  have := hz.le v hv
  simp only [one_smul, innerSL_apply_apply, Pi.zero_apply, add_zero] at this
  rw [inner_sub_left]; linarith

/-! ### Other sets and other terms: Falk's estimate -/

/-- An obstacle lower by `δ`: the solution follows it. -/
theorem spring_lower {δ : ℝ} (h : δ ≤ 1) :
    IsVISolution (hooke 1) (load (-1)) (Set.Ici (-δ)) 0 (-δ) := by
  refine ⟨Set.self_mem_Ici, fun v (hv : -δ ≤ v) => ?_⟩
  simp only [load_apply, spring_apply, Pi.zero_apply]
  nlinarith

/-- The error is `δ`, and the estimate gives `δ ^ 2 ≤ δ`. -/
theorem falk_outside {δ : ℝ} (hδ : 0 ≤ δ) (h1 : δ ≤ 1) :
    1 * ‖0 - -δ‖ ^ 2 ≤ 1 * ‖0 - -δ‖ * ‖(0 : ℝ) - 0‖ + ((hooke 1 0 - load (-1)) (0 - 0) + 0 - 0) +
      ((hooke 1 0 - load (-1)) (0 - -δ) + 0 - 0) := by
  have hu : IsVISolution (hooke 1) (load (-1)) (Set.Ici 0) 0 0 := by
    have h := spring_obstacle one_pos (-1)
    rwa [max_eq_left (by norm_num)] at h
  exact hu.falk (spring_lower h1) (spring_mono 1) (spring_lip zero_le_one) (v := 0) (vh := 0)
    Set.self_mem_Ici (by simpa using hδ)

/-- A smaller set: the exact solution is zero, the other one is one. -/
theorem falk_inside : ‖(0 : ℝ) - 1‖ ^ 2 ≤ (1 / 1) ^ 2 * ‖(0 : ℝ) - 1‖ ^ 2 + 2 / 1 *
    ((hooke 1 0 - load (-1)) (1 - 0) + 0 - 0 + ((hooke 1 0 - load (-1)) (1 - 1) + 0 - 0)) := by
  have hu : IsVISolution (hooke 1) (load (-1)) (Set.Ici 0) 0 0 := by
    have h := spring_obstacle one_pos (-1)
    rwa [max_eq_left (by norm_num)] at h
  have huh : IsVISolution (hooke 1) (load (-1)) (Set.Ici 1) 0 1 := by
    refine ⟨Set.self_mem_Ici, fun v (hv : 1 ≤ v) => ?_⟩
    simp only [load_apply, spring_apply, Pi.zero_apply]
    linarith
  exact hu.falk_sq huh one_pos (spring_mono 1) (spring_lip zero_le_one) (v := 1) (vh := 1)
    (by simp) Set.self_mem_Ici

/-- **Falk's estimate contains Céa's lemma**, without constraints and on a subspace. -/
theorem falk_cea {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (a : V →L[ℝ] V →L[ℝ] ℝ)
    (f : V →L[ℝ] ℝ) (Vh : Submodule ℝ V) {u uh vh : V} {α : ℝ} (hα : 0 < α)
    (hcoer : ∀ v, α * ‖v‖ ^ 2 ≤ a v v) (hu : ∀ v, a u v = f v) (huh : uh ∈ Vh)
    (h : ∀ v ∈ Vh, a uh v = f v) (hvh : vh ∈ Vh) : ‖u - uh‖ ^ 2 ≤ (‖a‖ / α) ^ 2 * ‖u - vh‖ ^ 2 := by
  have h1 : IsVISolution (fun v => a v) f Vh 0 uh :=
    ⟨huh, fun v hv => by simp [h _ (Vh.sub_mem hv huh)]⟩
  have := (isVISolution_univ_iff.2 hu).falk_sq h1 hα (fun v w => by rw [← map_sub]; exact hcoer _)
    (fun v w => by rw [← map_sub]; exact a.le_opNorm _) (v := uh) trivial hvh
  simpa [hu] using this

/-! ### Bilinear forms and nonlinear operators -/

/-- A form on the plane that is not symmetric: the product with `1 + i`. -/
noncomputable def turning : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  (innerSL ℝ).comp (ContinuousLinearMap.mul ℝ ℂ (1 + Complex.I))

theorem turning_apply (u v : ℂ) :
    turning u v = (u.re - u.im) * v.re + (u.re + u.im) * v.im := by
  change ⟪(1 + Complex.I) * u, v⟫_ℝ = _
  simp [Complex.inner]; ring

theorem turning_coercive (v : ℂ) : 1 * ‖v‖ ^ 2 ≤ turning v v := by
  rw [turning_apply, one_mul, Complex.sq_norm, Complex.normSq_apply]
  exact le_of_eq (by ring)

theorem turning_not_symm : turning 1 Complex.I ≠ turning Complex.I 1 := by
  norm_num [turning_apply]

/-- On the half plane `0 ≤ re z`, with load `-3 + 2 i`, the solution touches the boundary. -/
theorem turning_contact {u : ℂ} (hu : 0 ≤ u.re)
    (h : ∀ v : ℂ, 0 ≤ v.re → innerSL ℝ (-3 + 2 * Complex.I) (v - u) ≤ turning u (v - u)) :
    u = 2 * Complex.I := by
  refine (lions_stampacchia turning (innerSL ℝ (-3 + 2 * Complex.I)) one_pos turning_coercive
    (K := {z | 0 ≤ z.re}) ⟨0, by simp⟩ (convex_halfSpace_re_ge 0)
    (isClosed_le continuous_const Complex.continuous_re)).unique ⟨hu, h⟩ ⟨by simp, fun v hv => ?_⟩
  have hv : 0 ≤ v.re := hv
  rw [turning_apply, innerSL_apply_apply]
  simp [Complex.inner]
  linarith

/-- With load `-1 + 2 i` the projection of the load touches the boundary, the solution does not. -/
theorem turning_free {u : ℂ} (hu : 0 ≤ u.re)
    (h : ∀ v : ℂ, 0 ≤ v.re → innerSL ℝ (-1 + 2 * Complex.I) (v - u) ≤ turning u (v - u)) :
    u = 1 / 2 + 3 / 2 * Complex.I := by
  refine (lions_stampacchia turning (innerSL ℝ (-1 + 2 * Complex.I)) one_pos turning_coercive
    (K := {z | 0 ≤ z.re}) ⟨0, by simp⟩ (convex_halfSpace_re_ge 0)
    (isClosed_le continuous_const Complex.continuous_re)).unique ⟨hu, h⟩ ⟨by simp, fun v hv => ?_⟩
  rw [turning_apply, innerSL_apply_apply]
  refine le_of_eq ?_
  simp [Complex.inner]
  ring

/-- A nonlinear equation: `2 u + sin u = F` has exactly one solution for every `F`. -/
theorem existsUnique_two_mul_add_sin (F : ℝ) : ∃! u : ℝ, 2 * u + Real.sin u = F := by
  have hs : ∀ v w : ℝ, |Real.sin v - Real.sin w| ≤ |v - w| := fun v w => by
    simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul v w
  have h := existsUnique_strongMonotone (V := ℝ) (A := fun u => load (2 * u + Real.sin u)) (α := 1)
    (L := 3) one_pos (fun v w => ?_) (fun v w => ?_) (load F)
  · refine (existsUnique_congr fun u => ⟨fun h => by simpa using h 1, fun h v => by
      rw [load_apply, h, load_apply]⟩).1 h
  · rw [load_sub, load_apply, Real.norm_eq_abs, sq_abs]
    have h1 := hs v w
    have h2 : -(|v - w| * |v - w|) ≤ (Real.sin v - Real.sin w) * (v - w) := by
      have h3 := neg_abs_le ((Real.sin v - Real.sin w) * (v - w))
      rw [abs_mul] at h3
      nlinarith [abs_nonneg (v - w)]
    rw [abs_mul_abs_self] at h2
    nlinarith
  · rw [load_sub, norm_hookeLoad, Real.norm_eq_abs]
    have h1 := hs v w
    calc |2 * v + Real.sin v - (2 * w + Real.sin w)|
        = |2 * (v - w) + (Real.sin v - Real.sin w)| := by ring_nf
      _ ≤ |2 * (v - w)| + |Real.sin v - Real.sin w| := abs_add_le _ _
      _ ≤ 3 * |v - w| := by rw [abs_mul, abs_two]; linarith

/-- The linear case: the lemma of Lax and Milgram. -/
theorem existsUnique_turning (f : ℂ →L[ℝ] ℝ) : ∃! u, ∀ v, turning u v = f v :=
  existsUnique_strongMonotone one_pos (fun v w => by rw [← map_sub]; exact turning_coercive _)
    (fun v w => by rw [← map_sub]; exact turning.le_opNorm _) f

/-! ### Penalty -/

theorem proj_Ici (x : ℝ) :
    max x 0 ∈ Set.Ici (0 : ℝ) ∧ ∀ c ∈ Set.Ici (0 : ℝ), ⟪x - max x 0, c - max x 0⟫_ℝ ≤ 0 := by
  refine ⟨le_max_right _ _, fun c (hc : 0 ≤ c) => ?_⟩
  rcases le_total x 0 with h | h
  · rw [max_eq_right h]; simp; nlinarith
  · rw [max_eq_left h]; simp

theorem proj_zero (x : ℝ) : (0 : ℝ) ∈ ({0} : Set ℝ) ∧ ∀ c ∈ ({0} : Set ℝ), ⟪x - 0, c - 0⟫_ℝ ≤ 0 :=
  ⟨rfl, fun c hc => by rw [Set.mem_singleton_iff.1 hc]; simp⟩

/-- The parts outside the half line of `-2` and of `1`. -/
theorem outside_part : ‖((-2 : ℝ) - max (-2) 0) - (1 - max 1 0)‖ ^ 2 ≤
    ⟪((-2 : ℝ) - max (-2) 0) - (1 - max 1 0), -2 - 1⟫_ℝ := sq_norm_sub_proj_le proj_Ici (-2) 1

/-- Equality for two points outside. -/
theorem outside_part_eq : ‖((-2 : ℝ) - max (-2) 0) - (-1 - max (-1) 0)‖ ^ 2 ≤
      ⟪((-2 : ℝ) - max (-2) 0) - (-1 - max (-1) 0), -2 - -1⟫_ℝ ∧
    ‖((-2 : ℝ) - max (-2) 0) - (-1 - max (-1) 0)‖ ^ 2 = 1 :=
  ⟨sq_norm_sub_proj_le proj_Ici (-2) (-1), by norm_num⟩

/-- With penalty the spring goes into the obstacle by `ε / (1 + ε)`. -/
theorem penalty_value {ε u : ℝ} (hε : 0 < ε)
    (hu : ∀ v, hooke 1 u v + ε⁻¹ * ⟪ContinuousLinearMap.id ℝ ℝ u -
      max (ContinuousLinearMap.id ℝ ℝ u) 0, ContinuousLinearMap.id ℝ ℝ v⟫_ℝ = load (-1) v) :
    u = -(ε / (1 + ε)) := by
  refine (existsUnique_penalty one_pos (spring_mono 1) (spring_lip zero_le_one) (load (-1))
    (ContinuousLinearMap.id ℝ ℝ) proj_Ici hε).unique hu fun v => ?_
  have h : -(ε / (1 + ε)) ≤ 0 := neg_nonpos.2 (by positivity)
  simp only [ContinuousLinearMap.id_apply, max_eq_right h]
  simp
  field_simp
  ring

/-- The error for this spring, and how much it violates the constraint. -/
theorem penalty_spring {ε : ℝ} (hε : 0 < ε) :
    ε / (1 + ε) ≤ √(ε / 4) ∧ ε / (1 + ε) ≤ ε := by
  obtain ⟨u, hu, -⟩ := existsUnique_penalty one_pos (spring_mono 1) (spring_lip zero_le_one)
    (load (-1)) (ContinuousLinearMap.id ℝ ℝ) proj_Ici hε
  have h := penalty_error (u := 0) (l := (1 : ℝ)) one_pos hε (spring_mono 1) proj_Ici
    (by simp) (fun v => by simp) (fun c (hc : 0 ≤ c) => by simpa using hc) hu
  have h0 : 0 < ε / (1 + ε) := by positivity
  rw [penalty_value hε hu] at h
  rw [zero_sub, neg_neg, Real.norm_of_nonneg h0.le, norm_one, mul_one, mul_one,
    mul_one, ContinuousLinearMap.id_apply, max_eq_right (neg_nonpos.2 h0.le), sub_zero, norm_neg,
    Real.norm_of_nonneg h0.le] at h
  exact h

/-- **The constant of the penalty is reached**: a spring tied to zero, with `ε = 1`. -/
theorem penalty_sharp : ‖(0 : ℝ) - 1 / 2‖ ≤ √(1 / (4 * 1)) * ‖(-1 : ℝ)‖ ∧
    ‖(0 : ℝ) - 1 / 2‖ = √(1 / (4 * 1)) * ‖(-1 : ℝ)‖ := by
  have h := penalty_error (u := 0) (uε := 1 / 2) (l := (-1 : ℝ)) (ε := 1) (f := load 1)
    (T := ContinuousLinearMap.id ℝ ℝ) one_pos one_pos (spring_mono 1) proj_zero (by simp)
    (fun v => by simp) (fun c hc => by rw [Set.mem_singleton_iff.1 hc]; simp)
    (fun v => by simp; ring)
  refine ⟨h.1, ?_⟩
  rw [show (1 : ℝ) / (4 * 1) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

end NumericalAnalysis.Test
