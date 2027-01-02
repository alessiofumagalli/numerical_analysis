/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.LinearAlgebra.Matrix.ProjectedSOR
public import NumericalAnalysisTest.Inequalities

/-!
# Obstacle problems and relaxation with projection, with numbers

A string with two nodes over an obstacle, and the spring of `Inequalities`.
-/

@[expose] public section

open Matrix Finset

namespace NumericalAnalysis.Test

/-! ### A spring: the iteration with the constant three in place of two -/

/-- Three times the product and two times the product. -/
theorem hooke_forms (z w : ℝ) :
    4 * ‖z‖ ^ 2 = 2 * ((3 : ℝ) • ContinuousLinearMap.mul ℝ ℝ) z z -
      ((2 : ℝ) • ContinuousLinearMap.mul ℝ ℝ) z z ∧
    2 * ‖z‖ ^ 2 = ((2 : ℝ) • ContinuousLinearMap.mul ℝ ℝ) z z ∧
    ((2 : ℝ) • ContinuousLinearMap.mul ℝ ℝ) z w - ((3 : ℝ) • ContinuousLinearMap.mul ℝ ℝ) z w ≤
      1 * ‖z‖ * ‖w‖ := by
  simp only [smul_apply, ContinuousLinearMap.mul_apply', smul_eq_mul, Real.norm_eq_abs, sq_abs]
  refine ⟨by ring, by ring, ?_⟩
  rw [one_mul, ← abs_mul]
  linarith [neg_abs_le (z * w)]

theorem spring_form_symm (z w : ℝ) : ((2 : ℝ) • ContinuousLinearMap.mul ℝ ℝ) z w =
    ((2 : ℝ) • ContinuousLinearMap.mul ℝ ℝ) w z := by
  simp [mul_comm]

/-- Without constraints every step multiplies by `1 / 3`. -/
theorem spring_third (x : ℝ) : IsVISolution (fun v => ((3 : ℝ) • ContinuousLinearMap.mul ℝ ℝ) v)
    (((3 : ℝ) • ContinuousLinearMap.mul ℝ ℝ) x - ((2 : ℝ) • ContinuousLinearMap.mul ℝ ℝ) x +
      load 0) Set.univ 0 (x / 3) :=
  isVISolution_univ_iff.mpr fun v => by simp; ring

theorem spring_rest : IsVISolution (fun v => ((2 : ℝ) • ContinuousLinearMap.mul ℝ ℝ) v) (load 0)
    Set.univ 0 0 := isVISolution_univ_iff.mpr fun v => by simp

/-- The factor `1 / 9` for the energy is the exact one. -/
theorem spring_iterate (n : ℕ) : 2 / 2 * ‖(1 / 3 : ℝ) ^ n - 0‖ ^ 2 ≤ (1 / 9) ^ n ∧
    2 / 2 * ‖(1 / 3 : ℝ) ^ n - 0‖ ^ 2 = (1 / 9) ^ n := by
  have h := spring_rest.splitting_iterate (x := fun n => (1 / 3 : ℝ) ^ n) (m := 2) (δ := 4)
    (Γ := 1) trivial (fun n => by
      have := spring_third ((1 / 3) ^ n)
      rwa [show (1 / 3 : ℝ) ^ n / 3 = (1 / 3) ^ (n + 1) by ring] at this)
    spring_form_symm two_pos (fun z => (hooke_forms z z).2.1.le) four_pos
    (fun z => (hooke_forms z z).1.le) (fun z w => (hooke_forms z w).2.2) n
  refine ⟨h.trans (le_of_eq ?_), ?_⟩
  · norm_num [energy]
  · rw [sub_zero, norm_pow, ← pow_mul, mul_comm n, pow_mul]
    norm_num

/-- The a posteriori bound is an equality from one to `1 / 3`. -/
theorem spring_posteriori : 2 * ‖(1 / 3 : ℝ) - 0‖ ≤ 1 * ‖(1 / 3 : ℝ) - 1‖ ∧
    2 * ‖(1 / 3 : ℝ) - 0‖ = 1 * ‖(1 / 3 : ℝ) - 1‖ := by
  refine ⟨(spring_third 1).splitting_mul_norm_sub_le spring_rest
    (fun z => (hooke_forms z z).2.1.le) (fun z w => (hooke_forms z w).2.2) zero_le_one, ?_⟩
  norm_num [Real.norm_eq_abs, abs_of_neg]

/-- With dry friction the solution for the load three is one. -/
theorem friction_rest : IsVISolution (fun v => ((2 : ℝ) • ContinuousLinearMap.mul ℝ ℝ) v) (load 3)
    Set.univ (fun v => |v|) 1 :=
  ⟨trivial, fun v _ => by simp; linarith [le_abs_self v]⟩

/-- One step from zero gives `2 / 3`, a soft threshold. -/
theorem friction_step : IsVISolution (fun v => ((3 : ℝ) • ContinuousLinearMap.mul ℝ ℝ) v)
    (((3 : ℝ) • ContinuousLinearMap.mul ℝ ℝ) 0 - ((2 : ℝ) • ContinuousLinearMap.mul ℝ ℝ) 0 +
      load 3) Set.univ (fun v => |v|) (2 / 3) :=
  ⟨trivial, fun v _ => by
    simp [abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)]; linarith [le_abs_self v]⟩

/-- The distance of the energy from the minimum goes from `1` to `1 / 9`, also with friction. -/
theorem friction_energy :
    energy ((2 : ℝ) • ContinuousLinearMap.mul ℝ ℝ) (load 3) (2 / 3) + |2 / 3| - (-1) = 1 / 9 ∧
      energy ((2 : ℝ) • ContinuousLinearMap.mul ℝ ℝ) (load 3) (2 / 3) + |2 / 3| - (-1) ≤
        1 ^ 2 / (1 ^ 2 + 4 * 2) * (0 - -1) := by
  have h := friction_step.splitting_energy_sub_le friction_rest (m := 2) (δ := 4) (Γ := 1) trivial
    spring_form_symm two_pos (fun z => (hooke_forms z z).2.1.le) four_pos
    (fun z => (hooke_forms z z).1.le) (fun z w => (hooke_forms z w).2.2)
  have h1 : |(2 / 3 : ℝ)| = 2 / 3 := abs_of_pos (by norm_num)
  refine ⟨by norm_num [energy, h1], ?_⟩
  norm_num [energy, h1] at h ⊢

theorem friction_posteriori : 2 * ‖(2 / 3 : ℝ) - 1‖ ≤ 1 * ‖(2 / 3 : ℝ) - 0‖ :=
  friction_step.splitting_mul_norm_sub_le friction_rest (fun z => (hooke_forms z z).2.1.le)
    (fun z w => (hooke_forms z w).2.2) zero_le_one

/-- The minimum of `v ^ 2 - 3 v + |v|` is in one, with the distance. -/
theorem friction_minimum (v : ℝ) : -1 + (v - 1) ^ 2 ≤ v ^ 2 - 3 * v + |v| := by
  have h := friction_rest.energy_add_le spring_form_symm (v := v) trivial
  simp [energy] at h
  linarith

/-- With the load on the obstacle one step from one is enough. -/
theorem spring_contact (n : ℕ) : 2 / 2 * ‖(if n = 0 then (1 : ℝ) else 0) - 0‖ ^ 2 ≤
    (1 / 9) ^ n * 4 := by
  have h := IsVISolution.splitting_iterate (a := (2 : ℝ) • ContinuousLinearMap.mul ℝ ℝ)
    (p := (3 : ℝ) • ContinuousLinearMap.mul ℝ ℝ) (f := load (-3)) (K := Set.Ici 0) (j := 0)
    (x := fun n => if n = 0 then (1 : ℝ) else 0) (s := 0) (m := 2) (δ := 4) (Γ := 1)
    ⟨Set.self_mem_Ici, fun v (hv : 0 ≤ v) => by simp; linarith⟩ (by simp)
    (fun n => ⟨by simp, fun v (hv : 0 ≤ v) => by
      rcases n with - | n
      · simp; linarith
      · simp; linarith⟩)
    spring_form_symm two_pos (fun z => (hooke_forms z z).2.1.le) four_pos
    (fun z => (hooke_forms z z).1.le) (fun z w => (hooke_forms z w).2.2) n
  refine h.trans (le_of_eq ?_)
  norm_num [energy]

/-! ### Splittings without constraints -/

open scoped InnerProductSpace in
/-- On the line with `P = 2`: the error is halved and the energy is divided by four. -/
theorem splitting_line (e : ℝ) : (e - e / 2) * (e - e / 2) ≤ (1 - 3 * 1 / 2 ^ 2) * (e * e) ∧
    (e - e / 2) * (e - e / 2) = (1 - 3 * 1 / 2 ^ 2) * (e * e) := by
  refine ⟨?_, by ring⟩
  have h := splitting_energy_le (A := (LinearMap.id : ℝ →ₗ[ℝ] ℝ))
    (P := (2 : ℝ) • LinearMap.id) (m := 1) (δ := 3) (Γ := 2) (fun _ _ => rfl) one_pos zero_le_three
    two_pos (fun x => by simp [sq]) (fun z => by simp [sq]; linarith)
    (fun z => by simp) (e := e) (z := e / 2) (by simp; ring)
  simp only [LinearMap.id_apply, RCLike.inner_apply, conj_trivial] at h
  exact h

/-- In the plane with `P = 1 + i`, not symmetric: the factor is `1 / 2`. -/
theorem splitting_rotation (e : ℂ) : ‖e - e / (1 + Complex.I)‖ ^ 2 ≤ 1 / 2 * ‖e‖ ^ 2 := by
  have h0 : (1 + Complex.I) ≠ 0 := fun h => by simpa using congrArg Complex.re h
  have hP : ‖1 + Complex.I‖ = √2 := by
    rw [Complex.norm_def, Complex.normSq_apply]; norm_num
  have h := splitting_energy_le (A := (LinearMap.id : ℂ →ₗ[ℝ] ℂ))
    (P := LinearMap.mulLeft ℝ (1 + Complex.I)) (m := 1) (δ := 1) (Γ := √2) (fun _ _ => rfl) one_pos
    zero_le_one (by positivity) (fun x => by simp) (fun z => le_of_eq (by
      rw [LinearMap.mulLeft_apply, LinearMap.id_apply, real_inner_self_eq_norm_sq,
        Complex.inner, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp
      ring))
    (fun z => by rw [LinearMap.mulLeft_apply, norm_mul, hP]) (e := e) (z := e / (1 + Complex.I))
    (by rw [LinearMap.mulLeft_apply, LinearMap.id_apply, mul_div_cancel₀ _ h0])
  rw [LinearMap.id_apply, LinearMap.id_apply, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, Real.sq_sqrt zero_le_two] at h
  exact h.trans (le_of_eq (by norm_num))

/-! ### A string with two nodes -/

/-- The string is an M-matrix. -/
theorem isMMatrix_string : IsMMatrix (!![2, -1; -1, 2] : Matrix (Fin 2) (Fin 2) ℝ) :=
  isMMatrix_of_diagDominant (fun i => by
    fin_cases i
    · rw [show univ.erase (⟨0, by decide⟩ : Fin 2) = {1} by decide]; norm_num
    · rw [show univ.erase (⟨1, by decide⟩ : Fin 2) = {0} by decide]; norm_num)
    (fun i => by fin_cases i <;> norm_num) fun i j hij => by
      fin_cases i <;> fin_cases j <;> simp_all

theorem string_mulVec (x y : ℝ) : !![2, -1; -1, 2] *ᵥ ![x, y] = ![2 * x - y, 2 * y - x] := by
  ext i; fin_cases i <;> simp <;> ring

/-- A pin under the first node: the second one is free. -/
theorem string_pin {h : ℝ} (hh : 0 ≤ h) :
    IsComplementary !![2, -1; -1, 2] ![0, 0] ![h, 0] ![h, h / 2] where
  obstacle_le i := by
    fin_cases i
    · exact le_rfl
    · exact div_nonneg hh zero_le_two
  load_le i := by rw [string_mulVec]; fin_cases i <;> simp <;> linarith
  eq_or_eq i := by
    rw [string_mulVec]
    fin_cases i
    · exact Or.inr (by simp)
    · exact Or.inl (by simp; ring)

/-- The load on a table: everything is in contact. -/
theorem string_table : IsComplementary !![2, -1; -1, 2] ![-1, -1] ![0, 0] ![0, 0] where
  obstacle_le := le_rfl
  load_le i := by rw [string_mulVec]; fin_cases i <;> simp
  eq_or_eq i := Or.inr rfl

/-- Far from the obstacle the solution is that of the linear system. -/
theorem string_far {F : ℝ} (hF : 0 ≤ F) :
    IsComplementary !![2, -1; -1, 2] ![F, F] ![0, 0] ![F, F] where
  obstacle_le i := by fin_cases i <;> simp [hF]
  load_le i := by rw [string_mulVec]; fin_cases i <;> simp <;> linarith
  eq_or_eq i := Or.inl (by rw [string_mulVec]; fin_cases i <;> simp <;> ring)

/-- The height zero in the second node is not a solution: the residual is negative. -/
theorem not_string_pin : ¬ IsComplementary !![2, -1; -1, 2] ![0, 0] ![1, 0] ![1, 0] := fun h => by
  have := h.load_le 1
  rw [string_mulVec] at this
  norm_num at this

theorem string_pin_inequality (v : Fin 2 → ℝ) (hv : ![1, 0] ≤ v) :
    0 ≤ (!![2, -1; -1, 2] *ᵥ ![1, 1 / 2] - ![0, 0]) ⬝ᵥ (v - ![1, 1 / 2]) :=
  (isComplementary_iff.mp (string_pin zero_le_one)).2 v hv

/-- One unknown from the inequality to the complementarity. -/
theorem single_complementary : IsComplementary !![(2 : ℝ)] ![-3] ![1] ![1] :=
  isComplementary_iff.mpr ⟨le_rfl, fun v hv => by
    have := hv 0
    simp [vecHead] at this ⊢
    linarith⟩

theorem string_pin_le {w : Fin 2 → ℝ} (hw : ![1, 0] ≤ w) (h : ![0, 0] ≤ !![2, -1; -1, 2] *ᵥ w) :
    1 / 2 ≤ w 1 := by
  simpa using (string_pin zero_le_one).le_of_supersolution isMMatrix_string hw h 1

/-- Higher pin, higher string. -/
theorem string_pin_mono : (![1, 1 / 2] : Fin 2 → ℝ) ≤ ![2, 2 / 2] :=
  (string_pin zero_le_one).le_of_supersolution isMMatrix_string (fun i => by
    fin_cases i <;> norm_num) (string_pin zero_le_two).load_le

/-- With positive entries outside the diagonal the comparison is false. -/
theorem not_le_of_supersolution :
    IsComplementary !![2, 1; 1, 2] ![1, 1] ![0, 0] ![1 / 3, 1 / 3] ∧
      (![0, 0] : Fin 2 → ℝ) ≤ ![0, 1] ∧ ![1, 1] ≤ !![2, 1; 1, 2] *ᵥ (![0, 1] : Fin 2 → ℝ) ∧
        ¬ (![1 / 3, 1 / 3] : Fin 2 → ℝ) ≤ ![0, 1] := by
  refine ⟨⟨fun i => ?_, fun i => ?_, fun i => Or.inl ?_⟩, fun i => ?_, fun i => ?_, fun h => ?_⟩
  · fin_cases i <;> norm_num
  · fin_cases i <;> norm_num
  · fin_cases i <;> norm_num
  · fin_cases i <;> norm_num
  · fin_cases i <;> norm_num
  · have := h 0
    norm_num at this

theorem string_pin_unique {u : Fin 2 → ℝ}
    (h : IsComplementary !![2, -1; -1, 2] ![0, 0] ![1, 0] u) : u 1 = 1 / 2 := by
  rw [h.eq isMMatrix_string (string_pin zero_le_one)]
  simp

theorem string_table_unique {u : Fin 2 → ℝ}
    (h : IsComplementary !![2, -1; -1, 2] ![-1, -1] ![0, 0] u) : u = 0 := by
  rw [h.eq isMMatrix_string string_table]
  ext i; fin_cases i <;> rfl

/-- With the zero matrix every vector above the obstacle is a solution. -/
theorem zero_complementary (u : Fin 2 → ℝ) (hu : 0 ≤ u) : IsComplementary 0 0 0 u :=
  ⟨hu, by simp, fun i => Or.inl (by simp)⟩

theorem string_rows (i : Fin 2) : 0 ≤ ∑ j, (!![2, -1; -1, 2] : Matrix (Fin 2) (Fin 2) ℝ) i j := by
  fin_cases i <;> norm_num [Fin.sum_univ_two]

theorem string_one (i : Fin 2) : 1 ≤ (!![2, -1; -1, 2] *ᵥ (![1, 1] : Fin 2 → ℝ)) i := by
  rw [string_mulVec]; fin_cases i <;> norm_num

/-- The constant one for the obstacle is attained. -/
theorem string_pin_stability : |(1 : ℝ) - 1 / 3| ≤ 2 / 3 := by
  have h := (string_pin zero_le_one).abs_sub_le isMMatrix_string
    (string_pin (by norm_num : (0 : ℝ) ≤ 1 / 3)) string_rows string_one 0
  have h1 : ‖(![1, 0] - ![1 / 3, 0] : Fin 2 → ℝ)‖ ≤ 2 / 3 :=
    (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i => by
      fin_cases i <;> norm_num [Real.norm_eq_abs, abs_of_pos]
  rw [sub_self, norm_zero, zero_mul, add_zero] at h
  exact h.trans h1

/-- And that of the load: the values for the loads `3` and `1` are `3` and `1`. -/
theorem string_load_stability : |(3 : ℝ) - 1| ≤ 2 := by
  have h := (string_far (by norm_num : (0 : ℝ) ≤ 3)).abs_sub_le isMMatrix_string
    (string_far zero_le_one) string_rows string_one 0
  have h1 : ‖(![3, 3] - ![1, 1] : Fin 2 → ℝ)‖ ≤ 2 :=
    (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i => by
      fin_cases i <;> norm_num [Real.norm_eq_abs, abs_of_pos]
  rw [sub_self, norm_zero, zero_add] at h
  simpa using h.trans (mul_le_mul_of_nonneg_right h1 (by simp : (0 : ℝ) ≤ ![1, 1] 0))

/-! ### Relaxation with projection -/

theorem posDef_string : (!![2, -1; -1, 2] : Matrix (Fin 2) (Fin 2) ℝ).PosDef :=
  .of_dotProduct_mulVec_pos (by ext i j; fin_cases i <;> fin_cases j <;> simp) fun x hx => by
    have h1 : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
    have h2 : star x ⬝ᵥ !![2, -1; -1, 2] *ᵥ x = x 0 ^ 2 + x 1 ^ 2 + (x 0 - x 1) ^ 2 := by
      rw [h1, string_mulVec]
      simp [dotProduct, Fin.sum_univ_two]
      ring
    rw [h2]
    have h3 : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra! h3
      exact hx (by ext i; fin_cases i; exacts [h3.1, h3.2])
    rcases h3 with h3 | h3 <;> positivity

/-- Every load and every obstacle. -/
theorem string_exists (b ψ : Fin 2 → ℝ) :
    ∃! u, IsComplementary (!![2, -1; -1, 2] : Matrix (Fin 2) (Fin 2) ℝ) b ψ u :=
  existsUnique_isComplementary posDef_string b ψ

/-- Also with positive entries outside the diagonal. -/
theorem full_exists (b ψ : Fin 2 → ℝ) :
    ∃! u, IsComplementary (1 : Matrix (Fin 2) (Fin 2) ℝ) b ψ u :=
  existsUnique_isComplementary Matrix.PosDef.one b ψ

/-- One step of Gauss-Seidel with projection from `(1, 1)` is enough for the string on a pin. -/
theorem string_pin_step : IsProjectedSORStep !![2, -1; -1, 2] ![0, 0] 1
    (fun i => Set.Ici ((![1, 0] : Fin 2 → ℝ) i)) ![1, 1] ![1, 1 / 2] := by
  rw [isProjectedSORStep_Ici_iff one_pos (fun i => by fin_cases i <;> norm_num)]
  intro i
  fin_cases i <;> norm_num [Fin.sum_univ_two]

/-- With `ω = 3 / 2` the second node goes below. -/
theorem string_pin_step_over : IsProjectedSORStep !![2, -1; -1, 2] ![0, 0] (3 / 2)
    (fun i => Set.Ici ((![1, 0] : Fin 2 → ℝ) i)) ![1, 1] ![1, 1 / 4] := by
  rw [isProjectedSORStep_Ici_iff (by norm_num) (fun i => by fin_cases i <;> norm_num)]
  intro i
  fin_cases i <;> norm_num [Fin.sum_univ_two]

/-- Without projection the first node would go to `1 / 2`. -/
theorem string_free_step :
    IsProjectedSORStep !![2, -1; -1, 2] ![0, 0] 1 (fun _ => Set.univ) ![1, 1] ![1 / 2, 1 / 4] := by
  rw [isProjectedSORStep_univ_iff one_ne_zero]
  intro i
  fin_cases i
  · rw [show univ.erase (⟨0, by decide⟩ : Fin 2) = {1} by decide]; norm_num
  · rw [show univ.erase (⟨1, by decide⟩ : Fin 2) = {0} by decide]; norm_num

/-- Steps between two obstacles, as for an elastic-plastic bar. -/
theorem string_two_sided (x : Fin 2 → ℝ) : ∃ y, IsProjectedSORStep !![2, -1; -1, 2] ![9, 9] (1 / 2)
    (fun _ => Set.Icc (-1) 1) x y ∧ ∀ i, |y i| ≤ 1 := by
  obtain ⟨y, hy⟩ := exists_projectedSORStep (A := !![2, -1; -1, 2]) (ω := 1 / 2)
    (K := fun _ => Set.Icc (-1) 1) (by norm_num) (fun i => by fin_cases i <;> norm_num)
    (fun _ => ⟨0, by norm_num, by norm_num⟩) (fun _ => convex_Icc _ _) (fun _ => isClosed_Icc)
    ![9, 9] x
  exact ⟨y, hy, fun i => abs_le.mpr (hy i).1⟩

/-- Gauss-Seidel with projection for every load and every obstacle. -/
theorem string_exists_step (b ψ x : Fin 2 → ℝ) : ∃ y, ψ ≤ y ∧ ∀ i, y i = max (ψ i)
    (x i - 1 / !![2, -1; -1, 2] i i *
      (∑ j, !![2, -1; -1, 2] i j * (if j < i then y j else x j) - b i)) := by
  have hd : ∀ i, (0 : ℝ) < !![2, -1; -1, 2] i i := fun i => by fin_cases i <;> norm_num
  obtain ⟨y, hy⟩ := exists_projectedSORStep (A := !![2, -1; -1, 2]) (ω := 1)
    (K := fun i => Set.Ici (ψ i)) one_pos hd (fun _ => Set.nonempty_Ici) (fun _ => convex_Ici _)
    (fun _ => isClosed_Ici) b x
  exact ⟨y, fun i => (hy i).1, (isProjectedSORStep_Ici_iff one_pos hd).mp hy⟩

/-- On an open set the step may not exist. -/
theorem not_exists_step_open : ¬ ∃ y, IsProjectedSORStep (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 1
    (fun _ => Set.Ioi 0) 1 y := by
  rintro ⟨y, hy⟩
  obtain ⟨h1, h2⟩ := hy 0
  have h3 : 0 < y 0 := h1
  have h4 := h2 (y 0 / 2) (half_pos h3)
  simp at h4
  nlinarith

theorem matrixForm_string (u v : EuclideanSpace ℝ (Fin 2)) : matrixForm !![2, -1; -1, 2] u v =
    v 0 * (2 * u 0 - u 1) + v 1 * (2 * u 1 - u 0) := by
  rw [matrixForm_apply, show u.ofLp = ![u 0, u 1] by ext i; fin_cases i <;> rfl, string_mulVec]
  simp [dotProduct, Fin.sum_univ_two]

theorem matrixForm_one (u v : EuclideanSpace ℝ (Fin 3)) : matrixForm 1 u v = inner ℝ u v := by
  rw [matrixForm_apply, one_mulVec, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]

theorem matrixEnergy_string (x y : ℝ) :
    matrixEnergy !![2, -1; -1, 2] ![0, 0] ![x, y] = x ^ 2 - x * y + y ^ 2 := by
  rw [matrixEnergy, string_mulVec]
  simp [dotProduct, Fin.sum_univ_two]
  ring

/-- **The factor is `1 / 3`** for Gauss-Seidel with projection on the string, for all loads and
constraints: `m = 1`, `d = 2` and the norm of the upper part is one. -/
theorem string_factor {b s x y : Fin 2 → ℝ} {K : Fin 2 → Set ℝ}
    (h : IsProjectedSORStep !![2, -1; -1, 2] b 1 K x y) (hx : ∀ i, x i ∈ K i) (hs : ∀ i, s i ∈ K i)
    (hs' : ∀ v, (∀ i, v i ∈ K i) → 0 ≤ (!![2, -1; -1, 2] *ᵥ s - b) ⬝ᵥ (v - s)) :
    matrixEnergy !![2, -1; -1, 2] b y - matrixEnergy !![2, -1; -1, 2] b s ≤
      1 / 3 * (matrixEnergy !![2, -1; -1, 2] b x - matrixEnergy !![2, -1; -1, 2] b s) := by
  have hv : ∀ z : Fin 2 → ℝ, z = ![z 0, z 1] := fun z => by ext i; fin_cases i <;> rfl
  have h1 := h.energy_sub_le (m := 1) (d := 2) (Γ := 1)
    (by ext i j; fin_cases i <;> fin_cases j <;> rfl) one_pos one_lt_two one_pos
    (fun z => by
      rw [hv z, string_mulVec]
      simp only [dotProduct, Fin.sum_univ_two, cons_val_zero, cons_val_one]
      nlinarith [sq_nonneg (z 0 - z 1)])
    two_pos (fun i => by fin_cases i <;> norm_num)
    (fun z => by
      have h2 : (!![2, -1; -1, 2] - sorSplitting !![2, -1; -1, 2] 1) *ᵥ z = ![-z 1, 0] := by
        ext i
        fin_cases i <;> simp [sorSplitting, strictLower, mulVec, dotProduct, Fin.sum_univ_two]
      rw [h2, one_mul, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt ?_
      simpa [Fin.sum_univ_two] using sq_nonneg (z 0)) hx hs hs'
  norm_num at h1 ⊢
  exact h1

/-- On the pin, from `(1, 1)`: the energy goes from `1` to the minimum `3 / 4`. -/
theorem string_pin_energy : matrixEnergy !![2, -1; -1, 2] ![0, 0] ![1, 1] = 1 ∧
    matrixEnergy !![2, -1; -1, 2] ![0, 0] ![1, 1 / 2] = 3 / 4 := by
  constructor <;> rw [matrixEnergy_string] <;> norm_num

/-- Over-relaxation converges for every load and every pair of obstacles. -/
theorem string_sor {ω : ℝ} (h0 : 0 < ω) (h2 : ω < 2) : ∃ q < 1, 0 ≤ q ∧
    ∀ (b s x y : Fin 2 → ℝ) (K : Fin 2 → Set ℝ), (∀ i, x i ∈ K i) → (∀ i, s i ∈ K i) →
      (∀ v, (∀ i, v i ∈ K i) → 0 ≤ (!![2, -1; -1, 2] *ᵥ s - b) ⬝ᵥ (v - s)) →
        IsProjectedSORStep !![2, -1; -1, 2] b ω K x y →
          matrixEnergy !![2, -1; -1, 2] b y - matrixEnergy !![2, -1; -1, 2] b s ≤
            q * (matrixEnergy !![2, -1; -1, 2] b x - matrixEnergy !![2, -1; -1, 2] b s) :=
  exists_projectedSOR_energy_le posDef_string h0 h2

end NumericalAnalysis.Test
