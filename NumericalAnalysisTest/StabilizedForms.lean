/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Variational.Elasticity
public import NumericalAnalysis.Variational.HellingerReissner
public import NumericalAnalysis.Variational.ResidualStabilization
public import NumericalAnalysis.Variational.StabilizedMixed
public import NumericalAnalysisTest.Nonconforming
public import NumericalAnalysisTest.SaddlePoint

/-!
# Stabilized forms and abstract elasticity with numbers

The operators are the components of a vector of the plane: the second one has the role of the
divergence.
-/

@[expose] public section

open scoped InnerProductSpace

namespace NumericalAnalysis.Test

/-! ### Stabilizations with the residual -/

theorem inner_mul (x y : ℝ) : ⟪x, y⟫_ℝ = x * y := by simp [mul_comm]

/-- The antisymmetric form `u₀ v₁ - u₁ v₀`. -/
noncomputable def skewForm : Plane →ₗ[ℝ] Plane →ₗ[ℝ] ℝ :=
  (innerₗ Plane).comp (mat 0 (-1) 1 0).toLinearMap

theorem skewForm_apply (u v : Plane) : skewForm u v = u 0 * v 1 - u 1 * v 0 := by
  change ⟪mat 0 (-1) 1 0 u, v⟫_ℝ = _
  rw [inner_mat]
  ring

/-- The form with the identity, the convection `skewForm`, the residual `u₀` and the reaction
`κ u₀`. -/
theorem residualForm_plane (κ ρ : ℝ) (u v : Plane) :
    residualForm LinearMap.id skewForm (κ • comp 0) (comp 0) ρ u v =
      u 0 * v 0 + u 1 * v 1 + (u 0 * v 1 - u 1 * v 0) + (1 + κ) * (1 + ρ * κ) * (u 0 * v 0) := by
  rw [residualForm_apply, skewForm_apply, LinearMap.id_apply, LinearMap.id_apply, inner_plane]
  simp [comp]
  ring

theorem residualNorm_plane (v : Plane) :
    residualNorm LinearMap.id (comp 0) v = √(2 * v 0 ^ 2 + v 1 ^ 2) := by
  rw [residualNorm, LinearMap.id_apply, norm_sq_plane]
  simp [comp]
  ring_nf

/-- **For `ρ = 1` the form is the square of the norm**, as in the method of least squares. -/
theorem residualForm_square (κ : ℝ) (v : Plane) :
    residualForm LinearMap.id skewForm (κ • comp 0) (comp 0) 1 v v =
      residualNorm LinearMap.id (κ • comp 0 + comp 0) v ^ 2 :=
  residualForm_gls (by rw [skewForm_apply]; ring)

/-- **The stability of the discrete solution**: for the datum `f v₀` the solution is
`(f / 3, -f / 3)`, with norm `|f| / √3`, and the bound is `2 |f|`. -/
theorem residual_stable (f : ℝ) :
    residualNorm LinearMap.id (comp 0) !₂[f / 3, -f / 3] ≤ 2 * |f| ∧
      residualNorm LinearMap.id (comp 0) !₂[f / 3, -f / 3] ^ 2 = f ^ 2 / 3 := by
  constructor
  · refine residual_stability (c := skewForm) (S := (0 : ℝ) • comp 0) (ρ := 0) (abs_nonneg f)
      (by rw [skewForm_apply]; ring) (by simp) ?_
    rw [residualForm_plane, residualNorm_plane, ← Real.sqrt_sq_eq_abs,
      ← Real.sqrt_mul (sq_nonneg f)]
    refine Real.le_sqrt_of_sq_le ?_
    simp
    nlinarith [sq_nonneg (f ^ 2)]
  · rw [residualNorm_plane, Real.sq_sqrt (by positivity)]
    simp
    ring

/-- With a zero datum the solution is zero, for every reaction that is small. -/
theorem residual_zero {κ ρ : ℝ} (hκ : (1 + ρ ^ 2) * κ ^ 2 ≤ 1) {u : Plane} (h : ∀ v,
    residualForm LinearMap.id skewForm (κ • comp 0) (comp 0) ρ u v = 0) : u = 0 := by
  have h1 := residual_stability (G := LinearMap.id) (c := skewForm) (S := κ • comp 0)
    (A := comp 0) (ρ := ρ) (uh := u) le_rfl (by rw [skewForm_apply]; ring) (by
      have h2 : ‖(κ • comp 0) u‖ ^ 2 = κ ^ 2 * u 0 ^ 2 := by simp [comp, mul_pow]
      rw [h2, LinearMap.id_apply, norm_sq_plane]
      nlinarith [mul_le_mul_of_nonneg_right hκ (sq_nonneg (u 0)), sq_nonneg (u 1)]) (by simp [h u])
  rw [mul_zero, residualNorm_plane] at h1
  have h3 := (Real.sqrt_eq_zero (by positivity)).1 (le_antisymm h1 (Real.sqrt_nonneg _))
  exact ext_plane (by simpa using (by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)] : u 0 ^ 2 = 0))
    (by simpa using (by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)] : u 1 ^ 2 = 0))

/-- **The error of the method on the axis**: for the solution `(a, b)` the discrete one is
`(a - b / 2, 0)`; the square of the error in the norm of the method is `b² / 2`, and its bound is
`2 b²`. -/
theorem gls_axis (a b : ℝ) : residualNorm LinearMap.id (comp 0) !₂[b / 2, 0] ≤
      √((|b| + 0 * |b|) ^ 2 + (|b| + 0) ^ 2) ∧
    residualNorm LinearMap.id (comp 0) !₂[b / 2, 0] ^ 2 = b ^ 2 / 2 := by
  constructor
  · have hw : (!₂[a, 0] - !₂[a - b / 2, 0] : Plane) = !₂[b / 2, 0] := by
      apply ext_plane <;> simp
    have hu : (!₂[a, b] - !₂[a, 0] : Plane) = !₂[0, b] := by apply ext_plane <;> simp
    have h := gls_error (G := LinearMap.id) (c := skewForm) (S := (0 : ℝ) • comp 0) (A := comp 0)
      (Z := comp 1)
      (u := !₂[a, b]) (uh := !₂[a - b / 2, 0]) (w := !₂[a, 0]) (κ := 0) (by
        rw [hw, residualForm_plane]
        simp
        ring) (by rw [hw, skewForm_apply]; ring) (by simp) (by
        rw [hw, hu, skewForm_apply]
        simp [comp]
        ring)
    have hb : ‖(!₂[0, b] : Plane)‖ = |b| := by
      rw [norm_plane]
      simp [Real.sqrt_sq_eq_abs]
    rw [hw, hu, zero_smul, zero_add, LinearMap.id_apply, hb] at h
    simpa [comp] using h
  · rw [residualNorm_plane, Real.sq_sqrt (by positivity)]
    simp
    ring

/-- **If the solution is in the discrete space the method is exact.** -/
theorem gls_exact {a κ : ℝ} {uh : Plane} (huh : uh ∈ axis) (h : ∀ v ∈ axis,
    residualForm LinearMap.id skewForm (κ • comp 0) (comp 0) 1 (!₂[a, 0] - uh) v = 0) :
    uh = !₂[a, 0] := by
  have hv : (!₂[a, 0] - uh : Plane) ∈ axis := axis.sub_mem (by simp) huh
  have h1 := gls_error (G := LinearMap.id) (Z := 0) (κ := |κ|) (w := !₂[a, 0]) (h _ hv)
    (by rw [skewForm_apply]; ring) (by
      have h2 (v : Plane) : ‖(κ • comp 0) v‖ = |κ| * |v 0| := by simp [comp]
      have h3 (v : Plane) : |v 0| ≤ ‖v‖ := PiLp.norm_apply_le v 0
      rw [h2]
      exact mul_le_mul_of_nonneg_left (h3 _) (abs_nonneg κ)) (by simp)
  simp only [sub_self, map_zero, norm_zero, mul_zero, add_zero, zero_pow two_ne_zero,
    Real.sqrt_zero] at h1
  have h3 := (Real.sqrt_eq_zero (by positivity)).1 (le_antisymm h1 (Real.sqrt_nonneg _))
  rw [LinearMap.id_apply] at h3
  have h4 := pow_eq_zero_iff two_ne_zero |>.1 ((add_eq_zero_iff_of_nonneg (sq_nonneg _)
    (sq_nonneg _)).1 h3).1
  exact (sub_eq_zero.1 (norm_eq_zero.1 h4)).symm

/-- The problem has only one solution, in the plane and on the axis. -/
theorem residual_unique {u : Plane} (h : ∀ v,
    residualForm LinearMap.id skewForm ((0 : ℝ) • comp 0) (comp 0) 0 u v = 3 * v 0) :
    u = !₂[1, -1] := by
  have h1 := (existsUnique_residual (G := LinearMap.id) (c := skewForm) (S := (0 : ℝ) • comp 0)
    (A := comp 0) (ρ := 0) ⊤ (fun v _ => by rw [skewForm_apply]; ring) (fun v _ => by simp)
    (fun v _ hv => norm_eq_zero.1 hv) ((3 : ℝ) • comp 0)).unique (y₂ := !₂[1, -1])
    ⟨trivial, fun v _ => (h v).trans (by simp [comp])⟩ ⟨trivial, fun v _ => ?_⟩
  · exact h1
  · rw [residualForm_plane]
    simp [comp]
    ring

theorem residual_unique_axis {κ : ℝ} (hκ : 2 * κ ^ 2 ≤ 1) : ∃! u, u ∈ axis ∧ ∀ v ∈ axis,
    residualForm LinearMap.id skewForm (κ • comp 0) (comp 0) 1 u v = comp 0 v :=
  existsUnique_residual axis (fun v _ => by rw [skewForm_apply]; ring) (fun v hv => by
    have h2 : ‖(κ • comp 0) v‖ ^ 2 = κ ^ 2 * v 0 ^ 2 := by simp [comp, mul_pow]
    rw [h2, LinearMap.id_apply, norm_sq_plane]
    nlinarith [mul_le_mul_of_nonneg_right hκ (sq_nonneg (v 0)), sq_nonneg (v 1)])
    (fun v _ hv => norm_eq_zero.1 hv) _

/-! ### Grad-div stabilization -/

/-- **The effect of the pressure decreases with the stabilization**: the solution is zero, the
pressure is `p` and the discrete solution is `-p / (2 + γ) (1, 1)`. The energy of the error is
`p² / (2 + γ)` and the bound is `p² / γ`. -/
theorem gradDiv_pressure (p : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    ‖(0 - !₂[-p / (2 + γ), -p / (2 + γ)] : Plane)‖ ^ 2 +
      γ * ‖comp 1 (0 - !₂[-p / (2 + γ), -p / (2 + γ)])‖ ^ 2 ≤ (|p| / √γ) ^ 2 ∧
    ‖(0 - !₂[-p / (2 + γ), -p / (2 + γ)] : Plane)‖ ^ 2 +
      γ * ‖comp 1 (0 - !₂[-p / (2 + γ), -p / (2 + γ)])‖ ^ 2 = p ^ 2 / (2 + γ) := by
  constructor
  · have h := gradDiv_error (G := LinearMap.id) (D := comp 1) (P := LinearMap.id)
      (u := 0) (w := 0) (uh := !₂[-p / (2 + γ), -p / (2 + γ)]) (p := p) (r := 0) (ph := 0) hγ (by
        rw [LinearMap.id_apply, LinearMap.id_apply, inner_plane, inner_mul, inner_mul]
        simp [comp]
        field_simp
        ring) (by simp)
    simpa using h
  · rw [norm_sq_plane, Real.norm_eq_abs, sq_abs]
    simp [comp]
    field_simp
    ring

/-- Without pressure the error is bounded by the one of the interpolation. -/
theorem gradDiv_zero {γ : ℝ} (hγ : 0 < γ) :
    ‖(0 - !₂[1 / (2 + γ), 1 / (2 + γ)] : Plane)‖ ^ 2 +
      γ * ‖comp 1 (0 - !₂[1 / (2 + γ), 1 / (2 + γ)])‖ ^ 2 ≤ 1 := by
  have h := gradDiv_error (G := LinearMap.id) (D := comp 1) (P := (LinearMap.id : ℝ →ₗ[ℝ] ℝ))
    (u := !₂[1, 0]) (w := 0) (uh := !₂[1 / (2 + γ), 1 / (2 + γ)]) (p := 0) (r := 0) (ph := 0) hγ
    (by
      rw [LinearMap.id_apply, LinearMap.id_apply, inner_plane]
      simp [comp]
      field_simp
      ring) (by simp)
  have h1 : ‖(LinearMap.id : Plane →ₗ[ℝ] Plane) (!₂[1, 0] - 0)‖ = 1 := by
    rw [LinearMap.id_apply, norm_plane]
    simp
  rw [h1] at h
  simpa [comp] using h

/-! ### Elasticity -/

/-- The second component as a continuous map. -/
noncomputable abbrev second : Plane →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 1

theorem elasticForm_plane (μ l : ℝ) (u v : Plane) :
    elasticForm (ContinuousLinearMap.id ℝ Plane : Plane →ₗ[ℝ] Plane) (second : Plane →ₗ[ℝ] ℝ) μ l
      u v = 2 * μ * (u 0 * v 0 + u 1 * v 1) + l * (u 1 * v 1) := by
  change 2 * μ * ⟪u, v⟫_ℝ + l * ⟪u 1, v 1⟫_ℝ = _
  rw [inner_plane, inner_mul]

/-- The solution for the load `(a, b)`: only the second component depends on `l`. -/
theorem elastic_solution {μ l : ℝ} (hμ : 0 < μ) (hl : 0 ≤ l) (a b : ℝ) (v : Plane) :
    elasticForm (ContinuousLinearMap.id ℝ Plane : Plane →ₗ[ℝ] Plane) (second : Plane →ₗ[ℝ] ℝ) μ l
      !₂[a / (2 * μ), b / (2 * μ + l)] v = innerSL ℝ !₂[a, b] v := by
  have h1 : 2 * μ + l ≠ 0 := by positivity
  change _ = ⟪!₂[a, b], v⟫_ℝ
  rw [elasticForm_plane, inner_plane]
  simp
  field_simp
  ring

/-- **It is the only one.** -/
theorem elastic_unique {μ l a b : ℝ} (hμ : 0 < μ) (hl : 0 ≤ l) {u : Plane} (h : ∀ v,
    elasticForm (ContinuousLinearMap.id ℝ Plane : Plane →ₗ[ℝ] Plane) (second : Plane →ₗ[ℝ] ℝ) μ l
      u v = innerSL ℝ !₂[a, b] v) : u = !₂[a / (2 * μ), b / (2 * μ + l)] := by
  obtain ⟨w, -, -, hw⟩ := elastic_well_posed (E := ContinuousLinearMap.id ℝ Plane) (D := second)
    hμ hl one_pos (fun v => by simp) (innerSL ℝ !₂[a, b])
  exact (hw u h).trans (hw _ (elastic_solution hμ hl a b)).symm

/-- The bound of the solution does not depend on `l`, here with a strain that is not the
identity. -/
theorem elastic_bound {l : ℝ} (hl : 0 ≤ l) (F : Plane →L[ℝ] ℝ) : ∃ u : Plane,
    (∀ v, elasticForm (mat 2 1 1 2 : Plane →ₗ[ℝ] Plane) (second : Plane →ₗ[ℝ] ℝ) (1 / 2) l u v =
      F v) ∧ ‖u‖ ≤ ‖F‖ := by
  obtain ⟨w, h1, h2, -⟩ := elastic_well_posed (E := mat 2 1 1 2) (D := second) (μ := 1 / 2)
    (by norm_num) hl one_pos (fun v => by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [one_mul, norm_sq_plane, norm_sq_plane, mat_zero, mat_one]
      nlinarith [sq_nonneg (v 0 + v 1)]) F
  exact ⟨w, h1, h2.trans_eq (by norm_num)⟩

/-- **The pressure is bounded for every `l`**: `l |u₁| = l |b| / (2 μ + l)`. -/
theorem elastic_pressure {μ l : ℝ} (hμ : 0 < μ) (hl : 0 ≤ l) (a b : ℝ) :
    l * ‖b / (2 * μ + l)‖ ≤ 2 * ‖(!₂[a, b] : Plane)‖ := by
  have h := elastic_pressure_le (E := ContinuousLinearMap.id ℝ Plane) (D := second) (β := 1)
    (v := !₂[0, b / (2 * μ + l)]) hμ hl one_pos one_pos (fun v => by simp)
    (elastic_solution hμ hl a b) (by simp) (by
      rw [one_mul, norm_plane]
      simp [Real.sqrt_sq_eq_abs, abs_div])
  rw [ContinuousLinearMap.norm_id, innerSL_apply_norm] at h
  refine (le_of_eq ?_).trans (h.trans_eq (by norm_num))
  simp

theorem elastic_pressure_numbers : 1000 * ‖(1 : ℝ) / (2 * 1 + 1000)‖ ≤
    2 * ‖(!₂[0, 1] : Plane)‖ ∧ (0.99 : ℝ) < 1000 * ‖(1 : ℝ) / (2 * 1 + 1000)‖ :=
  ⟨elastic_pressure one_pos (by norm_num) 0 1, by norm_num [abs_of_pos]⟩

/-- The constants of the plane. -/
noncomputable def diagonalMap : ℝ →ₗ[ℝ] Plane := LinearMap.toSpanSingleton ℝ Plane !₂[1, 1]

/-- The mean of the two components. -/
noncomputable def meanMap : Plane →ₗ[ℝ] ℝ := (1 / 2 : ℝ) • (comp 0 + comp 1)

theorem reduced_form (μ l : ℝ) (u v : Plane) :
    elasticForm LinearMap.id (diagonalMap ∘ₗ meanMap) μ l u v =
      2 * μ * (u 0 * v 0 + u 1 * v 1) + l * ((u 0 + u 1) * (v 0 + v 1) / 2) := by
  rw [elasticForm_apply, LinearMap.id_apply, LinearMap.id_apply, inner_plane, inner_plane]
  simp only [diagonalMap, meanMap, comp, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply,
    LinearMap.smul_apply, LinearMap.add_apply, PiLp.smul_apply, smul_eq_mul]
  change 2 * μ * _ + l * (1 / 2 * (u 0 + u 1) * 1 * (1 / 2 * (v 0 + v 1) * 1) +
    1 / 2 * (u 0 + u 1) * 1 * (1 / 2 * (v 0 + v 1) * 1)) = _
  ring

theorem reduced_mean (v : Plane) (q : ℝ) :
    ⟪diagonalMap q, v⟫_ℝ = ⟪diagonalMap q, diagonalMap (meanMap v)⟫_ℝ := by
  rw [inner_plane, inner_plane]
  simp [diagonalMap, meanMap, comp]
  ring

/-- **Reduced integration is a mixed method**: the solution for the load `(1, 1)` is
`(1, 1) / (2 μ + l)`, and the pressure of the mixed method is `-l / (2 μ + l)`. -/
theorem reduced_pressure {μ l : ℝ} (hμ : 0 < μ) (hl : 0 < l) :
    ∃ p : ℝ, (∀ v : Plane, 2 * μ * ⟪(!₂[1 / (2 * μ + l), 1 / (2 * μ + l)] : Plane), v⟫_ℝ -
      ⟪diagonalMap p, v⟫_ℝ = v 0 + v 1) ∧ p = -l / (2 * μ + l) := by
  have h0 : 2 * μ + l ≠ 0 := by positivity
  obtain ⟨p, -, h1, h2⟩ := (elastic_reduced_integration (E := LinearMap.id) (D := LinearMap.id)
    (P := diagonalMap) (J := meanMap) (Vh := ⊤) (Qh := ⊤) (μ := μ) (F := fun v => v 0 + v 1)
    hl.ne' (fun _ _ => trivial) (fun v _ q _ => reduced_mean v q)
    (uh := !₂[1 / (2 * μ + l), 1 / (2 * μ + l)]) trivial).1 fun v _ => by
      rw [reduced_form]
      simp
      field_simp
      ring
  refine ⟨p, fun v => h1 v trivial, ?_⟩
  have h3 := h1 !₂[1, 0] trivial
  rw [LinearMap.id_apply, LinearMap.id_apply, inner_plane, inner_plane] at h3
  simp [diagonalMap] at h3
  field_simp at h3 ⊢
  linarith

/-- From the mixed method to the one with reduced integration. -/
theorem reduced_of_mixed {μ l p : ℝ} (hl : l ≠ 0) {u : Plane} {F : Plane → ℝ}
    (h1 : ∀ v : Plane, 2 * μ * ⟪u, v⟫_ℝ - ⟪diagonalMap p, v⟫_ℝ = F v)
    (h2 : ∀ q, ⟪diagonalMap q, u⟫_ℝ + l⁻¹ * ⟪diagonalMap p, diagonalMap q⟫_ℝ = 0) (v : Plane) :
    2 * μ * (u 0 * v 0 + u 1 * v 1) + l * ((u 0 + u 1) * (v 0 + v 1) / 2) = F v := by
  rw [← reduced_form]
  exact (elastic_reduced_integration (E := LinearMap.id) (D := LinearMap.id) (P := diagonalMap)
    (J := meanMap) (Vh := ⊤) (Qh := ⊤) hl (fun _ _ => trivial) (fun v _ q _ => reduced_mean v q)
    (uh := u) trivial).2 ⟨p, trivial, fun v _ => h1 v, fun q _ => h2 q⟩ v trivial

/-! ### The stress-displacement form -/

theorem compliance_plane (μ l : ℝ) (σ τ : Plane) :
    complianceForm (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : Plane →ₗ[ℝ] ℝ)
      (second : Plane →ₗ[ℝ] ℝ) μ l 1 σ τ =
        σ 0 * τ 0 / (2 * μ) + σ 1 * τ 1 / (2 * μ + l) := by
  rw [complianceForm_apply]
  simp
  ring

theorem stressNorm_plane (τ : Plane) :
    stressNorm (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : Plane →ₗ[ℝ] ℝ)
      (second : Plane →ₗ[ℝ] ℝ) 1 τ = ‖τ‖ := by
  rw [stressNorm, norm_plane]
  simp

/-- **The stress is the same for every `l`**: with the constraint `σ₁ = g` the solution is
`(2 μ a, g)`, and the displacement is `b - g / (2 μ + l)`. -/
theorem stress_unique {μ l a b g p : ℝ} (hμ : 0 < μ) (hl : 0 ≤ l) {σ : Plane}
    (h1 : ∀ τ, complianceForm (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : Plane →ₗ[ℝ] ℝ)
      (second : Plane →ₗ[ℝ] ℝ) μ l 1 σ τ + constr 1 τ p = innerSL ℝ !₂[a, b] τ)
    (h2 : ∀ q, constr 1 σ q = num g q) :
    σ = !₂[2 * μ * a, g] ∧ p = b - g / (2 * μ + l) := by
  have h0 : 2 * μ + l ≠ 0 := by positivity
  obtain ⟨σ', p', -, -, -, -, h⟩ := stress_well_posed
    (N := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) (T := second) (C₀ := 0) (constr 1) hμ hl
    one_pos one_pos (fun τ => (stressNorm_plane τ).le) (fun τ hτ => ⟨(stressNorm_plane τ).ge, by
      have h3 := (mem_ker_constr one_ne_zero).1 hτ
      simp [h3]⟩) (constr_infsup zero_le_one) (innerSL ℝ !₂[a, b]) (num g)
  obtain ⟨h3, h4⟩ := h σ p h1 h2
  obtain ⟨h5, h6⟩ := h !₂[2 * μ * a, g] (b - g / (2 * μ + l)) (fun τ => by
    change _ = ⟪!₂[a, b], τ⟫_ℝ
    rw [compliance_plane, constr_apply, inner_plane]
    simp
    field_simp
    ring) (fun q => by simp)
  exact ⟨h3.trans h5.symm, h4.trans h6.symm⟩

/-- **The bound of the stress with a constraint that links the two parts**: `σ₁ - σ₀ = g`. The
constants do not depend on `l`. -/
theorem stress_bound {l : ℝ} (hl : 0 ≤ l) (F : Plane →L[ℝ] ℝ) : ∃ (σ : Plane) (p : ℝ),
    (∀ τ, complianceForm (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : Plane →ₗ[ℝ] ℝ)
      (second : Plane →ₗ[ℝ] ℝ) (1 / 2) l 1 σ τ + (τ 1 - τ 0) * p = F τ) ∧ σ 0 = σ 1 ∧
        ‖σ‖ ≤ 2 * ‖F‖ := by
  obtain ⟨σ, p, h1, h2, h3, -, -⟩ := stress_well_posed
    (N := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) (T := second) (C₀ := 1) (μ := 1 / 2) (β := 1)
    ((constr 1).comp (mat 0 0 (-1) 1)) (by norm_num) hl one_pos one_pos
    (fun τ => (stressNorm_plane τ).le) (fun τ hτ => ⟨(stressNorm_plane τ).ge, by
      have h3 := (mem_ker_constr one_ne_zero).1 hτ
      have h4 : τ 1 = τ 0 := by
        change mat 0 0 (-1) 1 τ 1 = 0 at h3
        rw [mat_one] at h3
        linarith
      simp [h4]⟩) (fun q => by
      have h := (((constr 1).comp (mat 0 0 (-1) 1)).flip q).le_opNorm !₂[0, 1]
      have h4 : ‖(!₂[0, 1] : Plane)‖ = 1 := by
        rw [norm_plane]
        simp
      have h5 : ((constr 1).comp (mat 0 0 (-1) 1)).flip q !₂[0, 1] = q := by
        change constr 1 (mat 0 0 (-1) 1 !₂[0, 1]) q = q
        simp
      rwa [h4, mul_one, h5, ← one_mul ‖q‖] at h) F 0
  refine ⟨σ, p, fun τ => ?_, ?_, h3.trans_eq (by norm_num)⟩
  · rw [← h1 τ]
    congr 1
    change _ = constr 1 (mat 0 0 (-1) 1 τ) p
    rw [constr_apply, mat_one]
    ring
  · have h4 : constr 1 (mat 0 0 (-1) 1 σ) 1 = 0 := h2 1
    rw [constr_apply, mat_one] at h4
    linarith

end NumericalAnalysis.Test
