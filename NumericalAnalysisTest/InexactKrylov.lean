/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Analysis.InnerProductSpace.InexactKrylov
public import NumericalAnalysis.LinearAlgebra.EnergyMethods
public import NumericalAnalysisTest.Plane

/-!
# Inexact Krylov methods: cases of the plane

Least squares problems with two orthogonal vectors, where the coefficients and the residuals are
known, and one step of the conjugate gradients with a wrong preconditioner or step length.
-/

@[expose] public section

open scoped InnerProductSpace

namespace NumericalAnalysis.Test

/-! ### GMRES -/

/-- Two multiples of the coordinate vectors: the products by the identity, with errors. -/
noncomputable def columns (a b : ℝ) : Fin 2 → Plane := ![!₂[a, 0], !₂[0, b]]

theorem sum_columns (a b : ℝ) (z : Fin 2 → ℝ) :
    ∑ j, z j • columns a b j = !₂[z 0 * a, z 1 * b] := by
  rw [Fin.sum_univ_two]
  exact ext_plane (by simp [columns]) (by simp [columns])

theorem orthonormal_columns : Orthonormal ℝ (columns 1 1) := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · fin_cases i <;> simp [columns, norm_plane]
  · change ⟪columns 1 1 i, columns 1 1 j⟫_ℝ = 0
    rw [inner_plane]
    fin_cases i <;> fin_cases j <;> simp_all [columns]

/-- **The coefficient bound is attained** in a direction orthogonal to the other one. -/
theorem coeff_attained {ε : ℝ} (hε : 0 ≤ ε) :
    1 * |(![1, ε] : Fin 2 → ℝ) 1| = ‖∑ j, (![1, 0] : Fin 2 → ℝ) j • columns 1 1 j - !₂[1, ε]‖ ∧
      1 * |(![1, ε] : Fin 2 → ℝ) 1| ≤
        ‖∑ j, (![1, 0] : Fin 2 → ℝ) j • columns 1 1 j - !₂[1, ε]‖ := by
  constructor
  · rw [sum_columns, norm_plane]
    simp [Real.sqrt_sq hε, abs_of_nonneg hε]
  · refine mul_abs_coeff_le (fun z => ?_) (fun z => ?_) (by simp)
    · rw [sum_columns, norm_plane, one_mul]
      refine Real.le_sqrt_of_sq_le ?_
      simp [sq_nonneg]
    · rw [sum_columns, show (!₂[(![1, ε] : Fin 2 → ℝ) 0 * 1, (![1, ε] : Fin 2 → ℝ) 1 * 1] : Plane) -
        !₂[1, ε] = 0 from ext_plane (by simp) (by simp), norm_zero]
      exact norm_nonneg _

/-- **One vector**: the coefficient is the residual at the beginning over the norm of the vector. -/
theorem coeff_one_vector {p t : ℝ} :
    |p| * |t| ≤ ‖∑ j, (0 : Fin 1 → ℝ) j • (fun _ : Fin 1 => p) j - t * p‖ :=
  mul_abs_coeff_le (y := fun _ => t) (i := 0) (fun z => by simp [mul_comm])
    (fun z => by simp) rfl

/-- **The second product can be inaccurate** if the first one gives a small residual: for the
identity and `b = (1, ε)`, a relative error `δ` of the second product gives the true residual
`ε δ / (1 + δ)`, which is the bound. The computed residual is zero. -/
theorem inexact_gmres_attained {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    ‖(!₂[1, ε] : Plane) - !₂[1, ε / (1 + δ)]‖ = ε * δ / (1 + δ) ∧
      ‖(!₂[1, ε] : Plane) - !₂[1, ε / (1 + δ)]‖ ≤ ε * δ / (1 + δ) := by
  have hδ1 : 0 < 1 + δ := by linarith
  have h1 : ε - ε / (1 + δ) = ε * δ / (1 + δ) := by
    field_simp
    ring
  refine ⟨?_, ?_⟩
  · rw [norm_plane]
    simp [h1, Real.sqrt_sq (by positivity : 0 ≤ ε * δ / (1 + δ))]
  · have h0 : ∑ j, (![1, ε / (1 + δ)] : Fin 2 → ℝ) j • columns 1 (1 + δ) j - !₂[1, ε] = 0 := by
      rw [sum_columns]
      exact ext_plane (by simp) (by simp [div_mul_cancel₀ _ hδ1.ne'])
    have h := norm_residual_inexact_gmres_le (LinearMap.id : Plane →ₗ[ℝ] Plane) (b := !₂[1, ε])
      (r := !₂[1, ε]) (x₀ := 0) (v := columns 1 1) (p := columns 1 (1 + δ))
      (y := ![1, ε / (1 + δ)]) (σ := ![1, 1 + δ]) (ρ := ![1 + ε, ε])
      (τ := ![0, ε * δ / (1 + δ)]) (fun i => ?_) (fun i z => ?_) (fun z => ?_) (fun i => ?_)
      fun i => ?_
    · rw [h0, sum_columns] at h
      simpa using h
    · fin_cases i <;> simp [hδ1]
    · rw [sum_columns, norm_plane]
      refine Real.le_sqrt_of_sq_le ?_
      fin_cases i
      · simp [sq_nonneg]
      · simp [mul_pow, mul_comm, sq_nonneg]
    · rw [h0, norm_zero]
      exact norm_nonneg _
    · fin_cases i
      · refine ⟨0, rfl, ?_⟩
        rw [sum_columns, norm_plane]
        have h2 : ∀ i, (0 : Fin 2 → ℝ) i = 0 := fun _ => rfl
        refine Real.sqrt_le_iff.mpr ⟨add_nonneg zero_le_one hε, ?_⟩
        simp only [h2, zero_mul, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        change (0 - 1) ^ 2 + (0 - ε) ^ 2 ≤ (1 + ε) ^ 2
        nlinarith
      · refine ⟨![1, 0], rfl, ?_⟩
        rw [sum_columns, norm_plane]
        simp [Real.sqrt_sq hε]
    · fin_cases i
      · simp [columns]
      · have h2 : columns 1 (1 + δ) 1 - columns 1 1 1 = !₂[0, δ] :=
          ext_plane (by simp [columns]) (by simp [columns])
        change ε * ‖columns 1 (1 + δ) 1 - columns 1 1 1‖ ≤ (1 + δ) * (ε * δ / (1 + δ))
        rw [h2, norm_plane, mul_div_cancel₀ _ hδ1.ne']
        simp [Real.sqrt_sq hδ]

/-- **One step** for the equation `a x = b` with the error `f` in the product: the true residual is
`b f / (a + f)`, which is the bound. -/
theorem inexact_gmres_one_step {a b f : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hf : 0 ≤ f) :
    |b - a * (b / (a + f))| = b * f / (a + f) ∧ |b - a * (b / (a + f))| ≤ b * f / (a + f) := by
  have h0 : 0 < a + f := by linarith
  constructor
  · rw [show b - a * (b / (a + f)) = b * f / (a + f) by field_simp; ring]
    exact abs_of_nonneg (by positivity)
  · have h := norm_residual_inexact_gmres_le (LinearMap.mulLeft ℝ a) (b := b) (r := b) (x₀ := 0)
      (v := fun _ : Fin 1 => 1) (p := fun _ => a + f) (y := fun _ => b / (a + f))
      (σ := fun _ => a + f) (ρ := fun _ => b) (τ := fun _ => b * f / (a + f)) (fun _ => h0)
      (fun i z => by simp [Subsingleton.elim i 0, abs_of_pos h0, mul_comm])
      (fun z => by simp [div_mul_cancel₀ _ h0.ne'])
      (fun i => ⟨0, rfl, by simp [abs_of_nonneg hb]⟩) fun _ => by
        rw [mul_div_cancel₀ _ h0.ne']
        simp [abs_of_nonneg hf]
    simpa [div_mul_cancel₀ _ h0.ne'] using h

/-- **The constant of an orthonormal basis is attained**: the identity, with the error `δ` in the
second product. -/
theorem orthonormal_attained {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (1 - δ) * |(![0, 1] : Fin 2 → ℝ) 1| =
        ‖∑ j, (![0, 1] : Fin 2 → ℝ) j • columns 1 (1 - δ) j‖ ∧
      (1 - δ) * |(![0, 1] : Fin 2 → ℝ) 1| ≤
        ‖∑ j, (![0, 1] : Fin 2 → ℝ) j • columns 1 (1 - δ) j‖ := by
  constructor
  · rw [sum_columns, norm_plane]
    simp [Real.sqrt_sq (sub_nonneg.mpr hδ1)]
  · refine mul_abs_le_norm_sum_of_orthonormal (A := LinearMap.id) orthonormal_columns
      (fun x => (one_mul _).le) ?_ hδ hδ1 1 _
    have h1 : columns 1 (1 - δ) 1 - columns 1 1 1 = !₂[0, -δ] :=
      ext_plane (by simp [columns]) (by simp [columns])
    have h0 : columns 1 (1 - δ) 0 - columns 1 1 0 = 0 := sub_eq_zero.mpr rfl
    rw [Fin.sum_univ_two]
    change ‖columns 1 (1 - δ) 0 - columns 1 1 0‖ ^ 2 +
      ‖columns 1 (1 - δ) 1 - columns 1 1 1‖ ^ 2 ≤ δ ^ 2
    rw [h0, h1, norm_zero, norm_sq_plane]
    simp

/-- **A rotated basis**: products by `diag a b` with `0 < a ≤ b` and no errors. -/
theorem orthonormal_diag {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) {ι : Type*} [Fintype ι]
    {v : ι → Plane} (hv : Orthonormal ℝ v) (i : ι) (z : ι → ℝ) :
    a * |z i| ≤ ‖∑ j, z j • diag a b (v j)‖ := by
  have h := mul_abs_le_norm_sum_of_orthonormal (A := (diag a b : Plane →ₗ[ℝ] Plane))
    (p := fun j => diag a b (v j)) (a := a) (φ := 0) hv (fun x => ?_) (by simp) le_rfl ha i z
  · simpa using h
  · refine le_of_sq_le_sq ?_ (norm_nonneg _)
    change (a * ‖x‖) ^ 2 ≤ ‖diag a b x‖ ^ 2
    rw [mul_pow, norm_sq_plane, norm_sq_plane, diag_zero, diag_one]
    nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hab 2) (sq_nonneg (x 1))]

/-! ### Conjugate gradients -/

/-- **With the exact solution as preconditioned residual** one step is enough, for any operator. -/
theorem flexible_cg_exact {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {A : H →ₗ[ℝ] H} (hA : A.IsSymmetric) (hA0 : ∀ x, 0 ≤ ⟪A x, x⟫_ℝ) {e p q : H} {α β : ℝ}
    (hp : p = e + β • q) (hpq : ⟪A p, q⟫_ℝ = 0) (he : ⟪A e, q⟫_ℝ = 0)
    (hα : α * ⟪A p, p⟫_ℝ = ⟪A e, p⟫_ℝ) : ⟪A (e - α • p), e - α • p⟫_ℝ = 0 :=
  le_antisymm (by simpa using (energy_flexible_step_le hA hA0 hp hpq he hα).2 1 0) (hA0 _)

/-- **A preconditioner with the relative error `δ`**, of both signs: the energy of the error
`(1, 1)` is reduced by `δ ^ 2 / (1 + δ ^ 2)`, and the bound is `δ ^ 2`. -/
theorem flexible_cg_plane {δ : ℝ} {e p : ℕ → Plane} {α β : ℕ → ℝ} {z : ℕ → Plane}
    (he0 : e 0 = !₂[1, 1]) (hz0 : z 0 = !₂[1 + δ, 1 - δ]) (hp0 : p 0 = z 0)
    (hp : ∀ k, p (k + 1) = z (k + 1) + β k • p k) (hpq : ∀ k, ⟪p (k + 1), p k⟫_ℝ = 0)
    (hα : ∀ k, α k * ⟪p k, p k⟫_ℝ = ⟪e k, p k⟫_ℝ) (he : ∀ k, e (k + 1) = e k - α k • p k)
    (hz : ∀ k, ‖e k - z k‖ ≤ δ * ‖e k‖) :
    ‖e 1‖ ^ 2 = δ ^ 2 / (1 + δ ^ 2) * ‖e 0‖ ^ 2 ∧ ∀ n, ‖e n‖ ^ 2 ≤ (δ ^ 2) ^ n * ‖e 0‖ ^ 2 := by
  constructor
  · have h1 : α 0 = 1 / (1 + δ ^ 2) := by
      have h2 := hα 0
      rw [hp0, hz0, he0, inner_plane, inner_plane] at h2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h2
      rw [eq_div_iff (by positivity)]
      linarith
    rw [he 0, hp0, hz0, he0, h1, norm_sq_plane, norm_sq_plane]
    simp
    field_simp
    ring
  · intro n
    have h := flexible_cg_energy_le (A := LinearMap.id) (e := e) (θ := δ) (fun _ _ => rfl)
      (fun x => real_inner_self_nonneg) hp0 hp hpq hα he (fun k => ?_) n
    · simpa only [LinearMap.id_apply, real_inner_self_eq_norm_sq] using h
    · simp only [LinearMap.id_apply, real_inner_self_eq_norm_sq]
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hz k) 2

/-- **The inverse of the diagonal in half precision**: relative errors of one per mille, different
at each step, give thirty digits of the energy in five steps, for every condition number `κ`. -/
theorem flexible_cg_half_precision {κ : ℝ} (hκ : 1 ≤ κ) {e p z : ℕ → Plane} {s t α β : ℕ → ℝ}
    (hs : ∀ k, |s k| ≤ 1 / 1000) (ht : ∀ k, |t k| ≤ 1 / 1000)
    (hz : ∀ k, z k = diag (1 + s k) ((1 + t k) / κ) (diag 1 κ (e k))) (hp0 : p 0 = z 0)
    (hp : ∀ k, p (k + 1) = z (k + 1) + β k • p k) (hpq : ∀ k, ⟪diag 1 κ (p (k + 1)), p k⟫_ℝ = 0)
    (hα : ∀ k, α k * ⟪diag 1 κ (p k), p k⟫_ℝ = ⟪diag 1 κ (e k), p k⟫_ℝ)
    (he : ∀ k, e (k + 1) = e k - α k • p k) :
    ⟪diag 1 κ (e 5), e 5⟫_ℝ ≤ 1 / 10 ^ 30 * ⟪diag 1 κ (e 0), e 0⟫_ℝ := by
  have hκ0 : 0 < κ := by linarith
  have h := flexible_cg_energy_le (A := (diag 1 κ : Plane →ₗ[ℝ] Plane)) (diag_isSymmetric 1 κ)
    (fun x => (by positivity : 0 ≤ 1 * ‖x‖ ^ 2).trans (le_inner_diag hκ x)) (θ := 1 / 1000) hp0 hp
    hpq hα he (fun k => ?_) 5
  · exact h.trans_eq (by norm_num)
  · change ⟪diag 1 κ (e k - z k), e k - z k⟫_ℝ ≤ (1 / 1000) ^ 2 * ⟪diag 1 κ (e k), e k⟫_ℝ
    have h1 := sq_le_sq' (abs_le.mp (hs k)).1 (abs_le.mp (hs k)).2
    have h2 := sq_le_sq' (abs_le.mp (ht k)).1 (abs_le.mp (ht k)).2
    have h3 : e k - z k = diag (-s k) (-t k) (e k) := by
      rw [hz, diag_mul]
      refine ext_plane ?_ ?_
      · rw [PiLp.sub_apply, diag_zero, diag_zero]
        ring
      · rw [PiLp.sub_apply, diag_one, diag_one, div_mul_cancel₀ _ hκ0.ne']
        ring
    rw [h3, diag_mul, inner_plane, inner_plane]
    simp only [diag_zero, diag_one]
    nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg (e k 0)),
      mul_le_mul_of_nonneg_right h2 (mul_nonneg hκ0.le (sq_nonneg (e k 1)))]

/-- **The loss `δ ^ 2` is attained** when the exact step gives the solution. -/
theorem inexact_step_attained {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {A : H →ₗ[ℝ] H} (hA : A.IsSymmetric) (hA0 : ∀ x, 0 ≤ ⟪A x, x⟫_ℝ) (e : H) {δ : ℝ}
    (hδ : 0 ≤ δ) :
    ⟪A (e - (1 + δ) • e), e - (1 + δ) • e⟫_ℝ = δ ^ 2 * ⟪A e, e⟫_ℝ ∧
      ⟪A (e - (1 + δ) • e), e - (1 + δ) • e⟫_ℝ ≤ δ ^ 2 * ⟪A e, e⟫_ℝ := by
  constructor
  · rw [show e - (1 + δ) • e = (-δ) • e by module, map_smul, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real]
    ring
  · have h := energy_inexact_step_le hA hA0 (e := e) (p := e) (α := 1) (α' := 1 + δ) (δ := δ)
      (one_mul _) (by simp [abs_of_nonneg hδ])
    simpa using h

/-- **Steepest descent with two digits in the step length** loses nearly nothing: for eigenvalues
`1` and `9` the factor of the energy is `0.64`, and `0.6401` with a relative error of one
percent. -/
theorem steepest_descent_two_digits (e : Plane) {α α' : ℝ}
    (hα : α = ‖diag 1 9 e‖ ^ 2 / ⟪diag 1 9 (diag 1 9 e), diag 1 9 e⟫_ℝ)
    (hα' : |α' - α| ≤ 1 / 100 * |α|) :
    ⟪diag 1 9 (e - α' • diag 1 9 e), e - α' • diag 1 9 e⟫_ℝ ≤
      6401 / 10000 * ⟪diag 1 9 e, e⟫_ℝ := by
  have hm : ∀ x, 1 * ‖x‖ ^ 2 ≤ ⟪diag 1 9 x, x⟫_ℝ := le_inner_diag (by norm_num)
  have h0 : α * ⟪diag 1 9 (diag 1 9 e), diag 1 9 e⟫_ℝ = ⟪diag 1 9 e, diag 1 9 e⟫_ℝ := by
    rw [hα, real_inner_self_eq_norm_sq]
    refine div_mul_cancel_of_imp fun h1 => ?_
    have h2 := hm (diag 1 9 e)
    rw [h1, one_mul] at h2
    exact le_antisymm h2 (sq_nonneg _)
  have h1 := energy_inexact_step_le (A := (diag 1 9 : Plane →ₗ[ℝ] Plane)) (diag_isSymmetric 1 9)
    (fun x => (by positivity : (0 : ℝ) ≤ 1 * ‖x‖ ^ 2).trans (hm x)) (e := e) h0 hα'
  have h2 := steepest_descent_energy_le (A := (diag 1 9 : Plane →ₗ[ℝ] Plane))
    (diag_isSymmetric 1 9) one_pos (by norm_num) hm (inner_diag_le (by norm_num)) e
  rw [hα] at h1
  refine h1.trans ((add_le_add h2 le_rfl).trans (le_of_eq ?_))
  change _ * ⟪diag 1 9 e, e⟫_ℝ + _ * ⟪diag 1 9 e, e⟫_ℝ = _
  ring

end NumericalAnalysis.Test
