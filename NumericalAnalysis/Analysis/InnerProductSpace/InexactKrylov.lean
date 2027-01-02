/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Analysis.Matrix.QR

/-!
# Krylov methods with inexact products and variable preconditioners

The products by the matrix, or the applications of the preconditioner, have errors that can be large
and change at each step: a lower precision, an inner iteration, an approximate assembly.

## Main results

* `mul_abs_coeff_le`: in a least squares problem the coefficient of a vector is small if the other
  vectors are enough for a small residual.
* `norm_residual_inexact_gmres_le`: GMRES with inexact products (Simoncini and Szyld, van den Eshof
  and Sleijpen). The allowed error of a product is inversely proportional to the residual before it.
* `flexible_cg_energy_le`: conjugate gradients with any preconditioner at each step.
* `energy_inexact_step_le`: a relative error `δ` of the step length costs only `δ ^ 2`.
-/

@[expose] public section

open scoped InnerProductSpace

namespace NumericalAnalysis

/-! ### GMRES -/

section Gmres

variable {ι V W : Type*} [Fintype ι] [NormedAddCommGroup W] [InnerProductSpace ℝ W] {p : ι → W}
  {r : W} {y : ι → ℝ}

/-- **Coefficients of a least squares problem**: if a combination `c` without `p i` has a small
residual, then the coefficient `y i` of the solution is small. -/
theorem mul_abs_coeff_le {c : ι → ℝ} {i : ι} {σ : ℝ}
    (hσ : ∀ z : ι → ℝ, σ * |z i| ≤ ‖∑ j, z j • p j‖)
    (hy : ∀ z : ι → ℝ, ‖∑ j, y j • p j - r‖ ≤ ‖∑ j, z j • p j - r‖) (hc : c i = 0) :
    σ * |y i| ≤ ‖∑ j, c j • p j - r‖ := by
  let B : (ι → ℝ) →ₗ[ℝ] W := Fintype.linearCombination ℝ p
  have h1 := norm_sub_sq_eq_of_inner_eq_zero B ((norm_sub_le_iff_inner_eq_zero B).mp hy) c
  have h2 := hσ (c - y)
  rw [Pi.sub_apply, hc, zero_sub, abs_neg] at h2
  refine h2.trans (le_of_sq_le_sq ?_ (norm_nonneg _))
  change ‖B (c - y)‖ ^ 2 ≤ ‖B c - r‖ ^ 2
  rw [h1]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- **GMRES with inexact products.** The vectors `v i` are the stored basis, with any loss of
orthogonality, and `p i` the computed products by `A`. A combination without the vector `i` has a
residual at most `ρ i`, for instance the one computed before the product `i`. If the error of this
product is at most `σ i * τ i / ρ i`, the true residual exceeds the computed one at most by
`∑ i, τ i`. -/
theorem norm_residual_inexact_gmres_le [AddCommGroup V] [Module ℝ V] (A : V →ₗ[ℝ] W) {b : W}
    {x₀ : V} {v : ι → V} {σ ρ τ : ι → ℝ} (hσ0 : ∀ i, 0 < σ i)
    (hσ : ∀ i, ∀ z : ι → ℝ, σ i * |z i| ≤ ‖∑ j, z j • p j‖)
    (hy : ∀ z : ι → ℝ, ‖∑ j, y j • p j - r‖ ≤ ‖∑ j, z j • p j - r‖)
    (hρ : ∀ i, ∃ c : ι → ℝ, c i = 0 ∧ ‖∑ j, c j • p j - r‖ ≤ ρ i)
    (hτ : ∀ i, ρ i * ‖p i - A (v i)‖ ≤ σ i * τ i) :
    ‖b - A (x₀ + ∑ j, y j • v j)‖ ≤
      ‖∑ j, y j • p j - r‖ + ‖b - A x₀ - r‖ + ∑ i, τ i := by
  have h1 : b - A (x₀ + ∑ j, y j • v j) =
      -(∑ j, y j • p j - r) + (b - A x₀ - r) + ∑ j, y j • (p j - A (v j)) := by
    simp only [map_add, map_sum, map_smul, smul_sub, Finset.sum_sub_distrib]
    abel
  rw [h1]
  refine norm_add₃_le.trans (add_le_add (add_le_add (norm_neg _).le le_rfl)
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)))
  obtain ⟨c, hc, h2⟩ := hρ i
  have h3 := (mul_abs_coeff_le (hσ i) hy hc).trans h2
  rw [norm_smul, Real.norm_eq_abs]
  refine le_of_mul_le_mul_left ?_ (hσ0 i)
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right h3 (norm_nonneg _)).trans (hτ i)

/-- The constants `σ i` of `norm_residual_inexact_gmres_le` for an orthonormal basis, if
`a * ‖x‖ ≤ ‖A x‖`. -/
theorem mul_abs_le_norm_sum_of_orthonormal [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {A : V →ₗ[ℝ] W} {v : ι → V} (hv : Orthonormal ℝ v) {a φ : ℝ} (ha : ∀ x, a * ‖x‖ ≤ ‖A x‖)
    (hφ : ∑ i, ‖p i - A (v i)‖ ^ 2 ≤ φ ^ 2) (hφ0 : 0 ≤ φ) (hφa : φ ≤ a) (i : ι) (z : ι → ℝ) :
    (a - φ) * |z i| ≤ ‖∑ j, z j • p j‖ := by
  have h1 : ‖∑ j, z j • v j‖ ^ 2 = ∑ j, z j ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hv.inner_sum]
    simp [sq]
  have h2 : |z i| ≤ ‖∑ j, z j • v j‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [h1, sq_abs]
    exact Finset.single_le_sum (f := fun j => z j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have h3 : ‖∑ j, z j • (p j - A (v j))‖ ≤ φ * ‖∑ j, z j • v j‖ := by
    refine (norm_sum_le _ _).trans (le_of_sq_le_sq ?_ (by positivity))
    simp only [norm_smul, Real.norm_eq_abs]
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    rw [mul_pow, h1, mul_comm]
    simp only [sq_abs]
    gcongr
  have h4 : A (∑ j, z j • v j) = ∑ j, z j • p j - ∑ j, z j • (p j - A (v j)) := by
    simp only [map_sum, map_smul, smul_sub, Finset.sum_sub_distrib]
    abel
  have h5 := (ha _).trans ((congrArg norm h4).trans_le (norm_sub_le _ _))
  nlinarith [mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hφa)]

end Gmres

/-! ### Conjugate gradients -/

section Flexible

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {A : H →ₗ[ℝ] H}

/-- **One step of the flexible conjugate gradients.** The preconditioned residual `z` is arbitrary;
the direction `p` is conjugate only to the previous one, `q`. The new error is conjugate to `p`,
and it is the smallest one for corrections in the plane of `z` and `q`. -/
theorem energy_flexible_step_le (hA : A.IsSymmetric) (hA0 : ∀ x, 0 ≤ ⟪A x, x⟫_ℝ) {e p q z : H}
    {α β : ℝ} (hp : p = z + β • q) (hpq : ⟪A p, q⟫_ℝ = 0) (he : ⟪A e, q⟫_ℝ = 0)
    (hα : α * ⟪A p, p⟫_ℝ = ⟪A e, p⟫_ℝ) :
    ⟪A (e - α • p), p⟫_ℝ = 0 ∧ ∀ c d : ℝ, ⟪A (e - α • p), e - α • p⟫_ℝ ≤
      ⟪A (e - (c • z + d • q)), e - (c • z + d • q)⟫_ℝ := by
  have h1 : ⟪A (e - α • p), p⟫_ℝ = 0 := by
    rw [map_sub, map_smul, inner_sub_left, inner_smul_left, RCLike.conj_to_real, hα, sub_self]
  have h2 : ⟪A (e - α • p), q⟫_ℝ = 0 := by
    rw [map_sub, map_smul, inner_sub_left, inner_smul_left, hpq, he, mul_zero, sub_zero]
  refine ⟨h1, fun c d => ?_⟩
  obtain ⟨w, hw, h3⟩ : ∃ w, e - (c • z + d • q) = e - α • p + w ∧ ⟪A (e - α • p), w⟫_ℝ = 0 := by
    refine ⟨(α - c) • p + (c * β - d) • q, ?_, ?_⟩
    · rw [eq_sub_of_add_eq hp.symm]
      module
    · rw [inner_add_right, inner_smul_right, inner_smul_right, h1, h2, mul_zero, mul_zero, add_zero]
  have h4 : ⟪A w, e - α • p⟫_ℝ = 0 := by rw [hA, real_inner_comm, h3]
  rw [hw, map_add, inner_add_left, inner_add_right, inner_add_right, h3, h4, add_zero, zero_add]
  exact le_add_of_nonneg_right (hA0 w)

/-- **Convergence of the flexible conjugate gradients** (Golub and Ye, Notay). The preconditioner
can change at each step, for instance because it is applied in low precision. If `z k` approximates
the error `e k` with relative error `θ` in energy, each step reduces the energy error at least by
`θ`. -/
theorem flexible_cg_energy_le (hA : A.IsSymmetric) (hA0 : ∀ x, 0 ≤ ⟪A x, x⟫_ℝ) {e p z : ℕ → H}
    {α β : ℕ → ℝ} {θ : ℝ} (hp0 : p 0 = z 0) (hp : ∀ k, p (k + 1) = z (k + 1) + β k • p k)
    (hpq : ∀ k, ⟪A (p (k + 1)), p k⟫_ℝ = 0) (hα : ∀ k, α k * ⟪A (p k), p k⟫_ℝ = ⟪A (e k), p k⟫_ℝ)
    (he : ∀ k, e (k + 1) = e k - α k • p k)
    (hz : ∀ k, ⟪A (e k - z k), e k - z k⟫_ℝ ≤ θ ^ 2 * ⟪A (e k), e k⟫_ℝ) (n : ℕ) :
    ⟪A (e n), e n⟫_ℝ ≤ (θ ^ 2) ^ n * ⟪A (e 0), e 0⟫_ℝ := by
  have h1 : ∀ k, ⟪A (e (k + 1)), p k⟫_ℝ = 0 ∧
      ⟪A (e (k + 1)), e (k + 1)⟫_ℝ ≤ θ ^ 2 * ⟪A (e k), e k⟫_ℝ := fun k => by
    induction k with
    | zero =>
      obtain ⟨h2, h3⟩ := energy_flexible_step_le hA hA0 (q := 0) (β := 0) (z := z 0) (p := p 0)
        (by rw [hp0, smul_zero, add_zero]) (inner_zero_right _) (inner_zero_right _) (hα 0)
      rw [he]
      exact ⟨h2, (h3 1 0).trans (by simpa using hz 0)⟩
    | succ k ih =>
      obtain ⟨h2, h3⟩ := energy_flexible_step_le hA hA0 (hp k) (hpq k) ih.1 (hα (k + 1))
      rw [he (k + 1)]
      exact ⟨h2, (h3 1 0).trans (by simpa using hz (k + 1))⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    exact (h1 n).2.trans (mul_le_mul_of_nonneg_left ih (sq_nonneg θ))

/-- **The step length needs few digits**: with the relative error `δ` the energy of the new error is
larger than the smallest one by at most `δ ^ 2` times the energy of the previous error. -/
theorem energy_inexact_step_le (hA : A.IsSymmetric) (hA0 : ∀ x, 0 ≤ ⟪A x, x⟫_ℝ) {e p : H}
    {α α' δ : ℝ} (hα : α * ⟪A p, p⟫_ℝ = ⟪A e, p⟫_ℝ) (hδ : |α' - α| ≤ δ * |α|) :
    ⟪A (e - α' • p), e - α' • p⟫_ℝ ≤
      ⟪A (e - α • p), e - α • p⟫_ℝ + δ ^ 2 * ⟪A e, e⟫_ℝ := by
  have h1 : ⟪A p, e⟫_ℝ = ⟪A e, p⟫_ℝ := by rw [hA, real_inner_comm]
  have h2 : ∀ t : ℝ, ⟪A (e - t • p), e - t • p⟫_ℝ =
      ⟪A e, e⟫_ℝ - 2 * t * (α * ⟪A p, p⟫_ℝ) + t ^ 2 * ⟪A p, p⟫_ℝ := fun t => by
    simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, h1, hα]
    ring
  have h3 := hA0 (e - α • p)
  have h4 : (α' - α) ^ 2 ≤ δ ^ 2 * α ^ 2 := by
    rw [← sq_abs, ← sq_abs α, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hδ 2
  rw [h2] at h3 ⊢
  rw [h2]
  nlinarith [mul_le_mul_of_nonneg_right h4 (hA0 p), mul_le_mul_of_nonneg_left h3 (sq_nonneg δ)]

end Flexible

end NumericalAnalysis
