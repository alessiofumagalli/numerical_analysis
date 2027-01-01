/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Variational.Brezzi
public import NumericalAnalysis.Variational.Elasticity

/-!
# The formulation of Hellinger and Reissner, abstract theory

Linear elasticity with the stress as unknown. `N` and `T` give the deviatoric part and the trace of
a stress, `D` its divergence. The symmetry of the stress is imposed by a rotation `p`, which is in
the same space as `N σ`, because a skew-symmetric matrix sees only the deviatoric part. With
symmetric stresses the space of the rotations is zero. All the constants are bounded in `l`, which
goes to infinity for an incompressible material.

## Main definitions

* `complianceForm`: the energy `(N σ, N τ) / (2 μ) + (T σ, T τ) / (d (2 μ + d l))`.
* `stressNorm`: the norm `(‖N τ‖² + ‖T τ‖² / d) ^ (1 / 2)` of a stress.
* `IsStressSolution`: the equations, tested with given spaces.
* `IsStableStress`: the properties of a stable choice of the discrete spaces.

## Main results

* `stress_well_posed`: existence, uniqueness and stability in Hilbert spaces.
* `isStableStress_of_divFree`: stability from two inf-sup conditions, where the one of the rotations
  uses stresses without divergence.
* `IsStableStress.existsUnique`: existence and uniqueness of the discrete solution.
* `IsStableStress.stress_error`: the error of the deviatoric part has constant one, the one of the
  trace has the constant of the inequality between trace and deviatoric part.
* `IsStableStress.multiplier_error`: error of the displacement and of the rotation.
* `IsStableStress.exists_interpolant`: the interpolant of the previous estimates.
* `IsStableStress.strong`: symmetric stresses, from a method with weak symmetry.
-/

@[expose] public section

open scoped InnerProductSpace

namespace NumericalAnalysis

variable {W X Y U : Type*} [AddCommGroup W] [Module ℝ W] [SeminormedAddCommGroup X]
  [InnerProductSpace ℝ X] [SeminormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [SeminormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- **The energy of the stresses**: `N` is the deviatoric part and `T` the trace, in dimension `d`,
`μ` and `l` are the constants of Lamé. -/
noncomputable def complianceForm (N : W →ₗ[ℝ] X) (T : W →ₗ[ℝ] Y) (μ l d : ℝ) :
    LinearMap.BilinForm ℝ W :=
  elasticForm N T (1 / (4 * μ)) (1 / (d * (2 * μ + d * l)))

/-- **The norm of a stress**, from its deviatoric part and its trace. -/
noncomputable def stressNorm (N : W →ₗ[ℝ] X) (T : W →ₗ[ℝ] Y) (d : ℝ) (τ : W) : ℝ :=
  √(‖N τ‖ ^ 2 + ‖T τ‖ ^ 2 / d)

variable {N : W →ₗ[ℝ] X} {T : W →ₗ[ℝ] Y} {D : W →ₗ[ℝ] U} {μ l d : ℝ}

theorem complianceForm_apply (σ τ : W) : complianceForm N T μ l d σ τ =
    1 / (2 * μ) * ⟪N σ, N τ⟫_ℝ + 1 / (d * (2 * μ + d * l)) * ⟪T σ, T τ⟫_ℝ := by
  rw [complianceForm, elasticForm_apply]
  ring

theorem stressNorm_sq (hd : 0 ≤ d) (τ : W) :
    stressNorm N T d τ ^ 2 = ‖N τ‖ ^ 2 + ‖T τ‖ ^ 2 / d := Real.sq_sqrt (by positivity)

theorem stressNorm_nonneg (τ : W) : 0 ≤ stressNorm N T d τ := Real.sqrt_nonneg _

theorem norm_le_stressNorm (hd : 0 ≤ d) (τ : W) : ‖N τ‖ ≤ stressNorm N T d τ :=
  Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (by positivity))

theorem norm_trace_le_stressNorm (hd : 0 < d) (τ : W) : ‖T τ‖ ≤ √d * stressNorm N T d τ := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (stressNorm_nonneg _))
  rw [mul_pow, Real.sq_sqrt hd.le, stressNorm_sq hd.le, mul_add, mul_div_cancel₀ _ hd.ne']
  exact le_add_of_nonneg_left (by positivity)

theorem stressNorm_neg (τ : W) : stressNorm N T d (-τ) = stressNorm N T d τ := by
  rw [stressNorm, map_neg, map_neg, norm_neg, norm_neg, stressNorm]

theorem stressNorm_add_le (hd : 0 ≤ d) (σ τ : W) :
    stressNorm N T d (σ + τ) ≤ stressNorm N T d σ + stressNorm N T d τ := by
  have h : ∀ x, stressNorm N T d x = formNorm (elasticForm N T (1 / 2) (1 / d)) x := fun x => by
    rw [formNorm, elasticForm_self, stressNorm]
    congr 1
    ring
  rw [h, h, h]
  exact formNorm_add_le elasticForm_isSymm
    (elasticForm_self_nonneg (by norm_num) (by positivity)) σ τ

/-- **The energy controls the deviatoric part and is bounded**, with constants that do not depend
on `l`. -/
theorem complianceForm_self_bounds (hμ : 0 < μ) (hl : 0 ≤ l) (hd : 0 < d) (τ : W) :
    ‖N τ‖ ^ 2 ≤ 2 * μ * complianceForm N T μ l d τ τ ∧
      2 * μ * complianceForm N T μ l d τ τ ≤ stressNorm N T d τ ^ 2 := by
  have h1 : 2 * μ * complianceForm N T μ l d τ τ =
      ‖N τ‖ ^ 2 + 2 * μ / (2 * μ + d * l) * (‖T τ‖ ^ 2 / d) := by
    rw [complianceForm_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    field_simp
  rw [h1, stressNorm_sq hd.le]
  refine ⟨le_add_of_nonneg_right (by positivity), add_le_add_right ?_ _⟩
  refine mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).2 ?_)
  exact le_add_of_nonneg_right (by positivity)

theorem complianceForm_isSymm : (complianceForm N T μ l d).IsSymm := elasticForm_isSymm

theorem complianceForm_self_nonneg (hμ : 0 < μ) (hl : 0 ≤ l) (hd : 0 < d) (τ : W) :
    0 ≤ complianceForm N T μ l d τ τ :=
  elasticForm_self_nonneg (by positivity) (by positivity) τ

/-- The energy in terms of the seminorms. -/
theorem sqrt_mul_formNorm_le (hμ : 0 < μ) (hl : 0 ≤ l) (hd : 0 < d) (τ : W) :
    √(2 * μ) * formNorm (complianceForm N T μ l d) τ ≤ stressNorm N T d τ := by
  rw [formNorm, ← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_iff.2 ⟨stressNorm_nonneg τ, (complianceForm_self_bounds hμ hl hd τ).2⟩

/-- The seminorms in terms of the energy, with a constant that depends on `l`. -/
theorem stressNorm_le_sqrt_mul_formNorm (hμ : 0 < μ) (hl : 0 ≤ l) (hd : 0 < d) (τ : W) :
    stressNorm N T d τ ≤ √(2 * μ + d * l) * formNorm (complianceForm N T μ l d) τ := by
  rw [formNorm, ← Real.sqrt_mul (by positivity), stressNorm]
  refine Real.sqrt_le_sqrt ?_
  have h1 : (2 * μ + d * l) * complianceForm N T μ l d τ τ =
      ‖N τ‖ ^ 2 + ‖T τ‖ ^ 2 / d + d * l / (2 * μ) * ‖N τ‖ ^ 2 := by
    rw [complianceForm_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    field_simp
    ring
  rw [h1]
  exact le_add_of_nonneg_right (by positivity)

theorem norm_le_sqrt_mul_formNorm (hμ : 0 < μ) (hl : 0 ≤ l) (hd : 0 < d) (τ : W) :
    ‖N τ‖ ≤ √(2 * μ) * formNorm (complianceForm N T μ l d) τ := by
  rw [formNorm, ← Real.sqrt_mul (by positivity)]
  exact Real.le_sqrt_of_sq_le (complianceForm_self_bounds hμ hl hd τ).1

/-- **The equations of Hellinger and Reissner with weak symmetry**, tested with the stresses in
`Wh`, the displacements in `Uh` and the rotations in `Rh`: `F` is the datum on the displacement at
the boundary and `g` the one of the equilibrium, `D σ = g`. The exact solution satisfies them for
all the conforming spaces. -/
structure IsStressSolution (N : W →ₗ[ℝ] X) (T : W →ₗ[ℝ] Y) (D : W →ₗ[ℝ] U) (μ l d : ℝ)
    (Wh : Submodule ℝ W) (Uh : Submodule ℝ U) (Rh : Submodule ℝ X) (F : W → ℝ) (g : U) (σ : W)
    (u : U) (p : X) : Prop where
  constitutive : ∀ τ ∈ Wh, complianceForm N T μ l d σ τ + ⟪D τ, u⟫_ℝ + ⟪N τ, p⟫_ℝ = F τ
  equilibrium : ∀ v ∈ Uh, ⟪D σ, v⟫_ℝ = ⟪g, v⟫_ℝ
  symmetry : ∀ r ∈ Rh, ⟪N σ, r⟫_ℝ = 0

/-- **Stable discrete spaces**: the divergence of a stress is a displacement, the trace of a stress
without divergence is bounded by the deviatoric part, and there are stresses with every divergence
and every asymmetry. -/
structure IsStableStress (N : W →ₗ[ℝ] X) (T : W →ₗ[ℝ] Y) (D : W →ₗ[ℝ] U) (d : ℝ)
    (Wh : Submodule ℝ W) (Uh : Submodule ℝ U) (Rh : Submodule ℝ X) (C₀ C₁ C₂ : ℝ) : Prop where
  trace_nonneg : 0 ≤ C₀
  div_nonneg : 0 ≤ C₁
  asym_nonneg : 0 ≤ C₂
  div_mem : ∀ τ ∈ Wh, D τ ∈ Uh
  trace_le : ∀ τ ∈ Wh, ‖D τ‖ = 0 → ‖T τ‖ ≤ C₀ * ‖N τ‖
  exists_stress : ∀ v ∈ Uh, ∀ r ∈ Rh, ∃ τ ∈ Wh, (∀ v' ∈ Uh, ⟪D τ, v'⟫_ℝ = ⟪v, v'⟫_ℝ) ∧
    (∀ r' ∈ Rh, ⟪N τ, r'⟫_ℝ = ⟪r, r'⟫_ℝ) ∧ stressNorm N T d τ ≤ C₁ * ‖v‖ + C₂ * ‖r‖

variable {Wh : Submodule ℝ W} {Uh : Submodule ℝ U} {Rh : Submodule ℝ X} {C₀ C₁ C₂ : ℝ} {F : W → ℝ}
  {g : U} {σ σh z : W} {u uh : U} {p ph : X}

/-- The equations of the error. -/
theorem IsStressSolution.sub (h : IsStressSolution N T D μ l d Wh Uh Rh F g σ u p)
    (hh : IsStressSolution N T D μ l d Wh Uh Rh F g σh uh ph) :
    IsStressSolution N T D μ l d Wh Uh Rh 0 0 (σ - σh) (u - uh) (p - ph) where
  constitutive τ hτ := by
    have h1 := h.constitutive τ hτ
    have h2 := hh.constitutive τ hτ
    rw [LinearMap.BilinForm.sub_left, inner_sub_right, inner_sub_right, Pi.zero_apply]
    linarith
  equilibrium v hv := by
    rw [map_sub, inner_sub_left, h.equilibrium v hv, hh.equilibrium v hv, sub_self, inner_zero_left]
  symmetry r hr := by
    rw [map_sub, inner_sub_left, h.symmetry r hr, hh.symmetry r hr, sub_self]

/-- **Error of the stress**, for a discrete `z` with the discrete divergence and the discrete
asymmetry of `σ`, and a discrete rotation `r`. -/
theorem IsStableStress.stress_error (hs : IsStableStress N T D d Wh Uh Rh C₀ C₁ C₂) (hμ : 0 < μ)
    (hl : 0 ≤ l) (hd : 0 < d) (h : IsStressSolution N T D μ l d Wh Uh Rh F g σ u p)
    (hh : IsStressSolution N T D μ l d Wh Uh Rh F g σh uh ph) (hσh : σh ∈ Wh) (hph : ph ∈ Rh)
    (hz : z ∈ Wh) (hzD : ∀ v ∈ Uh, ⟪D (σ - z), v⟫_ℝ = 0) (hzN : ∀ r ∈ Rh, ⟪N (σ - z), r⟫_ℝ = 0)
    {r : X} (hr : r ∈ Rh) :
    complianceForm N T μ l d (σ - σh) (σ - σh) ≤
        complianceForm N T μ l d (σ - z) (σ - z) + (√(2 * μ) * ‖p - r‖) ^ 2 ∧
      ‖N (σ - σh)‖ ^ 2 ≤ stressNorm N T d (σ - z) ^ 2 + (2 * μ * ‖p - r‖) ^ 2 ∧
      ‖T (σ - σh)‖ ≤ ‖T (σ - z)‖ + C₀ * (stressNorm N T d (σ - z) + 2 * μ * ‖p - r‖) := by
  have hmem : σh - z ∈ Wh := Wh.sub_mem hσh hz
  have he := h.sub hh
  -- the difference from `z` has no divergence and no discrete asymmetry
  have hsub : σh - z = σ - z - (σ - σh) := (sub_sub_sub_cancel_left _ _ _).symm
  have hD : ‖D (σh - z)‖ = 0 := by
    rw [← sq_eq_zero_iff, ← real_inner_self_eq_norm_sq]
    nth_rewrite 1 [hsub]
    rw [map_sub D (σ - z), inner_sub_left, hzD _ (hs.div_mem _ hmem),
      he.equilibrium _ (hs.div_mem _ hmem), inner_zero_left, sub_zero]
  have hN : ⟪N (σh - z), r - ph⟫_ℝ = 0 := by
    rw [hsub, map_sub N (σ - z), inner_sub_left, hzN _ (Rh.sub_mem hr hph),
      he.symmetry _ (Rh.sub_mem hr hph), sub_zero]
  have h2μ : 0 < √(2 * μ) := Real.sqrt_pos.2 (by positivity)
  have h2μ' : √(2 * μ) * √(2 * μ) = 2 * μ := Real.mul_self_sqrt (by positivity)
  have h1 : |complianceForm N T μ l d (σ - σh) (σh - z)| ≤
      √(2 * μ) * ‖p - r‖ * formNorm (complianceForm N T μ l d) (σh - z) := by
    have h3 := he.constitutive _ hmem
    have h4 : ⟪D (σh - z), u - uh⟫_ℝ = 0 := abs_nonpos_iff.1
      ((abs_real_inner_le_norm _ _).trans_eq (by rw [hD, zero_mul]))
    rw [h4, ← sub_add_sub_cancel p r ph, inner_add_right, hN, Pi.zero_apply, add_zero,
      add_zero] at h3
    rw [eq_neg_of_add_eq_zero_left h3, abs_neg]
    refine (abs_real_inner_le_norm _ _).trans ?_
    have h5 := mul_le_mul_of_nonneg_right (norm_le_sqrt_mul_formNorm (N := N) (T := T) hμ hl hd
      (σh - z)) (norm_nonneg (p - r))
    linarith
  obtain ⟨h2, h3⟩ := galerkin_energy_le complianceForm_isSymm
    (complianceForm_self_nonneg hμ hl hd) (by positivity) h1
  refine ⟨h2, ?_, ?_⟩
  · have h4 := (complianceForm_self_bounds (N := N) (T := T) hμ hl hd (σ - σh)).1
    have h5 := (complianceForm_self_bounds (N := N) (T := T) hμ hl hd (σ - z)).2
    have h6 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * μ)
    rw [mul_add (2 * μ), mul_pow, sq √(2 * μ), h2μ'] at h6
    linarith
  · have h4 := hs.trace_le _ hmem hD
    have h5 := norm_le_sqrt_mul_formNorm (N := N) (T := T) hμ hl hd (σh - z)
    have h6 := mul_le_mul_of_nonneg_left h3 h2μ.le
    have h7 := sqrt_mul_formNorm_le (N := N) (T := T) hμ hl hd (σ - z)
    rw [mul_add √(2 * μ), ← mul_assoc √(2 * μ) √(2 * μ), h2μ'] at h6
    have h8 : T (σ - σh) = T (σ - z) - T (σh - z) := by
      rw [← map_sub, sub_sub_sub_cancel_right]
    rw [h8]
    refine (norm_sub_le _ _).trans (add_le_add_right (h4.trans ?_) _)
    exact mul_le_mul_of_nonneg_left (by linarith) hs.trace_nonneg

/-- **Error of the displacement and of the rotation**: `v` is the projection of `u` on the discrete
displacements, and `r` is any discrete rotation. -/
theorem IsStableStress.multiplier_error (hs : IsStableStress N T D d Wh Uh Rh C₀ C₁ C₂)
    (hμ : 0 < μ) (hl : 0 ≤ l) (hd : 0 < d) (h : IsStressSolution N T D μ l d Wh Uh Rh F g σ u p)
    (hh : IsStressSolution N T D μ l d Wh Uh Rh F g σh uh ph) (hσh : σh ∈ Wh) (huh : uh ∈ Uh)
    (hph : ph ∈ Rh) (hz : z ∈ Wh) (hzD : ∀ v ∈ Uh, ⟪D (σ - z), v⟫_ℝ = 0)
    (hzN : ∀ r ∈ Rh, ⟪N (σ - z), r⟫_ℝ = 0) {r : X} (hr : r ∈ Rh) {v : U} (hv : v ∈ Uh)
    (huv : ∀ v' ∈ Uh, ⟪u - v, v'⟫_ℝ = 0) :
    ‖v - uh‖ ≤ C₁ * (stressNorm N T d (σ - z) / (2 * μ) + 2 * ‖p - r‖) ∧
      ‖r - ph‖ ≤ C₂ * (stressNorm N T d (σ - z) / (2 * μ) + 2 * ‖p - r‖) := by
  have he := h.sub hh
  have h2μ : 0 < √(2 * μ) := Real.sqrt_pos.2 (by positivity)
  have h2μ' : √(2 * μ) * √(2 * μ) = 2 * μ := Real.mul_self_sqrt (by positivity)
  set e := stressNorm N T d (σ - z) / (2 * μ) + 2 * ‖p - r‖
  -- the constitutive equation without the two multipliers
  have key : ∀ τ ∈ Wh, |⟪D τ, v - uh⟫_ℝ + ⟪N τ, r - ph⟫_ℝ| ≤ e * stressNorm N T d τ :=
      fun τ hτ => by
    have h1 := he.constitutive τ hτ
    have h2 : ⟪D τ, u - uh⟫_ℝ = ⟪D τ, v - uh⟫_ℝ := by
      rw [← sub_add_sub_cancel u v uh, inner_add_right, real_inner_comm, huv _ (hs.div_mem τ hτ),
        zero_add]
    rw [h2, ← sub_add_sub_cancel p r ph, inner_add_right, Pi.zero_apply] at h1
    have h3 : ⟪D τ, v - uh⟫_ℝ + ⟪N τ, r - ph⟫_ℝ =
        -(complianceForm N T μ l d (σ - σh) τ + ⟪N τ, p - r⟫_ℝ) := by linarith
    have h4 := abs_le_formNorm_mul complianceForm_isSymm
      (complianceForm_self_nonneg (N := N) (T := T) hμ hl hd) (σ - σh) τ
    have h5 := (hs.stress_error hμ hl hd h hh hσh hph hz hzD hzN hr).1
    have h6 : formNorm (complianceForm N T μ l d) (σ - σh) ≤
        formNorm (complianceForm N T μ l d) (σ - z) + √(2 * μ) * ‖p - r‖ := by
      refine le_of_sq_le_sq ?_ (add_nonneg (formNorm_nonneg _) (by positivity))
      have h7 : 0 ≤ 2 * formNorm (complianceForm N T μ l d) (σ - z) * (√(2 * μ) * ‖p - r‖) :=
        mul_nonneg (mul_nonneg zero_le_two (formNorm_nonneg _)) (by positivity)
      rw [add_sq, formNorm_sq (complianceForm_self_nonneg hμ hl hd _),
        formNorm_sq (complianceForm_self_nonneg hμ hl hd _)]
      linarith
    have h7 := sqrt_mul_formNorm_le (N := N) (T := T) hμ hl hd (σ - z)
    have h8 := sqrt_mul_formNorm_le (N := N) (T := T) hμ hl hd τ
    have h9 := norm_le_stressNorm (N := N) (T := T) hd.le τ
    have h10 : formNorm (complianceForm N T μ l d) (σ - σh) *
        formNorm (complianceForm N T μ l d) τ ≤
          (stressNorm N T d (σ - z) / (2 * μ) + ‖p - r‖) * stressNorm N T d τ := by
      have h11 : √(2 * μ) * formNorm (complianceForm N T μ l d) (σ - σh) ≤
          stressNorm N T d (σ - z) + 2 * μ * ‖p - r‖ := by
        have := mul_le_mul_of_nonneg_left h6 h2μ.le
        rw [mul_add √(2 * μ), ← mul_assoc √(2 * μ) √(2 * μ), h2μ'] at this
        linarith
      have h12 := mul_le_mul h11 h8 (mul_nonneg h2μ.le (formNorm_nonneg _))
        ((mul_nonneg h2μ.le (formNorm_nonneg _)).trans h11)
      rw [mul_mul_mul_comm, h2μ'] at h12
      refine le_of_mul_le_mul_left (h12.trans_eq ?_) (by positivity : 0 < 2 * μ)
      field_simp
    rw [h3, abs_neg]
    refine (abs_add_le _ _).trans ?_
    have h11 := (abs_real_inner_le_norm (N τ) (p - r)).trans
      (mul_le_mul_of_nonneg_right h9 (norm_nonneg _))
    simp only [e]
    linarith
  have he0 : 0 ≤ e := by
    have := stressNorm_nonneg (N := N) (T := T) (d := d) (σ - z)
    positivity
  have finish : ∀ {t c s : ℝ}, 0 ≤ t → t ^ 2 ≤ e * s → s ≤ c * t → 0 ≤ c → t ≤ c * e :=
    fun {t c s} h0 h1 h2 hc => by
      rcases h0.eq_or_lt with h3 | h3
      · rw [← h3]
        exact mul_nonneg hc he0
      · refine le_of_mul_le_mul_right ?_ h3
        have := mul_le_mul_of_nonneg_left h2 he0
        linarith [sq t]
  constructor
  · obtain ⟨τ, hτ, h1, h2, h3⟩ := hs.exists_stress _ (Uh.sub_mem hv huh) 0 Rh.zero_mem
    have h4 := key τ hτ
    rw [h1 _ (Uh.sub_mem hv huh), h2 _ (Rh.sub_mem hr hph), inner_zero_left, add_zero,
      real_inner_self_eq_norm_sq] at h4
    rw [norm_zero, mul_zero, add_zero] at h3
    exact finish (norm_nonneg _) ((le_abs_self _).trans h4) h3 hs.div_nonneg
  · obtain ⟨τ, hτ, h1, h2, h3⟩ := hs.exists_stress 0 Uh.zero_mem _ (Rh.sub_mem hr hph)
    have h4 := key τ hτ
    rw [h1 _ (Uh.sub_mem hv huh), h2 _ (Rh.sub_mem hr hph), inner_zero_left, zero_add,
      real_inner_self_eq_norm_sq] at h4
    rw [norm_zero, mul_zero, zero_add] at h3
    exact finish (norm_nonneg _) ((le_abs_self _).trans h4) h3 hs.asym_nonneg

/-- The norm of a stress is the norm of a linear map. -/
theorem exists_norm_eq_stressNorm (N : W →ₗ[ℝ] X) (T : W →ₗ[ℝ] Y) (hd : 0 ≤ d) :
    ∃ G : W →ₗ[ℝ] WithLp 2 (SeparationQuotient X × SeparationQuotient Y),
      ∀ τ, ‖G τ‖ = stressNorm N T d τ := by
  refine ⟨prodL2 X Y ∘ₗ N.prod ((√d)⁻¹ • T), fun τ => ?_⟩
  rw [stressNorm, ← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq]
  congr 1
  refine (inner_prodL2 _ _).trans ?_
  change ⟪N τ, N τ⟫_ℝ + ⟪(√d)⁻¹ • T τ, (√d)⁻¹ • T τ⟫_ℝ = _
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hd]
  ring

/-- **Stability from two inf-sup conditions**: one for the displacements, with any asymmetry, and
one for the rotations, with stresses without divergence that come from the Stokes problem. -/
theorem isStableStress_of_divFree [FiniteDimensional ℝ Wh] [FiniteDimensional ℝ Uh]
    [FiniteDimensional ℝ Rh] (hd : 0 ≤ d) {A B : ℝ} (hC₀ : 0 ≤ C₀) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hmem : ∀ τ ∈ Wh, D τ ∈ Uh) (htr : ∀ τ ∈ Wh, ‖D τ‖ = 0 → ‖T τ‖ ≤ C₀ * ‖N τ‖)
    (hD : ∀ τ ∈ Wh, stressNorm N T d τ = 0 → ‖D τ‖ = 0)
    (hdiv : ∀ v ∈ Uh, ∃ τ ∈ Wh, ‖v‖ ^ 2 ≤ ⟪v, D τ⟫_ℝ ∧ stressNorm N T d τ ≤ A * ‖v‖)
    (hasym : ∀ r ∈ Rh, ∃ τ ∈ Wh, ‖D τ‖ = 0 ∧ ‖r‖ ^ 2 ≤ ⟪r, N τ⟫_ℝ ∧
      stressNorm N T d τ ≤ B * ‖r‖) :
    IsStableStress N T D d Wh Uh Rh C₀ (A * (1 + B)) B where
  trace_nonneg := hC₀
  div_nonneg := by positivity
  asym_nonneg := hB
  div_mem := hmem
  trace_le := htr
  exists_stress v hv r hr := by
    obtain ⟨G, hG⟩ := exists_norm_eq_stressNorm N T hd
    obtain ⟨τ₁, h1, h2⟩ := exists_forall_inner_eq (G := G ∘ₗ Wh.subtype) (D := D ∘ₗ Wh.subtype)
      (P := Uh.subtype) hA (fun τ h => hD τ τ.property ((hG τ).symm.trans h))
      (fun v => by
        obtain ⟨τ, hτ, h1, h2⟩ := hdiv v v.property
        exact ⟨⟨τ, hτ⟩, h1, (hG τ).trans_le h2⟩) v
    replace h2 : stressNorm N T d τ₁ ≤ A * ‖v‖ := (hG τ₁).symm.trans_le h2
    -- the stresses without divergence
    let W₀ := Wh ⊓ (nullSubmodule ℝ U).comap D
    obtain ⟨τ₂, h3, h4⟩ := exists_forall_inner_eq (G := G ∘ₗ W₀.subtype) (D := N ∘ₗ W₀.subtype)
      (P := Rh.subtype) hB (fun τ h => le_antisymm ((norm_le_stressNorm hd (τ : W)).trans_eq
        ((hG τ).symm.trans h)) (norm_nonneg _))
      (fun r => by
        obtain ⟨τ, hτ, h0, h1, h2⟩ := hasym r r.property
        exact ⟨⟨τ, hτ, h0⟩, h1, (hG τ).trans_le h2⟩) (r - N τ₁)
    replace h4 : stressNorm N T d τ₂ ≤ B * ‖r - N τ₁‖ := (hG τ₂).symm.trans_le h4
    refine ⟨τ₁ + τ₂, Wh.add_mem τ₁.property τ₂.property.1, fun v' h => ?_, fun r' h => ?_, ?_⟩
    · have h5 : ⟪D τ₂, v'⟫_ℝ = 0 := abs_nonpos_iff.1 ((abs_real_inner_le_norm _ _).trans_eq
        (by rw [show ‖D τ₂‖ = 0 from τ₂.property.2, zero_mul]))
      have h6 : ⟪v', D τ₁⟫_ℝ = ⟪v', v⟫_ℝ := h1 ⟨v', h⟩
      rw [map_add, inner_add_left, h5, add_zero, real_inner_comm, h6, real_inner_comm]
    · have h5 : ⟪r', N τ₂⟫_ℝ = ⟪r', r - N τ₁⟫_ℝ := h3 ⟨r', h⟩
      rw [map_add, real_inner_comm, inner_add_right, h5, inner_sub_right, real_inner_comm r']
      ring
    · have h5 : ‖r - N τ₁‖ ≤ ‖r‖ + A * ‖v‖ := (norm_sub_le _ _).trans
        (add_le_add_right ((norm_le_stressNorm hd (τ₁ : W)).trans h2) _)
      have h6 := mul_le_mul_of_nonneg_left h5 hB
      have h7 := stressNorm_add_le (N := N) (T := T) hd τ₁ τ₂
      linarith

/-- **The interpolant** of the error estimates, from any discrete stress `w`: `δ` bounds the part of
the error of the divergence that the discrete displacements see. -/
theorem IsStableStress.exists_interpolant [FiniteDimensional ℝ Uh] [FiniteDimensional ℝ Rh]
    (hs : IsStableStress N T D d Wh Uh Rh C₀ C₁ C₂) (hd : 0 ≤ d) (σ : W) {w : W} (hw : w ∈ Wh)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : ∀ v ∈ Uh, ⟪D (σ - w), v⟫_ℝ ≤ δ * ‖v‖) :
    ∃ z ∈ Wh, (∀ v ∈ Uh, ⟪D (σ - z), v⟫_ℝ = 0) ∧ (∀ r ∈ Rh, ⟪N (σ - z), r⟫_ℝ = 0) ∧
      stressNorm N T d (σ - z) ≤ (1 + C₂) * stressNorm N T d (σ - w) + C₁ * δ := by
  obtain ⟨v, hv, -, hv'⟩ := exists_projection Uh (D (σ - w))
  obtain ⟨r, hr, hrn, hr'⟩ := exists_projection Rh (N (σ - w))
  obtain ⟨τ, hτ, h1, h2, h3⟩ := hs.exists_stress v hv r hr
  have hvn : ‖v‖ ≤ δ := by
    have h4 := hv' v hv
    rw [inner_sub_left, real_inner_self_eq_norm_sq, sub_eq_zero] at h4
    have h5 := h4.symm.trans_le (hδ v hv)
    by_contra! h6
    nlinarith
  have hsub : σ - (w + τ) = σ - w - τ := sub_add_eq_sub_sub _ _ _
  refine ⟨w + τ, Wh.add_mem hw hτ, fun v' h => ?_, fun r' h => ?_, ?_⟩
  · rw [hsub, map_sub, inner_sub_left, h1 v' h, ← inner_sub_left, hv' v' h]
  · rw [hsub, map_sub, inner_sub_left, h2 r' h, ← inner_sub_left, hr' r' h]
  · have h4 := stressNorm_add_le (N := N) (T := T) hd (σ - w) (-τ)
    rw [stressNorm_neg, ← sub_eq_add_neg, ← hsub] at h4
    have h5 := mul_le_mul_of_nonneg_left hvn hs.div_nonneg
    have h6 := mul_le_mul_of_nonneg_left (hrn.trans
      (norm_le_stressNorm (N := N) (T := T) hd (σ - w))) hs.asym_nonneg
    linarith

/-- **Existence and uniqueness** of the discrete solution. -/
theorem IsStableStress.existsUnique [FiniteDimensional ℝ Wh] [FiniteDimensional ℝ Uh]
    [FiniteDimensional ℝ Rh] (hs : IsStableStress N T D d Wh Uh Rh C₀ C₁ C₂) (hμ : 0 < μ)
    (hl : 0 ≤ l) (hd : 0 < d) (hW : ∀ τ ∈ Wh, stressNorm N T d τ = 0 → τ = 0)
    (hU : ∀ v ∈ Uh, ‖v‖ = 0 → v = 0) (hR : ∀ r ∈ Rh, ‖r‖ = 0 → r = 0) (F : Module.Dual ℝ W)
    (g : U) : ∃! z : Wh × Uh × Rh,
      IsStressSolution N T D μ l d Wh Uh Rh F g z.1 (z.2.1 : U) (z.2.2 : X) := by
  -- a mixed method without stabilization, with the pair of the multipliers as pressure
  obtain ⟨G, hG⟩ := exists_stabilization N (√(1 / (d * (2 * μ + d * l))) • T)
    (by positivity : 0 < 2 * μ)
  have hG' : ∀ x y, ⟪G x, G y⟫_ℝ = complianceForm N T μ l d x y := fun x y => by
    rw [hG, complianceForm_apply, one_div (2 * μ)]
    change _ + ⟪√(1 / (d * (2 * μ + d * l))) • T x, √(1 / (d * (2 * μ + d * l))) • T y⟫_ℝ = _
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
      Real.mul_self_sqrt (by positivity)]
  let P : Uh × Rh →ₗ[ℝ] WithLp 2 (SeparationQuotient U × SeparationQuotient X) :=
    prodL2 U X ∘ₗ Uh.subtype.prodMap Rh.subtype
  let D' : Wh →ₗ[ℝ] WithLp 2 (SeparationQuotient U × SeparationQuotient X) :=
    -(prodL2 U X ∘ₗ (D.prod N) ∘ₗ Wh.subtype)
  have hPD : ∀ (q : Uh × Rh) (τ : Wh), ⟪P q, D' τ⟫_ℝ = -(⟪D τ, (q.1 : U)⟫_ℝ + ⟪N τ, (q.2 : X)⟫_ℝ) :=
    fun q τ => by
      change ⟪prodL2 U X _, -prodL2 U X _⟫_ℝ = _
      rw [inner_neg_right, real_inner_comm, inner_prodL2]
      rfl
  have hP : ∀ q : Uh × Rh, ‖P q‖ ^ 2 = ‖(q.1 : U)‖ ^ 2 + ‖(q.2 : X)‖ ^ 2 := fun q => by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    exact inner_prodL2 _ _
  have h1 := existsUnique_stabilized_mixed (G := G ∘ₗ Wh.subtype) (D := D') (P := P)
    (T := (0 : Uh × Rh →ₗ[ℝ] ℝ)) (C₁ := 0) (fun τ hτ => ?_) (fun q hq => ?_) (fun q => ?_)
    (F ∘ₗ Wh.subtype)
    (-((innerₗ U g ∘ₗ Uh.subtype) ∘ₗ LinearMap.fst ℝ Uh Rh))
  · refine (existsUnique_congr fun z => ?_).1 h1
    simp only [hPD, LinearMap.zero_apply, inner_zero_left, add_zero]
    constructor
    · rintro ⟨h2, h3⟩
      refine ⟨fun τ hτ => ?_, fun v hv => ?_, fun r hr => ?_⟩
      · have h4 := h2 ⟨τ, hτ⟩
        change ⟪G z.1, G τ⟫_ℝ - _ = F τ at h4
        rw [hG'] at h4
        change _ - -(⟪D τ, (z.2.1 : U)⟫_ℝ + ⟪N τ, (z.2.2 : X)⟫_ℝ) = _ at h4
        linarith
      · have h4 := h3 (⟨v, hv⟩, 0)
        change -(⟪D z.1, v⟫_ℝ + ⟪N z.1, (0 : X)⟫_ℝ) = -⟪g, v⟫_ℝ at h4
        rw [inner_zero_right] at h4
        linarith
      · have h4 := h3 (0, ⟨r, hr⟩)
        change -(⟪D z.1, (0 : U)⟫_ℝ + ⟪N z.1, r⟫_ℝ) = -⟪g, (0 : U)⟫_ℝ at h4
        rw [inner_zero_right, inner_zero_right] at h4
        linarith
    · intro h
      refine ⟨fun τ => ?_, fun q => ?_⟩
      · have h4 := h.constitutive τ τ.property
        change ⟪G z.1, G τ⟫_ℝ - _ = F τ
        rw [hG']
        linarith
      · change _ = -⟪g, (q.1 : U)⟫_ℝ
        rw [h.equilibrium _ q.1.property, h.symmetry _ q.2.property, add_zero]
  · -- the energy is definite
    have h2 : complianceForm N T μ l d τ τ = 0 := by
      rw [← hG', real_inner_self_eq_norm_sq]
      exact sq_eq_zero_iff.2 hτ
    rw [complianceForm_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      add_eq_zero_iff_of_nonneg (by positivity) (by positivity)] at h2
    refine Subtype.ext (hW τ τ.property ?_)
    rw [stressNorm, (mul_eq_zero.1 h2.1).resolve_left (by positivity),
      (mul_eq_zero.1 h2.2).resolve_left (by positivity), zero_div, add_zero, Real.sqrt_zero]
  · have h2 := hP q
    rw [hq, zero_pow two_ne_zero, eq_comm, add_eq_zero_iff_of_nonneg (by positivity)
      (by positivity), sq_eq_zero_iff, sq_eq_zero_iff] at h2
    exact Prod.ext (Subtype.ext (hU _ q.1.property h2.1)) (Subtype.ext (hR _ q.2.property h2.2))
  · obtain ⟨τ, hτ, h2, h3, -⟩ := hs.exists_stress _ q.1.property _ q.2.property
    refine ⟨-⟨τ, hτ⟩, ?_⟩
    rw [map_neg, inner_neg_right, hPD, h2 _ q.1.property, h3 _ q.2.property, hP,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    linarith

/-! ### Symmetric stresses -/

/-- **Stresses with exact symmetry**: if all the stresses of `Wh` without discrete asymmetry are in
`Ws`, the stresses of `Ws` are stable without rotations. -/
theorem IsStableStress.strong (hs : IsStableStress N T D d Wh Uh Rh C₀ C₁ C₂) {Ws : Submodule ℝ W}
    (h1 : Ws ≤ Wh) (h2 : ∀ τ ∈ Wh, (∀ r ∈ Rh, ⟪N τ, r⟫_ℝ = 0) → τ ∈ Ws) :
    IsStableStress N T D d Ws Uh ⊥ C₀ C₁ 0 where
  trace_nonneg := hs.trace_nonneg
  div_nonneg := hs.div_nonneg
  asym_nonneg := le_rfl
  div_mem τ hτ := hs.div_mem τ (h1 hτ)
  trace_le τ hτ := hs.trace_le τ (h1 hτ)
  exists_stress v hv r hr := by
    obtain ⟨τ, hτ, h3, h4, h5⟩ := hs.exists_stress v hv 0 Rh.zero_mem
    rw [norm_zero, mul_zero] at h5
    refine ⟨τ, h2 τ hτ fun r hr => (h4 r hr).trans (inner_zero_left r), h3, fun r' hr' => ?_, ?_⟩
    · rw [(Submodule.mem_bot ℝ).1 hr', inner_zero_right, inner_zero_right]
    · rwa [zero_mul]

/-- The rotation disappears from the equations if the stresses are orthogonal to it. -/
theorem IsStressSolution.strong (h : IsStressSolution N T D μ l d Wh Uh Rh F g σ u p)
    {Ws : Submodule ℝ W} (h1 : Ws ≤ Wh) (h2 : ∀ τ ∈ Ws, ⟪N τ, p⟫_ℝ = 0) :
    IsStressSolution N T D μ l d Ws Uh ⊥ F g σ u 0 where
  constitutive τ hτ := by
    rw [← h.constitutive τ (h1 hτ), h2 τ hτ, inner_zero_right]
  equilibrium := h.equilibrium
  symmetry r hr := by rw [(Submodule.mem_bot ℝ).1 hr, inner_zero_right]

/-- **Existence and uniqueness** of the discrete solution without rotations. -/
theorem IsStableStress.existsUnique_strong [FiniteDimensional ℝ Wh] [FiniteDimensional ℝ Uh]
    {C₂ : ℝ} (hs : IsStableStress N T D d Wh Uh ⊥ C₀ C₁ C₂) (hμ : 0 < μ) (hl : 0 ≤ l) (hd : 0 < d)
    (hW : ∀ τ ∈ Wh, stressNorm N T d τ = 0 → τ = 0) (hU : ∀ v ∈ Uh, ‖v‖ = 0 → v = 0)
    (F : Module.Dual ℝ W) (g : U) :
    ∃! z : Wh × Uh, IsStressSolution N T D μ l d Wh Uh ⊥ F g z.1 (z.2 : U) 0 := by
  obtain ⟨z, hz, huniq⟩ := hs.existsUnique hμ hl hd hW hU (fun r hr _ => (Submodule.mem_bot ℝ).1 hr)
    F g
  have h0 : ∀ r : (⊥ : Submodule ℝ X), (r : X) = 0 := fun r => (Submodule.mem_bot ℝ).1 r.property
  refine ⟨(z.1, z.2.1), ?_, fun y hy => ?_⟩
  · change IsStressSolution N T D μ l d Wh Uh ⊥ F g z.1 (z.2.1 : U) (z.2.2 : X) at hz
    rwa [h0] at hz
  · rw [← huniq (y.1, y.2, 0) hy]

section WellPosed

variable {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q] {N : V →L[ℝ] X}
  {T : V →L[ℝ] Y}

/-- **The problem in the stresses is well posed**, with bounds that do not depend on `l`. The norm
of `V` is the one of the stresses on the kernel of the constraint `b`, where the trace is bounded by
the deviatoric part. -/
theorem stress_well_posed (b : V →L[ℝ] Q →L[ℝ] ℝ) {β : ℝ} (hμ : 0 < μ) (hl : 0 ≤ l) (hd : 0 < d)
    (hβ : 0 < β) (hS : ∀ τ, stressNorm (N : V →ₗ[ℝ] X) (T : V →ₗ[ℝ] Y) d τ ≤ ‖τ‖)
    (hK : ∀ τ, (∀ q, b τ q = 0) → ‖τ‖ ≤ stressNorm (N : V →ₗ[ℝ] X) (T : V →ₗ[ℝ] Y) d τ ∧
      ‖T τ‖ ≤ C₀ * ‖N τ‖) (hb : ∀ q, β * ‖q‖ ≤ ‖b.flip q‖) (F : V →L[ℝ] ℝ) (g : Q →L[ℝ] ℝ) :
    let k := 1 + C₀ ^ 2 / d
    ∃ σ p, (∀ τ, complianceForm (N : V →ₗ[ℝ] X) (T : V →ₗ[ℝ] Y) μ l d σ τ + b τ p = F τ) ∧
      (∀ q, b σ q = g q) ∧ ‖σ‖ ≤ 2 * μ * k * ‖F‖ + (1 + k) / β * ‖g‖ ∧
      ‖p‖ ≤ (1 + k) / β * ‖F‖ + (1 + k) / (2 * μ * β ^ 2) * ‖g‖ ∧
      ∀ σ' p', (∀ τ, complianceForm (N : V →ₗ[ℝ] X) (T : V →ₗ[ℝ] Y) μ l d σ' τ + b τ p' = F τ) →
        (∀ q, b σ' q = g q) → σ' = σ ∧ p' = p := by
  intro k
  have hk : 0 < k := by positivity
  let a : V →L[ℝ] V →L[ℝ] ℝ := (2 * (1 / (4 * μ))) • (innerSL ℝ).bilinearComp N N +
    (1 / (d * (2 * μ + d * l))) • (innerSL ℝ).bilinearComp T T
  have ha : ∀ σ τ, a σ τ = complianceForm (N : V →ₗ[ℝ] X) (T : V →ₗ[ℝ] Y) μ l d σ τ :=
    fun _ _ => rfl
  have hbounds := fun τ => complianceForm_self_bounds (N := (N : V →ₗ[ℝ] X))
    (T := (T : V →ₗ[ℝ] Y)) hμ hl hd τ
  have hpos := complianceForm_self_nonneg (N := (N : V →ₗ[ℝ] X)) (T := (T : V →ₗ[ℝ] Y)) hμ hl hd
  have hnorm : ‖a‖ ≤ 1 / (2 * μ) := by
    refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun σ τ => ?_
    have h1 := abs_le_formNorm_mul (complianceForm_isSymm (N := (N : V →ₗ[ℝ] X))
      (T := (T : V →ₗ[ℝ] Y)) (μ := μ) (l := l) (d := d)) hpos σ τ
    have h2 := fun τ => (sqrt_mul_formNorm_le (N := (N : V →ₗ[ℝ] X)) (T := (T : V →ₗ[ℝ] Y))
      hμ hl hd τ).trans (hS τ)
    have h3 := mul_le_mul (h2 σ) (h2 τ) (mul_nonneg (Real.sqrt_nonneg _) (formNorm_nonneg _))
      (norm_nonneg _)
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (by positivity)] at h3
    rw [ha, Real.norm_eq_abs, mul_assoc, one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    have h4 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 2 * μ)
    linarith
  have hcoer : ∀ τ, (∀ q, b τ q = 0) → 1 / (2 * μ * k) * ‖τ‖ ^ 2 ≤ a τ τ := fun τ hτ => by
    obtain ⟨h1, h2⟩ := hK τ hτ
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h4 := div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h2 2) hd.le
    rw [stressNorm_sq hd.le] at h3
    have h5 : ‖τ‖ ^ 2 ≤ k * ‖N τ‖ ^ 2 := h3.trans
      ((add_le_add_right h4 _).trans_eq (by simp only [k, ContinuousLinearMap.coe_coe]; ring))
    have h6 := mul_le_mul_of_nonneg_left (hbounds τ).1 hk.le
    rw [ha, one_div, inv_mul_le_iff₀ (by positivity)]
    change k * ‖N τ‖ ^ 2 ≤ _ at h6
    linarith
  obtain ⟨σ, p, h1, h2, h3, h4⟩ := brezzi a b F g (by positivity : 0 < 1 / (2 * μ * k)) hβ hcoer hb
  have h5 : ‖a‖ / (1 / (2 * μ * k)) ≤ k := by
    rw [div_div_eq_mul_div, div_one]
    refine (mul_le_mul_of_nonneg_right hnorm (by positivity)).trans_eq ?_
    field_simp
  refine ⟨σ, p, h1.momentum, h1.constraint, h2.trans ?_, h3.trans ?_, fun σ' p' h6 h7 =>
    h4 σ' p' ⟨h6, h7⟩⟩
  · rw [one_div_one_div]
    gcongr
  · have h6 : ‖a‖ * (1 + ‖a‖ / (1 / (2 * μ * k))) / β ^ 2 ≤ (1 + k) / (2 * μ * β ^ 2) := by
      have h7 : (1 + k) / (2 * μ * β ^ 2) = 1 / (2 * μ) * ((1 + k) / β ^ 2) := by field_simp
      rw [h7, mul_div_assoc]
      gcongr
    gcongr

end WellPosed

end NumericalAnalysis
