/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.LinearAlgebra.Conditioning
public import NumericalAnalysis.LinearAlgebra.EigenvaluePerturbation
public import NumericalAnalysis.LinearAlgebra.EnergyMethods
public import NumericalAnalysis.LinearAlgebra.IterativeMethods
public import NumericalAnalysis.LinearAlgebra.NeumannSeries
public import NumericalAnalysis.LinearAlgebra.PowerMethod
public import NumericalAnalysis.LinearAlgebra.Richardson
public import NumericalAnalysisTest.Plane

/-!
# Conditioning, iterative methods and eigenvalues, with exact numbers

For the operator `(x, y) ↦ (a x, b y)` everything is known. Many estimates are equalities for some
vector: their constants cannot be improved.
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace

namespace NumericalAnalysis.Test

/-! ### Conditioning -/

/-- **The condition number** is the ratio of the eigenvalues. -/
theorem cond_diag {a b : ℝ} (ha : 0 < a) (h : a ≤ b) :
    cond (diagEquiv a b ha.ne' (ha.trans_le h).ne') = b / a := by
  have hb := ha.trans_le h
  have h1 : ‖diag a⁻¹ b⁻¹‖ = a⁻¹ := by
    refine ContinuousLinearMap.opNorm_eq_of_bounds (by positivity) (fun x => ?_) fun N hN h1 => ?_
    · refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, norm_sq_plane, norm_sq_plane, diag_zero, diag_one]
      have h2 : b⁻¹ ^ 2 ≤ a⁻¹ ^ 2 := pow_le_pow_left₀ (by positivity) (inv_anti₀ ha h) 2
      nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg (x 1))]
    · have h2 := h1 !₂[1, 0]
      rw [norm_plane, norm_plane] at h2
      simpa [Real.sqrt_sq ha.le] using h2
  change ‖diag a b‖ * ‖diag a⁻¹ b⁻¹‖ = b / a
  rw [norm_diag ha.le h, h1, div_eq_mul_inv]

/-- `cond A ≥ 1`, with equality for the identity. -/
theorem cond_one : cond (diagEquiv 1 1 one_ne_zero one_ne_zero) = 1 := by
  simpa using cond_diag one_pos le_rfl

theorem one_le_cond_diag : 1 ≤ cond (diagEquiv 2 5 (by norm_num) (by norm_num)) := one_le_cond _

/-- **The worst case of the error of a linear system**: the data along the largest eigenvalue and
the perturbation along the smallest one. The bound with the residual is attained. -/
theorem relative_error_eq :
    let A := diagEquiv 1 10 one_ne_zero (by norm_num)
    let x : Plane := !₂[0, 1]
    let y : Plane := !₂[1, 1]
    ‖y - x‖ / ‖x‖ = cond A * (‖A x - A y‖ / ‖A x‖) := by
  intro A x y
  have h1 : ‖y - x‖ = 1 := by rw [norm_plane]; simp [x, y]
  have h2 : ‖x‖ = 1 := by rw [norm_plane]; simp [x]
  have h3 : ‖A x - A y‖ = 1 := by
    change ‖diag 1 10 x - diag 1 10 y‖ = 1
    rw [norm_plane]; simp [x, y]
  have h4 : ‖A x‖ = 10 := by
    change ‖diag 1 10 x‖ = 10
    rw [norm_plane]; simp [x]
  rw [cond_diag one_pos (by norm_num), h1, h2, h3, h4]
  norm_num

/-- The two bounds with the residual, for a right-hand side and an approximation with numbers. -/
theorem residual_bounds (y : Plane) :
    let A := diagEquiv 1 10 one_ne_zero (by norm_num)
    let x : Plane := !₂[3, 1]
    1 / 10 * (‖A x - A y‖ / ‖A x‖) ≤ ‖y - x‖ / ‖x‖ ∧
      ‖y - x‖ / ‖x‖ ≤ 10 * (‖A x - A y‖ / ‖A x‖) := by
  intro A x
  have hc : cond A = 10 := by rw [cond_diag one_pos (by norm_num)]; norm_num
  have hb : A x ≠ 0 := fun h => by
    have h1 := congrArg (· 0) h
    change (1 : ℝ) * 3 = 0 at h1
    norm_num at h1
  have h1 := residual_le_relative_error A hb rfl (y := y)
  have h2 := relative_error_le_residual A hb rfl (y := y)
  rw [hc] at h1 h2
  exact ⟨h1, h2⟩

/-- A perturbation of the matrix `diag 1 2` of norm `1 / 4`. The inverse of the sum has norm at most
`4 / 3`, and this is its norm: the sum is `diag (3 / 4) 2`. -/
theorem perturbed_inverse : ∃ B : Plane ≃L[ℝ] Plane, (B : Plane →L[ℝ] Plane) =
    diagEquiv 1 2 one_ne_zero two_ne_zero + diag (-(1 / 4)) 0 ∧
      ‖(B.symm : Plane →L[ℝ] Plane)‖ ≤ 4 / 3 ∧ B.symm !₂[1, 0] = (4 / 3 : ℝ) • !₂[1, 0] := by
  have h1 : ‖diag (-(1 / 4)) 0‖ ≤ 1 / 4 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x => ?_
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, norm_sq_plane, norm_sq_plane, diag_zero, diag_one]
    nlinarith [sq_nonneg (x 1)]
  have h2 : ‖((diagEquiv 1 2 one_ne_zero two_ne_zero).symm : Plane →L[ℝ] Plane)‖ ≤ 1 := by
    change ‖diag 1⁻¹ 2⁻¹‖ ≤ 1
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, norm_sq_plane, norm_sq_plane, diag_zero, diag_one]
    nlinarith [sq_nonneg (x 1)]
  have h3 := mul_le_mul h2 h1 (norm_nonneg _) zero_le_one
  obtain ⟨B, hB, h⟩ := exists_equiv_add_norm_symm_le (diagEquiv 1 2 one_ne_zero two_ne_zero)
    (diag (-(1 / 4)) 0) (by linarith)
  refine ⟨B, hB, h.trans ((div_le_div₀ zero_le_one h2 (by norm_num) (by linarith)).trans_eq
    (by norm_num : (1 : ℝ) / (3 / 4) = _)), ?_⟩
  rw [ContinuousLinearEquiv.symm_apply_eq]
  change _ = (B : Plane →L[ℝ] Plane) _
  rw [hB]
  change _ = diag 1 2 _ + diag (-(1 / 4)) 0 _
  refine ext_plane ?_ ?_ <;>
    simp only [PiLp.add_apply, PiLp.smul_apply, diag_zero, diag_one] <;> norm_num

/-- The multiplication by a number. -/
noncomputable def scal (a : ℝ) (ha : a ≠ 0) : ℝ ≃L[ℝ] ℝ :=
  .ofContinuousLinearMap (a • .id ℝ ℝ) (a⁻¹ • .id ℝ ℝ)
    (ContinuousLinearMap.ext fun x => by simp [ha]) (ContinuousLinearMap.ext fun x => by simp [ha])

theorem norm_smul_id (a : ℝ) : ‖a • ContinuousLinearMap.id ℝ ℝ‖ = |a| := by
  rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs]

theorem norm_scal (a : ℝ) (ha : a ≠ 0) : ‖(scal a ha : ℝ →L[ℝ] ℝ)‖ = |a| := norm_smul_id a

theorem norm_scal_symm (a : ℝ) (ha : a ≠ 0) : ‖((scal a ha).symm : ℝ →L[ℝ] ℝ)‖ = |a|⁻¹ :=
  (norm_smul_id a⁻¹).trans (abs_inv a)

/-- A number has condition number one. -/
theorem cond_scal (a : ℝ) (ha : a ≠ 0) : cond (scal a ha) = 1 := by
  rw [cond, norm_scal, norm_scal_symm, mul_inv_cancel₀ (abs_ne_zero.2 ha)]

/-- **The bound of the error is attained**: `x = 1` and `(1 - 1 / 2) (x + dx) = 1`, with
`dx = 1`. -/
theorem norm_error_scal {dx : ℝ}
    (h : (scal 1 one_ne_zero + (-(1 / 2) : ℝ) • .id ℝ ℝ : ℝ →L[ℝ] ℝ) (1 + dx) = 1 + 0) :
    ‖dx‖ ≤ 1 ∧ dx = 1 := by
  constructor
  · refine (norm_error_le (scal 1 one_ne_zero) ((-(1 / 2) : ℝ) • .id ℝ ℝ) (x := 1) (b := 1) ?_
      (mul_one 1) h).trans_eq ?_ <;> rw [norm_scal_symm, norm_smul_id] <;> norm_num [abs_of_pos]
  · change (1 : ℝ) * (1 + dx) + -(1 / 2) * (1 + dx) = 1 + 0 at h
    linarith

/-- **The relative bounds are attained**: matrix and data perturbed by `1 / 4`, in the worst
directions, and the relative error is `2 / 3`. -/
theorem relative_error_scal {dx : ℝ}
    (h : (scal 1 one_ne_zero + (-(1 / 4) : ℝ) • .id ℝ ℝ : ℝ →L[ℝ] ℝ) (1 + dx) = 1 + 1 / 4) :
    ‖dx‖ / ‖(1 : ℝ)‖ ≤ 2 / 3 ∧ dx = 2 / 3 := by
  constructor
  · refine (relative_error_le (scal 1 one_ne_zero) ((-(1 / 4) : ℝ) • .id ℝ ℝ) (x := 1) (b := 1) ?_
      one_ne_zero (mul_one 1) h).trans_eq ?_
    · rw [norm_scal_symm, norm_smul_id]; norm_num [abs_of_pos]
    · rw [norm_scal, norm_smul_id, cond_scal]; norm_num [abs_of_pos]
  · change (1 : ℝ) * (1 + dx) + -(1 / 4) * (1 + dx) = 1 + 1 / 4 at h
    linarith

/-- The same number from the bound with one parameter for both perturbations. -/
theorem relative_error_scal_of_le {dx : ℝ}
    (h : (scal 1 one_ne_zero + (-(1 / 4) : ℝ) • .id ℝ ℝ : ℝ →L[ℝ] ℝ) (1 + dx) = 1 + 1 / 4) :
    ‖dx‖ / ‖(1 : ℝ)‖ ≤ 2 / 3 := by
  refine (relative_error_le_of_le (scal 1 one_ne_zero) ((-(1 / 4) : ℝ) • .id ℝ ℝ) (x := 1) (b := 1)
    (γ := 1 / 4) ?_ ?_ ?_ one_ne_zero (mul_one 1) h).trans_eq ?_
  · rw [norm_scal, norm_smul_id]; norm_num [abs_of_pos]
  · norm_num
  · rw [cond_scal]; norm_num
  · rw [cond_scal]; norm_num

/-- A perturbation of the system with the matrix `diag 1 10`, of size `1 / 100` of its norm: the
condition number is `10` and the relative error at most `2 / 9`. -/
theorem relative_error_diag {E : Plane →L[ℝ] Plane} (hE : ‖E‖ ≤ 1 / 10) {x dx b db : Plane}
    (hb : b ≠ 0) (hdb : ‖db‖ ≤ 1 / 100 * ‖b‖) (hx : diag 1 10 x = b)
    (h : diag 1 10 (x + dx) + E (x + dx) = b + db) : ‖dx‖ / ‖x‖ ≤ 2 / 9 := by
  have hc : cond (diagEquiv 1 10 one_ne_zero (by norm_num)) = 10 := by
    rw [cond_diag one_pos (by norm_num)]; norm_num
  refine (relative_error_le_of_le (diagEquiv 1 10 one_ne_zero (by norm_num)) E (γ := 1 / 100)
    (hE.trans_eq ?_) hdb (by rw [hc]; norm_num) hb hx h).trans_eq (by rw [hc]; norm_num)
  change 1 / 10 = 1 / 100 * ‖diag 1 10‖
  rw [norm_diag zero_le_one (by norm_num)]
  norm_num

/-- **The bound with an approximate inverse is attained**: the equation `x = b` with the
approximate inverse `1 / 2`. -/
theorem approx_inverse_scal (b y : ℝ) : ‖y - b‖ ≤ 1 * ‖b - y‖ := by
  have h1 : ContinuousLinearMap.id ℝ ℝ ∘L ((1 / 2 : ℝ) • .id ℝ ℝ) - .id ℝ ℝ =
      (-(1 / 2) : ℝ) • .id ℝ ℝ := by
    ext; norm_num
  have h := norm_error_le_of_approx_inverse (.id ℝ ℝ) ((1 / 2 : ℝ) • .id ℝ ℝ) (fun _ _ h => h)
    (by rw [h1, norm_smul_id]; norm_num [abs_of_pos]) (x := b) (y := y) rfl
  rw [h1, norm_smul_id, norm_smul_id] at h
  exact h.trans_eq (by norm_num [abs_of_pos])

/-- An approximate inverse of `diag 1 3` in which `1 / 3` is replaced by `3 / 10`: the error is at
most `10 / 9` times the residual. -/
theorem approx_inverse_diag {x y b : Plane} (hx : diag 1 3 x = b) :
    ‖y - x‖ ≤ 10 / 9 * ‖b - diag 1 3 y‖ := by
  have h1 : ‖diag 1 3 ∘L diag 1 (3 / 10) - .id ℝ Plane‖ ≤ 1 / 10 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x => ?_
    have h2 : (diag 1 3 ∘L diag 1 (3 / 10) - .id ℝ Plane) x = !₂[0, -(1 / 10) * x 1] := by
      refine ext_plane ?_ ?_
      · change 1 * (1 * x 0) - x 0 = 0; ring
      · change 3 * (3 / 10 * x 1) - x 1 = -(1 / 10) * x 1; ring
    rw [h2]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, norm_sq_plane, norm_sq_plane]
    change (0 : ℝ) ^ 2 + (-(1 / 10) * x 1) ^ 2 ≤ _
    nlinarith [sq_nonneg (x 0)]
  have h2 : ‖diag 1 (3 / 10)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, norm_sq_plane, norm_sq_plane, diag_zero, diag_one]
    nlinarith [sq_nonneg (x 1)]
  have h3 : Function.Injective (diag 1 3) :=
    (diagEquiv 1 3 one_ne_zero three_ne_zero).injective
  refine (norm_error_le_of_approx_inverse (diag 1 3) (diag 1 (3 / 10)) h3 (by linarith)
    hx).trans ?_
  have h4 : ‖diag 1 (3 / 10)‖ / (1 - ‖diag 1 3 ∘L diag 1 (3 / 10) - .id ℝ Plane‖) ≤
      1 / (9 / 10) := div_le_div₀ zero_le_one h2 (by norm_num) (by linarith)
  exact mul_le_mul_of_nonneg_right (h4.trans_eq (by norm_num)) (norm_nonneg _)

/-- **The smallness condition is sharp**: with `‖A⁻¹‖ ‖A - B‖ = 1` the operator `B` can be
singular. The same holds for the sum `A + E`. -/
theorem singular_perturbation : ∃ A E : ℝ →L[ℝ] ℝ, IsUnit A ∧ ‖E‖ = 1 / ‖Ring.inverse A‖ ∧
    ¬ IsUnit (A + E) := by
  obtain ⟨A, B, hA, h, hB⟩ := not_isUnit_of_norm_sub_eq
  exact ⟨A, B - A, hA, by rw [← h, norm_sub_rev], by rwa [add_sub_cancel]⟩

/-- No factor larger than one can be put in front of `1 / ‖A⁻¹‖`. -/
theorem not_forall_isUnit {c : ℝ} (hc : 1 < c) : ¬ ∀ A B : ℝ →L[ℝ] ℝ, IsUnit A →
    ‖A - B‖ < c * (1 / ‖Ring.inverse A‖) → IsUnit B := by
  intro h
  obtain ⟨A, B, hA, h1, hB⟩ := not_isUnit_of_norm_sub_eq
  have h2 : 0 < ‖Ring.inverse A‖ := norm_pos_iff.2 hA.ringInverse.ne_zero
  exact hB (h A B hA (by rw [h1]; exact lt_mul_of_one_lt_left (by positivity) hc))

/-! ### Stationary iterations -/

/-- The iteration `x ← x / 2 + 1`, with limit `2`, from `0`: the error is `2 / 2 ^ k`. -/
theorem affineIter_half (k : ℕ) :
    affineIter ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) 1 0 k = 2 - 2 * (1 / 2) ^ k := by
  induction k with
  | zero => norm_num [affineIter]
  | succ k ih =>
    rw [affineIter_succ, ih]
    simp
    ring

/-- The estimate of the error is an equality for this iteration. -/
theorem norm_affineIter_half (k : ℕ) :
    ‖affineIter ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) 1 0 k - 2‖ =
        (1 / 2) ^ k * ‖(0 : ℝ) - 2‖ ∧
      ‖affineIter ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) 1 0 k - 2‖ ≤
        ‖(1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ‖ ^ k * ‖(0 : ℝ) - 2‖ := by
  refine ⟨?_, norm_affineIter_sub_le _ (by norm_num) 0 k⟩
  rw [affineIter_half, sub_sub_cancel_left, norm_neg, zero_sub, norm_neg, norm_mul, norm_pow]
  norm_num [mul_comm]

/-- The bound with the increment, also an equality. -/
theorem norm_affineIter_half_succ (k : ℕ) :
    ‖affineIter ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) 1 0 (k + 1) - 2‖ ≤
      ‖affineIter ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) 1 0 (k + 1) -
        affineIter ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) 1 0 k‖ := by
  have h1 : ‖(1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ‖ = 1 / 2 := by
    rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have h := norm_affineIter_succ_sub_le ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
    (by rw [h1]; norm_num) (f := 1) (x := 2) (by norm_num) 0 k
  rw [h1] at h
  exact h.trans_eq (by norm_num)

/-- **The norm can be large**: the iteration with `(x, y) ↦ (5 y, 0)` stops after two steps. Then
its spectral radius is less than one. -/
theorem spectralRadius_nilpotent :
    let B : ℂ × ℂ →L[ℂ] ℂ × ℂ := ((5 : ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ).prod 0
    spectralRadius ℂ B < 1 := by
  intro B
  refine (forall_tendsto_affineIter_iff B (f := 0) (x := 0) (by simp)).1 fun x₀ => ?_
  refine tendsto_const_nhds.congr' (Filter.eventually_atTop.2 ⟨2, fun k hk => ?_⟩)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [affineIter_succ, affineIter_succ]
  ext <;> simp [B]

/-- The iteration with the factor `1 / 2` converges from every starting point. -/
theorem tendsto_affineIter_half (x₀ : ℂ) :
    Tendsto (affineIter ((1 / 2 : ℂ) • ContinuousLinearMap.id ℂ ℂ) 1 x₀) atTop (𝓝 2) := by
  refine (forall_tendsto_affineIter_iff _ (by norm_num)).2 ?_ x₀
  refine lt_of_le_of_lt (spectralRadius_le_eNorm ℂ _) ?_
  rw [← ENNReal.coe_one, eNorm_lt_coe, ← NNReal.coe_lt_coe, coe_nnNorm, norm_smul,
    ContinuousLinearMap.norm_id]
  norm_num

/-- With the factor `2` the iteration does not converge: the spectral radius is not less than
one. -/
theorem one_le_spectralRadius_two :
    1 ≤ spectralRadius ℂ ((2 : ℂ) • ContinuousLinearMap.id ℂ ℂ) := by
  by_contra! h
  have h1 := (forall_tendsto_affineIter_iff ((2 : ℂ) • ContinuousLinearMap.id ℂ ℂ)
    (f := 0) (x := 0) (by simp)).2 h 1
  have h2 (k : ℕ) : affineIter ((2 : ℂ) • ContinuousLinearMap.id ℂ ℂ) 0 1 k = 2 ^ k := by
    induction k with
    | zero => simp [affineIter]
    | succ k ih => rw [affineIter_succ, ih]; simp; ring
  have h3 := (h1.congr h2).norm
  simp only [norm_pow, Complex.norm_ofNat, norm_zero] at h3
  exact not_tendsto_nhds_of_tendsto_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two) _ h3

/-! ### Neumann series -/

/-- For the number `1 / 2`, `(1 - a)⁻¹ = 2`: the upper bound is attained, the lower one is
`2 / 3`. -/
theorem neumann_half : 1 / (1 + ‖(1 / 2 : ℝ)‖) ≤ ‖Ring.inverse (1 - (1 / 2 : ℝ))‖ ∧
    ‖Ring.inverse (1 - (1 / 2 : ℝ))‖ = 1 / (1 - ‖(1 / 2 : ℝ)‖) := by
  refine ⟨le_norm_inverse_one_sub (by norm_num), ?_⟩
  rw [Ring.inverse_eq_inv']
  norm_num

/-- For `-1 / 2` it is the lower bound that is attained. -/
theorem neumann_neg_half : ‖Ring.inverse (1 - (-(1 / 2) : ℝ))‖ = 1 / (1 + ‖(-(1 / 2) : ℝ)‖) ∧
    ‖Ring.inverse (1 - (-(1 / 2) : ℝ))‖ ≤ 1 / (1 - ‖(-(1 / 2) : ℝ)‖) := by
  refine ⟨?_, norm_inverse_one_sub_le (by norm_num)⟩
  rw [Ring.inverse_eq_inv']
  norm_num

/-- The remainder of the series after `n` terms is `2 / 2 ^ n`, the bound. -/
theorem neumann_remainder (n : ℕ) :
    ‖Ring.inverse (1 - (1 / 2 : ℝ)) - ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k‖ ≤ 2 * (1 / 2) ^ n ∧
      Ring.inverse (1 - (1 / 2 : ℝ)) - ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k = 2 * (1 / 2) ^ n := by
  constructor
  · exact (norm_inverse_one_sub_sub_sum_le (a := (1 / 2 : ℝ)) (by norm_num) n).trans_eq
      (by norm_num; ring)
  · rw [Ring.inverse_eq_inv', geom_sum_eq (by norm_num)]
    norm_num
    ring

/-! ### Richardson's method and steepest descent, for the eigenvalues `1` and `3` -/

/-- **The optimal parameter** is `1 / 2` and the factor is `1 / 2`, attained by both
eigenvectors. -/
theorem richardson_diag : ‖1 - (2 / (1 + 3) : ℝ) • diag 1 3‖ ≤ 1 / 2 ∧
    (1 - (2 / (1 + 3) : ℝ) • diag 1 3) !₂[1, 0] = (1 / 2 : ℝ) • !₂[1, 0] ∧
    (1 - (2 / (1 + 3) : ℝ) • diag 1 3) !₂[0, 1] = (-(1 / 2) : ℝ) • !₂[0, 1] := by
  refine ⟨(norm_one_sub_optimal_smul_le (diag_isSymmetric 1 3) one_pos (by norm_num)
    (le_inner_diag (by norm_num)) (inner_diag_le (by norm_num))).trans_eq (by norm_num),
      ext_plane ?_ ?_, ext_plane ?_ ?_⟩ <;>
    simp only [_root_.sub_apply, _root_.smul_apply, one_apply_eq_self, PiLp.sub_apply,
      PiLp.smul_apply, diag_zero, diag_one] <;> norm_num

/-- No parameter is better, for instance `ω = 1` has factor `2`. -/
theorem richardson_optimal (ω : ℝ) : 1 / 2 ≤ max |1 - ω * 1| |1 - ω * 3| :=
  (by norm_num : (1 / 2 : ℝ) = (3 - 1) / (3 + 1)).trans_le
    (optimal_factor_le one_pos (by norm_num) ω)

/-- **The worst case of steepest descent** is `e = (1 / m, 1 / M)`: the energy is reduced exactly by
`((M - m) / (M + m))²`, here `1 / 4`. -/
theorem steepest_descent_worst :
    let A := (diag 1 3 : Plane →ₗ[ℝ] Plane)
    let e : Plane := !₂[1, 1 / 3]
    ⟪A (e - (‖A e‖ ^ 2 / ⟪A (A e), A e⟫_ℝ) • A e), e - (‖A e‖ ^ 2 / ⟪A (A e), A e⟫_ℝ) • A e⟫_ℝ =
      ((3 - 1) / (3 + 1)) ^ 2 * ⟪A e, e⟫_ℝ := by
  intro A e
  have hA : ∀ x, A x = diag 1 3 x := fun _ => rfl
  simp only [hA, norm_sq_plane, inner_plane, diag_zero, diag_one, PiLp.sub_apply, PiLp.smul_apply]
  norm_num [e]

/-- The general estimate for any initial error. -/
theorem steepest_descent_diag (e : Plane) :
    let A := (diag 1 3 : Plane →ₗ[ℝ] Plane)
    ⟪A (e - (‖A e‖ ^ 2 / ⟪A (A e), A e⟫_ℝ) • A e), e - (‖A e‖ ^ 2 / ⟪A (A e), A e⟫_ℝ) • A e⟫_ℝ ≤
      1 / 4 * ⟪A e, e⟫_ℝ :=
  (steepest_descent_energy_le (diag_isSymmetric 1 3) one_pos (by norm_num)
    (le_inner_diag (by norm_num)) (inner_diag_le (by norm_num)) e).trans_eq (by norm_num)

/-! ### Eigenvalues -/

theorem diag_eigenvector (a b : ℝ) : diag a b !₂[0, 1] = b • !₂[0, 1] :=
  ext_plane (by simp) (by simp)

theorem norm_diag_orthogonal {a b : ℝ} (ha : 0 ≤ a) (u : Plane)
    (hu : ⟪(!₂[0, 1] : Plane), u⟫_ℝ = 0) : ‖diag a b u‖ ≤ a * ‖u‖ := by
  rw [inner_plane] at hu
  have h1 : u 1 = 0 := by simpa using hu
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, norm_sq_plane, norm_sq_plane, diag_zero, diag_one, h1]
  exact le_of_eq (by ring)

/-- **The power method** for the eigenvalues `1` and `3`, from `(1, 1)`: the error of the
eigenvector after `k` steps is at most `3 ^ (-k)`, and it is that number. -/
theorem powerMethod_diag (k : ℕ) :
    ‖((3 : ℝ) ^ k)⁻¹ • ((diag 1 3 : Plane →ₗ[ℝ] Plane) ^ k) (!₂[0, 1] + !₂[1, 0]) - !₂[0, 1]‖ ≤
      (1 / 3) ^ k ∧
    ((3 : ℝ) ^ k)⁻¹ • ((diag 1 3 : Plane →ₗ[ℝ] Plane) ^ k) (!₂[0, 1] + !₂[1, 0]) - !₂[0, 1] =
      !₂[(1 / 3) ^ k, 0] := by
  have h1 : ((diag 1 3 : Plane →ₗ[ℝ] Plane) ^ k) (!₂[0, 1] + !₂[1, 0]) = !₂[1, 3 ^ k] := by
    induction k with
    | zero => exact ext_plane (by simp) (by simp)
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih]
      exact ext_plane (by change (1 : ℝ) * 1 = 1; norm_num)
        (by change (3 : ℝ) * 3 ^ k = 3 ^ (k + 1); ring)
  constructor
  · refine (norm_powerMethod_sub_le (diag_isSymmetric 1 3) (diag_eigenvector 1 3) (by norm_num)
      zero_le_one (fun u hu => norm_diag_orthogonal zero_le_one u hu)
        (by rw [inner_plane]; simp) k).trans_eq ?_
    rw [norm_plane]
    norm_num
  · rw [h1]
    refine ext_plane (by simp) ?_
    have h3 : (3 : ℝ) ^ k ≠ 0 := by positivity
    simp [h3]

/-- The quotient of Rayleigh converges with the square of the ratio. -/
theorem rayleigh_diag (k : ℕ) :
    let T := (diag 1 3 : Plane →ₗ[ℝ] Plane)
    let x : Plane := (T ^ k) (!₂[0, 1] + !₂[1, 0])
    |⟪T x, x⟫_ℝ / ‖x‖ ^ 2 - 3| ≤ 4 * (1 / 9) ^ k := by
  intro T x
  have h := abs_rayleigh_powerMethod_sub_le (diag_isSymmetric 1 3) (diag_eigenvector 1 3)
    (by norm_num) (fun h => by simpa using congrArg (· 1) h) zero_le_one
      (fun u hu => norm_diag_orthogonal zero_le_one u hu) (w := !₂[1, 0])
        (by rw [inner_plane]; simp) k
  refine h.trans_eq ?_
  rw [norm_plane, norm_plane]
  norm_num

/-- An approximate eigenpair: `(1, 0)` with the number `9 / 10` has residual `1 / 10`, and the
eigenvalue `1` is at this distance. -/
theorem approximate_eigenvalue {n : ℕ} (hn : Module.finrank ℝ Plane = n) :
    ∃ i, |(diag_isSymmetric 1 3).eigenvalues hn i - 9 / 10| ≤ 1 / 10 := by
  obtain ⟨i, hi⟩ := exists_eigenvalue_abs_sub_mul_le (diag_isSymmetric 1 3) hn (9 / 10)
    (x := !₂[1, 0]) (fun h => by simpa using congrArg (· 0) h)
  refine ⟨i, ?_⟩
  have h1 : ‖(!₂[1, 0] : Plane)‖ = 1 := by rw [norm_plane]; simp
  have h2 : ‖(diag 1 3 : Plane →ₗ[ℝ] Plane) !₂[1, 0] - (9 / 10 : ℝ) • !₂[1, 0]‖ = 1 / 10 := by
    change ‖diag 1 3 !₂[1, 0] - (9 / 10 : ℝ) • !₂[1, 0]‖ = 1 / 10
    rw [norm_plane]
    simp only [PiLp.sub_apply, PiLp.smul_apply, diag_zero, diag_one]
    norm_num
  rwa [h1, h2, mul_one] at hi

/-- **The estimate of Bauer and Fike is attained** by a shift of a diagonal matrix. -/
theorem bauer_fike_shift (d : Fin 2 → ℝ) (ε : ℝ) :
    let E : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := ε • .id ℝ _
    (∃ i, ‖d i - (d 0 + ε)‖ ≤ ‖E‖) ∧ ‖d 0 - (d 0 + ε)‖ = |ε| := by
  intro E
  refine ⟨?_, by rw [sub_add_cancel_left, norm_neg, Real.norm_eq_abs]⟩
  obtain ⟨i, hi⟩ := bauer_fike (ContinuousLinearMap.mul ℝ (Fin 2 → ℝ) d) E (.refl ℝ _) d
    (fun w => rfl) (v := Pi.single 0 1) (by simp) (μ := d 0 + ε) (by
      funext i
      fin_cases i <;> simp [E])
  refine ⟨i, hi.trans_eq ?_⟩
  change ‖ContinuousLinearMap.id ℝ (Fin 2 → ℝ)‖ * ‖ContinuousLinearMap.id ℝ (Fin 2 → ℝ)‖ * ‖E‖ = _
  rw [ContinuousLinearMap.norm_id, one_mul, one_mul]

/-- The eigenvectors `(1, 0)` and `(1, 1)` of the matrix `[1, 1; 0, 2]`. -/
noncomputable def shear : (Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ) :=
  .ofContinuousLinearMap
    (LinearMap.toContinuousLinearMap (Matrix.toLin' !![1, 1; 0, 1]))
    (LinearMap.toContinuousLinearMap (Matrix.toLin' !![1, -1; 0, 1]))
    (ContinuousLinearMap.ext fun x => by
      change Matrix.mulVec !![1, 1; 0, 1] (Matrix.mulVec !![1, -1; 0, 1] x) = x
      rw [Matrix.mulVec_mulVec]; simp [Matrix.one_fin_two.symm])
    (ContinuousLinearMap.ext fun x => by
      change Matrix.mulVec !![1, -1; 0, 1] (Matrix.mulVec !![1, 1; 0, 1] x) = x
      rw [Matrix.mulVec_mulVec]; simp [Matrix.one_fin_two.symm])

/-- **Bauer-Fike for a matrix that is not normal**: `[1, 1; ε, 2]` has its eigenvalues at most at
distance `cond X * ‖E‖` from `1` and `2`. -/
theorem bauer_fike_shear {ε μ : ℝ} {v : Fin 2 → ℝ} (hv : v ≠ 0)
    (h : Matrix.mulVec !![1, 1; ε, 2] v = μ • v) :
    let E := LinearMap.toContinuousLinearMap (Matrix.toLin' !![0, 0; ε, 0])
    |1 - μ| ≤ cond shear * ‖E‖ ∨ |2 - μ| ≤ cond shear * ‖E‖ := by
  intro E
  have h1 (w : Fin 2 → ℝ) : Matrix.mulVec !![1, 1; 0, 2] (Matrix.mulVec !![1, 1; 0, 1] w) =
      Matrix.mulVec !![1, 1; 0, 1] (![1, 2] * w) := by
    funext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  have h2 : Matrix.mulVec !![1, 1; 0, 2] v + Matrix.mulVec !![0, 0; ε, 0] v = μ • v := by
    rw [← h, ← Matrix.add_mulVec]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  obtain ⟨i, hi⟩ := bauer_fike (LinearMap.toContinuousLinearMap (Matrix.toLin' !![1, 1; 0, 2])) E
    shear ![1, 2] h1 hv h2
  fin_cases i
  · exact .inl hi
  · exact .inr hi

end NumericalAnalysis.Test
