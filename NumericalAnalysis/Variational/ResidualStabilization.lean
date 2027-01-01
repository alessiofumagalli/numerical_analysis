/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Analysis.Inequalities

/-!
# Stabilization with the residual: SUPG, Galerkin least squares, Douglas-Wang

The operator is the sum of a symmetric part `S` and of a skew-symmetric part `A`, both already
multiplied by the square root of the stabilization parameter. The method adds to the Galerkin form
the products of the residual with `A v + ρ S v`: `ρ = 0` is SUPG, `ρ = 1` is GLS, `ρ = -1` is the
method of Douglas and Wang. The Galerkin form is `⟪G u, G v⟫ + c u v`, with `c` skew-symmetric.

## Main results

* `residualForm`, `residualNorm`: the stabilized form and its norm.
* `residualForm_coercive`: coercivity with constant `1 / 2`, for every `ρ`.
* `residualForm_gls`: for `ρ = 1` the form is coercive for every parameter.
* `residual_error`, `gls_error`: error estimates.
* `existsUnique_residual`: existence and uniqueness of the discrete solution.
-/

@[expose] public section

open scoped InnerProductSpace

namespace NumericalAnalysis

variable {V X Y : Type*} [AddCommGroup V] [Module ℝ V] [SeminormedAddCommGroup X]
  [InnerProductSpace ℝ X] [SeminormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- **The stabilized form** `⟪G u, G v⟫ + c (u, v) + ⟪S u + A u, A v + ρ S v⟫`. -/
noncomputable def residualForm (G : V →ₗ[ℝ] X) (c : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (S A : V →ₗ[ℝ] Y) (ρ : ℝ) :
    V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  (innerₗ X).compl₁₂ G G + c + (innerₗ Y).compl₁₂ (S + A) (A + ρ • S)

/-- The norm of the method: the energy and the skew-symmetric part of the residual. -/
noncomputable def residualNorm (G : V →ₗ[ℝ] X) (A : V →ₗ[ℝ] Y) (v : V) : ℝ :=
  √(‖G v‖ ^ 2 + ‖A v‖ ^ 2)

variable {G : V →ₗ[ℝ] X} {c : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {S A Z : V →ₗ[ℝ] Y} {ρ : ℝ}

theorem residualForm_apply (u v : V) :
    residualForm G c S A ρ u v = ⟪G u, G v⟫_ℝ + c u v + ⟪S u + A u, A v + ρ • S v⟫_ℝ := rfl

theorem residualNorm_sq (v : V) : residualNorm G A v ^ 2 = ‖G v‖ ^ 2 + ‖A v‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- The norm of the method is a norm in a product, thus it has the triangle inequality. -/
theorem residualNorm_add_le (v w : V) :
    residualNorm G A (v + w) ≤ residualNorm G A v + residualNorm G A w := by
  have h1 : 0 ≤ residualNorm G A v := Real.sqrt_nonneg _
  have h2 : 0 ≤ residualNorm G A w := Real.sqrt_nonneg _
  have h3 := residualNorm_sq (G := G) (A := A) v
  have h4 := residualNorm_sq (G := G) (A := A) w
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have h5 : ‖G v‖ * ‖G w‖ + ‖A v‖ * ‖A w‖ ≤ residualNorm G A v * residualNorm G A w :=
    mul_add_mul_le_sqrt_mul_sqrt _ _ _ _
  have h6 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (G v) (G w)) 2
  have h7 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (A v) (A w)) 2
  rw [map_add, map_add]
  nlinarith

/-- **Coercivity**, if the symmetric part of the residual is small with respect to the energy. For
`P1` elements this is a bound on the parameter, in general it needs an inverse inequality. -/
theorem residualForm_coercive {v : V} (hc : c v v = 0)
    (hS : (1 + ρ ^ 2) * ‖S v‖ ^ 2 ≤ ‖G v‖ ^ 2) :
    residualNorm G A v ^ 2 / 2 ≤ residualForm G c S A ρ v v := by
  have h1 : residualForm G c S A ρ v v =
      ‖G v‖ ^ 2 + ‖A v‖ ^ 2 + (1 + ρ) * ⟪S v, A v⟫_ℝ + ρ * ‖S v‖ ^ 2 := by
    rw [residualForm_apply, hc]
    simp only [inner_add_left, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_comm (S v) (A v)]
    ring
  have h2 : 0 ≤ ‖(1 + ρ) • S v + A v‖ ^ 2 := sq_nonneg _
  rw [norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inner_smul_left] at h2
  simp only [conj_trivial] at h2
  rw [h1, residualNorm_sq]
  nlinarith

/-- **Galerkin least squares**: for `ρ = 1` the form is the square of a norm. -/
theorem residualForm_gls {v : V} (hc : c v v = 0) :
    residualForm G c S A 1 v v = residualNorm G (S + A) v ^ 2 := by
  rw [residualForm_apply, hc, residualNorm_sq, one_smul, add_comm (A v), LinearMap.add_apply,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, add_zero]

/-- **Stability** of the discrete solution: `Λ` is the norm of the data. -/
theorem residual_stability {uh : V} {Λ : ℝ} (hΛ : 0 ≤ Λ) (hc : c uh uh = 0)
    (hS : (1 + ρ ^ 2) * ‖S uh‖ ^ 2 ≤ ‖G uh‖ ^ 2)
    (h : residualForm G c S A ρ uh uh ≤ Λ * residualNorm G A uh) :
    residualNorm G A uh ≤ 2 * Λ := by
  have h1 := residualForm_coercive (A := A) hc hS
  have h2 : 0 ≤ residualNorm G A uh := Real.sqrt_nonneg _
  rcases h2.eq_or_lt with h3 | h3
  · rw [← h3]; positivity
  · nlinarith

/-- **Error of the stabilized method**: `w` is any discrete function, `u - w` its error. The skew
part is integrated by parts, so that the error is multiplied by the inverse of the parameter in
`Z`. -/
theorem residual_error {u uh w : V} (horth : residualForm G c S A ρ (u - uh) (w - uh) = 0)
    (hc : c (w - uh) (w - uh) = 0) (hS : (1 + ρ ^ 2) * ‖S (w - uh)‖ ^ 2 ≤ ‖G (w - uh)‖ ^ 2)
    (hZ : c (u - w) (w - uh) = -⟪Z (u - w), A (w - uh)⟫_ℝ) :
    residualNorm G A (w - uh) ≤ 2 * √((‖G (u - w)‖ + |ρ| * ‖S (u - w) + A (u - w)‖) ^ 2 +
      (‖Z (u - w)‖ + ‖S (u - w) + A (u - w)‖) ^ 2) := by
  set v := w - uh
  set η := u - w
  have h1 := residualForm_coercive (A := A) hc hS
  have h2 : residualForm G c S A ρ v v = -residualForm G c S A ρ η v := by
    have h3 : u - uh = η + v := by simp only [η, v]; abel
    rw [h3, map_add, LinearMap.add_apply] at horth
    linarith
  set L := ‖S η + A η‖
  have hSG : ‖S v‖ ≤ ‖G v‖ := by
    refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
    nlinarith [sq_nonneg (ρ * ‖S v‖)]
  have h3 : -residualForm G c S A ρ η v ≤
      (‖G η‖ + |ρ| * L) * ‖G v‖ + (‖Z η‖ + L) * ‖A v‖ := by
    rw [residualForm_apply, hZ, inner_add_right, inner_smul_right]
    have h4 := neg_le_of_abs_le (abs_real_inner_le_norm (G η) (G v))
    have h5 := le_of_abs_le (abs_real_inner_le_norm (Z η) (A v))
    have h6 := neg_le_of_abs_le (abs_real_inner_le_norm (S η + A η) (A v))
    have h7 : -(|ρ| * (L * ‖G v‖)) ≤ ρ * ⟪S η + A η, S v⟫_ℝ := by
      refine neg_le_of_abs_le ?_
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans ?_) (abs_nonneg _)
      exact mul_le_mul_of_nonneg_left hSG (norm_nonneg _)
    linarith
  set P := ‖G η‖ + |ρ| * L
  set R := ‖Z η‖ + L
  have h4 : P * ‖G v‖ + R * ‖A v‖ ≤ √(P ^ 2 + R ^ 2) * residualNorm G A v :=
    mul_add_mul_le_sqrt_mul_sqrt _ _ _ _
  have h5 : 0 ≤ residualNorm G A v := Real.sqrt_nonneg _
  rcases h5.eq_or_lt with h6 | h6
  · rw [← h6]; positivity
  · nlinarith

/-- **Error of Galerkin least squares**, for every parameter: `κ` bounds the symmetric part of the
residual with the energy. -/
theorem gls_error {u uh w : V} {κ : ℝ} (horth : residualForm G c S A 1 (u - uh) (w - uh) = 0)
    (hc : c (w - uh) (w - uh) = 0) (hS : ‖S (w - uh)‖ ≤ κ * ‖G (w - uh)‖)
    (hZ : c (u - w) (w - uh) = -⟪Z (u - w), A (w - uh)⟫_ℝ) :
    residualNorm G (S + A) (w - uh) ≤ √((‖G (u - w)‖ + κ * ‖Z (u - w)‖) ^ 2 +
      (‖Z (u - w)‖ + ‖S (u - w) + A (u - w)‖) ^ 2) := by
  set v := w - uh
  set η := u - w
  have h1 := residualForm_gls (G := G) (S := S) (A := A) hc
  have h2 : residualForm G c S A 1 v v = -residualForm G c S A 1 η v := by
    have h3 : u - uh = η + v := by simp only [η, v]; abel
    rw [h3, map_add, LinearMap.add_apply] at horth
    linarith
  set L := ‖S η + A η‖
  have h3 : -residualForm G c S A 1 η v ≤
      (‖G η‖ + κ * ‖Z η‖) * ‖G v‖ + (‖Z η‖ + L) * ‖(S + A) v‖ := by
    have h7 : ⟪Z η, A v⟫_ℝ = ⟪Z η, (S + A) v⟫_ℝ - ⟪Z η, S v⟫_ℝ := by
      rw [← inner_sub_right, LinearMap.add_apply, add_sub_cancel_left]
    rw [residualForm_apply, hZ, h7, one_smul, add_comm (A v), ← LinearMap.add_apply S A v]
    have h4 := neg_le_of_abs_le (abs_real_inner_le_norm (G η) (G v))
    have h5 := le_of_abs_le (abs_real_inner_le_norm (Z η) ((S + A) v))
    have h6 := neg_le_of_abs_le (abs_real_inner_le_norm (S η + A η) ((S + A) v))
    have h8 := (neg_le_of_abs_le (abs_real_inner_le_norm (Z η) (S v)))
    have h9 := mul_le_mul_of_nonneg_left hS (norm_nonneg (Z η))
    linarith
  set P := ‖G η‖ + κ * ‖Z η‖
  set R := ‖Z η‖ + L
  have h4 : P * ‖G v‖ + R * ‖(S + A) v‖ ≤ √(P ^ 2 + R ^ 2) * residualNorm G (S + A) v :=
    mul_add_mul_le_sqrt_mul_sqrt _ _ _ _
  have h5 : 0 ≤ residualNorm G (S + A) v := Real.sqrt_nonneg _
  rcases h5.eq_or_lt with h6 | h6
  · rw [← h6]; positivity
  · nlinarith

/-- A bilinear form on a space of finite dimension that is not zero on the diagonal has one solution
for every datum. -/
theorem existsUnique_of_forall_self_eq_zero (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (Vh : Submodule ℝ V)
    [FiniteDimensional ℝ Vh] (h : ∀ v ∈ Vh, B v v = 0 → v = 0) (F : V →ₗ[ℝ] ℝ) :
    ∃! u, u ∈ Vh ∧ ∀ v ∈ Vh, B u v = F v := by
  set T : Vh →ₗ[ℝ] Module.Dual ℝ Vh := B.compl₁₂ Vh.subtype Vh.subtype
  have hT : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).mpr fun u hu => ?_
    exact Subtype.ext (h u u.property (LinearMap.congr_fun hu u))
  have hT' : Function.Surjective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).mp hT
  obtain ⟨u, hu⟩ := hT' (F.comp Vh.subtype)
  refine ⟨u, ⟨u.property, fun v hv => LinearMap.congr_fun hu ⟨v, hv⟩⟩, fun w ⟨hw, h1⟩ => ?_⟩
  have h2 : T ⟨w, hw⟩ = T u := by
    rw [hu]
    exact LinearMap.ext fun v => h1 v v.property
  exact congrArg Subtype.val (hT h2)

/-- **Existence and uniqueness** of the discrete solution. -/
theorem existsUnique_residual (Vh : Submodule ℝ V) [FiniteDimensional ℝ Vh]
    (hc : ∀ v ∈ Vh, c v v = 0) (hS : ∀ v ∈ Vh, (1 + ρ ^ 2) * ‖S v‖ ^ 2 ≤ ‖G v‖ ^ 2)
    (hG : ∀ v ∈ Vh, ‖G v‖ = 0 → v = 0) (F : V →ₗ[ℝ] ℝ) :
    ∃! u, u ∈ Vh ∧ ∀ v ∈ Vh, residualForm G c S A ρ u v = F v := by
  refine existsUnique_of_forall_self_eq_zero _ Vh (fun v hv h => hG v hv ?_) F
  have h1 := residualForm_coercive (A := A) (hc v hv) (hS v hv)
  rw [h, residualNorm_sq] at h1
  nlinarith [sq_nonneg ‖A v‖, sq_nonneg ‖G v‖]

end NumericalAnalysis
