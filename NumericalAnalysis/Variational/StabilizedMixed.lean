/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Analysis.Inequalities
public import NumericalAnalysis.Analysis.InnerProductSpace.Semidefinite
public import NumericalAnalysis.LinearAlgebra.FormNorm

/-!
# Errors of stabilized mixed methods for the Stokes problem

The velocities and the pressures are vector spaces without a norm: the gradient `G`, the divergence
`D`, the identity `P` of the pressures and the stabilization `T` are linear maps with values in
spaces with a semidefinite inner product. In this form the theorems apply to functions on a mesh
without Sobolev spaces. The form is `⟪G u, G v⟫ - ⟪P p, D v⟫ + ⟪P q, D u⟫ + ⟪T p, T q⟫`.

## Main results

* `stabilized_mixed_error`: error of a method with the weak inf-sup condition
  `‖P q‖² ≤ ⟪P q, D v⟫ + C₁ ‖P q‖ ‖T q‖`, `‖G v‖ ≤ C₂ ‖P q‖`. With `T = 0` and `C₁ = 0` the pair of
  spaces is stable.
* `stabilized_mixed_error_form`, `existsUnique_mixed_form`: the same with bilinear forms, for a
  coupling between the two unknowns that has terms on the faces.
* `stabilized_mixed_error_total`: the same for the differences from the exact solution.
* `existsUnique_stabilized_mixed`: existence and uniqueness of the discrete solution.
* `exists_forall_inner_eq`: a right inverse of the divergence from the discrete inf-sup condition.
* `gradDiv_error`: with the grad-div stabilization the error of the velocity does not have the
  inverse of the viscosity in front of the error of the pressure.
-/

@[expose] public section

open scoped InnerProductSpace

namespace NumericalAnalysis

variable {U R X Y Z : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup R] [Module ℝ R]
  [SeminormedAddCommGroup X] [InnerProductSpace ℝ X] [SeminormedAddCommGroup Y]
  [InnerProductSpace ℝ Y] [SeminormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  {G : U →ₗ[ℝ] X} {D : U →ₗ[ℝ] Y} {P : R →ₗ[ℝ] Y} {T : R →ₗ[ℝ] Z}

/-- **Error of a stabilized mixed method**, with bilinear forms. `w` and `r` are discrete functions,
`v` is the velocity given by the weak inf-sup condition for the pressure `r - ph` of norm `ν`, and
`h1`, `h1'`, `h2` are the equations of the error. `δ` and `θ` are the bounds of the form `B` for the
approximation errors `p - r` and `u - w`. -/
theorem stabilized_mixed_error_form {a : LinearMap.BilinForm ℝ U} (hs : a.IsSymm)
    (hp : ∀ v, 0 ≤ a v v) {B : R →ₗ[ℝ] U →ₗ[ℝ] ℝ} {u w uh v : U} {p r ph : R}
    {δ θ ν C₁ C₂ : ℝ} (hδ : 0 ≤ δ) (hθ : 0 ≤ θ) (hν : 0 ≤ ν) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hB : B (p - r) (w - uh) ≤ δ * formNorm a (w - uh))
    (hBv : -(δ * formNorm a v) ≤ B (p - r) v) (hη : -(θ * ν) ≤ B (r - ph) (u - w))
    (h1 : a (u - uh) (w - uh) = B (p - ph) (w - uh)) (h1' : a (u - uh) v = B (p - ph) v)
    (h2 : B (r - ph) (u - uh) = ⟪T ph, T (r - ph)⟫_ℝ)
    (hv : ν ^ 2 ≤ B (r - ph) v + C₁ * ν * ‖T (r - ph)‖) (hGv : formNorm a v ≤ C₂ * ν) :
    let c := √((formNorm a (u - w) + δ + C₂ * θ) ^ 2 + (C₁ * θ + ‖T r‖) ^ 2)
    √(formNorm a (w - uh) ^ 2 + ‖T (r - ph)‖ ^ 2) ≤ 5 / 4 * c ∧
      ν ≤ C₂ * (formNorm a (u - w) + formNorm a (w - uh) + δ) + C₁ * ‖T (r - ph)‖ := by
  intro c
  set e := w - uh
  set η := u - w
  set s := r - ph
  have hu : u - uh = η + e := by simp only [η, e]; abel
  have hpr : p - ph = p - r + s := by simp only [s]; abel
  have hph : T ph = T r - T s := by simp only [s, map_sub]; abel
  rw [hu, LinearMap.BilinForm.add_left, hpr, map_add, LinearMap.add_apply] at h1 h1'
  rw [hu, map_add, hph, inner_sub_left, real_inner_self_eq_norm_sq] at h2
  rw [← formNorm_sq (hp e)] at h1
  have hN : ∀ v, 0 ≤ formNorm a v := fun v => formNorm_nonneg v
  set x := formNorm a η + δ
  have hx : 0 ≤ x := add_nonneg (hN η) hδ
  -- the pressure
  have h3 : ν ≤ C₂ * (x + formNorm a e) + C₁ * ‖T s‖ := by
    rcases hν.eq_or_lt with h3 | h3
    · rw [← h3]
      exact add_nonneg (mul_nonneg hC₂ (add_nonneg hx (hN e))) (mul_nonneg hC₁ (norm_nonneg _))
    · refine le_of_mul_le_mul_right ?_ h3
      have h4 := le_of_abs_le (abs_le_formNorm_mul hs hp η v)
      have h5 := le_of_abs_le (abs_le_formNorm_mul hs hp e v)
      have h8 := mul_le_mul_of_nonneg_left hGv (add_nonneg hx (hN e))
      nlinarith
  refine ⟨?_, h3.trans_eq (by simp only [x]; ring)⟩
  -- the energy
  set y := C₂ * θ
  have hy : 0 ≤ y := mul_nonneg hC₂ hθ
  set N := √(formNorm a e ^ 2 + ‖T s‖ ^ 2)
  have hN' : N ^ 2 = formNorm a e ^ 2 + ‖T s‖ ^ 2 := Real.sq_sqrt (by positivity)
  have h3 : N ^ 2 ≤ (x + y) * formNorm a e + (C₁ * θ + ‖T r‖) * ‖T s‖ + y * x := by
    have h4 := neg_le_of_abs_le (abs_le_formNorm_mul hs hp η e)
    have h7 := le_of_abs_le (abs_real_inner_le_norm (T r) (T s))
    have h9 := mul_le_mul_of_nonneg_left h3 hθ
    rw [hN']
    simp only [x, y] at h9 ⊢
    linarith
  have h4 : (x + y) * formNorm a e + (C₁ * θ + ‖T r‖) * ‖T s‖ ≤ c * N :=
    mul_add_mul_le_sqrt_mul_sqrt _ _ _ _
  have ha : x + y ≤ c := Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have h5 : y * x ≤ c ^ 2 / 4 := by nlinarith [sq_nonneg (x - y)]
  have ha0 : 0 ≤ c := (add_nonneg hx hy).trans ha
  by_contra! h6
  nlinarith

/-- The energy of `G`, as a bilinear form. -/
theorem formNorm_compl₁₂ (G : U →ₗ[ℝ] X) (v : U) : formNorm ((innerₗ X).compl₁₂ G G) v = ‖G v‖ := by
  rw [formNorm]
  exact (congrArg _ (real_inner_self_eq_norm_sq (G v))).trans (Real.sqrt_sq (norm_nonneg _))

/-- **Error of a stabilized mixed method**. `w` and `r` are discrete functions, `v` is the velocity
given by the weak inf-sup condition for the pressure `r - ph`, and the equations `h1`, `h1'`, `h2`
are the ones of the method, where the divergence of `u` is zero. -/
theorem stabilized_mixed_error {u w uh v : U} {p r ph : R} {c C₁ C₂ : ℝ} (hc : 0 ≤ c)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hD : ‖D (w - uh)‖ ≤ c * ‖G (w - uh)‖)
    (hDv : ‖D v‖ ≤ c * ‖G v‖)
    (h1 : ⟪G (u - uh), G (w - uh)⟫_ℝ = ⟪P (p - ph), D (w - uh)⟫_ℝ)
    (h1' : ⟪G (u - uh), G v⟫_ℝ = ⟪P (p - ph), D v⟫_ℝ)
    (h2 : ⟪P (r - ph), D (u - uh)⟫_ℝ = ⟪T ph, T (r - ph)⟫_ℝ)
    (hv : ‖P (r - ph)‖ ^ 2 ≤ ⟪P (r - ph), D v⟫_ℝ + C₁ * ‖P (r - ph)‖ * ‖T (r - ph)‖)
    (hGv : ‖G v‖ ≤ C₂ * ‖P (r - ph)‖) :
    let a := √((‖G (u - w)‖ + c * ‖P (p - r)‖ + C₂ * ‖D (u - w)‖) ^ 2 +
      (C₁ * ‖D (u - w)‖ + ‖T r‖) ^ 2)
    √(‖G (w - uh)‖ ^ 2 + ‖T (r - ph)‖ ^ 2) ≤ 5 / 4 * a ∧
      ‖P (r - ph)‖ ≤ C₂ * (‖G (u - w)‖ + ‖G (w - uh)‖ + c * ‖P (p - r)‖) +
        C₁ * ‖T (r - ph)‖ := by
  have h := stabilized_mixed_error_form (a := (innerₗ X).compl₁₂ G G)
    (B := (innerₗ Y).compl₁₂ P D) (T := T) (u := u) (w := w) (uh := uh) (v := v) (p := p) (r := r)
    (ph := ph) (δ := c * ‖P (p - r)‖) (θ := ‖D (u - w)‖) (ν := ‖P (r - ph)‖) (C₁ := C₁) (C₂ := C₂)
    ⟨fun v w => real_inner_comm _ _⟩ (fun v => real_inner_self_nonneg) (by positivity)
    (norm_nonneg _) (norm_nonneg _) hC₁ hC₂
  simp only [formNorm_compl₁₂] at h
  refine h ?_ ?_ ?_ h1 h1' h2 hv hGv
  · refine (real_inner_le_norm _ _).trans ?_
    rw [mul_right_comm, mul_comm (c * _)]
    exact mul_le_mul_of_nonneg_left hD (norm_nonneg _)
  · refine le_trans ?_ (neg_le_of_abs_le (abs_real_inner_le_norm _ _))
    rw [mul_right_comm, mul_comm (c * _)]
    exact neg_le_neg (mul_le_mul_of_nonneg_left hDv (norm_nonneg _))
  · rw [mul_comm]
    exact neg_le_of_abs_le (abs_real_inner_le_norm _ _)

/-- **The error against the exact solution**, when `‖D η‖ ≤ c ‖G η‖` also for the approximation
error `η = u - w` of the velocity. -/
theorem stabilized_mixed_error_total {u w uh v : U} {p r ph : R} {c C₁ C₂ : ℝ} (hc : 0 ≤ c)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hη : ‖D (u - w)‖ ≤ c * ‖G (u - w)‖)
    (hD : ‖D (w - uh)‖ ≤ c * ‖G (w - uh)‖) (hDv : ‖D v‖ ≤ c * ‖G v‖)
    (h1 : ⟪G (u - uh), G (w - uh)⟫_ℝ = ⟪P (p - ph), D (w - uh)⟫_ℝ)
    (h1' : ⟪G (u - uh), G v⟫_ℝ = ⟪P (p - ph), D v⟫_ℝ)
    (h2 : ⟪P (r - ph), D (u - uh)⟫_ℝ = ⟪T ph, T (r - ph)⟫_ℝ)
    (hv : ‖P (r - ph)‖ ^ 2 ≤ ⟪P (r - ph), D v⟫_ℝ + C₁ * ‖P (r - ph)‖ * ‖T (r - ph)‖)
    (hGv : ‖G v‖ ≤ C₂ * ‖P (r - ph)‖) :
    let B := (1 + c * (C₁ + C₂)) * ‖G (u - w)‖ + c * ‖P (p - r)‖ + ‖T r‖
    ‖G (u - uh)‖ ≤ 9 / 4 * B ∧
      ‖P (p - ph)‖ ≤ ‖P (p - r)‖ + (C₂ + 5 / 4 * (C₁ + C₂)) * B := by
  intro B
  obtain ⟨h3, h4⟩ := stabilized_mixed_error hc hC₁ hC₂ hD hDv h1 h1' h2 hv hGv
  have h5 : √((‖G (u - w)‖ + c * ‖P (p - r)‖ + C₂ * ‖D (u - w)‖) ^ 2 +
      (C₁ * ‖D (u - w)‖ + ‖T r‖) ^ 2) ≤ B := by
    have h6 := mul_le_mul_of_nonneg_left hη (add_nonneg hC₁ hC₂)
    have h7 : ‖G (u - w)‖ + c * ‖P (p - r)‖ + C₂ * ‖D (u - w)‖ +
        (C₁ * ‖D (u - w)‖ + ‖T r‖) ≤ B := by
      simp only [B]
      linarith
    refine (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩).trans h7
    have h8 : 0 ≤ (‖G (u - w)‖ + c * ‖P (p - r)‖ + C₂ * ‖D (u - w)‖) *
        (C₁ * ‖D (u - w)‖ + ‖T r‖) := by positivity
    linarith
  have h6 : ‖G (w - uh)‖ ≤ 5 / 4 * B := (Real.le_sqrt_of_sq_le
    (le_add_of_nonneg_right (sq_nonneg _))).trans (h3.trans (by linarith))
  have h7 : ‖T (r - ph)‖ ≤ 5 / 4 * B := (Real.le_sqrt_of_sq_le
    (le_add_of_nonneg_left (sq_nonneg _))).trans (h3.trans (by linarith))
  have h8 : ‖G (u - w)‖ + c * ‖P (p - r)‖ ≤ B := by
    have : 0 ≤ c * (C₁ + C₂) * ‖G (u - w)‖ + ‖T r‖ := by positivity
    simp only [B]
    linarith
  constructor
  · rw [← sub_add_sub_cancel u w uh, map_add]
    refine (norm_add_le _ _).trans ?_
    have : 0 ≤ c * ‖P (p - r)‖ := by positivity
    linarith
  · rw [← sub_add_sub_cancel p r ph, map_add]
    refine (norm_add_le _ _).trans ((add_le_add_iff_left _).2 (h4.trans ?_))
    have h9 := mul_le_mul_of_nonneg_left h7 hC₁
    have h10 : ‖G (u - w)‖ + ‖G (w - uh)‖ + c * ‖P (p - r)‖ ≤ B + 5 / 4 * B := by linarith
    have h11 := mul_le_mul_of_nonneg_left h10 hC₂
    linarith

/-- **Existence and uniqueness** for a stabilized mixed method on spaces of finite dimension, with
bilinear forms. -/
theorem existsUnique_mixed_form [FiniteDimensional ℝ U] [FiniteDimensional ℝ R]
    {a : LinearMap.BilinForm ℝ U} {B : R →ₗ[ℝ] U →ₗ[ℝ] ℝ} {t : LinearMap.BilinForm ℝ R}
    (ha : ∀ v, 0 ≤ a v v) (ha0 : ∀ v, a v v = 0 → v = 0) (ht : ∀ q, 0 ≤ t q q)
    (hB : ∀ q, (∀ v, B q v = 0) → t q q = 0 → q = 0) (F : U →ₗ[ℝ] ℝ) (g : R →ₗ[ℝ] ℝ) :
    ∃! z : U × R, (∀ v, a z.1 v - B z.2 v = F v) ∧ ∀ q, B q z.1 + t z.2 q = g q := by
  let L : U × R →ₗ[ℝ] Module.Dual ℝ U × Module.Dual ℝ R := (a.coprod (-B)).prod (B.flip.coprod t)
  have hL : ∀ z v, (L z).1 v = a z.1 v - B z.2 v := fun z v => (sub_eq_add_neg _ _).symm
  have hL' : ∀ z q, (L z).2 q = B q z.1 + t z.2 q := fun z q => rfl
  have h1 : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun ⟨v, q⟩ h => ?_
    have h2 : ∀ w, a v w - B q w = 0 := fun w => by rw [← hL (v, q), h]; rfl
    have h3 : B q v + t q q = 0 := by rw [← hL' (v, q), h]; rfl
    have h4 := h2 v
    have hv : v = 0 := ha0 v (by linarith [ha v, ht q])
    refine Prod.ext hv (hB q (fun w => ?_) (by linarith [ha v, ht q]))
    have h5 := h2 w
    rw [hv, map_zero, LinearMap.zero_apply, zero_sub] at h5
    exact neg_eq_zero.1 h5
  have h2 : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [Module.finrank_prod, Module.finrank_prod, Subspace.dual_finrank_eq,
        Subspace.dual_finrank_eq])).1 h1
  obtain ⟨z, hz⟩ := h2 (F, g)
  refine ⟨z, ⟨fun v => by rw [← hL, hz], fun q => by rw [← hL', hz]⟩, fun w hw => h1 ?_⟩
  rw [hz]
  exact Prod.ext (LinearMap.ext fun v => (hL w v).trans (hw.1 v))
    (LinearMap.ext fun q => (hL' w q).trans (hw.2 q))

/-- **Existence and uniqueness** for a stabilized mixed method on spaces of finite dimension. -/
theorem existsUnique_stabilized_mixed [FiniteDimensional ℝ U] [FiniteDimensional ℝ R] {C₁ : ℝ}
    (hG : ∀ v, ‖G v‖ = 0 → v = 0) (hP : ∀ q, ‖P q‖ = 0 → q = 0)
    (hs : ∀ q, ∃ v, ‖P q‖ ^ 2 ≤ ⟪P q, D v⟫_ℝ + C₁ * ‖P q‖ * ‖T q‖) (F : U →ₗ[ℝ] ℝ)
    (g : R →ₗ[ℝ] ℝ) : ∃! z : U × R, (∀ v, ⟪G z.1, G v⟫_ℝ - ⟪P z.2, D v⟫_ℝ = F v) ∧
      ∀ q, ⟪P q, D z.1⟫_ℝ + ⟪T z.2, T q⟫_ℝ = g q := by
  refine existsUnique_mixed_form (a := (innerₗ X).compl₁₂ G G) (B := (innerₗ Y).compl₁₂ P D)
    (t := (innerₗ Z).compl₁₂ T T) (fun v => real_inner_self_nonneg) (fun v h => hG v ?_)
    (fun q => real_inner_self_nonneg) (fun q h h0 => hP q ?_) F g
  · exact (sq_eq_zero_iff).1 ((real_inner_self_eq_norm_sq (G v)).symm.trans h)
  · have hT : ‖T q‖ = 0 := (sq_eq_zero_iff).1 ((real_inner_self_eq_norm_sq (T q)).symm.trans h0)
    obtain ⟨v, hv⟩ := hs q
    have h1 : ⟪P q, D v⟫_ℝ = 0 := h v
    rw [hT, mul_zero, add_zero, h1] at hv
    exact (sq_eq_zero_iff).1 (hv.antisymm (sq_nonneg _))

/-- **Grad-div stabilization** with parameter `γ`, for a discrete `w` with the same discrete
divergence as `u`: `h2` says that the divergence of `w - uh` is orthogonal to the pressures. -/
theorem gradDiv_error {u w uh : U} {p r ph : R} {γ : ℝ} (hγ : 0 < γ)
    (h1 : ⟪G (u - uh), G (w - uh)⟫_ℝ + γ * ⟪D (u - uh), D (w - uh)⟫_ℝ =
      ⟪P (p - ph), D (w - uh)⟫_ℝ) (h2 : ⟪P (r - ph), D (w - uh)⟫_ℝ = 0) :
    ‖G (w - uh)‖ ^ 2 + γ * ‖D (w - uh)‖ ^ 2 ≤
      ‖G (u - w)‖ ^ 2 + (√γ * ‖D (u - w)‖ + ‖P (p - r)‖ / √γ) ^ 2 := by
  set e := w - uh
  set η := u - w
  set θ := p - r
  have hu : u - uh = η + e := by simp only [η, e]; abel
  have hp : p - ph = θ + (r - ph) := by simp only [θ]; abel
  rw [hu, map_add, map_add, inner_add_left, inner_add_left, hp, map_add, inner_add_left, h2,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h1
  have hs := Real.sq_sqrt hγ.le
  have hs0 : 0 < √γ := Real.sqrt_pos.2 hγ
  have h3 := neg_le_of_abs_le (abs_real_inner_le_norm (G η) (G e))
  have h4 := neg_le_of_abs_le (abs_real_inner_le_norm (D η) (D e))
  have h5 := le_of_abs_le (abs_real_inner_le_norm (P θ) (D e))
  set y := √γ * ‖D e‖
  have hy : y ^ 2 = γ * ‖D e‖ ^ 2 := by simp only [y]; rw [mul_pow, hs]
  have h6 : (√γ * ‖D η‖ + ‖P θ‖ / √γ) * y = γ * (‖D η‖ * ‖D e‖) + ‖P θ‖ * ‖D e‖ := by
    simp only [y]
    field_simp
    rw [hs]
    ring
  have h7 : ‖G e‖ ^ 2 + y ^ 2 ≤ ‖G η‖ * ‖G e‖ + (√γ * ‖D η‖ + ‖P θ‖ / √γ) * y := by
    rw [hy, h6]
    nlinarith
  rw [← hy]
  nlinarith [sq_nonneg (‖G η‖ - ‖G e‖), sq_nonneg (√γ * ‖D η‖ + ‖P θ‖ / √γ - y)]

/-- **A right inverse from the discrete inf-sup condition**, with the same constant: a `v` whose
`D v` has the products of any `p` with the discrete pressures. -/
theorem exists_forall_inner_eq [FiniteDimensional ℝ U] [FiniteDimensional ℝ R] {C : ℝ}
    (hC : 0 ≤ C) (hGD : ∀ v, ‖G v‖ = 0 → ‖D v‖ = 0)
    (hs : ∀ q, ∃ v, ‖P q‖ ^ 2 ≤ ⟪P q, D v⟫_ℝ ∧ ‖G v‖ ≤ C * ‖P q‖) (p : Y) :
    ∃ v, (∀ q, ⟪P q, D v⟫_ℝ = ⟪P q, p⟫_ℝ) ∧ ‖G v‖ ≤ C * ‖p‖ := by
  -- complements of the kernels of the seminorms
  obtain ⟨U₁, hU, hU'⟩ := exists_forall_norm_eq_zero G
  obtain ⟨R₁, hR, hR'⟩ := exists_forall_norm_eq_zero P
  have h0 : ∀ y z : Y, ‖z‖ = 0 → ⟪y, z⟫_ℝ = 0 := fun y z hz => abs_nonpos_iff.1
    ((abs_real_inner_le_norm _ _).trans_eq (by rw [hz, mul_zero]))
  have h0' : ∀ y z : X, ‖z‖ = 0 → ⟪y, z⟫_ℝ = 0 := fun y z hz => abs_nonpos_iff.1
    ((abs_real_inner_le_norm _ _).trans_eq (by rw [hz, mul_zero]))
  have hD : ∀ (y : Y) {v w : U}, ‖G (v - w)‖ = 0 → ⟪y, D v⟫_ℝ = ⟪y, D w⟫_ℝ := fun y v w h => by
    rw [← sub_eq_zero, ← inner_sub_right, ← map_sub, h0 _ _ (hGD _ h)]
  have hG : ∀ (x : X) {v w : U}, ‖G (v - w)‖ = 0 → ⟪x, G v⟫_ℝ = ⟪x, G w⟫_ℝ := fun x v w h => by
    rw [← sub_eq_zero, ← inner_sub_right, ← map_sub, h0' _ _ h]
  obtain ⟨z, ⟨h1, h2⟩, -⟩ := existsUnique_stabilized_mixed (G := G ∘ₗ U₁.subtype)
    (D := D ∘ₗ U₁.subtype) (P := P ∘ₗ R₁.subtype) (T := (0 : R₁ →ₗ[ℝ] ℝ)) (C₁ := 0)
    (fun v h => Subtype.ext (hU v v.property h)) (fun q h => Subtype.ext (hR q q.property h))
    (fun q => by
      obtain ⟨v, hv, -⟩ := hs q
      obtain ⟨v₁, hv₁, h⟩ := hU' v
      exact ⟨⟨v₁, hv₁⟩, by rw [zero_mul, zero_mul, add_zero]; exact hv.trans_eq (hD _ h)⟩)
    0 ((innerₗ Y p) ∘ₗ P ∘ₗ R₁.subtype)
  replace h1 : ∀ w, ⟪G z.1, G w⟫_ℝ = ⟪P z.2, D w⟫_ℝ := fun w => by
    obtain ⟨w₁, hw₁, h⟩ := hU' w
    rw [hG _ h, hD _ h]
    exact sub_eq_zero.1 (h1 ⟨w₁, hw₁⟩)
  replace h2 : ∀ q, ⟪P q, D z.1⟫_ℝ = ⟪P q, p⟫_ℝ := fun q => by
    obtain ⟨q₁, hq₁, h⟩ := hR' q
    have h3 : ⟪P q₁, D z.1⟫_ℝ + 0 * 0 = ⟪p, P q₁⟫_ℝ := h2 ⟨q₁, hq₁⟩
    have h4 : ∀ y, ⟪P q, y⟫_ℝ = ⟪P q₁, y⟫_ℝ := fun y => by
      rw [← sub_eq_zero, ← inner_sub_left, ← map_sub, real_inner_comm, h0 _ _ h]
    rw [h4, h4, real_inner_comm p, ← h3, mul_zero, add_zero]
  refine ⟨z.1, h2, ?_⟩
  obtain ⟨w, hw, hw'⟩ := hs z.2
  have h3 := h1 z.1
  rw [h2, real_inner_self_eq_norm_sq] at h3
  have h4 := real_inner_le_norm (P z.2) p
  have h5 := real_inner_le_norm (G z.1) (G w)
  rw [h1] at h5
  have h6 : ‖P z.2‖ ≤ C * ‖G z.1‖ := by
    rcases (norm_nonneg (P z.2)).eq_or_lt with h | h
    · rw [← h]; positivity
    · refine le_of_mul_le_mul_right ?_ h
      have h7 := mul_le_mul_of_nonneg_left hw' (norm_nonneg (G z.1))
      linarith
  rcases (norm_nonneg (G z.1)).eq_or_lt with h | h
  · rw [← h]; positivity
  · refine le_of_mul_le_mul_right ?_ h
    have h7 := mul_le_mul_of_nonneg_right h6 (norm_nonneg p)
    linarith

end NumericalAnalysis
