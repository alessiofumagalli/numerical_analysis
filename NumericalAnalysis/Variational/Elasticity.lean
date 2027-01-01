/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Variational.LaxMilgram
public import NumericalAnalysis.Variational.StabilizedMixed

/-!
# Linear elasticity, abstract theory

The strain `E` and the divergence `D` of the displacements are linear maps with values in spaces
with a semidefinite inner product, and the form is `2 μ (E u, E v) + l (D u, D v)`. All the
constants are explicit in `l`, which goes to infinity for an incompressible material.

## Main definitions

* `elasticForm`: the bilinear form in the displacements.

## Main results

* `elastic_well_posed`: existence, uniqueness and stability, from Korn's inequality. The bound of
  the displacement does not depend on `l`.
* `elastic_pressure_le`: bound of `l ‖D u‖`, robust in `l`.
* `elastic_cea`, `elastic_cea_strain`: Céa's lemma in energy, and for the strain.
* `elastic_locking`: if the discrete displacements are controlled by their divergence, the relative
  error for a displacement with zero divergence is at least `l / (l + 2 μ C²)`.
* `elastic_mixed_error`: the error of the displacement-pressure form is robust in `l`.
* `elastic_reduced_integration`: eliminating a pressure is the same as projecting the divergence.
-/

@[expose] public section

open scoped InnerProductSpace

namespace NumericalAnalysis

section Displacement

variable {U X Y : Type*} [AddCommGroup U] [Module ℝ U] [SeminormedAddCommGroup X]
  [InnerProductSpace ℝ X] [SeminormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- **The form of linear elasticity**, with the constants of Lamé `μ` and `l`. -/
noncomputable def elasticForm (E : U →ₗ[ℝ] X) (D : U →ₗ[ℝ] Y) (μ l : ℝ) (u v : U) : ℝ :=
  2 * μ * ⟪E u, E v⟫_ℝ + l * ⟪D u, D v⟫_ℝ

variable {E : U →ₗ[ℝ] X} {D : U →ₗ[ℝ] Y} {μ l c : ℝ}

theorem elasticForm_self (v : U) :
    elasticForm E D μ l v v = 2 * μ * ‖E v‖ ^ 2 + l * ‖D v‖ ^ 2 := by
  rw [elasticForm, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

theorem elasticForm_sub_left (u v w : U) :
    elasticForm E D μ l (u - v) w = elasticForm E D μ l u w - elasticForm E D μ l v w := by
  simp only [elasticForm, map_sub, inner_sub_left]
  ring

/-- The energy of the sum of two displacements. -/
theorem elasticForm_add_self (v w : U) : elasticForm E D μ l (v + w) (v + w) =
    elasticForm E D μ l v v + 2 * elasticForm E D μ l v w + elasticForm E D μ l w w := by
  simp only [elasticForm, map_add, inner_add_left, inner_add_right, real_inner_comm (E v) (E w),
    real_inner_comm (D v) (D w)]
  ring

/-- **The energy and the strain**: the constant on the left does not depend on `l`, the one on the
right is not bounded in `l`. -/
theorem elasticForm_self_bounds (hl : 0 ≤ l) {v : U} (hD : ‖D v‖ ≤ c * ‖E v‖) :
    2 * μ * ‖E v‖ ^ 2 ≤ elasticForm E D μ l v v ∧
      elasticForm E D μ l v v ≤ (2 * μ + c ^ 2 * l) * ‖E v‖ ^ 2 := by
  have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hD 2) hl
  rw [elasticForm_self]
  exact ⟨le_add_of_nonneg_right (by positivity), by linarith⟩

/-- **Pythagoras' theorem in energy** for the Galerkin solution `uh`, and a discrete `w`. -/
theorem elastic_pythagoras {u w uh : U} (h : elasticForm E D μ l (u - uh) (uh - w) = 0) :
    elasticForm E D μ l (u - w) (u - w) = elasticForm E D μ l (u - uh) (u - uh) +
      elasticForm E D μ l (uh - w) (uh - w) := by
  rw [← sub_add_sub_cancel u uh w, elasticForm_add_self, h]
  ring

/-- **Céa's lemma in energy**: the Galerkin solution is the best one. -/
theorem elastic_cea (hμ : 0 ≤ μ) (hl : 0 ≤ l) {u w uh : U}
    (h : elasticForm E D μ l (u - uh) (uh - w) = 0) :
    elasticForm E D μ l (u - uh) (u - uh) ≤ elasticForm E D μ l (u - w) (u - w) := by
  rw [elastic_pythagoras h, elasticForm_self (uh - w)]
  exact le_add_of_nonneg_right (by positivity)

/-- **Céa's lemma for the strain**. The constant grows as the square root of `l`. -/
theorem elastic_cea_strain (hμ : 0 < μ) (hl : 0 ≤ l) {u w uh : U}
    (h : elasticForm E D μ l (u - uh) (uh - w) = 0) (hD : ‖D (u - w)‖ ≤ c * ‖E (u - w)‖) :
    ‖E (u - uh)‖ ≤ √(1 + c ^ 2 * l / (2 * μ)) * ‖E (u - w)‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  have h1 := elastic_cea hμ.le hl h
  have h2 := (elasticForm_self_bounds (μ := μ) hl hD).2
  rw [elasticForm_self (u - uh)] at h1
  have h3 : 2 * μ * ((1 + c ^ 2 * l / (2 * μ)) * ‖E (u - w)‖ ^ 2) =
      (2 * μ + c ^ 2 * l) * ‖E (u - w)‖ ^ 2 := by field_simp
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 2 * μ)
  rw [h3]
  exact (le_add_of_nonneg_right (by positivity)).trans (h1.trans h2)

/-- **Locking**: `u` has zero divergence and the discrete solution `uh` is controlled by its
divergence, `‖E uh‖ ≤ C ‖D uh‖`. Then `uh` is small, and its relative error is near to one as soon
as `l` is larger than `2 μ C²`. -/
theorem elastic_locking (hμ : 0 < μ) (hl : 0 ≤ l) {C : ℝ} {u uh : U} (hu : ‖D u‖ = 0)
    (h : elasticForm E D μ l (u - uh) uh = 0) (hC : ‖E uh‖ ≤ C * ‖D uh‖) :
    (l + 2 * μ * C ^ 2) * ‖E uh‖ ≤ 2 * μ * C ^ 2 * ‖E u‖ ∧
      l * ‖E u‖ ≤ (l + 2 * μ * C ^ 2) * ‖E (u - uh)‖ := by
  have h1 : 2 * μ * ‖E uh‖ ^ 2 + l * ‖D uh‖ ^ 2 = 2 * μ * ⟪E u, E uh⟫_ℝ := by
    have h0 : ⟪D u, D uh⟫_ℝ = 0 := abs_eq_zero.1 (((abs_real_inner_le_norm _ _).trans_eq
      (by rw [hu, zero_mul])).antisymm (abs_nonneg _))
    rw [elasticForm_sub_left, elasticForm, h0, elasticForm_self] at h
    linarith
  have h2 := mul_le_mul_of_nonneg_left (real_inner_le_norm (E u) (E uh)) (by positivity : 0 ≤ 2 * μ)
  have h3 : l * ‖E uh‖ ^ 2 ≤ C ^ 2 * (l * ‖D uh‖ ^ 2) := by
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hC 2) hl
    linarith
  have h4 : (l + 2 * μ * C ^ 2) * ‖E uh‖ ≤ 2 * μ * C ^ 2 * ‖E u‖ := by
    rcases (norm_nonneg (E uh)).eq_or_lt with h5 | h5
    · rw [← h5, mul_zero]
      positivity
    · refine le_of_mul_le_mul_right ?_ h5
      have h6 := mul_le_mul_of_nonneg_left (h1.trans_le h2) (sq_nonneg C)
      linarith
  refine ⟨h4, ?_⟩
  have h5 := mul_le_mul_of_nonneg_left (norm_le_norm_add_norm_sub' (E u) (E uh))
    (by positivity : 0 ≤ l + 2 * μ * C ^ 2)
  rw [map_sub]
  linarith

end Displacement

section WellPosed

variable {V X Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [SeminormedAddCommGroup X] [InnerProductSpace ℝ X] [SeminormedAddCommGroup Y]
  [InnerProductSpace ℝ Y] {E : V →L[ℝ] X} {D : V →L[ℝ] Y} {μ l K : ℝ}

/-- **The problem of linear elasticity is well posed** if Korn's inequality `‖v‖ ≤ K ‖E v‖` holds.
The bound does not depend on `l`. -/
theorem elastic_well_posed (hμ : 0 < μ) (hl : 0 ≤ l) (hK : 0 < K) (hE : ∀ v, ‖v‖ ≤ K * ‖E v‖)
    (F : V →L[ℝ] ℝ) :
    ∃ u, (∀ v, elasticForm (E : V →ₗ[ℝ] X) (D : V →ₗ[ℝ] Y) μ l u v = F v) ∧
      ‖u‖ ≤ K ^ 2 / (2 * μ) * ‖F‖ ∧
      ∀ w, (∀ v, elasticForm (E : V →ₗ[ℝ] X) (D : V →ₗ[ℝ] Y) μ l w v = F v) → w = u := by
  let a : V →L[ℝ] V →L[ℝ] ℝ := (2 * μ) • (innerSL ℝ).bilinearComp E E +
    l • (innerSL ℝ).bilinearComp D D
  have ha : ∀ u v, a u v = elasticForm (E : V →ₗ[ℝ] X) (D : V →ₗ[ℝ] Y) μ l u v := fun _ _ => rfl
  obtain ⟨u, h1, h2, h3⟩ := lax_milgram a F (α := 2 * μ / K ^ 2) (by positivity) fun v => by
    rw [ha, elasticForm_self, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hE v) 2)
      (by positivity : 0 ≤ 2 * μ)
    have h2 : 0 ≤ l * ‖(D : V →ₗ[ℝ] Y) v‖ ^ 2 * K ^ 2 := by positivity
    change _ ≤ (2 * μ * ‖E v‖ ^ 2 + _) * _
    linarith
  refine ⟨u, h1, h2.trans_eq ?_, h3⟩
  rw [div_div_eq_mul_div, mul_comm, mul_div_right_comm]

omit [CompleteSpace V] in
/-- **The pressure** `l D u` is bounded independently of `l`, if the divergence of `u` is also the
divergence of some `v` with `β ‖v‖ ≤ ‖D u‖`, as the inf-sup condition gives. -/
theorem elastic_pressure_le (hμ : 0 < μ) (hl : 0 ≤ l) {β : ℝ} (hβ : 0 < β) (hK : 0 < K)
    (hE : ∀ v, ‖v‖ ≤ K * ‖E v‖) {F : V →L[ℝ] ℝ} {u v : V}
    (hu : ∀ v, elasticForm (E : V →ₗ[ℝ] X) (D : V →ₗ[ℝ] Y) μ l u v = F v)
    (hv : D v = D u) (hβv : β * ‖v‖ ≤ ‖D u‖) :
    l * ‖D u‖ ≤ (1 + K * ‖E‖) / β * ‖F‖ := by
  -- the strain
  have h1 : 2 * μ * ‖E u‖ ≤ K * ‖F‖ := by
    rcases (norm_nonneg (E u)).eq_or_lt with h2 | h2
    · rw [← h2, mul_zero]
      positivity
    · refine le_of_mul_le_mul_right ?_ h2
      have h3 := hu u
      rw [elasticForm_self] at h3
      have h4 := (Real.le_norm_self _).trans (F.le_opNorm u)
      have h5 := mul_le_mul_of_nonneg_left (hE u) (norm_nonneg F)
      have h6 : 0 ≤ l * ‖(D : V →ₗ[ℝ] Y) u‖ ^ 2 := by positivity
      change 2 * μ * ‖E u‖ ^ 2 + _ = _ at h3
      linarith
  rcases (norm_nonneg (D u)).eq_or_lt with h2 | h2
  · rw [← h2, mul_zero]
    positivity
  · refine le_of_mul_le_mul_right ?_ (mul_pos hβ h2)
    have h3 := hu v
    change 2 * μ * ⟪E u, E v⟫_ℝ + l * ⟪D u, D v⟫_ℝ = F v at h3
    rw [hv, real_inner_self_eq_norm_sq] at h3
    have h4 := (Real.le_norm_self _).trans (F.le_opNorm v)
    have h5 := neg_le_of_abs_le (abs_real_inner_le_norm (E u) (E v))
    have h6 := E.le_opNorm v
    have h7 : 2 * μ * (‖E u‖ * ‖E v‖) ≤ K * ‖F‖ * (‖E‖ * ‖v‖) := by
      rw [← mul_assoc]
      exact mul_le_mul h1 h6 (norm_nonneg _) (by positivity)
    have h8 : l * ‖D u‖ ^ 2 ≤ (1 + K * ‖E‖) * ‖F‖ * ‖v‖ := by nlinarith
    have h9 := mul_le_mul_of_nonneg_left h8 hβ.le
    have h10 := mul_le_mul_of_nonneg_left hβv (by positivity : 0 ≤ (1 + K * ‖E‖) * ‖F‖)
    have h11 : (1 + K * ‖E‖) / β * ‖F‖ * (β * ‖D u‖) = (1 + K * ‖E‖) * ‖F‖ * ‖D u‖ := by
      field_simp
    rw [h11]
    linarith

end WellPosed

section Mixed

variable {U R X Y Z : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup R] [Module ℝ R]
  [SeminormedAddCommGroup X] [InnerProductSpace ℝ X] [SeminormedAddCommGroup Y]
  [InnerProductSpace ℝ Y] [SeminormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  {E : U →ₗ[ℝ] X} {D : U →ₗ[ℝ] Y} {P : R →ₗ[ℝ] Y} {S : R →ₗ[ℝ] Z} {μ l : ℝ}

/-- The two stabilizing terms of the pressures, `l⁻¹ (P p, P q)` and `(S p, S q)`, as the product of
one map. -/
theorem exists_stabilization (P : R →ₗ[ℝ] Y) (S : R →ₗ[ℝ] Z) (hl : 0 < l) :
    ∃ T : R →ₗ[ℝ] WithLp 2 (SeparationQuotient Y × SeparationQuotient Z),
      ∀ x y, ⟪T x, T y⟫_ℝ = l⁻¹ * ⟪P x, P y⟫_ℝ + ⟪S x, S y⟫_ℝ := by
  refine ⟨(WithLp.linearEquiv 2 ℝ _).symm.toLinearMap ∘ₗ
    (((√l)⁻¹ • (SeparationQuotient.mkCLM ℝ Y).toLinearMap) ∘ₗ P).prod
      ((SeparationQuotient.mkCLM ℝ Z).toLinearMap ∘ₗ S), fun x y => ?_⟩
  change ⟪(√l)⁻¹ • SeparationQuotient.mk (P x), (√l)⁻¹ • SeparationQuotient.mk (P y)⟫_ℝ +
    ⟪SeparationQuotient.mk (S x), SeparationQuotient.mk (S y)⟫_ℝ = _
  rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← mul_inv,
    Real.mul_self_sqrt hl.le, SeparationQuotient.inner_mk_mk, SeparationQuotient.inner_mk_mk]

/-- **Error of the displacement-pressure form**, with the pressure `p = -l D u` and a stabilization
`S` that can be zero. The discrete functions are `w`, `uh`, `v` and `r`, `ph`; `v` is the
displacement of the weak inf-sup condition for `r - ph`. No constant grows with `l`. -/
theorem elastic_mixed_error {u w uh v : U} {p r ph : R} {c C₁ C₂ : ℝ} (hμ : 0 < μ) (hl : 0 < l)
    (hc : 0 ≤ c) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hη : ‖D (u - w)‖ ≤ c * ‖E (u - w)‖)
    (hD : ‖D (w - uh)‖ ≤ c * ‖E (w - uh)‖) (hDv : ‖D v‖ ≤ c * ‖E v‖) (hp : S p = 0)
    (h1 : 2 * μ * ⟪E (u - uh), E (w - uh)⟫_ℝ = ⟪P (p - ph), D (w - uh)⟫_ℝ)
    (h1' : 2 * μ * ⟪E (u - uh), E v⟫_ℝ = ⟪P (p - ph), D v⟫_ℝ)
    (h2 : ⟪P (r - ph), D (u - uh)⟫_ℝ + l⁻¹ * ⟪P (p - ph), P (r - ph)⟫_ℝ =
      ⟪S ph, S (r - ph)⟫_ℝ)
    (hv : ‖P (r - ph)‖ ^ 2 ≤ ⟪P (r - ph), D v⟫_ℝ + C₁ * ‖P (r - ph)‖ * ‖S (r - ph)‖)
    (hEv : √(2 * μ) * ‖E v‖ ≤ C₂ * ‖P (r - ph)‖) :
    let t := c / √(2 * μ)
    let B := (1 + t * (C₁ + C₂)) * (√(2 * μ) * ‖E (u - w)‖) + (t + 1 / √l) * ‖P (p - r)‖ + ‖S r‖
    √(2 * μ) * ‖E (u - uh)‖ ≤ 9 / 4 * B ∧
      ‖P (p - ph)‖ ≤ ‖P (p - r)‖ + (C₂ + 5 / 4 * (C₁ + C₂)) * B := by
  intro t B
  have hs : 0 < √(2 * μ) := Real.sqrt_pos.2 (by positivity)
  have hs' : 0 < √l := Real.sqrt_pos.2 hl
  -- the abstract theorem, with the pressures measured from the exact one
  let G : U →ₗ[ℝ] X := √(2 * μ) • E
  obtain ⟨T, hTi⟩ := exists_stabilization P S hl
  have hG : ∀ x, ‖G x‖ = √(2 * μ) * ‖E x‖ := fun x => by
    change ‖√(2 * μ) • E x‖ = _
    rw [norm_smul, Real.norm_of_nonneg hs.le]
  have hGi : ∀ x y, ⟪G x, G y⟫_ℝ = 2 * μ * ⟪E x, E y⟫_ℝ := fun x y => by
    change ⟪√(2 * μ) • E x, √(2 * μ) • E y⟫_ℝ = _
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
      Real.mul_self_sqrt (by positivity)]
  have hT : ∀ x, ‖T x‖ ^ 2 = l⁻¹ * ‖P x‖ ^ 2 + ‖S x‖ ^ 2 := fun x => by
    rw [← real_inner_self_eq_norm_sq, hTi, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have hS : ∀ x, ‖S x‖ ≤ ‖T x‖ := fun x => by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [hT]
    exact le_add_of_nonneg_left (by positivity)
  have ht : ∀ x, ‖D x‖ ≤ c * ‖E x‖ → ‖D x‖ ≤ t * ‖G x‖ := fun x hx => by
    rw [hG]
    refine hx.trans_eq ?_
    simp only [t]
    field_simp
  have e1 : r - p - (ph - p) = r - ph := sub_sub_sub_cancel_right r ph p
  have e2 : (0 : R) - (ph - p) = p - ph := by rw [zero_sub, neg_sub]
  have e3 : (0 : R) - (r - p) = p - r := by rw [zero_sub, neg_sub]
  have h3 := stabilized_mixed_error_total (G := G) (D := D) (P := P) (T := T) (u := u) (w := w)
    (uh := uh) (v := v) (p := 0) (r := r - p) (ph := ph - p) (c := t) (by positivity) hC₁ hC₂
    (ht _ hη) (ht _ hD) (ht _ hDv) (by rw [hGi, e2, h1]) (by rw [hGi, e2, h1'])
    (by
      rw [e1, hTi, map_sub S, hp, sub_zero, ← h2, ← neg_sub p ph, map_neg, inner_neg_left]
      ring)
    (by
      rw [e1]
      refine hv.trans (add_le_add_right ?_ _)
      exact mul_le_mul_of_nonneg_left (hS _) (by positivity))
    (by rw [e1, hG]; exact hEv)
  rw [e2, e3] at h3
  have h4 : ‖T (r - p)‖ ≤ 1 / √l * ‖P (p - r)‖ + ‖S r‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have h5 : (1 / √l) ^ 2 = l⁻¹ := by rw [div_pow, one_pow, Real.sq_sqrt hl.le, one_div]
    have h6 : ‖P (r - p)‖ = ‖P (p - r)‖ := by rw [map_sub, map_sub, norm_sub_rev]
    rw [hT, map_sub S, hp, sub_zero, add_sq, mul_pow, h5, h6]
    have : 0 ≤ 2 * (1 / √l * ‖P (p - r)‖) * ‖S r‖ := by positivity
    linarith
  have h5 : (1 + t * (C₁ + C₂)) * ‖G (u - w)‖ + t * ‖P (p - r)‖ + ‖T (r - p)‖ ≤ B := by
    simp only [B, hG]
    linarith
  refine ⟨?_, ?_⟩
  · rw [← hG]
    exact h3.1.trans (mul_le_mul_of_nonneg_left h5 (by norm_num))
  · exact h3.2.trans (add_le_add_right (mul_le_mul_of_nonneg_left h5 (by positivity)) _)

/-- **Existence and uniqueness** of the discrete displacement and pressure, also with `S = 0`. The
inf-sup condition is not necessary, but without it there is no bound independent of `l`. -/
theorem existsUnique_elastic_mixed [FiniteDimensional ℝ U] [FiniteDimensional ℝ R] (hμ : 0 < μ)
    (hl : 0 < l) (hE : ∀ v, ‖E v‖ = 0 → v = 0) (hP : ∀ q, ‖P q‖ = 0 → q = 0)
    (F : Module.Dual ℝ U) (g : Module.Dual ℝ R) :
    ∃! z : U × R, (∀ v, 2 * μ * ⟪E z.1, E v⟫_ℝ - ⟪P z.2, D v⟫_ℝ = F v) ∧
      ∀ q, ⟪P q, D z.1⟫_ℝ + l⁻¹ * ⟪P z.2, P q⟫_ℝ + ⟪S z.2, S q⟫_ℝ = g q := by
  obtain ⟨T, hT⟩ := exists_stabilization P S hl
  have h1 : ∀ x y, ⟪(√(2 * μ) • E) x, (√(2 * μ) • E) y⟫_ℝ = 2 * μ * ⟪E x, E y⟫_ℝ := fun x y => by
    change ⟪√(2 * μ) • E x, √(2 * μ) • E y⟫_ℝ = _
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
      Real.mul_self_sqrt (by positivity)]
  have h2 := existsUnique_stabilized_mixed (G := √(2 * μ) • E) (D := D) (P := P) (T := T)
    (C₁ := √l) (fun v hv => hE v ?_) hP (fun q => ⟨0, ?_⟩) F g
  · simpa only [h1, hT, ← add_assoc] using h2
  · have h3 : √(2 * μ) * ‖E v‖ = 0 := by
      rw [← hv]
      change _ = ‖√(2 * μ) • E v‖
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_eq_zero.1 h3).resolve_left (Real.sqrt_pos.2 (by positivity)).ne'
  · have h3 : ‖P q‖ ≤ √l * ‖T q‖ := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, Real.sq_sqrt hl.le, ← real_inner_self_eq_norm_sq (T q), hT,
        real_inner_self_eq_norm_sq, mul_add, mul_inv_cancel_left₀ hl.ne',
        real_inner_self_eq_norm_sq]
      exact le_add_of_nonneg_right (by positivity)
    rw [map_zero, inner_zero_right, zero_add, sq, mul_right_comm]
    exact mul_le_mul_of_nonneg_right h3 (norm_nonneg _)

/-- **Reduced integration**: `J v` is the projection of the divergence of `v` on the discrete
pressures. The displacement-pressure form is equivalent to the displacement form with `J` in the
place of the divergence, with the pressure `-l J u`. -/
theorem elastic_reduced_integration {Vh : Submodule ℝ U} {Qh : Submodule ℝ R} (hl : l ≠ 0)
    {J : U →ₗ[ℝ] R} (hJ : ∀ v ∈ Vh, J v ∈ Qh)
    (hJ' : ∀ v ∈ Vh, ∀ q ∈ Qh, ⟪P q, D v⟫_ℝ = ⟪P q, P (J v)⟫_ℝ) {F : U → ℝ} {uh : U}
    (huh : uh ∈ Vh) :
    (∀ v ∈ Vh, elasticForm E (P ∘ₗ J) μ l uh v = F v) ↔
      ∃ ph ∈ Qh, (∀ v ∈ Vh, 2 * μ * ⟪E uh, E v⟫_ℝ - ⟪P ph, D v⟫_ℝ = F v) ∧
        ∀ q ∈ Qh, ⟪P q, D uh⟫_ℝ + l⁻¹ * ⟪P ph, P q⟫_ℝ = 0 := by
  have h1 : ∀ v ∈ Vh, ⟪P (-l • J uh), D v⟫_ℝ = -l * ⟪P (J uh), P (J v)⟫_ℝ := fun v hv => by
    rw [hJ' v hv _ (Qh.smul_mem _ (hJ uh huh)), map_smul, real_inner_smul_left]
  constructor
  · intro h
    refine ⟨-l • J uh, Qh.smul_mem _ (hJ uh huh), fun v hv => ?_, fun q hq => ?_⟩
    · rw [h1 v hv, ← h v hv, elasticForm]
      change _ = _ + l * ⟪P (J uh), P (J v)⟫_ℝ
      ring
    · rw [hJ' uh huh q hq, map_smul, real_inner_smul_left, real_inner_comm]
      field_simp
      ring
  · rintro ⟨ph, hph, h2, h3⟩ v hv
    have h4 := h3 (J v) (hJ v hv)
    rw [hJ' uh huh _ (hJ v hv), ← hJ' v hv ph hph, real_inner_comm] at h4
    rw [← h2 v hv, elasticForm]
    change _ + l * ⟪P (J uh), P (J v)⟫_ℝ = _
    have h5 : l * ⟪P (J uh), P (J v)⟫_ℝ = -⟪P ph, D v⟫_ℝ := by
      have := congrArg (l * ·) h4
      simp only [mul_add, mul_zero, mul_inv_cancel_left₀ hl] at this
      linarith
    rw [h5]
    ring

end Mixed

end NumericalAnalysis
