/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Nonlinear.LScheme

/-!
# The fixed-stress splitting for Biot's equations

One implicit time step of linear poroelasticity couples the displacement `u` and the pressure `p`:
`E(u, v) - γ (p, D v) = f(v)`, `c (p, q) + γ (D u, q) + T(p, q) = g(q)`, where `E` is the elastic
energy, `D` the divergence, `γ` Biot's coefficient, `c` the storage coefficient and `T` the Darcy
term multiplied by the time step. The splitting solves first the flow with the old displacement and
the stabilization `L (p - p_old, q)`, then the mechanics: it is an L-scheme for the pressure
equation, in which the nonlinearity is replaced by the volumetric strain.
-/

@[expose] public section

namespace NumericalAnalysis

open scoped RealInnerProductSpace

variable {U P H : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup P]
  [NormedSpace ℝ P] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The mechanics: `u` is the displacement for the pressure `p`. -/
def IsBiotMechanics (E : U →L[ℝ] U →L[ℝ] ℝ) (D : U →L[ℝ] H) (ι : P →L[ℝ] H) (γ : ℝ)
    (f : U →L[ℝ] ℝ) (u : U) (p : P) : Prop :=
  ∀ v, E u v - γ * ⟪ι p, D v⟫ = f v

/-- The flow step of the fixed-stress splitting: `p` follows the iterate `(u', p')`. For `p' = p`
and `u' = u` this is the flow equation of the coupled problem. -/
def IsFixedStressFlow (T : P →L[ℝ] P →L[ℝ] ℝ) (D : U →L[ℝ] H) (ι : P →L[ℝ] H) (γ c L : ℝ)
    (g : P →L[ℝ] ℝ) (u' : U) (p' p : P) : Prop :=
  ∀ q, c * ⟪ι p, ι q⟫ + L * ⟪ι p - ι p', ι q⟫ + γ * ⟪D u', ι q⟫ + T p q = g q

variable {E : U →L[ℝ] U →L[ℝ] ℝ} {T : P →L[ℝ] P →L[ℝ] ℝ} {D : U →L[ℝ] H} {ι : P →L[ℝ] H}
  {γ c L K : ℝ} {f : U →L[ℝ] ℝ} {g : P →L[ℝ] ℝ}

/-- The elastic energy of the difference of two displacements is controlled by the difference of the
pressures. -/
theorem biot_mechanics_energy_le (hK : 0 < K) (hE : ∀ v, K * ‖D v‖ ^ 2 ≤ E v v) {u u₀ : U}
    {p p₀ : P} (h : IsBiotMechanics E D ι γ f u p) (h₀ : IsBiotMechanics E D ι γ f u₀ p₀) :
    E (u - u₀) (u - u₀) ≤ γ ^ 2 / K * ‖ι p - ι p₀‖ ^ 2 := by
  have h1 : E (u - u₀) (u - u₀) = γ * ⟪ι p - ι p₀, D (u - u₀)⟫ := by
    rw [map_sub E, sub_apply, inner_sub_left (ι p)]
    linarith [h (u - u₀), h₀ (u - u₀)]
  have h2 : γ * ⟪ι p - ι p₀, D (u - u₀)⟫ ≤ |γ| * ‖ι p - ι p₀‖ * ‖D (u - u₀)‖ := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, mul_assoc]
    gcongr
    exact abs_real_inner_le_norm _ _
  have h3 := two_mul_le_of_sq_le (k := |γ|) (p := γ ^ 2 / K) (q := K) (by positivity) hK.le
    (by rw [sq_abs]; field_simp; exact le_rfl) ‖ι p - ι p₀‖ ‖D (u - u₀)‖
  linarith [hE (u - u₀)]

/-- **Fixed-stress splitting**: one step, for `δ` in `(0, 2]` and `L ≥ γ² / (δ K)`, `K` the drained
bulk modulus. The pair `(u₀, p₀)` is the solution of the coupled problem. -/
theorem fixedStress_step {δ : ℝ} (hsymm : ∀ v w, E v w = E w v) (hK : 0 < K)
    (hE : ∀ v, K * ‖D v‖ ^ 2 ≤ E v v) (hδ : 0 < δ) (hL : γ ^ 2 ≤ δ * K * L)
    {u₀ u u' : U} {p₀ p p' : P} (h₀ : IsBiotMechanics E D ι γ f u₀ p₀)
    (h₀p : IsFixedStressFlow T D ι γ c L g u₀ p₀ p₀) (h : IsBiotMechanics E D ι γ f u p)
    (h' : IsBiotMechanics E D ι γ f u' p') (hp : IsFixedStressFlow T D ι γ c L g u p p') :
    (L + 2 * c) * ‖ι p' - ι p₀‖ ^ 2 + 2 * T (p' - p₀) (p' - p₀)
      + (2 - δ) * E (u' - u₀) (u' - u₀) ≤ L * ‖ι p - ι p₀‖ ^ 2 := by
  -- the flow equation for the error, tested with the error
  have h1 := hp (p' - p₀)
  have h2 := h₀p (p' - p₀)
  rw [sub_self, inner_zero_left, mul_zero, add_zero] at h2
  have h3 : ⟪ι p', ι (p' - p₀)⟫ - ⟪ι p₀, ι (p' - p₀)⟫ = ‖ι p' - ι p₀‖ ^ 2 := by
    rw [← inner_sub_left, map_sub, real_inner_self_eq_norm_sq]
  have h4 : 2 * ⟪ι p' - ι p, ι (p' - p₀)⟫ =
      ‖ι p' - ι p₀‖ ^ 2 + ‖ι p' - ι p‖ ^ 2 - ‖ι p - ι p₀‖ ^ 2 := by
    have := norm_sub_sq_real (ι p' - ι p₀) (ι p' - ι p)
    rw [sub_sub_sub_cancel_left, real_inner_comm] at this
    rw [map_sub, this]
    ring
  have h5 : T (p' - p₀) (p' - p₀) = T p' (p' - p₀) - T p₀ (p' - p₀) := by
    rw [map_sub T, sub_apply]
  -- the volumetric strain through the mechanics
  have h6 : E (u' - u₀) (u - u₀) = γ * (⟪D u, ι (p' - p₀)⟫ - ⟪D u₀, ι (p' - p₀)⟫) := by
    rw [← inner_sub_left, ← map_sub, real_inner_comm, map_sub E, sub_apply, map_sub ι,
      inner_sub_left (ι p')]
    linarith [h' (u - u₀), h₀ (u - u₀)]
  have h7 : E (u' - u₀) (u - u₀) = E (u' - u₀) (u' - u₀) - E (u' - u₀) (u' - u) := by
    rw [← map_sub (E (u' - u₀)), sub_sub_sub_cancel_left]
  have h8 : 2 * E (u' - u₀) (u' - u) ≤ δ * E (u' - u₀) (u' - u₀) + 1 / δ * E (u' - u) (u' - u) := by
    have hpos : 0 ≤ E (δ • (u' - u₀) - (u' - u)) (δ • (u' - u₀) - (u' - u)) :=
      (by positivity : (0 : ℝ) ≤ K * _).trans (hE _)
    have hexp : E (δ • (u' - u₀) - (u' - u)) (δ • (u' - u₀) - (u' - u)) =
        δ * (δ * E (u' - u₀) (u' - u₀) + 1 / δ * E (u' - u) (u' - u)
          - 2 * E (u' - u₀) (u' - u)) := by
      generalize u' - u₀ = x
      generalize u' - u = y
      simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hsymm y x]
      field_simp
      ring
    rw [hexp] at hpos
    linarith [nonneg_of_mul_nonneg_right hpos hδ]
  have h9 : 1 / δ * E (u' - u) (u' - u) ≤ L * ‖ι p' - ι p‖ ^ 2 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hδ]
    refine (biot_mechanics_energy_le hK hE h' h).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ hK]
    nlinarith [mul_le_mul_of_nonneg_right hL (sq_nonneg ‖ι p' - ι p‖)]
  have h3' := congrArg (c * ·) h3
  have h4' := congrArg (L * ·) h4
  beta_reduce at h3' h4'
  linarith

/-- **Convergence of the fixed-stress splitting** in the pressure, with the constant `C` of
Poincare's inequality and the constant `β` of a bounded right inverse of the divergence. For `δ = 2`
the latter plays no role. -/
theorem fixedStress_contraction {δ κ C β : ℝ} (hsymm : ∀ v w, E v w = E w v) (hK : 0 < K)
    (hE : ∀ v, K * ‖D v‖ ^ 2 ≤ E v v) (hδ : 0 < δ) (hδ2 : δ ≤ 2) (hL0 : 0 < L)
    (hL : γ ^ 2 ≤ δ * K * L) (hc : 0 ≤ c) (hκ : 0 ≤ κ) (hT : ∀ q, κ * ‖q‖ ^ 2 ≤ T q q) (hC : 0 < C)
    (hι : ∀ q, ‖ι q‖ ≤ C * ‖q‖) (hβ : 0 < β)
    (hD : ∀ q : P, ∃ v, ⟪ι q, D v⟫ = ‖ι q‖ ^ 2 ∧ E v v ≤ β * ‖ι q‖ ^ 2)
    {u₀ u u' : U} {p₀ p p' : P} (h₀ : IsBiotMechanics E D ι γ f u₀ p₀)
    (h₀p : IsFixedStressFlow T D ι γ c L g u₀ p₀ p₀) (h : IsBiotMechanics E D ι γ f u p)
    (h' : IsBiotMechanics E D ι γ f u' p') (hp : IsFixedStressFlow T D ι γ c L g u p p') :
    ‖ι p' - ι p₀‖ ≤
      lSchemeRate L (2 * c + 2 * κ / C ^ 2 + (2 - δ) * γ ^ 2 / β) * ‖ι p - ι p₀‖ := by
  have h2δ : 0 ≤ 2 - δ := sub_nonneg.2 hδ2
  refine le_lSchemeRate_mul hL0 (by positivity) (norm_nonneg _) ?_
  have h1 := fixedStress_step hsymm hK hE hδ hL h₀ h₀p h h' hp
  have h2 : κ / C ^ 2 * ‖ι p' - ι p₀‖ ^ 2 ≤ T (p' - p₀) (p' - p₀) := by
    refine le_trans ?_ (hT (p' - p₀))
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_assoc, ← mul_pow, mul_comm ‖p' - p₀‖,
      ← map_sub]
    gcongr
    exact hι _
  have h3 : γ ^ 2 / β * ‖ι p' - ι p₀‖ ^ 2 ≤ E (u' - u₀) (u' - u₀) := by
    obtain ⟨v, hv, hvE⟩ := hD (p' - p₀)
    rw [map_sub] at hv hvE
    have hpos : ∀ v, 0 ≤ E v v := fun v => (by positivity : (0 : ℝ) ≤ K * _).trans (hE v)
    have hcs : E (u' - u₀) v ^ 2 ≤ E (u' - u₀) (u' - u₀) * E v v :=
      LinearMap.BilinForm.apply_sq_le_of_symm E.toLinearMap₁₂ hpos ⟨hsymm⟩ _ v
    have h4 : E (u' - u₀) v = γ * ‖ι p' - ι p₀‖ ^ 2 := by
      rw [← hv, map_sub E, sub_apply, inner_sub_left (ι p')]
      linarith [h' v, h₀ v]
    rw [h4] at hcs
    rw [div_mul_eq_mul_div, div_le_iff₀ hβ]
    rcases (sq_nonneg ‖ι p' - ι p₀‖).eq_or_lt with h5 | h5
    · rw [← h5, mul_zero]
      exact mul_nonneg (hpos _) hβ.le
    · refine le_of_mul_le_mul_right ?_ h5
      nlinarith [mul_le_mul_of_nonneg_left hvE (hpos (u' - u₀))]
  have h4 : (2 - δ) * (γ ^ 2 / β * ‖ι p' - ι p₀‖ ^ 2) ≤ (2 - δ) * E (u' - u₀) (u' - u₀) := by gcongr
  have h5 : (L + (2 * c + 2 * κ / C ^ 2 + (2 - δ) * γ ^ 2 / β)) * ‖ι p' - ι p₀‖ ^ 2 =
      (L + 2 * c) * ‖ι p' - ι p₀‖ ^ 2 + 2 * (κ / C ^ 2 * ‖ι p' - ι p₀‖ ^ 2)
        + (2 - δ) * (γ ^ 2 / β * ‖ι p' - ι p₀‖ ^ 2) := by ring
  rw [h5]
  linarith

/-- **The optimal stabilization**: among the rates of `fixedStress_contraction` with the smallest
admissible `L = S / δ`, the best is that of `δ = min (1 + A / (2 B)) 2`. Here `S = γ² / K`,
`A = 2 c + 2 κ / C²`, `B = γ² / β`. -/
theorem fixedStress_optimal {S A B δ : ℝ} (hS : 0 < S) (hA : 0 ≤ A) (hB : 0 < B) (hδ : 0 < δ)
    (hδ2 : δ ≤ 2) :
    lSchemeRate (S / min (1 + A / (2 * B)) 2) (A + (2 - min (1 + A / (2 * B)) 2) * B) ≤
      lSchemeRate (S / δ) (A + (2 - δ) * B) := by
  have key : ∀ d, 0 < d → S / d / (S / d + (A + (2 - d) * B)) = S / (S + d * (A + (2 - d) * B)) :=
    fun d hd => by field_simp
  set d := min (1 + A / (2 * B)) 2 with hd
  have hd0 : 0 < d := lt_min (by positivity) two_pos
  have hd2 : d ≤ 2 := min_le_right _ _
  have hx : A / (2 * B) * (2 * B) = A := by field_simp
  have hle : δ * (A + (2 - δ) * B) ≤ d * (A + (2 - d) * B) := by
    rcases min_cases (1 + A / (2 * B)) 2 with ⟨h, -⟩ | ⟨h, h1⟩ <;> rw [← hd] at h
    · have hA' : A = (d - 1) * (2 * B) := by rw [h, add_sub_cancel_left, hx]
      rw [hA']
      nlinarith [mul_nonneg hB.le (sq_nonneg (d - δ))]
    · have h2 : 2 * B < A := by nlinarith
      rw [h]
      nlinarith [mul_nonneg (sub_nonneg.2 hδ2) (sub_nonneg.2 h2.le),
        mul_nonneg (mul_self_nonneg (2 - δ)) hB.le]
  rw [lSchemeRate, lSchemeRate, key d hd0, key δ hδ]
  have h1 : 0 ≤ δ * (A + (2 - δ) * B) := by have := sub_nonneg.2 hδ2; positivity
  gcongr

end NumericalAnalysis
