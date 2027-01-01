/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.LinearAlgebra.Compliance
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Stresses without divergence, from a velocity

For a skew-symmetric `Ω` and the gradient `G` of a velocity, `tr G Ω + G Ω - Ω Gᵀ` is a stress in
equilibrium without forces, and its skew-symmetric part is `tr G Ω`. In two dimensions, with the
rotation `Ω` of a right angle, its rows are twice the curls of the components of the velocity. It
turns the stability of the Stokes problem into the one of the stresses with weak symmetry.

## Main results

* `frob_velocityStress`: the product with a skew-symmetric map is `tr G (Ω : R)`.
* `velocityStress_normal`: the normal components have only tangential derivatives.
* `trace_velocityStressRow`: the divergence is zero.
-/

@[expose] public section

open Finset
open scoped InnerProductSpace

namespace NumericalAnalysis

variable {κ V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [Fintype κ]

/-- **The stress of a velocity** with gradient `G`, for a skew-symmetric `Ω`. -/
noncomputable def velocityStress (Ω : V →L[ℝ] V) : (V →L[ℝ] V) →ₗ[ℝ] V →L[ℝ] V where
  toFun G := LinearMap.trace ℝ V G • Ω + G ∘L Ω - Ω ∘L ContinuousLinearMap.adjoint G
  map_add' G H := by
    have h : LinearMap.trace ℝ V (G + H : V →L[ℝ] V) = LinearMap.trace ℝ V G +
      LinearMap.trace ℝ V H := map_add (LinearMap.trace ℝ V) (G : V →ₗ[ℝ] V) H
    rw [h, map_add, add_smul, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
    abel
  map_smul' r G := by
    have h : LinearMap.trace ℝ V (r • G : V →L[ℝ] V) = r * LinearMap.trace ℝ V G :=
      map_smul (LinearMap.trace ℝ V) r (G : V →ₗ[ℝ] V)
    rw [h, map_smulₛₗ, mul_smul, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smulₛₗ]
    simp only [RingHom.id_apply, conj_trivial, smul_sub, smul_add]

/-- **The row `e` of a stress**, `w ↦ ⟪e, S w⟫`, as a linear map of the stress. -/
noncomputable def rowL (e : V) : (V →L[ℝ] V) →L[ℝ] V :=
  LinearMap.toContinuousLinearMap
    { toFun S := ContinuousLinearMap.adjoint S e
      map_add' S T := by rw [map_add, _root_.add_apply]
      map_smul' r S := by rw [map_smulₛₗ, _root_.smul_apply, conj_trivial, RingHom.id_apply] }

/-- The row `e` of the stress of a velocity. -/
noncomputable def velocityStressRow (Ω : V →L[ℝ] V) (e : V) : (V →L[ℝ] V) →L[ℝ] V :=
  LinearMap.toContinuousLinearMap ((rowL e : (V →L[ℝ] V) →ₗ[ℝ] V) ∘ₗ velocityStress Ω)

variable {o : OrthonormalBasis κ ℝ V} {Ω G R : V →L[ℝ] V}

theorem velocityStress_apply (w : V) : velocityStress Ω G w =
    LinearMap.trace ℝ V G • Ω w + G (Ω w) - Ω (ContinuousLinearMap.adjoint G w) := rfl

theorem inner_velocityStressRow (e w : V) :
    ⟪velocityStressRow Ω e G, w⟫_ℝ = ⟪e, velocityStress Ω G w⟫_ℝ :=
  ContinuousLinearMap.adjoint_inner_left _ _ _

theorem inner_skew (hΩ : ContinuousLinearMap.adjoint Ω = -Ω) (v w : V) :
    ⟪Ω v, w⟫_ℝ = -⟪v, Ω w⟫_ℝ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, hΩ, _root_.neg_apply, inner_neg_right]

theorem velocityStressRow_apply (hΩ : ContinuousLinearMap.adjoint Ω = -Ω) (e : V) :
    velocityStressRow Ω e G = G (Ω e) - LinearMap.trace ℝ V G • Ω e -
      Ω (ContinuousLinearMap.adjoint G e) := by
  refine ext_inner_right ℝ fun w => ?_
  rw [inner_velocityStressRow, velocityStress_apply, inner_sub_right, inner_add_right,
    real_inner_smul_right, inner_sub_left, inner_sub_left, real_inner_smul_left, inner_skew hΩ,
    inner_skew hΩ, ContinuousLinearMap.adjoint_inner_left,
    ← ContinuousLinearMap.adjoint_inner_right G, inner_skew hΩ]
  ring

/-- **The skew-symmetric part** of the stress of a velocity is the divergence times `Ω`. -/
theorem frob_velocityStress (hΩ : ContinuousLinearMap.adjoint Ω = -Ω)
    (hR : ContinuousLinearMap.adjoint R = -R) :
    frob o (velocityStress Ω G) R = LinearMap.trace ℝ V G * frob o Ω R := by
  have h1 : velocityStress Ω G = LinearMap.trace ℝ V G • Ω +
      (G ∘L Ω - Ω ∘L ContinuousLinearMap.adjoint G) := add_sub_assoc _ _ _
  have h2 : ContinuousLinearMap.adjoint (G ∘L Ω - Ω ∘L ContinuousLinearMap.adjoint G) =
      G ∘L Ω - Ω ∘L ContinuousLinearMap.adjoint G := by
    rw [map_sub, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint, hΩ, ContinuousLinearMap.neg_comp,
      ContinuousLinearMap.comp_neg]
    abel
  rw [h1, frob_add_left, frob_smul_left, frob_eq_zero_of_skew o h2 hR, add_zero]

omit [Fintype κ] in
theorem trace_velocityStress (hΩ : ContinuousLinearMap.adjoint Ω = -Ω) :
    LinearMap.trace ℝ V (velocityStress Ω G) = 2 * LinearMap.trace ℝ V (G ∘L Ω : V →L[ℝ] V) := by
  have h0 : ∀ A : V →L[ℝ] V, LinearMap.trace ℝ V (-A : V →L[ℝ] V) = -LinearMap.trace ℝ V A :=
    fun A => map_neg (LinearMap.trace ℝ V) (A : V →ₗ[ℝ] V)
  have h1 := trace_adjoint Ω
  have h2 := trace_adjoint (Ω ∘L ContinuousLinearMap.adjoint G)
  rw [hΩ, h0] at h1
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint, hΩ,
    ContinuousLinearMap.comp_neg, h0] at h2
  have h3 : LinearMap.trace ℝ V (velocityStress Ω G) =
      LinearMap.trace ℝ V G * LinearMap.trace ℝ V Ω + LinearMap.trace ℝ V (G ∘L Ω : V →L[ℝ] V) -
        LinearMap.trace ℝ V (Ω ∘L ContinuousLinearMap.adjoint G : V →L[ℝ] V) := by
    change LinearMap.trace ℝ V (LinearMap.trace ℝ V G • (Ω : V →ₗ[ℝ] V) +
      (G ∘L Ω : V →L[ℝ] V) - (Ω ∘L ContinuousLinearMap.adjoint G : V →L[ℝ] V)) = _
    rw [map_sub, map_add, map_smul, smul_eq_mul]
  have h4 : LinearMap.trace ℝ V Ω = 0 := by linarith
  rw [h3, h4, mul_zero]
  linarith

omit [Fintype κ] in
/-- **The normal components have only tangential derivatives**: they are zero if `G` has only the
derivative across the plane of equation `φ = 0`. -/
theorem velocityStress_normal (hΩ : ContinuousLinearMap.adjoint Ω = -Ω) (φ : V →ₗ[ℝ] ℝ) {a : V}
    (hG : ∀ w, G w = φ w • a) (e : V) : φ (velocityStressRow Ω e G) = 0 := by
  set n := (InnerProductSpace.toDual ℝ V).symm φ.toContinuousLinearMap
  have hn : ∀ w, φ w = ⟪n, w⟫_ℝ := fun w =>
    (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := w) (y := φ.toContinuousLinearMap)).symm
  have h1 : LinearMap.trace ℝ V G = φ a := by
    have h2 : (G : V →ₗ[ℝ] V) = φ.smulRight a := LinearMap.ext hG
    rw [h2, LinearMap.trace_smulRight]
  have h2 : ContinuousLinearMap.adjoint G e = ⟪a, e⟫_ℝ • n := ext_inner_right ℝ fun w => by
    rw [ContinuousLinearMap.adjoint_inner_left, hG, real_inner_smul_right, real_inner_smul_left,
      hn, real_inner_comm e, mul_comm]
  have h3 : ⟪n, Ω n⟫_ℝ = 0 := by
    have h4 := inner_skew hΩ n n
    rw [real_inner_comm] at h4
    linarith
  rw [velocityStressRow_apply hΩ, map_sub, map_sub, map_smul, hG, map_smul, h1, h2, map_smul,
    map_smul, hn (Ω n), h3, smul_eq_mul, smul_eq_mul, smul_zero]
  ring

omit [Fintype κ] in
/-- **The divergence of the rows is zero**, by the symmetry of the second derivatives `D`. -/
theorem trace_velocityStressRow (hΩ : ContinuousLinearMap.adjoint Ω = -Ω)
    {D : V →L[ℝ] V →L[ℝ] V} (hD : ∀ v w, D v w = D w v) (e : V) :
    LinearMap.trace ℝ V (velocityStressRow Ω e ∘L D : V →L[ℝ] V) = 0 := by
  set o := stdOrthonormalBasis ℝ V
  -- the second derivatives of the component `e`
  let A : V →L[ℝ] V := LinearMap.toContinuousLinearMap
    { toFun v := ContinuousLinearMap.adjoint (D v) e
      map_add' v w := by rw [map_add, map_add, _root_.add_apply]
      map_smul' r v := by
        rw [map_smul, map_smulₛₗ, _root_.smul_apply, conj_trivial, RingHom.id_apply] }
  have hA : ∀ v w, ⟪A v, w⟫_ℝ = ⟪e, D v w⟫_ℝ := fun v w =>
    ContinuousLinearMap.adjoint_inner_left _ _ _
  have hA' : ContinuousLinearMap.adjoint A = A := ContinuousLinearMap.ext fun v =>
    ext_inner_right ℝ fun w => by
      rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm, hA, hA, hD]
  have h1 := frob_eq_zero_of_skew o hA' hΩ
  let t : V →ₗ[ℝ] ℝ := LinearMap.trace ℝ V ∘ₗ ContinuousLinearMap.coeLM ℝ ∘ₗ D.toLinearMap
  have h2 : ∑ k, LinearMap.trace ℝ V (D (o k)) * ⟪o k, Ω e⟫_ℝ =
      LinearMap.trace ℝ V (D (Ω e)) := by
    change ∑ k, t (o k) * ⟪o k, Ω e⟫_ℝ = t (Ω e)
    conv_rhs => rw [← o.sum_repr (Ω e), map_sum]
    exact sum_congr rfl fun k _ => by rw [map_smul, o.repr_apply_apply, smul_eq_mul, mul_comm]
  have h3 : ∑ k, ⟪o k, D (o k) (Ω e)⟫_ℝ = LinearMap.trace ℝ V (D (Ω e)) := by
    rw [LinearMap.trace_eq_sum_inner _ o]
    exact sum_congr rfl fun k _ => by rw [hD]; rfl
  have h4 : ∀ k, ⟪o k, (velocityStressRow Ω e ∘L D) (o k)⟫_ℝ = ⟪o k, D (o k) (Ω e)⟫_ℝ -
      LinearMap.trace ℝ V (D (o k)) * ⟪o k, Ω e⟫_ℝ + ⟪A (o k), Ω (o k)⟫_ℝ := fun k => by
    have h5 := inner_skew hΩ (o k) (A (o k))
    rw [ContinuousLinearMap.comp_apply, velocityStressRow_apply hΩ, inner_sub_right,
      inner_sub_right, real_inner_smul_right, real_inner_comm (Ω (o k)), h5]
    change _ - ⟪o k, Ω (A (o k))⟫_ℝ = _
    ring
  rw [LinearMap.trace_eq_sum_inner _ o]
  change ∑ k, ⟪o k, (velocityStressRow Ω e ∘L D) (o k)⟫_ℝ = 0
  simp only [h4, sum_add_distrib, sum_sub_distrib]
  rw [h2, h3, sub_self, zero_add]
  exact h1

/-- **The norm of the stress of a velocity**, in dimension `d`: at most `(d + 2) ‖Ω‖` times the one
of the gradient. -/
theorem frob_velocityStress_self_le [Nonempty κ] (hΩ : ContinuousLinearMap.adjoint Ω = -Ω) :
    frob o (velocityStress Ω G) (velocityStress Ω G) ≤
      ((Fintype.card κ + 2) * ‖Ω‖) ^ 2 * frob o G G := by
  have hd : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.2 Fintype.card_pos
  set d := (Fintype.card κ : ℝ)
  set t := LinearMap.trace ℝ V (G : V →ₗ[ℝ] V)
  have h1 : t ^ 2 * frob o Ω Ω ≤ d * frob o G G * (d * ‖Ω‖ ^ 2) :=
    mul_le_mul (sq_trace_le o G) (frob_self_le_card_mul_sq o Ω)
      (by rw [frob_self]; positivity) (by rw [frob_self]; positivity)
  have h2 := frob_comp_self_le o Ω (ContinuousLinearMap.adjoint G)
  rw [frob_adjoint_adjoint] at h2
  have h3 : frob o (G ∘L Ω) (G ∘L Ω) ≤ ‖Ω‖ ^ 2 * frob o G G := by
    rw [← frob_adjoint_adjoint, ContinuousLinearMap.adjoint_comp, hΩ, ContinuousLinearMap.neg_comp,
      frob_self]
    simp only [_root_.neg_apply, norm_neg]
    rwa [← frob_self]
  -- the inequality of Cauchy and Schwarz with the weights `d`, `1`, `1`
  have h4 : ∀ x y z : ℝ, (x + y + z) ^ 2 ≤ (d + 2) * (x ^ 2 / d + y ^ 2 + z ^ 2) := fun x y z => by
    have h5 : (d + 2) * (x ^ 2 / d + y ^ 2 + z ^ 2) - (x + y + z) ^ 2 =
        ((x - d * y) ^ 2 + (x - d * z) ^ 2) / d + (y - z) ^ 2 := by
      field_simp
      ring
    have h6 : 0 ≤ ((x - d * y) ^ 2 + (x - d * z) ^ 2) / d + (y - z) ^ 2 := by positivity
    linarith
  have h7 : frob o (velocityStress Ω G) (velocityStress Ω G) ≤ (d + 2) *
      (t ^ 2 * frob o Ω Ω / d + frob o (G ∘L Ω) (G ∘L Ω) +
        frob o (Ω ∘L ContinuousLinearMap.adjoint G) (Ω ∘L ContinuousLinearMap.adjoint G)) := by
    simp only [frob_self, mul_sum, sum_div, ← sum_add_distrib]
    refine sum_le_sum fun k _ => ?_
    refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
      (add_le_add_left (norm_add_le _ _) _)) 2).trans ((h4 _ _ _).trans_eq ?_)
    have h5 : ‖(t • Ω) (o k)‖ ^ 2 = t ^ 2 * ‖Ω (o k)‖ ^ 2 := by
      rw [_root_.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [← h5]
    rfl
  refine h7.trans ?_
  have h8 : t ^ 2 * frob o Ω Ω / d ≤ d * ‖Ω‖ ^ 2 * frob o G G := by
    rw [div_le_iff₀ hd]
    linarith
  have h9 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add h8 h3) h2)
    (by positivity : 0 ≤ d + 2)
  linarith

omit [FiniteDimensional ℝ V] [Fintype κ] in
/-- **The elementary skew-symmetric map** `a ∧ b`: `w ↦ (b · w) a - (a · w) b`. -/
noncomputable def wedge (a b : V) : V →L[ℝ] V :=
  InnerProductSpace.rankOne ℝ a b - InnerProductSpace.rankOne ℝ b a

omit [FiniteDimensional ℝ V] [Fintype κ] in
theorem wedge_apply (a b w : V) : wedge a b w = ⟪b, w⟫_ℝ • a - ⟪a, w⟫_ℝ • b := rfl

omit [Fintype κ] in
theorem adjoint_wedge (a b : V) : ContinuousLinearMap.adjoint (wedge a b) = -wedge a b := by
  rw [wedge, map_sub, InnerProductSpace.adjoint_rankOne, InnerProductSpace.adjoint_rankOne, neg_sub]

omit [FiniteDimensional ℝ V] in
/-- The product with an elementary map gives the difference of two entries. -/
theorem frob_wedge_left (a b : V) (A : V →L[ℝ] V) :
    frob o (wedge a b) A = ⟪a, A b⟫_ℝ - ⟪b, A a⟫_ℝ := by
  have h : ∀ a b : V, ∑ k, ⟪b, o k⟫_ℝ * ⟪a, A (o k)⟫_ℝ = ⟪a, A b⟫_ℝ := fun a b => by
    conv_rhs => rw [← o.sum_repr b, map_sum, inner_sum]
    exact sum_congr rfl fun k _ => by
      rw [map_smul, real_inner_smul_right, o.repr_apply_apply, real_inner_comm b]
  rw [← h a b, ← h b a, ← sum_sub_distrib]
  exact sum_congr rfl fun k _ => by
    rw [wedge_apply, inner_sub_left, real_inner_smul_left, real_inner_smul_left]

omit [FiniteDimensional ℝ V] in
theorem norm_wedge_le_one (i j : κ) : ‖wedge (o i) (o j)‖ ≤ 1 := by
  classical
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => ?_
  rw [one_mul, wedge_apply]
  rcases eq_or_ne i j with rfl | h
  · rw [sub_self, norm_zero]
    exact norm_nonneg w
  refine le_of_sq_le_sq ?_ (norm_nonneg w)
  have h1 := sum_le_univ_sum_of_nonneg (s := {i, j}) (f := fun k => ⟪o k, w⟫_ℝ ^ 2)
    fun k => sq_nonneg _
  rw [o.sum_sq_inner_right, sum_pair h] at h1
  rw [norm_sub_sq_real, norm_smul, norm_smul, o.norm_eq_one, o.norm_eq_one, real_inner_smul_left,
    real_inner_smul_right, o.inner_eq_zero h, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs]
  linarith

omit [FiniteDimensional ℝ V] in
/-- The product from the entries. -/
theorem frob_eq_sum_entries (A B : V →L[ℝ] V) :
    frob o A B = ∑ p : κ × κ, ⟪o p.1, A (o p.2)⟫_ℝ * ⟪o p.1, B (o p.2)⟫_ℝ := by
  rw [Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun k _ => (o.sum_inner_mul_inner _ _).symm.trans
    (sum_congr rfl fun i _ => ?_)
  rw [real_inner_comm]

/-- **The elementary rotations are complete**: they give the skew-symmetric part. -/
theorem sum_frob_wedge_mul (A : V →L[ℝ] V) (hR : ContinuousLinearMap.adjoint R = -R) :
    ∑ p : κ × κ, frob o (wedge (o p.1) (o p.2)) A * frob o (wedge (o p.1) (o p.2)) R =
      4 * frob o A R := by
  have h1 : ∀ p : κ × κ, frob o (wedge (o p.1) (o p.2)) A * frob o (wedge (o p.1) (o p.2)) R =
      2 * (⟪o p.1, A (o p.2)⟫_ℝ * ⟪o p.1, R (o p.2)⟫_ℝ) +
        2 * (⟪o p.2, A (o p.1)⟫_ℝ * ⟪o p.2, R (o p.1)⟫_ℝ) := fun p => by
    have h2 : ⟪o p.1, R (o p.2)⟫_ℝ = -⟪o p.2, R (o p.1)⟫_ℝ := by
      rw [real_inner_comm, inner_skew hR]
    rw [frob_wedge_left, frob_wedge_left, h2]
    ring
  rw [sum_congr rfl fun p _ => h1 p, sum_add_distrib, ← mul_sum, ← mul_sum, ← frob_eq_sum_entries,
    ← Equiv.sum_comp (Equiv.prodComm κ κ) fun p : κ × κ =>
      ⟪o p.2, A (o p.1)⟫_ℝ * ⟪o p.2, R (o p.1)⟫_ℝ]
  refine (congrArg _ (congrArg _ (frob_eq_sum_entries (o := o) A R).symm)).trans ?_
  ring

omit [FiniteDimensional ℝ V] in
theorem sum_frob_wedge_sq_le (A : V →L[ℝ] V) :
    ∑ p : κ × κ, frob o (wedge (o p.1) (o p.2)) A ^ 2 ≤ 4 * frob o A A := by
  have h1 : ∀ p : κ × κ, frob o (wedge (o p.1) (o p.2)) A ^ 2 ≤
      2 * (⟪o p.1, A (o p.2)⟫_ℝ * ⟪o p.1, A (o p.2)⟫_ℝ) +
        2 * (⟪o p.2, A (o p.1)⟫_ℝ * ⟪o p.2, A (o p.1)⟫_ℝ) := fun p => by
    rw [frob_wedge_left]
    nlinarith [sq_nonneg (⟪o p.1, A (o p.2)⟫_ℝ + ⟪o p.2, A (o p.1)⟫_ℝ)]
  refine (sum_le_sum fun p _ => h1 p).trans_eq ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← frob_eq_sum_entries,
    ← Equiv.sum_comp (Equiv.prodComm κ κ) fun p : κ × κ =>
      ⟪o p.2, A (o p.1)⟫_ℝ * ⟪o p.2, A (o p.1)⟫_ℝ]
  refine (congrArg _ (congrArg _ (frob_eq_sum_entries (o := o) A A).symm)).trans ?_
  ring

end NumericalAnalysis
