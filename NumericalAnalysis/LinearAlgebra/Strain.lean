/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Strain and stress of linear elasticity

The gradient of a displacement is a linear map `A : V → V`, its strain is the symmetric part of `A`,
and Hooke's law gives the stress `2 μ ε + λ tr(ε) I`. The dimension of `V` is any.

## Main definitions

* `frob o A B`: the product `A : B` of Frobenius, with the sum on an orthonormal basis `o`.
* `symPart A`: the symmetric part.
* `hooke μ l A`: the stress, with the constants of Lamé `μ` and `l`.

## Main results

* `frob_eq_trace`: the product does not depend on the basis.
* `two_mul_frob_symPart`: `2 |ε|² = |A|² + tr(A²)`.
* `frob_hooke`: `σ : B = 2 μ ε(A) : ε(B) + λ tr(A) tr(B)`.
* `le_frob_hooke`, `frob_hooke_le`: the energy is between `2 μ |ε|²` and `(2 μ + d λ) |ε|²`.
-/

@[expose] public section

open scoped InnerProductSpace

namespace NumericalAnalysis

variable {κ V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [Fintype κ]

omit [FiniteDimensional ℝ V] in
/-- **The product of Frobenius** `A : B`, in an orthonormal basis. -/
noncomputable def frob (o : OrthonormalBasis κ ℝ V) (A B : V →L[ℝ] V) : ℝ :=
  ∑ k, ⟪A (o k), B (o k)⟫_ℝ

/-- **The symmetric part** of a linear map: the strain, if the map is the gradient of a
displacement. -/
noncomputable def symPart (A : V →L[ℝ] V) : V →L[ℝ] V :=
  (1 / 2 : ℝ) • (A + ContinuousLinearMap.adjoint A)

/-- **Hooke's law** for an isotropic material, with the constants of Lamé `μ` and `l`. -/
noncomputable def hooke (μ l : ℝ) (A : V →L[ℝ] V) : V →L[ℝ] V :=
  (2 * μ) • symPart A + (l * LinearMap.trace ℝ V A) • ContinuousLinearMap.id ℝ V

variable (o : OrthonormalBasis κ ℝ V) (A B C : V →L[ℝ] V)

/-- The product does not depend on the basis. -/
theorem frob_eq_trace :
    frob o A B = LinearMap.trace ℝ V (ContinuousLinearMap.adjoint A ∘L B : V →L[ℝ] V) := by
  rw [LinearMap.trace_eq_sum_inner _ o, frob]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact (ContinuousLinearMap.adjoint_inner_right A (o k) (B (o k))).symm

omit [FiniteDimensional ℝ V] in
theorem frob_comm : frob o A B = frob o B A :=
  Finset.sum_congr rfl fun _ _ => real_inner_comm _ _

omit [FiniteDimensional ℝ V] in
theorem frob_add_left : frob o (A + B) C = frob o A C + frob o B C :=
  (Finset.sum_congr rfl fun k _ => inner_add_left (A (o k)) (B (o k)) (C (o k))).trans
    Finset.sum_add_distrib

omit [FiniteDimensional ℝ V] in
theorem frob_add_right : frob o A (B + C) = frob o A B + frob o A C := by
  rw [frob_comm, frob_add_left, frob_comm o B, frob_comm o C]

omit [FiniteDimensional ℝ V] in
theorem frob_smul_left (r : ℝ) : frob o (r • A) B = r * frob o A B :=
  (Finset.sum_congr rfl fun k _ => real_inner_smul_left (A (o k)) (B (o k)) r).trans
    (Finset.mul_sum _ _ _).symm

omit [FiniteDimensional ℝ V] in
theorem frob_smul_right (r : ℝ) : frob o A (r • B) = r * frob o A B := by
  rw [frob_comm, frob_smul_left, frob_comm]

omit [FiniteDimensional ℝ V] in
theorem frob_id_left : frob o (ContinuousLinearMap.id ℝ V) A = LinearMap.trace ℝ V A := by
  rw [LinearMap.trace_eq_sum_inner _ o]
  rfl

omit [FiniteDimensional ℝ V] in
theorem frob_self : frob o A A = ∑ k, ‖A (o k)‖ ^ 2 := by
  simp only [frob, real_inner_self_eq_norm_sq]

omit [FiniteDimensional ℝ V] in
/-- The norm of Frobenius against the operator norm. -/
theorem frob_self_le_card_mul_sq : frob o A A ≤ Fintype.card κ * ‖A‖ ^ 2 := by
  rw [frob_self, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  simpa using A.le_opNorm (o k)

omit [FiniteDimensional ℝ V] in
/-- **The trace** against the norm of Frobenius. -/
theorem sq_trace_le : LinearMap.trace ℝ V A ^ 2 ≤ Fintype.card κ * frob o A A := by
  rw [LinearMap.trace_eq_sum_inner _ o, frob_self]
  refine sq_sum_le_card_mul_sum_sq.trans ?_
  rw [Finset.card_univ]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (Nat.cast_nonneg _)
  have h1 := abs_real_inner_le_norm (o k) (A (o k))
  rw [o.norm_eq_one, one_mul] at h1
  exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) h1 2)

omit [FiniteDimensional ℝ V] in
/-- The norm of a composition. -/
theorem frob_comp_self_le : frob o (A ∘L B) (A ∘L B) ≤ ‖A‖ ^ 2 * frob o B B := by
  rw [frob_self, frob_self, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm _) 2

/-- The transposition is an isometry. -/
theorem frob_adjoint_adjoint :
    frob o (ContinuousLinearMap.adjoint A) (ContinuousLinearMap.adjoint B) = frob o A B := by
  rw [frob_comm o A, frob_eq_trace, frob_eq_trace, ContinuousLinearMap.adjoint_adjoint]
  exact LinearMap.trace_comp_comm' _ _

theorem frob_adjoint_left :
    frob o (ContinuousLinearMap.adjoint A) B = LinearMap.trace ℝ V (A ∘L B : V →L[ℝ] V) := by
  rw [frob_eq_trace, ContinuousLinearMap.adjoint_adjoint]

theorem trace_adjoint :
    LinearMap.trace ℝ V (ContinuousLinearMap.adjoint A) = LinearMap.trace ℝ V A := by
  rw [← frob_id_left (stdOrthonormalBasis ℝ V), ← frob_id_left (stdOrthonormalBasis ℝ V),
    ← frob_adjoint_adjoint _ _ A]
  congr 1
  exact ContinuousLinearMap.adjoint_id.symm

omit [Fintype κ] in
/-- The symmetric part is the self-adjoint part of mathlib. -/
theorem symPart_eq_selfAdjointPart : symPart A = selfAdjointPart ℝ A := by
  rw [selfAdjointPart_apply_coe, invOf_eq_inv, ← one_div]
  rfl

omit [Fintype κ] in
theorem symPart_add : symPart (A + B) = symPart A + symPart B := by
  simp only [symPart_eq_selfAdjointPart, map_add, AddSubgroup.coe_add]

omit [Fintype κ] in
theorem symPart_smul (r : ℝ) : symPart (r • A) = r • symPart A := by
  simp only [symPart_eq_selfAdjointPart, map_smul, selfAdjoint.val_smul]

omit [Fintype κ] in
theorem adjoint_symPart : ContinuousLinearMap.adjoint (symPart A) = symPart A := by
  rw [symPart_eq_selfAdjointPart]
  exact (selfAdjointPart ℝ A).property

omit [Fintype κ] in
theorem symPart_eq_self (hA : ContinuousLinearMap.adjoint A = A) : symPart A = A := by
  rw [symPart, hA]
  module

/-- The rest is skew-symmetric. -/
theorem adjoint_sub_symPart :
    ContinuousLinearMap.adjoint (A - symPart A) = -(A - symPart A) := by
  rw [map_sub, adjoint_symPart, symPart]
  module

theorem trace_symPart : LinearMap.trace ℝ V (symPart A) = LinearMap.trace ℝ V A := by
  change LinearMap.trace ℝ V ((1 / 2 : ℝ) • ((A : V →ₗ[ℝ] V) +
    (ContinuousLinearMap.adjoint A : V →L[ℝ] V))) = _
  rw [map_smul, map_add, trace_adjoint, smul_eq_mul]
  ring

/-- A symmetric map does not see the skew-symmetric part: `ε(A) : B = ε(A) : ε(B)`. -/
theorem frob_symPart_left : frob o (symPart A) B = frob o (symPart A) (symPart B) := by
  have h1 : frob o A (ContinuousLinearMap.adjoint B) =
      frob o (ContinuousLinearMap.adjoint A) B := by
    rw [← frob_adjoint_adjoint, ContinuousLinearMap.adjoint_adjoint]
  simp only [symPart, frob_smul_left, frob_smul_right, frob_add_left, frob_add_right]
  rw [h1, frob_adjoint_adjoint]
  ring

/-- The product with a symmetric map. -/
theorem frob_of_symm (hA : ContinuousLinearMap.adjoint A = A) :
    frob o A B = frob o A (symPart B) := by
  rw [← symPart_eq_self A hA, frob_symPart_left]

/-- **The norm of the strain**: `2 |ε(A)|² = |A|² + tr(A²)`. -/
theorem two_mul_frob_symPart : 2 * frob o (symPart A) (symPart A) =
    frob o A A + LinearMap.trace ℝ V (A ∘L A : V →L[ℝ] V) := by
  rw [← frob_symPart_left, symPart, frob_smul_left, frob_add_left, frob_adjoint_left]
  ring

/-- The strain is not larger than the gradient. -/
theorem frob_symPart_le : frob o (symPart A) (symPart A) ≤ frob o A A := by
  have h1 : 0 ≤ frob o (A + (-1 : ℝ) • ContinuousLinearMap.adjoint A)
      (A + (-1 : ℝ) • ContinuousLinearMap.adjoint A) := by
    rw [frob_self]
    positivity
  have h2 := two_mul_frob_symPart o A
  have h3 := frob_adjoint_adjoint o A A
  simp only [frob_add_left, frob_add_right, frob_smul_left, frob_smul_right, h3,
    frob_comm o A (ContinuousLinearMap.adjoint A)] at h1
  rw [frob_adjoint_left] at h1
  linarith

/-- **The divergence is bounded with the strain**: `tr(A)² ≤ d |ε(A)|²`. -/
theorem sq_trace_le_symPart :
    LinearMap.trace ℝ V A ^ 2 ≤ Fintype.card κ * frob o (symPart A) (symPart A) := by
  rw [← trace_symPart]
  exact sq_trace_le o _

/-- **The product of a stress and a gradient**. -/
theorem frob_hooke (μ l : ℝ) : frob o (hooke μ l A) B =
    2 * μ * frob o (symPart A) (symPart B) +
      l * (LinearMap.trace ℝ V A * LinearMap.trace ℝ V B) := by
  rw [hooke, frob_add_left, frob_smul_left, frob_smul_left, frob_id_left, frob_symPart_left]
  ring

/-- **The energy controls the strain**, with a constant that does not depend on `l`. -/
theorem le_frob_hooke {μ l : ℝ} (hl : 0 ≤ l) :
    2 * μ * frob o (symPart A) (symPart A) ≤ frob o (hooke μ l A) A := by
  rw [frob_hooke]
  exact le_add_of_nonneg_right (mul_nonneg hl (mul_self_nonneg _))

/-- The energy is bounded with the strain, with a constant that is not bounded in `l`. -/
theorem frob_hooke_le {μ l : ℝ} (hl : 0 ≤ l) : frob o (hooke μ l A) A ≤
    (2 * μ + Fintype.card κ * l) * frob o (symPart A) (symPart A) := by
  have h1 := mul_le_mul_of_nonneg_left (sq_trace_le_symPart o A) hl
  rw [frob_hooke]
  linarith

/-- The stress is symmetric. -/
theorem adjoint_hooke (μ l : ℝ) : ContinuousLinearMap.adjoint (hooke μ l A) = hooke μ l A := by
  rw [hooke, map_add, map_smulₛₗ, map_smulₛₗ, adjoint_symPart, ContinuousLinearMap.adjoint_id]
  rfl

end NumericalAnalysis
