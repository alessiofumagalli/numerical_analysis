/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.LinearAlgebra.Strain

/-!
# Compliance of linear elasticity

The inverse of Hooke's law gives the strain from the stress. Its energy controls the deviatoric part
of the stress with a constant that does not depend on `l`, and the trace only with a constant that
vanishes when `l` goes to infinity. The dimension `d` of `V` is any.

## Main definitions

* `devPart A`: the deviatoric part `A - tr(A) / d I`.
* `compliance μ l S`: the strain `(S - l / (2 μ + d l) tr(S) I) / (2 μ)`.

## Main results

* `compliance_hooke`, `hooke_compliance`: the compliance is the inverse of Hooke's law on the
  symmetric maps.
* `frob_self_eq_devPart`: `|S|² = |dev S|² + tr(S)² / d`.
* `frob_eq_zero_of_skew`, `frob_devPart_of_skew`: a skew-symmetric map is orthogonal to the
  symmetric ones, and sees only the deviatoric part.
* `frob_compliance`: the energy is the sum of the ones of the deviatoric part and of the trace.
* `mul_frob_self_le_compliance`, `frob_compliance_id`: the energy controls the whole stress only
  with a constant that goes to zero when `l` goes to infinity.
-/

@[expose] public section

open scoped InnerProductSpace

namespace NumericalAnalysis

variable {κ V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [Fintype κ]

/-- **The deviatoric part** of a linear map, in dimension `d`: `A - tr(A) / d I`. -/
noncomputable def devPart (A : V →L[ℝ] V) : V →L[ℝ] V :=
  A - (LinearMap.trace ℝ V A / Module.finrank ℝ V) • ContinuousLinearMap.id ℝ V

/-- **The compliance**, which gives the strain from the stress, with the constants of Lamé `μ`
and `l`. -/
noncomputable def compliance (μ l : ℝ) (S : V →L[ℝ] V) : V →L[ℝ] V :=
  (1 / (2 * μ)) • (S - (l / (2 * μ + Module.finrank ℝ V * l) * LinearMap.trace ℝ V S) •
    ContinuousLinearMap.id ℝ V)

variable (o : OrthonormalBasis κ ℝ V) (A B S T : V →L[ℝ] V)

omit [Fintype κ] in
theorem trace_smul_add_smul_id (r s : ℝ) :
    LinearMap.trace ℝ V (r • A + s • ContinuousLinearMap.id ℝ V : V →L[ℝ] V) =
      r * LinearMap.trace ℝ V A + s * Module.finrank ℝ V := by
  change LinearMap.trace ℝ V (r • (A : V →ₗ[ℝ] V) + s • LinearMap.id) = _
  rw [map_add, map_smul, map_smul, LinearMap.trace_id, smul_eq_mul, smul_eq_mul]

/-- The trace of a map of a space of dimension zero is zero. -/
theorem trace_div_mul_finrank :
    LinearMap.trace ℝ V A / Module.finrank ℝ V * Module.finrank ℝ V = LinearMap.trace ℝ V A := by
  rcases eq_or_ne (Module.finrank ℝ V) 0 with h | h
  · have := Module.finrank_zero_iff.1 h
    rw [Subsingleton.elim A 0]
    simp
  · exact div_mul_cancel₀ _ (Nat.cast_ne_zero.2 h)

/-- The deviatoric part has zero trace. -/
theorem trace_devPart : LinearMap.trace ℝ V (devPart A) = 0 := by
  rw [devPart, sub_eq_add_neg, ← neg_smul, ← one_smul ℝ A, trace_smul_add_smul_id, one_smul,
    one_mul, neg_mul, trace_div_mul_finrank, add_neg_cancel]

/-- The deviatoric part is orthogonal to the identity: `dev A : B = dev A : dev B`. -/
theorem frob_devPart_left : frob o (devPart A) B = frob o (devPart A) (devPart B) := by
  have h1 : B = devPart B +
      (LinearMap.trace ℝ V B / Module.finrank ℝ V) • ContinuousLinearMap.id ℝ V := by
    rw [devPart, sub_add_cancel]
  conv_lhs => rw [h1]
  rw [frob_add_right, frob_smul_right, frob_comm o _ (ContinuousLinearMap.id ℝ V), frob_id_left,
    trace_devPart, mul_zero, add_zero]

/-- **The orthogonal decomposition** in deviatoric part and trace:
`A : B = dev A : dev B + tr(A) tr(B) / d`. -/
theorem frob_eq_devPart : frob o A B = frob o (devPart A) (devPart B) +
    LinearMap.trace ℝ V A * LinearMap.trace ℝ V B / Module.finrank ℝ V := by
  rw [← frob_devPart_left]
  conv_lhs => rw [show A = devPart A +
      (LinearMap.trace ℝ V A / Module.finrank ℝ V) • ContinuousLinearMap.id ℝ V by
    rw [devPart, sub_add_cancel]]
  rw [frob_add_left, frob_smul_left, frob_id_left]
  ring

/-- **The norm of a stress**: `|S|² = |dev S|² + tr(S)² / d`. -/
theorem frob_self_eq_devPart : frob o S S =
    frob o (devPart S) (devPart S) + LinearMap.trace ℝ V S ^ 2 / Module.finrank ℝ V := by
  rw [frob_eq_devPart, sq]

/-- The deviatoric part is not larger than the map. -/
theorem frob_devPart_le : frob o (devPart S) (devPart S) ≤ frob o S S := by
  rw [frob_self_eq_devPart o S]
  exact le_add_of_nonneg_right (by positivity)

variable {A B} in
/-- A skew-symmetric map is orthogonal to the symmetric ones. -/
theorem frob_eq_zero_of_skew (hA : ContinuousLinearMap.adjoint A = A)
    (hB : ContinuousLinearMap.adjoint B = -B) : frob o A B = 0 := by
  have h1 := frob_adjoint_adjoint o A B
  rw [hA, hB, ← neg_one_smul ℝ, frob_smul_right] at h1
  linarith

variable {B} in
/-- The product with a skew-symmetric map sees only the deviatoric part. -/
theorem frob_devPart_of_skew (hB : ContinuousLinearMap.adjoint B = -B) :
    frob o (devPart A) B = frob o A B := by
  rw [devPart, sub_eq_add_neg, ← neg_smul, frob_add_left, frob_smul_left,
    frob_eq_zero_of_skew o ContinuousLinearMap.adjoint_id hB, mul_zero, add_zero]

section Compliance

variable {μ l : ℝ}

theorem trace_hooke : LinearMap.trace ℝ V (hooke μ l A) =
    (2 * μ + Module.finrank ℝ V * l) * LinearMap.trace ℝ V A := by
  rw [hooke, trace_smul_add_smul_id, trace_symPart]
  ring

theorem trace_compliance (h : 2 * μ + Module.finrank ℝ V * l ≠ 0) (hμ : μ ≠ 0) :
    LinearMap.trace ℝ V (compliance μ l S) =
      LinearMap.trace ℝ V S / (2 * μ + Module.finrank ℝ V * l) := by
  have h1 : LinearMap.trace ℝ V S + -(l / (2 * μ + Module.finrank ℝ V * l) *
      LinearMap.trace ℝ V S) * Module.finrank ℝ V =
        2 * μ * (LinearMap.trace ℝ V S / (2 * μ + Module.finrank ℝ V * l)) := by
    rw [mul_div_assoc', eq_div_iff h, add_mul, mul_right_comm, neg_mul, mul_right_comm (l / _),
      div_mul_cancel₀ _ h]
    ring
  rw [compliance, sub_eq_add_neg, ← neg_smul, smul_add, smul_smul, trace_smul_add_smul_id,
    mul_assoc, ← mul_add, h1, ← mul_assoc, one_div, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hμ),
    one_mul]

/-- **The compliance inverts Hooke's law**: the strain from the stress. -/
theorem compliance_hooke (h : 2 * μ + Module.finrank ℝ V * l ≠ 0) (hμ : μ ≠ 0) :
    compliance μ l (hooke μ l A) = symPart A := by
  rw [compliance, trace_hooke, ← mul_assoc, div_mul_cancel₀ _ h, hooke, add_sub_cancel_right,
    smul_smul, one_div, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hμ), one_smul]

/-- **Hooke's law inverts the compliance**, on the symmetric stresses. -/
theorem hooke_compliance (h : 2 * μ + Module.finrank ℝ V * l ≠ 0) (hμ : μ ≠ 0)
    (hS : ContinuousLinearMap.adjoint S = S) : hooke μ l (compliance μ l S) = S := by
  have h1 : symPart (compliance μ l S) = compliance μ l S := by
    rw [symPart, compliance, map_smulₛₗ, map_sub, map_smulₛₗ, hS, ContinuousLinearMap.adjoint_id]
    simp only [conj_trivial]
    module
  rw [hooke, h1, trace_compliance S h hμ, compliance, smul_smul, one_div,
    mul_inv_cancel₀ (mul_ne_zero two_ne_zero hμ), one_smul, mul_div_assoc', div_mul_eq_mul_div,
    sub_add_cancel]

/-- **The energy of the stresses** is the sum of a deviatoric part and of a part with the trace:
`A S : T = dev S : dev T / (2 μ) + tr(S) tr(T) / (d (2 μ + d l))`. -/
theorem frob_compliance (h : 2 * μ + Module.finrank ℝ V * l ≠ 0) (hμ : μ ≠ 0) :
    frob o (compliance μ l S) T = 1 / (2 * μ) * frob o (devPart S) (devPart T) +
      1 / (Module.finrank ℝ V * (2 * μ + Module.finrank ℝ V * l)) *
        (LinearMap.trace ℝ V S * LinearMap.trace ℝ V T) := by
  have h1 := trace_div_mul_finrank S
  rw [compliance, frob_smul_left, sub_eq_add_neg, ← neg_smul, frob_add_left, frob_smul_left,
    frob_id_left, frob_eq_devPart]
  rcases eq_or_ne (Module.finrank ℝ V : ℝ) 0 with h0 | h0
  · rw [h0, mul_zero] at h1
    rw [← h1]
    simp
  · field_simp
    ring

theorem frob_compliance_comm (h : 2 * μ + Module.finrank ℝ V * l ≠ 0) (hμ : μ ≠ 0) :
    frob o (compliance μ l S) T = frob o (compliance μ l T) S := by
  rw [frob_compliance o S T h hμ, frob_compliance o T S h hμ, frob_comm o (devPart S),
    mul_comm (LinearMap.trace ℝ V S)]

/-- The energy controls the whole stress, but the constant goes to zero when `l` goes to
infinity. -/
theorem mul_frob_self_le_compliance (hμ : 0 < μ) (hl : 0 ≤ l) :
    1 / (2 * μ + Module.finrank ℝ V * l) * frob o S S ≤ frob o (compliance μ l S) S := by
  rw [frob_compliance o S S (by positivity) hμ.ne', frob_self_eq_devPart, mul_add, ← sq]
  have h1 : 0 ≤ frob o (devPart S) (devPart S) := by rw [frob_self]; positivity
  refine add_le_add ?_ (le_of_eq ?_)
  · gcongr
    exact le_add_of_nonneg_right (by positivity)
  · rw [one_div, one_div, mul_inv]
    ring

/-- The constant of `mul_frob_self_le_compliance` cannot be improved: it is attained by the
identity, a uniform pressure. -/
theorem frob_compliance_id (hμ : 0 < μ) (hl : 0 ≤ l) :
    frob o (compliance μ l (ContinuousLinearMap.id ℝ V)) (ContinuousLinearMap.id ℝ V) =
      1 / (2 * μ + Module.finrank ℝ V * l) *
        frob o (ContinuousLinearMap.id ℝ V) (ContinuousLinearMap.id ℝ V) := by
  have h1 : 2 * μ + Module.finrank ℝ V * l ≠ 0 := by positivity
  rw [frob_comm, frob_id_left, trace_compliance _ h1 hμ.ne', frob_id_left, one_div_mul_eq_div]

end Compliance

end NumericalAnalysis
