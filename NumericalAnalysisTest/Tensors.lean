/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.LinearAlgebra.Compliance
public import NumericalAnalysis.LinearAlgebra.VelocityStress
public import NumericalAnalysisTest.Plane

/-!
# Strains and stresses of the plane, by entries

The products, the law of Hooke and its inverse for a matrix `[a, b; c, d]`, and the cases in which
the estimates are equalities.
-/

@[expose] public section

open scoped InnerProductSpace

namespace NumericalAnalysis.Test

/-- The operator with the matrix `[a, b; c, d]`. -/
noncomputable def mat (a b c d : ℝ) : Plane →L[ℝ] Plane := LinearMap.toContinuousLinearMap
  { toFun := fun x => !₂[a * x 0 + b * x 1, c * x 0 + d * x 1]
    map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
    map_smul' := fun r x => by ext i; fin_cases i <;> simp <;> ring }

@[simp] theorem mat_zero (a b c d : ℝ) (x : Plane) : mat a b c d x 0 = a * x 0 + b * x 1 := rfl

@[simp] theorem mat_one (a b c d : ℝ) (x : Plane) : mat a b c d x 1 = c * x 0 + d * x 1 := rfl

/-- The canonical basis. -/
noncomputable abbrev e : OrthonormalBasis (Fin 2) ℝ Plane := EuclideanSpace.basisFun (Fin 2) ℝ

theorem ext_mat {A : Plane →L[ℝ] Plane} {a b c d : ℝ}
    (h0 : ∀ x, A x 0 = a * x 0 + b * x 1) (h1 : ∀ x, A x 1 = c * x 0 + d * x 1) :
    A = mat a b c d :=
  ContinuousLinearMap.ext fun x => ext_plane (h0 x) (h1 x)

theorem mat_id : ContinuousLinearMap.id ℝ Plane = mat 1 0 0 1 :=
  ext_mat (fun x => by simp) (fun x => by simp)

/-- **The product is the sum of the products of the entries.** -/
theorem frob_mat (a b c d a' b' c' d' : ℝ) :
    frob e (mat a b c d) (mat a' b' c' d') = a * a' + b * b' + c * c' + d * d' := by
  simp [frob, Fin.sum_univ_two, inner_plane]
  ring

theorem trace_mat (a b c d : ℝ) : LinearMap.trace ℝ Plane (mat a b c d) = a + d := by
  rw [← frob_id_left e, mat_id, frob_mat]
  ring

theorem adjoint_mat (a b c d : ℝ) :
    ContinuousLinearMap.adjoint (mat a b c d) = mat a c b d :=
  ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x y => by
    rw [inner_plane, inner_plane, mat_zero, mat_one, mat_zero, mat_one]
    ring).symm

theorem symPart_mat (a b c d : ℝ) :
    symPart (mat a b c d) = mat a ((b + c) / 2) ((b + c) / 2) d := by
  rw [symPart, adjoint_mat]
  refine ext_mat (fun x => ?_) fun x => ?_ <;>
    simp only [_root_.smul_apply, _root_.add_apply, PiLp.smul_apply, PiLp.add_apply, mat_zero,
      mat_one, smul_eq_mul] <;> ring

/-- **The law of Hooke by entries.** -/
theorem hooke_mat (μ l a b c d : ℝ) : hooke μ l (mat a b c d) =
    mat (2 * μ * a + l * (a + d)) (μ * (b + c)) (μ * (b + c)) (2 * μ * d + l * (a + d)) := by
  rw [hooke, symPart_mat, trace_mat, mat_id]
  refine ext_mat (fun x => ?_) fun x => ?_ <;>
    simp only [_root_.smul_apply, _root_.add_apply, PiLp.smul_apply, PiLp.add_apply, mat_zero,
      mat_one, smul_eq_mul] <;> ring

theorem devPart_mat (a b c d : ℝ) :
    devPart (mat a b c d) = mat ((a - d) / 2) b c ((d - a) / 2) := by
  rw [devPart, trace_mat, mat_id, finrank_euclideanSpace_fin]
  refine ext_mat (fun x => ?_) fun x => ?_ <;>
    simp only [_root_.smul_apply, _root_.sub_apply, PiLp.smul_apply, PiLp.sub_apply, mat_zero,
      mat_one, smul_eq_mul] <;> push_cast <;> ring

/-- **The inverse of the law of Hooke**, with `μ = 1` and `l = 1`: the coefficient of the trace is
`1 / 4`. -/
theorem compliance_mat (a b c d : ℝ) : compliance 1 1 (mat a b c d) =
    mat (1 / 2 * (a - (a + d) / 4)) (1 / 2 * b) (1 / 2 * c) (1 / 2 * (d - (a + d) / 4)) := by
  rw [compliance, trace_mat, mat_id, finrank_euclideanSpace_fin]
  refine ext_mat (fun x => ?_) fun x => ?_ <;>
    simp only [_root_.smul_apply, _root_.sub_apply, PiLp.smul_apply, PiLp.sub_apply, mat_zero,
      mat_one, smul_eq_mul] <;> push_cast <;> ring

/-- The stress `[4, 1; 1, 0]` of the strain `[3 / 2, 1 / 2; 1 / 2, -1 / 2]`. -/
theorem hooke_numbers : hooke 1 1 (mat (3 / 2) (1 / 2) (1 / 2) (-1 / 2)) = mat 4 1 1 0 ∧
    compliance 1 1 (mat 4 1 1 0) = mat (3 / 2) (1 / 2) (1 / 2) (-1 / 2) := by
  rw [hooke_mat, compliance_mat]
  norm_num

/-- The two laws are inverse of each other on the symmetric stresses, for any coefficients. -/
theorem hooke_compliance_mat {μ l : ℝ} (hμ : 0 < μ) (hl : 0 ≤ l) (a b d : ℝ) :
    hooke μ l (compliance μ l (mat a b b d)) = mat a b b d :=
  hooke_compliance _ (by positivity) hμ.ne' (adjoint_mat a b b d)

/-- **The symmetry is necessary**: a rotation is not a stress of the law of Hooke. -/
theorem hooke_compliance_rotation :
    hooke 1 1 (compliance 1 1 (mat 0 (-1) 1 0)) = mat 0 0 0 0 := by
  rw [compliance_mat, hooke_mat]
  norm_num

/-! ### The constants of the estimates are attained -/

/-- **The lower bound of the energy** is attained by a strain without trace, and the constant
`2 μ` does not depend on `l`. -/
theorem energy_lower {μ l : ℝ} (hl : 0 ≤ l) (a b c d : ℝ) :
    2 * μ * (a ^ 2 + (b + c) ^ 2 / 2 + d ^ 2) ≤ frob e (hooke μ l (mat a b c d)) (mat a b c d) ∧
      frob e (hooke μ l (mat a b c (-a))) (mat a b c (-a)) =
        2 * μ * (a ^ 2 + (b + c) ^ 2 / 2 + (-a) ^ 2) := by
  constructor
  · refine le_trans (le_of_eq ?_) (le_frob_hooke e _ hl)
    rw [symPart_mat, frob_mat]
    ring
  · rw [hooke_mat, frob_mat]
    ring

/-- **The upper bound of the energy** is attained by the identity. -/
theorem energy_upper {μ l : ℝ} (hl : 0 ≤ l) (a b c d : ℝ) :
    frob e (hooke μ l (mat a b c d)) (mat a b c d) ≤
        (2 * μ + 2 * l) * (a ^ 2 + (b + c) ^ 2 / 2 + d ^ 2) ∧
      frob e (hooke μ l (mat a 0 0 a)) (mat a 0 0 a) = (2 * μ + 2 * l) * (a ^ 2 + a ^ 2) := by
  constructor
  · refine (frob_hooke_le e _ hl).trans_eq ?_
    rw [symPart_mat, frob_mat, Fintype.card_fin]
    push_cast
    ring
  · rw [hooke_mat, frob_mat]
    ring

/-- Numbers for the two bounds: the energy of `[1, 2; 0, 3]` with `μ = 1`, `l = 2` is between `24`
and `72`, and it is `56`. -/
theorem energy_numbers : frob e (hooke 1 2 (mat 1 2 0 3)) (mat 1 2 0 3) = 56 ∧
    2 * 1 * frob e (symPart (mat 1 2 0 3)) (symPart (mat 1 2 0 3)) ≤ 56 ∧
      56 ≤ (2 * 1 + Fintype.card (Fin 2) * 2) *
        frob e (symPart (mat 1 2 0 3)) (symPart (mat 1 2 0 3)) := by
  have h : frob e (hooke 1 2 (mat 1 2 0 3)) (mat 1 2 0 3) = 56 := by
    rw [hooke_mat, frob_mat]
    norm_num
  exact ⟨h, h ▸ le_frob_hooke e _ zero_le_two, h ▸ frob_hooke_le e _ zero_le_two⟩

/-- **The coercivity of the compliance degenerates with `l`**, and the constant is attained by the
identity: for `μ = l = 1` it is `1 / 4`. -/
theorem compliance_lower (a b c d : ℝ) : 1 / 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ≤
      frob e (compliance 1 1 (mat a b c d)) (mat a b c d) ∧
    frob e (compliance 1 1 (mat 1 0 0 1)) (mat 1 0 0 1) = 1 / 4 * 2 := by
  constructor
  · refine le_trans (le_of_eq ?_) (mul_frob_self_le_compliance e _ one_pos zero_le_one)
    rw [finrank_euclideanSpace_fin, frob_mat]
    push_cast
    ring
  · rw [← mat_id, frob_compliance_id e one_pos zero_le_one, mat_id, frob_mat,
      finrank_euclideanSpace_fin]
    norm_num

/-- For an incompressible material the energy of the pressure goes to zero. -/
theorem compliance_pressure {l : ℝ} (hl : 0 ≤ l) :
    frob e (compliance 1 l (ContinuousLinearMap.id ℝ Plane)) (ContinuousLinearMap.id ℝ Plane) =
      1 / (1 + l) := by
  rw [frob_compliance_id e one_pos hl, mat_id, frob_mat, finrank_euclideanSpace_fin]
  have h : 1 + l ≠ 0 := by positivity
  have h' : 2 * (1 : ℝ) + (2 : ℕ) * l ≠ 0 := by push_cast; positivity
  field_simp
  push_cast
  ring

/-- The bound for a general `l`, on a stress without trace: there the energy does not depend on
`l`. -/
theorem compliance_deviatoric {l : ℝ} (hl : 0 ≤ l) (a b c : ℝ) :
    1 / (2 * 1 + (2 : ℕ) * l) * (2 * a ^ 2 + b ^ 2 + c ^ 2) ≤
      1 / 2 * (2 * a ^ 2 + b ^ 2 + c ^ 2) := by
  have h := mul_frob_self_le_compliance e (mat a b c (-a)) one_pos hl
  rw [frob_compliance e _ _ (by rw [finrank_euclideanSpace_fin]; push_cast; positivity)
    one_ne_zero, devPart_mat, trace_mat, frob_mat, frob_mat, finrank_euclideanSpace_fin] at h
  refine (le_of_eq ?_).trans (h.trans_eq ?_) <;> ring

/-- The compliance is a symmetric operator. -/
theorem compliance_symmetric (a b c d a' b' c' d' : ℝ) :
    frob e (compliance 1 1 (mat a b c d)) (mat a' b' c' d') =
      frob e (compliance 1 1 (mat a' b' c' d')) (mat a b c d) :=
  frob_compliance_comm e _ _ (by rw [finrank_euclideanSpace_fin]; norm_num) one_ne_zero

theorem compliance_symmetric_numbers :
    frob e (compliance 1 1 (mat 4 1 1 0)) (mat 1 0 0 0) = 3 / 2 ∧
      frob e (compliance 1 1 (mat 1 0 0 0)) (mat 4 1 1 0) = 3 / 2 := by
  have h : frob e (compliance 1 1 (mat 4 1 1 0)) (mat 1 0 0 0) = 3 / 2 := by
    rw [compliance_mat, frob_mat]
    norm_num
  exact ⟨h, (compliance_symmetric _ _ _ _ _ _ _ _).trans h⟩

/-- **The deviatoric part is shorter**: `(a - d)² / 2` in place of `a² + d²`. -/
theorem deviatoric_le (a b c d : ℝ) : (a - d) ^ 2 / 2 + b ^ 2 + c ^ 2 ≤
    a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  have h := frob_devPart_le e (mat a b c d)
  rw [devPart_mat, frob_mat, frob_mat] at h
  linarith

/-- A multiple of the identity has no deviatoric part. -/
theorem devPart_identity (a : ℝ) : devPart (mat a 0 0 a) = mat 0 0 0 0 ∧
    frob e (devPart (mat a 0 0 a)) (devPart (mat a 0 0 a)) ≤ 2 * a ^ 2 := by
  refine ⟨by rw [devPart_mat]; norm_num, (frob_devPart_le e _).trans_eq ?_⟩
  rw [frob_mat]
  ring

/-! ### Stresses from a velocity -/

/-- **The wedge product of the two vectors of the basis** is the rotation by ninety degrees. -/
theorem wedge_basis : wedge (e 0) (e 1) = mat 0 1 (-1) 0 := by
  refine ext_mat (fun x => ?_) fun x => ?_ <;>
    simp [wedge_apply, inner_plane]

/-- Its entries for two vectors: the determinant. -/
theorem wedge_plane (a b : Plane) :
    wedge a b = mat 0 (a 0 * b 1 - a 1 * b 0) (-(a 0 * b 1 - a 1 * b 0)) 0 := by
  refine ext_mat (fun x => ?_) fun x => ?_ <;>
    simp [wedge_apply, inner_plane] <;> ring

/-- **The stress of a velocity gradient** `[a, b; c, d]` for the rotation: the trace is the one of
the rotation of the gradient. -/
theorem velocityStress_mat (a b c d : ℝ) :
    velocityStress (mat 0 1 (-1) 0) (mat a b c d) = mat (-2 * b) (2 * a) (-2 * d) (2 * c) := by
  refine ext_mat (fun x => ?_) fun x => ?_ <;>
    simp only [velocityStress_apply, trace_mat, adjoint_mat, PiLp.sub_apply, PiLp.add_apply,
      PiLp.smul_apply, mat_zero, mat_one, smul_eq_mul] <;> ring

/-- A rigid rotation of the velocity gives a hydrostatic stress. -/
theorem velocityStress_rotation :
    velocityStress (mat 0 1 (-1) 0) (mat 0 1 (-1) 0) = mat (-2) 0 0 (-2) := by
  rw [velocityStress_mat]
  norm_num

/-- The rows of a matrix. -/
theorem rowL_mat (a b c d : ℝ) :
    rowL (e 0) (mat a b c d) = !₂[a, b] ∧ rowL (e 1) (mat a b c d) = !₂[c, d] := by
  have h (v : Plane) : rowL v (mat a b c d) = mat a c b d v := by
    change ContinuousLinearMap.adjoint (mat a b c d) v = _
    rw [adjoint_mat]
  constructor <;> rw [h] <;> exact ext_plane (by simp) (by simp)

theorem rowL_combination (a b c d : ℝ) :
    rowL !₂[1, 1] (mat a b c d) = !₂[a + c, b + d] := by
  have h : rowL !₂[1, 1] (mat a b c d) = mat a c b d !₂[1, 1] := by
    change ContinuousLinearMap.adjoint (mat a b c d) _ = _
    rw [adjoint_mat]
  rw [h]
  exact ext_plane (by simp) (by simp)

/-- The rows of the stress of a velocity. -/
theorem velocityStressRow_mat (a b c d : ℝ) :
    velocityStressRow (mat 0 1 (-1) 0) (e 0) (mat a b c d) = !₂[-2 * b, 2 * a] ∧
      velocityStressRow (mat 0 1 (-1) 0) (e 1) (mat a b c d) = !₂[-2 * d, 2 * c] := by
  have h (v : Plane) : velocityStressRow (mat 0 1 (-1) 0) v (mat a b c d) =
      rowL v (velocityStress (mat 0 1 (-1) 0) (mat a b c d)) := rfl
  rw [h, h, velocityStress_mat]
  exact rowL_mat _ _ _ _

/-- **A row sees only the tangential derivatives**: with `φ (x, y) = y` and the gradient
`w ↦ φ w • a` its second component is zero. -/
theorem velocityStressRow_normal (a v : Plane) :
    (velocityStressRow (mat 0 1 (-1) 0) v (mat 0 (a 0) 0 (a 1))) 1 = 0 :=
  velocityStress_normal (Ω := mat 0 1 (-1) 0) (by
    rw [adjoint_mat]
    refine (ext_mat (fun x => ?_) fun x => ?_).symm <;> simp)
    ((EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ) : Plane →ₗ[ℝ] ℝ) (a := a)
    (fun w => ext_plane (by simp [mul_comm]) (by simp [mul_comm])) v

/-- **On the strains**, in any dimension. -/
theorem hooke_compliance_symPart {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {μ l : ℝ} (hμ : 0 < μ) (hl : 0 ≤ l) (A : V →L[ℝ] V) :
    hooke μ l (compliance μ l (symPart A)) = symPart A :=
  hooke_compliance _ (by positivity) hμ.ne' (adjoint_symPart A)

end NumericalAnalysis.Test
