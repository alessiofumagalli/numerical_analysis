/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FiniteElement.NedelecInterpolation
public import NumericalAnalysis.FiniteElement.WhitneyInterpolation
public import NumericalAnalysisTest.Mesh
public import NumericalAnalysisTest.Traces

/-!
# Nédélec elements and Whitney forms with exact numbers

The rotation `x dy - y dx` and the gradient `d (x ^ 2)` on the reference triangle.
-/

@[expose] public section

open Finset
open scoped Nat InnerProductSpace Matrix

namespace NumericalAnalysis.Test

attribute [-simp] AffineBasis.linear_eq_sumCoords

/-- The coordinates of the plane, as forms. -/
noncomputable abbrev dx (i : Fin 2) : Plane →L[ℝ] ℝ := EuclideanSpace.proj i

/-- **The rotation** `x dy - y dx`. -/
noncomputable def rotation : Plane →L[ℝ] Plane →L[ℝ] ℝ :=
  (dx 0).smulRight (dx 1) - (dx 1).smulRight (dx 0)

theorem rot_apply (x v : Plane) : rotation x v = x 0 * v 1 - x 1 * v 0 := rfl

/-- The form `x dx`, half of the differential of `x ^ 2`. -/
noncomputable def xdx : Plane →L[ℝ] Plane →L[ℝ] ℝ := (dx 0).smulRight (dx 0)

theorem xdx_apply (x v : Plane) : xdx x v = x 0 * v 0 := rfl

/-! ## Nédélec elements -/

theorem rot_mem_nedelec : (fun x => rotation x) ∈ nedelec Plane :=
  ⟨0, rotation, fun x => by rw [rot_apply]; ring, fun x => (zero_add _).symm⟩

/-- **The form `x dx` is not in the space**: its tangential component is not constant. -/
theorem xdx_notMem_nedelec : (fun x => xdx x) ∉ nedelec Plane := fun h => by
  have h1 := nedelec_tangent h 0 (EuclideanSpace.single 0 1) 1
  simp [xdx_apply] at h1

theorem edgeField_unitSeg (a b x v : ℝ) :
    edgeField unitSeg ![![0, a], ![b, 0]] x v = ((1 - x) * a - x * b) * v := by
  simp [edgeField_apply, Fin.sum_univ_two]
  ring

/-- **The circulations of the rotation**: one on the hypotenuse, zero on the other edges. -/
theorem rot_eq_edgeField (x : Plane) :
    rotation x = edgeField (ref 2) ![![0, 0, 0], ![0, 0, 1], ![0, -1, 0]] x := by
  ext v
  rw [edgeField_apply, rot_apply]
  simp [Fin.sum_univ_three]
  ring

theorem edgeAffine_unitSeg (a b : ℝ) :
    edgeAffine unitSeg ![![0, a], ![b, 0]] (1 / 2) 1 = (a - b) / 2 := by
  rw [edgeAffine_apply, edgeField_unitSeg]
  ring

theorem edgeAffine_rot (x : Plane) :
    edgeAffine (ref 2) ![![0, 0, 0], ![0, 0, 1], ![0, -1, 0]] x = rotation x := by
  rw [edgeAffine_apply, rot_eq_edgeField]

/-- **The curl of the rotation** is two: the derivative and its transpose. -/
theorem curl_rot (u v : Plane) :
    edgeFieldDeriv (ref 2) ![![0, 0, 0], ![0, 0, 1], ![0, -1, 0]] u v -
      edgeFieldDeriv (ref 2) ![![0, 0, 0], ![0, 0, 1], ![0, -1, 0]] v u =
        2 * (u 0 * v 1 - u 1 * v 0) := by
  simp [edgeFieldDeriv_apply, Fin.sum_univ_three]
  ring

/-- **The theorem of Stokes on the triangle**: the curl on two edges is the sum of the
circulations. -/
theorem circulation_triangle (a b c : ℝ) :
    edgeFieldDeriv (ref 2) ![![0, a, -c], ![-a, 0, b], ![c, -b, 0]] (ref 2 1 - ref 2 0)
        (ref 2 2 - ref 2 0) -
      edgeFieldDeriv (ref 2) ![![0, a, -c], ![-a, 0, b], ![c, -b, 0]] (ref 2 2 - ref 2 0)
        (ref 2 1 - ref 2 0) = 2 * (a + b + c) := by
  rw [edgeFieldDeriv_circulation]
  simp
  ring

/-- **Unisolvence**: with circulations zero the form is zero. -/
theorem nedelec_unisolvent {E : Plane → Plane →L[ℝ] ℝ} (hE : E ∈ nedelec Plane)
    (h : ∀ i j, E (ref 2 i) (ref 2 j - ref 2 i) = 0) : E = 0 :=
  (existsUnique_nedelec (ref 2) (σ := fun _ _ => 0) fun _ _ => neg_zero.symm).unique ⟨hE, h⟩
    ⟨Submodule.zero_mem _, fun _ _ => rfl⟩

theorem nedelec_eq_rot {E : Plane → Plane →L[ℝ] ℝ} (hE : E ∈ nedelec Plane)
    (h : ∀ i j, E (ref 2 i) (ref 2 j - ref 2 i) =
      ![![0, 0, 0], ![0, 0, 1], ![0, -1, 0]] i j) : E = fun x => rotation x :=
  (existsUnique_nedelec (ref 2) (σ := ![![0, 0, 0], ![0, 0, 1], ![0, -1, 0]]) fun i j => by
    fin_cases i <;> fin_cases j <;> simp).unique ⟨hE, h⟩ ⟨rot_mem_nedelec, fun i j => by
      rw [rot_eq_edgeField, edgeField_vertex fun i => by fin_cases i <;> rfl]⟩

/-- **The second kind**: all the affine forms, with two numbers for each edge. -/
theorem edgeField_unisolvent (E : Plane →ᵃ[ℝ] Plane →L[ℝ] ℝ)
    (h : ∀ i j, E (ref 2 i) (ref 2 j - ref 2 i) = 0) : E = 0 :=
  (existsUnique_edgeField (ref 2) (τ := fun _ _ => 0) fun _ => rfl).unique h fun _ _ => rfl

theorem edgeField_xdx (E : Plane →ᵃ[ℝ] Plane →L[ℝ] ℝ)
    (h : ∀ i j, E (ref 2 i) (ref 2 j - ref 2 i) = ref 2 i 0 * (ref 2 j 0 - ref 2 i 0)) :
    E = (xdx : Plane →ₗ[ℝ] Plane →L[ℝ] ℝ).toAffineMap :=
  (existsUnique_edgeField (ref 2) fun i => by rw [sub_self, mul_zero]).unique h fun _ _ => rfl

/-- **The tangential components on the common edge** of two triangles are equal. -/
theorem edgeField_conforming (τ : Fin 3 → Fin 3 → ℝ) {y : Plane} (hy : y 0 + y 1 = 1) (t : ℝ) :
    edgeField (mirror (ref 2)) τ y (!₂[t, -t]) = edgeField (ref 2) τ y (!₂[t, -t]) :=
  edgeField_trace_eq (fun i hi => mirror_of_ne (ref 2) hi) (fun _ _ _ _ => rfl)
    (by simp [Fin.sum_univ_two, hy]) (by simp [Fin.sum_univ_two])

/-- In the space: the rotation around the third axis. -/
theorem mem_nedelec_space {E : (Fin 3 → ℝ) → (Fin 3 → ℝ) →L[ℝ] ℝ}
    (h : ∀ x v, E x v = (![1, 2, 3] + ![0, 0, 1] ⨯₃ x) ⬝ᵥ v) : E ∈ nedelec (Fin 3 → ℝ) :=
  mem_nedelec_iff_cross.2 ⟨_, _, h⟩

/-- A form of the space is determined by six numbers. -/
theorem nedelec_space_form {E : (Fin 3 → ℝ) → (Fin 3 → ℝ) →L[ℝ] ℝ} (hE : E ∈ nedelec (Fin 3 → ℝ)) :
    ∃ a c : Fin 3 → ℝ, E 0 ![1, 0, 0] = a 0 ∧ E ![0, 1, 0] ![1, 0, 0] = a 0 - c 2 := by
  obtain ⟨a, c, h⟩ := mem_nedelec_iff_cross.1 hE
  refine ⟨a, c, ?_, ?_⟩ <;> rw [h] <;> simp [cross_apply, dotProduct, Fin.sum_univ_three]
  rfl

theorem cross_circulation_values : (![0, 0, 1] ⨯₃ ![1, 0, 0]) ⬝ᵥ ![0, 1, 0] -
    (![0, 0, 1] ⨯₃ ![0, 1, 0]) ⬝ᵥ ![1, 0, 0] = (2 : ℝ) := by
  rw [cross_circulation]
  simp [cross_apply, dotProduct, Fin.sum_univ_three]

theorem cross_circulation_self (c u : Fin 3 → ℝ) : (2 • c) ⬝ᵥ (u ⨯₃ u) = (0 : ℝ) := by
  rw [← cross_circulation, sub_self]

/-! ## Interpolation -/

theorem edgeTrace_xdx (t : ℝ) : edgeTrace (ref 2) (fun x => xdx x) 0 1 t = t := by
  simp [edgeTrace, xdx_apply]

theorem edgeTrace_unitSeg (f : ℝ → ℝ →L[ℝ] ℝ) (t : ℝ) :
    edgeTrace unitSeg f 1 0 t = -edgeTrace unitSeg f 0 1 (1 - t) := edgeTrace_symm 0 1 t

/-- **The interpolation on the interval** is the mean value. -/
theorem nedelecInterp_unitSeg (f : ℝ → ℝ) (x : ℝ) :
    nedelecInterp unitSeg (fun x => f x • ContinuousLinearMap.id ℝ ℝ) x 1 =
      ∫ t in (0 : ℝ)..1, f t := by
  have h1 : (fun i j => ∫ t in (0 : ℝ)..1,
      edgeTrace unitSeg (fun x => f x • ContinuousLinearMap.id ℝ ℝ) i j t) =
        ![![0, ∫ t in (0 : ℝ)..1, f t], ![-∫ t in (0 : ℝ)..1, f t, 0]] := by
    have h2 : ∫ t in (0 : ℝ)..1,
        edgeTrace unitSeg (fun x => f x • ContinuousLinearMap.id ℝ ℝ) 0 1 t =
          ∫ t in (0 : ℝ)..1, f t := by simp [edgeTrace]
    ext i j
    fin_cases i <;> fin_cases j
    · simp [edgeTrace]
    · exact h2
    · exact (integral_edgeTrace_symm 0 1).trans (congrArg Neg.neg h2)
    · simp [edgeTrace]
  rw [nedelecInterp, h1, edgeField_unitSeg]
  ring

/-- The rotation is interpolated exactly, and `x dx` only by the second kind. -/
theorem nedelecInterp_rot : nedelecInterp (ref 2) (fun x => rotation x) = fun x => rotation x :=
  nedelecInterp_eq_self rot_mem_nedelec

theorem nedelec2Interp_xdx : nedelec2Interp (ref 2) (fun x => xdx x) = fun x => xdx x :=
  nedelec2Interp_eq_self (xdx : Plane →ₗ[ℝ] Plane →L[ℝ] ℝ).toAffineMap

theorem nedelecInterp_xdx_ne : nedelecInterp (ref 2) (fun x => xdx x) ≠ fun x => xdx x := fun h =>
  xdx_notMem_nedelec (h ▸ nedelecInterp_mem)

theorem nedelec2Interp_unitSeg (a b x : ℝ) :
    nedelec2Interp unitSeg (fun x => (a + b * x) • ContinuousLinearMap.id ℝ ℝ) x 1 =
      a + b * x := by
  let E : ℝ →ᵃ[ℝ] ℝ →L[ℝ] ℝ := (LinearMap.toSpanSingleton ℝ (ℝ →L[ℝ] ℝ)
    (b • ContinuousLinearMap.id ℝ ℝ)).toAffineMap +
      AffineMap.const ℝ ℝ (a • ContinuousLinearMap.id ℝ ℝ)
  have hE : ⇑E = fun x => (a + b * x) • ContinuousLinearMap.id ℝ ℝ := by
    ext x
    simp [E]
    ring
  rw [← hE, nedelec2Interp_eq_self, hE]
  simp

/-- **The gradients are interpolated by gradients**: the derivative of `x`, interpolation of
degree one of `x ^ 2` on the interval. -/
theorem nedelecInterp_derivative (x : ℝ) : HasFDerivAt (p1Interp unitSeg fun x : ℝ => x ^ 2)
    (nedelecInterp unitSeg (fun x => (2 * x) • ContinuousLinearMap.id ℝ ℝ) x) x :=
  nedelecInterp_gradient (fun x _ => by simpa using (hasFDerivAt_id x).pow 2) (by fun_prop) x

theorem nedelecInterp_gradient_plane (x : Plane) :
    HasFDerivAt (p1Interp (ref 2) fun x => x 0 ^ 2)
      (nedelecInterp (ref 2) (fun x => (2 * x 0) • dx 0) x) x :=
  nedelecInterp_gradient (fun x _ => hasFDerivAt_sq 0 x) (by fun_prop) x

/-- The Lipschitz constant of `2 x`. -/
theorem lipschitz_two (x y : ℝ) : ‖(2 * x) • ContinuousLinearMap.id ℝ ℝ -
    (2 * y) • ContinuousLinearMap.id ℝ ℝ‖ ≤ 2 * ‖x - y‖ := by
  rw [← sub_smul, norm_smul, ContinuousLinearMap.norm_id, mul_one, ← mul_sub, norm_mul]
  norm_num

/-- **The estimates of the errors** for `2 x` on the interval. -/
theorem nedelecInterp_error {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ‖nedelecInterp unitSeg (fun x => (2 * x) • ContinuousLinearMap.id ℝ ℝ) x -
      (2 * x) • ContinuousLinearMap.id ℝ ℝ‖ ≤
        2 * 1 ^ 2 * ∑ j, ‖(unitSeg.coord j).linear.toContinuousLinearMap‖ ∧
    ‖nedelec2Interp unitSeg (fun x => (2 * x) • ContinuousLinearMap.id ℝ ℝ) x -
      (2 * x) • ContinuousLinearMap.id ℝ ℝ‖ ≤
        2 * 2 * 1 ^ 2 * ∑ j, ‖(unitSeg.coord j).linear.toContinuousLinearMap‖ :=
  ⟨norm_nedelecInterp_sub_le (E := fun x => (2 * x) • ContinuousLinearMap.id ℝ ℝ)
      norm_unitSeg_sub_le zero_le_two (fun x _ y _ => lipschitz_two x y) (mem_unitSeg_iff.2 hx),
    norm_nedelec2Interp_sub_le (E := fun x => (2 * x) • ContinuousLinearMap.id ℝ ℝ)
      norm_unitSeg_sub_le zero_le_two (fun x _ y _ => lipschitz_two x y) (mem_unitSeg_iff.2 hx)⟩

/-- **The curls of the two interpolations** of the rotation are equal. -/
theorem curl_interp_rot (u v : Plane) :
    edgeFieldDeriv (ref 2)
        (fun i j => edgeDof (edgeTrace (ref 2) (fun x => rotation x) i j) 0) u v -
      edgeFieldDeriv (ref 2)
        (fun i j => edgeDof (edgeTrace (ref 2) (fun x => rotation x) i j) 0) v u =
    edgeFieldDeriv (ref 2) (fun i j => ∫ t in (0 : ℝ)..1,
        edgeTrace (ref 2) (fun x => rotation x) i j t) u v -
      edgeFieldDeriv (ref 2) (fun i j => ∫ t in (0 : ℝ)..1,
        edgeTrace (ref 2) (fun x => rotation x) i j t) v u :=
  curl_nedelec2Interp rotation.continuous.continuousOn u v

/-- **A constant curl is exact**: the Lipschitz constant in the estimate is zero. -/
theorem curl_nedelecInterp_const (B : Plane →L[ℝ] Plane →L[ℝ] ℝ) (u v : Plane) :
    edgeFieldDeriv (ref 2) (fun i j => ∫ t in (0 : ℝ)..1,
        edgeTrace (ref 2) (fun x => B x) i j t) u v -
      edgeFieldDeriv (ref 2) (fun i j => ∫ t in (0 : ℝ)..1,
        edgeTrace (ref 2) (fun x => B x) i j t) v u = B u v - B v u := by
  have h := abs_curl_nedelecInterp_sub_le (b := ref 2) norm_ref_sub_le (E' := fun _ => B)
    (fun _ _ => B.hasFDerivWithinAt) continuousOn_const le_rfl
    (fun _ _ _ _ _ _ => by simp) (subset_convexHull ℝ _ ⟨0, rfl⟩) u v
  simp only [zero_mul] at h
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h)

/-! ## Whitney forms -/

theorem detForm_two (a b c d : ℝ) : detForm 2 ![![a, b], ![c, d]] = a * d - b * c := by
  rw [detForm_apply, Matrix.det_fin_two_of]

theorem detForm_swap (u v : Fin 2 → ℝ) : detForm 2 ![u, v] = -detForm 2 ![v, u] := by
  rw [detForm_apply, detForm_apply, Matrix.det_fin_two, Matrix.det_fin_two]
  simp
  ring

theorem coordDeriv_plane (v : Plane) : coordDeriv (ref 2) ![1, 2] v = ![v 0, v 1] := by
  ext i
  fin_cases i <;> simp [coordDeriv]

theorem coordDeriv_unitSeg (v : ℝ) : coordDeriv unitSeg ![0, 1] v = ![-v, v] := by
  ext i
  fin_cases i <;> simp [coordDeriv]

/-- The forms of degree one: `λ_i dλ_j - λ_j dλ_i`. -/
theorem whitneyForm_one (i j : Fin 3) (x v : Plane) : whitneyForm (ref 2) ![i, j] x ![v] =
    (ref 2).coord i x * ((ref 2).coord j).linear v -
      (ref 2).coord j x * ((ref 2).coord i).linear v := by
  rw [whitneyForm_apply, Matrix.det_fin_two, Nat.factorial_one, Nat.cast_one, one_mul]
  rfl

/-- The forms of degree two. -/
theorem whitneyForm_two (i j k : Fin 3) (x u v : Plane) :
    whitneyForm (ref 2) ![i, j, k] x ![u, v] = 2 *
      ((ref 2).coord i x * ((ref 2).coord j).linear u * ((ref 2).coord k).linear v -
        (ref 2).coord i x * ((ref 2).coord k).linear u * ((ref 2).coord j).linear v -
        (ref 2).coord j x * ((ref 2).coord i).linear u * ((ref 2).coord k).linear v +
        (ref 2).coord j x * ((ref 2).coord k).linear u * ((ref 2).coord i).linear v +
        (ref 2).coord k x * ((ref 2).coord i).linear u * ((ref 2).coord j).linear v -
        (ref 2).coord k x * ((ref 2).coord j).linear u * ((ref 2).coord i).linear v) := by
  rw [whitneyForm_apply, Matrix.det_fin_three, Nat.factorial_two, Nat.cast_ofNat]
  rfl

/-- **The Whitney form of the hypotenuse is the rotation.** -/
theorem whitneyForm_edge (x v : Plane) : whitneyForm (ref 2) ![1, 2] x ![v] = rotation x v := by
  rw [whitneyForm_one, rot_apply]
  simp

/-- In degree zero these are the barycentric coordinates. -/
theorem whitneyForm_vertex (i : Fin 3) (x : Plane) :
    whitneyForm (ref 2) ![i] x ![] = (ref 2).coord i x := by
  rw [whitneyForm_apply, Matrix.det_fin_one, Nat.factorial_zero, Nat.cast_one, one_mul]
  rfl

/-- The form of the whole triangle has integral one: twice the determinant. -/
theorem whitneyForm_triangle (x u v : Plane) :
    whitneyForm (ref 2) ![0, 1, 2] x ![u, v] = 2 * (u 0 * v 1 - u 1 * v 0) := by
  rw [whitneyForm_two]
  simp [Fin.sum_univ_two]
  ring

/-- **The integrals on the edges** are the Kronecker symbol. -/
theorem formIntegral_edges :
    formIntegral (ref 2 ∘ ![1, 2]) (whitneyForm (ref 2) ![1, 2]) = 1 ∧
      formIntegral (ref 2 ∘ ![2, 1]) (whitneyForm (ref 2) ![1, 2]) = -1 ∧
      formIntegral (ref 2 ∘ ![0, 1]) (whitneyForm (ref 2) ![1, 2]) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [formIntegral_whitneyForm, Matrix.det_fin_two] <;> simp

/-- The derivative of the rotation. -/
theorem whitneyFormDeriv_edge (x v : Plane) :
    whitneyFormDeriv (ref 2) ![1, 2] x ![v] = rotation x v := by
  have h : whitneyFormDeriv (ref 2) ![1, 2] x = (1 ! : ℝ) •
      ((detForm 2).compContinuousLinearMap (coordDeriv (ref 2) ![1, 2])).curryLeft x := rfl
  have h1 : whitneyFormDeriv (ref 2) ![1, 2] x ![v] = (1 ! : ℝ) *
      detForm 2 fun i => coordDeriv (ref 2) ![1, 2] (![x, v] i) := by
    rw [h]
    rfl
  rw [h1, detForm_apply, Matrix.det_fin_two, rot_apply, Nat.factorial_one, Nat.cast_one, one_mul]
  simp [coordDeriv_plane]

/-- **The exterior derivative of the rotation** is the form of the triangle. -/
theorem extDeriv_rotation (x u v : Plane) :
    extDeriv (whitneyForm (ref 2) ![1, 2]) x ![u, v] = 2 * (u 0 * v 1 - u 1 * v 0) := by
  rw [extDeriv_whitneyForm, Fin.sum_univ_three]
  have h (j : Fin 3) : whitneyForm (ref 2) (Fin.cons j ![1, 2] : Fin 3 → Fin 3) x ![u, v] =
      whitneyForm (ref 2) ![j, 1, 2] x ![u, v] := rfl
  change whitneyForm (ref 2) (Fin.cons 0 ![1, 2] : Fin 3 → Fin 3) x ![u, v] +
    whitneyForm (ref 2) (Fin.cons 1 ![1, 2] : Fin 3 → Fin 3) x ![u, v] +
    whitneyForm (ref 2) (Fin.cons 2 ![1, 2] : Fin 3 → Fin 3) x ![u, v] = _
  rw [h, h, h, whitneyForm_triangle, whitneyForm_two, whitneyForm_two]
  ring

/-- The sum of the coordinates, with the definition of the field. -/
theorem whitneyField_const (x : Plane) :
    whitneyField (k := 0) (ref 2) (fun _ => 1) x ![] = 1 := by
  have h (σ : Fin 1 → Fin 3) : whitneyForm (ref 2) σ x ![] = (ref 2).coord (σ 0) x := by
    rw [whitneyForm_apply, Matrix.det_fin_one, Nat.factorial_zero, Nat.cast_one, one_mul]
    rfl
  have h1 : whitneyField (k := 0) (ref 2) (fun _ => 1) x ![] =
      (1 ! : ℝ)⁻¹ * ∑ σ : Fin 1 → Fin 3, 1 * whitneyForm (ref 2) σ x ![] := by
    simp [whitneyField]
  rw [h1, Nat.factorial_one, Nat.cast_one, inv_one, one_mul]
  simp only [one_mul, h]
  exact (Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 3)) _ _ fun _ => rfl).trans
    ((ref 2).sum_coord_apply_eq_one x)

/-- **Unisolvence** of the forms of degree one. -/
theorem whitney_unisolvent {ω : Plane → Plane [⋀^Fin 1]→L[ℝ] ℝ} (hω : ω ∈ whitneySpace (ref 2) 1)
    (h : ∀ σ : Fin 2 → Fin 3, formIntegral (ref 2 ∘ σ) ω = 0) : ω = 0 :=
  (existsUnique_whitneyForm (b := ref 2) (c := fun _ : Fin 2 → Fin 3 => (0 : ℝ))
    fun _ _ => (smul_zero _).symm).unique ⟨hω, h⟩
      ⟨Submodule.zero_mem _, fun σ => by simp [formIntegral, simplexAverage]⟩

theorem whitneySpace_edge : whitneyForm (ref 2) ![1, 2] ∈ whitneySpace (ref 2) 1 :=
  Submodule.subset_span ⟨_, rfl⟩

/-- **The constants and the contractions of the constants**: the forms of degree two on a triangle
are constant. -/
theorem whitneySpace_top {ω : Plane → Plane [⋀^Fin 2]→L[ℝ] ℝ} (hω : ω ∈ whitneySpace (ref 2) 2)
    (x y : Plane) : ω x = ω y := by
  obtain ⟨α, β, rfl⟩ := mem_whitneySpace_iff.1 hω
  have h : β = 0 := by
    ext v
    exact β.toAlternatingMap.map_linearDependent v fun h => by
      have h1 := h.fintype_card_le_finrank
      simp at h1
  simp [h]

theorem mem_whitneySpace_const (α : Plane [⋀^Fin 1]→L[ℝ] ℝ) :
    (fun _ => α) ∈ whitneySpace (ref 2) 1 :=
  mem_whitneySpace_iff.2 ⟨α, 0, by ext; simp⟩

theorem whitneyInterp_edge :
    whitneyInterp (ref 2) (whitneyForm (ref 2) ![1, 2]) = whitneyForm (ref 2) ![1, 2] :=
  whitneyInterp_eq_self whitneySpace_edge

/-- The integrals on the edges are preserved. -/
theorem whitneyInterp_integral (ω : Plane → Plane [⋀^Fin 1]→L[ℝ] ℝ) :
    formIntegral (ref 2 ∘ ![1, 2]) (whitneyInterp (ref 2) ω) =
      formIntegral (ref 2 ∘ ![1, 2]) ω := formIntegral_whitneyInterp ω _

/-- **The interpolation commutes with the exterior derivative**, for the forms with constant
coefficients. -/
theorem extDeriv_whitneyInterp_const (α : Plane [⋀^Fin 1]→L[ℝ] ℝ) :
    extDeriv (whitneyInterp (ref 2) fun _ => α) = 0 := by
  have h := extDeriv_whitneyInterp (b := ref 2) (ω := fun _ => α) (ω' := fun _ => 0)
    (fun x _ => hasFDerivWithinAt_const α x _) continuousOn_const
  rw [h]
  ext x v
  simp [whitneyInterp, whitneyField, formIntegral, simplexAverage,
    ContinuousAlternatingMap.alternatizeUncurryFin_apply]

/-- The derivative of a form of the space is in the next one. -/
theorem extDeriv_mem_example :
    extDeriv (whitneyForm (ref 2) ![1, 2]) ∈ whitneySpace (ref 2) 2 :=
  extDeriv_mem_whitneySpace whitneySpace_edge

/-- **The norm of the interpolation** of a form with norm at most one. -/
theorem norm_whitneyInterp_example {ω : ℝ → ℝ [⋀^Fin 1]→L[ℝ] ℝ}
    (h : ∀ x ∈ convexHull ℝ (Set.range unitSeg), ‖ω x‖ ≤ 1) :
    ‖whitneyInterp unitSeg ω (1 / 2)‖ ≤
      1 * (1 * ∑ i, ‖(unitSeg.coord i).linear.toContinuousLinearMap‖) ^ 1 :=
  norm_whitneyInterp_le norm_unitSeg_sub_le h (mem_unitSeg_iff.2 ⟨by norm_num, by norm_num⟩)

/-- **The constant forms have no interpolation error**: the estimate with `L = 0`. -/
theorem whitneyInterp_const (α : Plane [⋀^Fin 1]→L[ℝ] ℝ) :
    whitneyInterp (ref 2) (fun _ => α) 0 = α := by
  have h := norm_whitneyInterp_sub_le (b := ref 2) norm_ref_sub_le (ω := fun _ => α) le_rfl
    (fun _ _ _ _ => by simp) (subset_convexHull ℝ _ ⟨0, rfl⟩)
  simp only [zero_mul] at h
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h)

/-- The same for the derivative of a linear form. -/
theorem extDeriv_whitneyInterp_linear (B : Plane →L[ℝ] Plane [⋀^Fin 1]→L[ℝ] ℝ) :
    extDeriv (whitneyInterp (ref 2) fun x => B x) 0 =
      ContinuousAlternatingMap.alternatizeUncurryFin B := by
  have h := norm_extDeriv_whitneyInterp_sub_le (b := ref 2) norm_ref_sub_le (ω := fun x => B x)
    (ω' := fun _ => B) (fun _ _ => B.hasFDerivWithinAt) continuousOn_const le_rfl
    (fun _ _ _ _ => by simp) (subset_convexHull ℝ _ ⟨0, rfl⟩)
  simp only [zero_mul] at h
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h)

/-- On the interval Whitney forms of degree one are the Nédélec elements. -/
theorem whitneyInterp_unitSeg (f : ℝ → ℝ) (hf : Continuous f) (x : ℝ) :
    whitneyInterp unitSeg (fun y => ContinuousAlternatingMap.ofSubsingleton ℝ ℝ ℝ (0 : Fin 1)
      (f y • ContinuousLinearMap.id ℝ ℝ)) x ![1] = ∫ t in (0 : ℝ)..1, f t := by
  rw [whitneyInterp_ofSubsingleton (E := fun y => f y • ContinuousLinearMap.id ℝ ℝ)
    (by fun_prop)]
  exact nedelecInterp_unitSeg f x

end NumericalAnalysis.Test
