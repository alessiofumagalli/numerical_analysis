/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FiniteElement.CrouzeixRaviart
public import NumericalAnalysis.FiniteElement.RaviartThomas
public import NumericalAnalysis.FiniteElement.RaviartThomasBox
public import NumericalAnalysisTest.Mesh
public import NumericalAnalysisTest.Traces

/-!
# Crouzeix-Raviart, Raviart-Thomas and BDM elements with exact numbers

The elements whose degrees of freedom are on the faces. On the unit interval the faces are points,
so the interpolations are the one of degree one; on the reference triangle the averages are known.
-/

@[expose] public section

open Finset MeasureTheory
open scoped Nat InnerProductSpace

namespace NumericalAnalysis.Test

attribute [-simp] AffineBasis.linear_eq_sumCoords

/-! ## Crouzeix-Raviart -/

/-- In dimension one the face opposite to `0` is the point `1`. -/
theorem faceAverage_unitSeg (f : ℝ → ℝ) : faceAverage unitSeg f 0 = f 1 ∧
    faceAverage unitSeg f 1 = f 0 := by
  constructor
  · rw [faceAverage, simplexAverage_congr (g := fun _ => f 1) fun x hx => ?_, simplexAverage_const]
    have h := coord_eq_zero_of_mem_face unitSeg hx
    rw [coord_unitSeg_zero] at h
    rw [show x = 1 by linarith]
  · rw [faceAverage, simplexAverage_congr (g := fun _ => f 0) fun x hx => ?_, simplexAverage_const]
    have h := coord_eq_zero_of_mem_face unitSeg hx
    rw [coord_unitSeg_one] at h
    rw [h]

/-- The average of an affine function on an edge is its value in the midpoint. -/
theorem faceAverage_plane : faceAverage (ref 2) (fun x => x 0) 0 = 1 / 2 := by
  have h := faceAverage_affine (b := ref 2) ((ref 2).coord 1) 0
  rw [show ⇑((ref 2).coord 1) = fun x => x 0 from funext coord_ref_one] at h
  rw [h]
  simp [Fin.sum_univ_succ]
  norm_num

theorem crAffine_unitSeg (a b x : ℝ) : crAffine unitSeg ![a, b] x = x * a + (1 - x) * b := by
  simp [crAffine_apply, Fin.sum_univ_two]

/-- The basis function of the hypotenuse is `-1` in the opposite vertex. -/
theorem crAffine_plane (x : Plane) :
    crAffine (ref 2) ![(1 : ℝ), 0, 0] x = 2 * (x 0 + x 1) - 1 := by
  simp [crAffine_apply, Fin.sum_univ_three, Fin.sum_univ_two]
  ring

/-- **The interpolation on the interval** is the one of degree one. -/
theorem crInterp_unitSeg (f : ℝ → ℝ) (x : ℝ) : crInterp unitSeg f x = x * f 1 + (1 - x) * f 0 := by
  rw [crInterp, show faceAverage unitSeg f = ![f 1, f 0] by
    ext i
    fin_cases i
    exacts [(faceAverage_unitSeg f).1, (faceAverage_unitSeg f).2], crAffine_unitSeg]

/-- **The gradient of the interpolation is the average of the gradient**: `2 / 3` for `x ^ 2`. -/
theorem crInterp_gradient :
    (crInterp (ref 2) fun x => x 0 ^ 2).linear (EuclideanSpace.single 0 1) = 2 / 3 := by
  have h1 := average_quadratic 0 2 0 0 0 0
  simp only [zero_mul, add_zero, zero_add] at h1
  rw [crInterp_linear (fun x _ => (hasFDerivAt_sq 0 x).hasFDerivWithinAt) (by fun_prop),
    simplexAverage_congr (g := fun x => 2 * x 0) fun x _ => by simp, h1]
  norm_num

/-- The energy does not grow: `4 / 9 ≤ 2 / 3`. -/
theorem crInterp_energy : (2 / 3 : ℝ) ^ 2 ≤ 4 * (1 / 6) := by
  have h1 := average_quadratic 0 0 0 4 0 0
  simp only [zero_mul, add_zero, zero_add] at h1
  have h := crInterp_norm_sq_le (b := ref 2) (fun x _ => (hasFDerivAt_sq 0 x).hasFDerivWithinAt)
    (by fun_prop) (EuclideanSpace.single 0 1)
  rw [crInterp_gradient, simplexAverage_congr (g := fun x => 4 * x 0 ^ 2) fun x _ => ?_, h1] at h
  · rw [Real.norm_eq_abs, sq_abs] at h
    linarith
  · rw [Real.norm_eq_abs, sq_abs]
    simp
    ring

/-- **The estimates of the errors** for `x ^ 2` on the interval: `1 / 4 ≤ 1` and `1 ≤ 2`. -/
theorem crInterp_error :
    ‖crInterp unitSeg (fun x : ℝ => x ^ 2) (1 / 2) - (1 / 2 : ℝ) ^ 2‖ = 1 / 4 ∧
    ‖crInterp unitSeg (fun x : ℝ => x ^ 2) (1 / 2) - (1 / 2 : ℝ) ^ 2‖ ≤
      (2 * (0 : ℕ) + 1) * (2 / 2 * 1 ^ 2) := by
  refine ⟨by rw [crInterp_unitSeg]; norm_num, ?_⟩
  refine norm_crInterp_sub_le (u' := fun x => (2 * x) • ContinuousLinearMap.id ℝ ℝ) zero_le_two
    (fun x _ => ?_) (fun x _ y _ => ?_) norm_unitSeg_sub_le
    (mem_unitSeg_iff.2 ⟨by norm_num, by norm_num⟩)
  · simpa using (hasFDerivAt_id x).pow 2
  · rw [← sub_smul, norm_smul, ContinuousLinearMap.norm_id, mul_one, ← mul_sub, norm_mul]
    norm_num

theorem crInterp_linear_error :
    ‖(crInterp unitSeg fun x : ℝ => x ^ 2).linear 1 -
      ((2 * 0 : ℝ) • ContinuousLinearMap.id ℝ ℝ) 1‖ ≤ 2 * 1 * ‖(1 : ℝ)‖ := by
  refine norm_crInterp_linear_sub_le (u' := fun x => (2 * x) • ContinuousLinearMap.id ℝ ℝ)
    zero_le_two (fun x _ => ?_) (by fun_prop) (fun x _ y _ => ?_) norm_unitSeg_sub_le
    (mem_unitSeg_iff.2 ⟨le_rfl, zero_le_one⟩) 1
  · simpa using ((hasFDerivAt_id x).pow 2).hasFDerivWithinAt
  · rw [← sub_smul, norm_smul, ContinuousLinearMap.norm_id, mul_one, ← mul_sub, norm_mul]
    norm_num

/-- **Unisolvence**: an affine function with average zero on the three edges is zero. -/
theorem cr_unisolvent (g : Plane →ᵃ[ℝ] ℝ) (h : ∀ i, faceAverage (ref 2) g i = 0) : g = 0 :=
  (existsUnique_cr (ref 2) fun _ => (0 : ℝ)).unique h fun i => by
    rw [faceAverage_affine]
    simp

/-- The values at the midpoints determine the function, here `1 - 2 x`. -/
theorem cr_eq_of_averages (g : Plane →ᵃ[ℝ] ℝ)
    (h : ∀ i, faceAverage (ref 2) g i = ![0, 1, 0] i) (x : Plane) : g x = 1 - 2 * x 0 := by
  rw [(existsUnique_cr (ref 2) ![(0 : ℝ), 1, 0]).unique h fun i => faceAverage_crAffine _ i,
    crAffine_apply]
  simp [Fin.sum_univ_three]
  norm_num

/-- **A family that is not continuous**: on the common edge of two triangles the averages are equal,
the values are not. -/
theorem isCRFamily_jump : IsCRFamily (twoMesh (ref 2)) ∅
    (fun K => if K then crAffine (mirror (ref 2)) ![(0 : ℝ), 1, 0] else 0) ∧
      crAffine (mirror (ref 2)) ![(0 : ℝ), 1, 0] (ref 2 1) = -1 := by
  have h0 (K : Bool) : faceAverage (twoMesh (ref 2) K)
      (if K then crAffine (mirror (ref 2)) ![(0 : ℝ), 1, 0] else 0 : Plane →ᵃ[ℝ] ℝ) 0 = 0 := by
    cases K
    · exact simplexAverage_const _ (0 : ℝ)
    · simpa [twoMesh] using faceAverage_crAffine (b := mirror (ref 2)) ![(0 : ℝ), 1, 0] 0
  refine ⟨⟨fun K L i j h => ?_, fun _ _ h => absurd h (Set.notMem_empty _)⟩, ?_⟩
  · by_cases hKL : K = L
    · subst hKL
      rw [eq_of_meshFace_eq (ref 2) h]
    · obtain rfl := eq_zero_of_meshFace_eq (ref 2) hKL h
      obtain rfl := eq_zero_of_meshFace_eq (ref 2) (Ne.symm hKL) h.symm
      rw [h0, h0]
  · rw [← mirror_of_ne (ref 2) (i := 1) (by decide), crAffine_apply]
    simp [Fin.sum_univ_three, -ref_one]

/-- The interpolations of a function form a family, on any mesh. -/
theorem isCRFamily_interp (u : Plane → ℝ) :
    IsCRFamily (twoMesh (ref 2)) ∅ fun K => crInterp (twoMesh (ref 2) K) u :=
  isCRFamily_crInterp fun _ h => absurd h (Set.notMem_empty _)

/-- **The inf-sup condition on one triangle** with the constant `√2`, attained by the identity. -/
theorem cr_infsup_triangle : ∃ g : Unit → Plane →ᵃ[ℝ] Plane,
    IsCRFamily (fun _ => ref 2) ∅ g ∧ (∀ K, LinearMap.trace ℝ Plane (g K).linear = 2) ∧
      √2 ^ 2 * ∑ _ : Unit, 1 * ∑ k, ‖(g ()).linear (EuclideanSpace.basisFun (Fin 2) ℝ k)‖ ^ 2 ≤
        ∑ _ : Unit, 1 * (2 : ℝ) ^ 2 := by
  have h1 : LinearMap.trace ℝ Plane (ContinuousLinearMap.id ℝ Plane) = 2 := divergence_identity.1 ▸
    (simplexAverage_const (ref 2) _).symm
  refine cr_inf_sup (𝒯 := Unit) (ω := fun _ => 1) (u := fun x => x) (u' := fun _ _ => .id ℝ _)
    (q := fun _ => 2) (fun _ => zero_le_one) _ (fun _ h => absurd h (Set.notMem_empty _))
    (fun _ x _ => hasFDerivWithinAt_id x _) (fun _ => continuousOn_const)
    (fun _ => by rw [h1, simplexAverage_const]) ?_
  simp [simplexAverage_const]
  norm_num

/-- **The divergence of the interpolation** is the average of the divergence. -/
theorem cr_fortin_triangle :
    LinearMap.trace ℝ Plane (crInterp (ref 2) fun x : Plane => diag 3 4 x).linear = 7 := by
  rw [trace_crInterp (u' := fun _ => diag 3 4) (fun x _ => (diag 3 4).hasFDerivWithinAt)
    continuousOn_const, trace_diag, simplexAverage_const]
  norm_num

/-! ## Raviart-Thomas -/

theorem mem_rt0_example : (fun x : Plane => !₂[1, 2] + (3 : ℝ) • x) ∈ rt0 Plane := ⟨_, _, rfl⟩

/-- **Not all the linear fields** are in the space: `(x, 0)` is not. -/
theorem diag_notMem_rt0 : (fun x : Plane => diag 1 0 x) ∉ rt0 Plane := by
  rintro ⟨a, c, h⟩
  have k (x : Plane) (i : Fin 2) : diag 1 0 x i = a i + c * x i :=
    congrFun (congrArg _ (congrFun h x)) i
  have h1 := k 0 0
  have h2 := k 0 1
  have h3 := k (!₂[1, 1]) 0
  have h4 := k (!₂[1, 1]) 1
  simp at h1 h2 h3 h4
  linarith

theorem rt0Field_unitSeg (s t x : ℝ) : rt0Field unitSeg ![s, t] x = s * x + t * (x - 1) := by
  simp [rt0Field, Fin.sum_univ_two]

theorem rt0Field_plane (x : Plane) : rt0Field (ref 2) ![1, 0, 0] x = x := by
  simp [rt0Field, Fin.sum_univ_three]

/-- **The flux of a basis function** on the hypotenuse is constant. -/
theorem rt0_flux (x : Plane) (hx : x 0 + x 1 = 1) :
    -((ref 2).coord 0).linear (rt0Field (ref 2) ![1, 0, 0] x) = 1 := by
  rw [rt0Field_plane, linear_coord_ref_zero, Fin.sum_univ_two, hx, neg_neg]

/-- **Unisolvence**: with zero fluxes the field is zero. -/
theorem rt0_unisolvent {v : Plane → Plane} (hv : v ∈ rt0 Plane)
    (h : ∀ i y, (ref 2).coord i y = 0 → -((ref 2).coord i).linear (v y) = 0) : v = 0 :=
  (existsUnique_rt0 (ref 2) fun _ => 0).unique ⟨hv, h⟩
    ⟨Submodule.zero_mem _, fun i y _ => by simp⟩

theorem rt0_eq_identity {v : Plane → Plane} (hv : v ∈ rt0 Plane)
    (h : ∀ i y, (ref 2).coord i y = 0 → -((ref 2).coord i).linear (v y) = ![1, 0, 0] i) :
    v = fun x => x := by
  have h1 := (existsUnique_rt0 (ref 2) ![1, 0, 0]).unique ⟨hv, h⟩
    ⟨rt0Field_mem _ _, fun i y hy => rt0_normal_eq _ hy⟩
  rw [h1]
  exact funext rt0Field_plane

/-- The divergence of a basis function. -/
theorem divergence_rt0 (s : Fin 3 → ℝ) (x : Plane) :
    LinearMap.trace ℝ Plane (fderiv ℝ (rt0Field (ref 2) s) x) = 2 * (s 0 + s 1 + s 2) := by
  rw [trace_fderiv_rt0Field, Fin.sum_univ_three]
  simp

/-- **The unit masses of the endpoints** are the measures of the faces of the interval. -/
theorem isFaceMeasure_dirac (i : Fin 2) : IsFaceMeasure unitSeg i (![.dirac 1, .dirac 0] i) where
  prob := by fin_cases i <;> exact Measure.dirac.isProbabilityMeasure
  mem := by
    fin_cases i
    · refine (ae_dirac_iff ?_).2 ⟨mem_unitSeg_iff.2 ⟨zero_le_one, le_rfl⟩, by simp⟩
      exact ((Set.finite_range unitSeg).isClosed_convexHull ℝ |>.inter
        (isClosed_eq (AffineMap.continuous_of_finiteDimensional _) continuous_const)).measurableSet
    · refine (ae_dirac_iff ?_).2 ⟨mem_unitSeg_iff.2 ⟨le_rfl, zero_le_one⟩, by simp⟩
      exact ((Set.finite_range unitSeg).isClosed_convexHull ℝ |>.inter
        (isClosed_eq (AffineMap.continuous_of_finiteDimensional _) continuous_const)).measurableSet
  moment j k hj hk := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hj hk ⊢ <;> norm_num

/-- The measures of the edges of the triangle. -/
theorem isFaceMeasure_plane (i : Fin 3) :
    IsFaceMeasure (ref 2) i (simplexMeasure (ref 2 ∘ i.succAbove)) :=
  isFaceMeasure_simplexMeasure (ref 2) i

theorem rt0Dof_unitSeg (v : ℝ → ℝ) :
    rt0Dof unitSeg ![.dirac 1, .dirac 0] v = ![v 1, -v 0] := by
  ext i
  fin_cases i <;> simp [rt0Dof]

/-- **On the interval the interpolation is the one of degree one.** -/
theorem rt0Interp_unitSeg (v : ℝ → ℝ) (x : ℝ) :
    rt0Interp unitSeg ![.dirac 1, .dirac 0] v x = (1 - x) * v 0 + x * v 1 := by
  rw [rt0Interp, rt0Dof_unitSeg, rt0Field_unitSeg]
  ring

/-- The estimate for `x ^ 2`: `1 / 4 ≤ 4`. -/
theorem rt0Interp_error :
    ‖rt0Interp unitSeg ![.dirac 1, .dirac 0] (fun x : ℝ => x ^ 2) (1 / 2) - (1 / 2 : ℝ) ^ 2‖ =
      1 / 4 ∧
    ‖rt0Interp unitSeg ![.dirac 1, .dirac 0] (fun x : ℝ => x ^ 2) (1 / 2) - (1 / 2 : ℝ) ^ 2‖ ≤
      2 * 1 ^ 2 * ∑ i, ‖(unitSeg.coord i).linear.toContinuousLinearMap‖ := by
  refine ⟨by rw [rt0Interp_unitSeg]; norm_num, ?_⟩
  refine norm_rt0Interp_sub_le (v := fun x : ℝ => x ^ 2) isFaceMeasure_dirac norm_unitSeg_sub_le
    zero_le_two (fun x hx y hy => ?_) (mem_unitSeg_iff.2 ⟨by norm_num, by norm_num⟩)
  rw [mem_unitSeg_iff] at hx hy
  rw [show x ^ 2 - y ^ 2 = (x + y) * (x - y) by ring, norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

/-- The fields of the space are interpolated exactly. -/
theorem rt0Interp_plane :
    rt0Interp (ref 2) (fun i => simplexMeasure (ref 2 ∘ i.succAbove))
      (fun x : Plane => !₂[1, 2] + (3 : ℝ) • x) = fun x => !₂[1, 2] + (3 : ℝ) • x :=
  rt0Interp_eq_self isFaceMeasure_plane mem_rt0_example

/-- **The divergence of the interpolation** of `(3 x, 4 y)`. -/
theorem divergence_rt0Interp (x : Plane) : LinearMap.trace ℝ Plane (fderiv ℝ (rt0Interp (ref 2)
    (fun i => simplexMeasure (ref 2 ∘ i.succAbove)) fun x => diag 3 4 x) x) = 7 := by
  rw [trace_fderiv_rt0Interp_eq_average (ref 2) (v' := fun _ => diag 3 4)
    (fun x _ => (diag 3 4).hasFDerivWithinAt) continuousOn_const, trace_diag, simplexAverage_const]
  norm_num

/-! ## BDM -/

theorem bdm1Field_unitSeg (s t x : ℝ) :
    bdm1Field unitSeg ![![0, s], ![t, 0]] x = x * s - (1 - x) * t := by
  simp [bdm1Field, Fin.sum_univ_two]
  ring

/-- The values at the vertices of the triangle, from the fluxes of the two edges. -/
theorem bdm1Field_origin (τ : Fin 3 → Fin 3 → ℝ) :
    bdm1Field (ref 2) τ 0 = !₂[-τ 1 0, -τ 2 0] := by
  have h := bdm1Field_vertex (b := ref 2) τ 0
  rw [ref_zero] at h
  rw [h]
  ext i
  fin_cases i <;> simp [Fin.sum_univ_three]

/-- **Unisolvence**: an affine field whose normal components at the vertices of the edges are zero
is zero. -/
theorem bdm1_unisolvent (v : Plane →ᵃ[ℝ] Plane)
    (h : ∀ i j, i ≠ j → -((ref 2).coord i).linear (v (ref 2 j)) = 0) : v = 0 :=
  (existsUnique_bdm1 (ref 2) fun _ _ => 0).unique h fun i j _ => by simp

/-- With the edges of the interval: the affine function with values `2` and `5`. -/
theorem bdm1_unitSeg (v : ℝ →ᵃ[ℝ] ℝ)
    (h : ∀ i j, i ≠ j → -(unitSeg.coord i).linear (v (unitSeg j)) = ![![0, 5], ![-2, 0]] i j) :
    v 0 = 2 ∧ v 1 = 5 := by
  have h1 := h 0 1 (by decide)
  have h2 := h 1 0 (by decide)
  constructor
  · simpa using congrArg Neg.neg h2
  · simpa using h1

theorem divergence_bdm1 (τ : Fin 3 → Fin 3 → ℝ) (x : Plane) :
    LinearMap.trace ℝ Plane (fderiv ℝ (bdm1Field (ref 2) τ) x) =
      (τ 0 1 + τ 0 2) + (τ 1 0 + τ 1 2) + (τ 2 0 + τ 2 1) := by
  have h0 : univ.erase (0 : Fin 3) = {1, 2} := by decide
  have h1 : univ.erase (1 : Fin 3) = {0, 2} := by decide
  have h2 : univ.erase (2 : Fin 3) = {0, 1} := by decide
  rw [trace_fderiv_bdm1Field, Fin.sum_univ_three, h0, h1, h2]
  simp

/-- The moments on the endpoints are the values. -/
theorem bdm1Dof_unitSeg (v : ℝ → ℝ) :
    bdm1Dof unitSeg ![.dirac 1, .dirac 0] v 0 1 = v 1 ∧
      bdm1Dof unitSeg ![.dirac 1, .dirac 0] v 1 0 = -v 0 := by
  constructor <;> norm_num [bdm1Dof]

/-- **All the linear fields are interpolated exactly**, `(x, 0)` included. -/
theorem bdm1Interp_plane :
    bdm1Interp (ref 2) (fun i => simplexMeasure (ref 2 ∘ i.succAbove))
      (fun x : Plane => diag 1 0 x) = fun x => diag 1 0 x :=
  bdm1Interp_eq_self isFaceMeasure_plane (diag 1 0 : Plane →ₗ[ℝ] Plane).toAffineMap

/-- The estimate of second order for `x ^ 2` on the interval. -/
theorem bdm1Interp_error :
    ‖bdm1Interp unitSeg ![.dirac 1, .dirac 0] (fun x : ℝ => x ^ 2) (1 / 2) - (1 / 2 : ℝ) ^ 2‖ ≤
      (Fintype.card (Fin 2) - 1) ^ 2 * (2 / 2) * 1 ^ 3 *
        ∑ i, ‖(unitSeg.coord i).linear.toContinuousLinearMap‖ := by
  refine norm_bdm1Interp_sub_le (v := fun x : ℝ => x ^ 2)
    (v' := fun x => (2 * x) • ContinuousLinearMap.id ℝ ℝ) isFaceMeasure_dirac norm_unitSeg_sub_le
    zero_le_two (fun x _ => ?_) (fun x _ y _ => ?_)
    (mem_unitSeg_iff.2 ⟨by norm_num, by norm_num⟩)
  · simpa using (hasFDerivAt_id x).pow 2
  · rw [← sub_smul, norm_smul, ContinuousLinearMap.norm_id, mul_one, ← mul_sub, norm_mul]
    norm_num

/-- **Conservation**: the integral of the divergence is the one of the field, for both spaces. -/
theorem conservation_plane (a b : ℝ) :
    (∫ x in convexHull ℝ (Set.range (ref 2)), LinearMap.trace ℝ Plane (fderiv ℝ (rt0Interp (ref 2)
      (fun i => simplexMeasure (ref 2 ∘ i.succAbove)) fun x => diag a b x) x) =
        ∫ _ in convexHull ℝ (Set.range (ref 2)), (a + b)) ∧
    ∫ x in convexHull ℝ (Set.range (ref 2)), LinearMap.trace ℝ Plane (fderiv ℝ (bdm1Interp (ref 2)
      (fun i => simplexMeasure (ref 2 ∘ i.succAbove)) fun x => diag a b x) x) =
        ∫ _ in convexHull ℝ (Set.range (ref 2)), (a + b) := by
  have h := integral_trace_fderiv_interp (ref 2) volume (v := fun x => diag a b x)
    (v' := fun _ => diag a b) (fun x _ => (diag a b).hasFDerivWithinAt) continuousOn_const
  simpa only [trace_diag] using h

/-! ## Boxes -/

theorem boxRT0_unit (m p x : Fin 2 → ℝ) (k : Fin 2) :
    boxRT0 0 1 m p k x = (1 - x k) * m k + x k * p k := by
  simp [boxRT0]

/-- A rectangle with sides `2` and `3`: the value in the centre is the mean of the fluxes. -/
theorem boxRT0_centre (m p : Fin 2 → ℝ) (k : Fin 2) :
    boxRT0 0 ![2, 3] m p k ![1, 3 / 2] = (m k + p k) / 2 := by
  fin_cases k <;> simp [boxRT0] <;> ring

/-- **Unisolvence** on the unit square. -/
theorem boxRT0_unisolvent {v : Fin 2 → (Fin 2 → ℝ) → ℝ} (hv : ∀ k, ∃ α β, ∀ x, v k x = α + β * x k)
    (h : ∀ k x, (x k = 0 → v k x = 0) ∧ (x k = 1 → v k x = 0)) : v = 0 :=
  (existsUnique_boxRT0 (a := 0) (b := 1) (fun _ => one_pos) 0 0).unique ⟨hv, h⟩
    ⟨fun _ => ⟨0, 0, by simp⟩, by simp⟩

theorem boxRT0_exists : ∃! v : Fin 1 → (Fin 1 → ℝ) → ℝ, (∀ k, ∃ α β, ∀ x, v k x = α + β * x k) ∧
    ∀ k x, (x k = 0 → v k x = 3) ∧ (x k = 2 → v k x = 7) :=
  existsUnique_boxRT0 (a := 0) (b := fun _ => 2) (fun _ => two_pos) (fun _ => 3) fun _ => 7

theorem volume_box {n : ℕ} {a b : Fin n → ℝ} (h : a ≤ b) :
    volume.real (Set.Icc a b) = ∏ i, (b i - a i) := Real.volume_Icc_pi_toReal h

/-- The mean of a constant, and of a function that is constant on the face. -/
theorem faceMean_const (c : ℝ) : faceMean (0 : Fin 2 → ℝ) 1 0 1 (fun x => c * x 0) = c := by
  simp [faceMean, volume_box]

theorem faceMean_rectangle (c : ℝ) :
    faceMean (0 : Fin 2 → ℝ) ![2, 3] 1 3 (fun x => c * x 1) = 3 * c := by
  have h : (0 : Fin 1 → ℝ) ≤ ![2, 3] ∘ Fin.succAbove 1 := fun i => by
    fin_cases i
    exact zero_le_two
  have h1 := volume_box h
  simp only [faceMean, Fin.insertNth_apply_same, setIntegral_const, smul_eq_mul]
  rw [show (0 : Fin 2 → ℝ) ∘ Fin.succAbove 1 = 0 from rfl, h1]
  simp
  ring

/-- The interpolation of `(x, 0)` on the unit square is exact in the first component. -/
theorem boxRT0Interp_coe (x : Fin 2 → ℝ) :
    boxRT0Interp (0 : Fin 2 → ℝ) 1 (fun k x => if k = 0 then x 0 else 0) 0 x = x 0 := by
  have h0 := faceMean_const 1
  simp only [one_mul] at h0
  have h1 : faceMean (0 : Fin 2 → ℝ) 1 0 0 (fun x => x 0) = 0 := by simp [faceMean]
  rw [boxRT0Interp, boxRT0_unit]
  simp [h0, h1]

/-- **The divergence of the interpolation** of `(x, y)` on the unit square is `2`. -/
theorem divergence_boxRT0 (x : Fin 2 → ℝ) :
    ∑ k, fderiv ℝ (boxRT0Interp (0 : Fin 2 → ℝ) 1 (fun k x => x k) k) x (Pi.single k 1) = 2 := by
  have h := integral_divergence_boxRT0 (a := (0 : Fin 2 → ℝ)) (b := 1) (fun _ => one_pos)
    (v := fun k x => x k) (v' := fun k _ => ContinuousLinearMap.proj k)
    (fun k => (continuous_apply k).continuousOn)
    (fun x _ k => hasFDerivAt_apply k x)
    (by simpa using isCompact_Icc.measure_lt_top) x
  simpa [Fin.sum_univ_two, volume_box] using h

/-- The estimate of the error, for `(x, y)` on the unit square. -/
theorem boxRT0_error {x : Fin 2 → ℝ} (hx : x ∈ Set.Icc 0 1) :
    |boxRT0Interp (0 : Fin 2 → ℝ) 1 (fun k x => x k) 0 x - x 0| ≤ 1 * 1 :=
  abs_boxRT0_interp_sub_le (a := (0 : Fin 2 → ℝ)) (b := 1) (v := fun k x => x k)
    (fun _ => one_pos) (fun _ => by simp) zero_le_one (continuous_apply 0).continuousOn
    (fun x _ y _ => by rw [one_mul, ← Pi.sub_apply]; exact norm_le_pi_norm (y - x) 0) hx

/-- **On every simplex**: an affine field with the normal components of the identity in the vertices
of the faces is the identity. -/
theorem bdm1_identity {ι V : Type*} [Finite ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (b : AffineBasis ι ℝ V) (v : V →ᵃ[ℝ] V)
    (h : ∀ i j, i ≠ j → -(b.coord i).linear (v (b j)) = -(b.coord i).linear (b j)) :
    v = AffineMap.id ℝ V :=
  (existsUnique_bdm1 b fun i j => -(b.coord i).linear (b j)).unique h fun _ _ _ => rfl

end NumericalAnalysis.Test
