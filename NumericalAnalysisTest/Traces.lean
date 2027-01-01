/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.MeasureTheory.Poincare
public import NumericalAnalysis.MeasureTheory.StokesSimplex
public import NumericalAnalysisTest.Reference

/-!
# Faces of the reference triangle

The theorem of the divergence, the theorem of Stokes, the traces on the edges and the inequality of
Poincaré, for functions whose integrals are computed by hand.
-/

@[expose] public section

open Finset MeasureTheory
open scoped Nat InnerProductSpace

namespace NumericalAnalysis.Test

attribute [-simp] AffineBasis.linear_eq_sumCoords

/-- The derivative of the first coordinate. -/
theorem hasFDerivAt_coe {n : ℕ} (i : Fin n) (x : Space n) :
    HasFDerivAt (fun x : Space n => x i) (EuclideanSpace.proj i : Space n →L[ℝ] ℝ) x :=
  (EuclideanSpace.proj i : Space n →L[ℝ] ℝ).hasFDerivAt

/-- The derivative of its square. -/
theorem hasFDerivAt_sq {n : ℕ} (i : Fin n) (x : Space n) :
    HasFDerivAt (fun x : Space n => x i ^ 2)
      ((2 * x i) • (EuclideanSpace.proj i : Space n →L[ℝ] ℝ)) x := by
  simpa using (hasFDerivAt_coe i x).pow 2

/-! ## Traces -/

/-- The average of `x ^ 2` on the edge `x + y = 1`, from the one on the triangle. -/
theorem average_hypotenuse_sq :
    simplexAverage (ref 2 ∘ Fin.succAbove 0) (fun x => x 0 ^ 2) = 1 / 3 := by
  have h1 := average_quadratic 0 0 0 1 0 0
  have h2 := average_quadratic 0 0 0 2 0 0
  simp only [one_mul, zero_mul, add_zero, zero_add] at h1 h2
  have h := simplexAverage_face_eq (ref 2) 0 (f := fun x => x 0 ^ 2)
    (fun x _ => (hasFDerivAt_sq 0 x).hasFDerivWithinAt) (by fun_prop)
  rw [h, h1, simplexAverage_congr (g := fun x => 2 * x 0 ^ 2) fun x _ => ?_, h2]
  · norm_num
  · simp
    ring

/-- The same number, with the integral on the edge. -/
theorem integral_hypotenuse_sq :
    simplexAverage (ref 2 ∘ Fin.succAbove 0) (fun x => x 0 ^ 2) =
      ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 := by
  rw [simplexAverage_segment _ (Continuous.continuousOn (by fun_prop))]
  refine intervalIntegral.integral_congr fun t _ => ?_
  change ((ref 2 1) 0 + t • ((ref 2 2) 0 - (ref 2 1) 0)) ^ 2 = _
  simp
  ring

/-- The function vanishes on the edge opposite to the vertex `1`. -/
theorem average_edge_zero :
    simplexAverage (ref 2 ∘ Fin.succAbove 1) (fun x => x 0) = 0 := by
  rw [simplexAverage_congr (g := fun _ => 0) fun x hx => ?_, simplexAverage_const]
  simpa using coord_eq_zero_of_mem_face (ref 2) hx

/-- **The difference of the averages on a face and on the simplex**, for a vector field: the
identity, whose averages are the two barycentres. -/
theorem barycentre_face (i : Fin 3) :
    ‖simplexAverage (ref 2 ∘ i.succAbove) (fun x => x) - simplexAverage (ref 2) (fun x => x)‖ ≤
      √2 / 2 := by
  have h := norm_simplexAverage_face_sub_le (ref 2) i (f := fun x => x)
    (f' := fun _ => .id ℝ _) (fun x _ => hasFDerivWithinAt_id x _) continuousOn_const
    (fun j => norm_ref_sub_le j i)
  rw [ContinuousLinearMap.norm_id, simplexAverage_const] at h
  refine h.trans_eq ?_
  norm_num

/-- **The trace inequality** is an identity for the constants. -/
theorem trace_const (c : ℝ) (i : Fin 3) :
    simplexAverage (ref 2 ∘ i.succAbove) (fun _ => ‖c‖ ^ 2) = c ^ 2 ∧
      simplexAverage (ref 2 ∘ i.succAbove) (fun _ => ‖c‖ ^ 2) ≤
        simplexAverage (ref 2) (fun _ => ‖c‖ ^ 2) + 2 * √2 / (1 + 1) *
          simplexAverage (ref 2) fun _ => ‖c‖ * ‖(0 : Plane →L[ℝ] ℝ)‖ := by
  refine ⟨by rw [simplexAverage_const, Real.norm_eq_abs, sq_abs], ?_⟩
  exact_mod_cast simplexAverage_face_norm_sq_le (ref 2) i (u := fun _ => c) (u' := fun _ => 0)
    (fun x _ => hasFDerivWithinAt_const c x _) continuousOn_const fun j => norm_ref_sub_le j i

/-- For `x` on the hypotenuse: `1 / 3 ≤ 1 / 4 + 1`. -/
theorem trace_linear : (1 / 3 : ℝ) ≤ (1 + 1 / (1 + 1)) * (1 / 6) + √2 ^ 2 / (1 + 1) * 1 := by
  have h1 := average_quadratic 0 0 0 1 0 0
  simp only [one_mul, zero_mul, add_zero, zero_add] at h1
  have h := simplexAverage_face_norm_sq_le' (ref 2) 0 (u := fun x => x 0)
    (fun x _ => (hasFDerivAt_coe 0 x).hasFDerivWithinAt) continuousOn_const
    fun j => norm_ref_sub_le j 0
  simp only [Real.norm_eq_abs, sq_abs] at h
  rw [average_hypotenuse_sq, h1, simplexAverage_const] at h
  have h2 : ‖(EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      rw [one_mul]
      exact PiLp.norm_apply_le x 0
  have h3 : ‖(EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ)‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h2
  norm_num at h ⊢

/-! ## The divergence -/

/-- **The area from the boundary**: the field `x` has divergence `2`, and its flux is zero on the
two edges through the origin. -/
theorem divergence_identity :
    simplexAverage (ref 2) (fun _ => LinearMap.trace ℝ Plane (ContinuousLinearMap.id ℝ Plane)) =
      2 ∧ ∑ i, simplexAverage (ref 2 ∘ i.succAbove) (fun x => -((ref 2).coord i).linear x) = 1 := by
  have h := simplexAverage_trace_fderiv (ref 2) (v := fun x => x) (v' := fun _ => .id ℝ _)
    (fun x _ => hasFDerivWithinAt_id x _) continuousOn_const
  have h1 : LinearMap.trace ℝ Plane (ContinuousLinearMap.id ℝ Plane) = 2 := by
    rw [ContinuousLinearMap.coe_id, LinearMap.trace_id]
    simp
  rw [h1, simplexAverage_const] at h
  refine ⟨by rw [h1, simplexAverage_const], ?_⟩
  norm_num at h
  linarith

/-- The trace with the barycentric coordinates of a triangle. -/
theorem trace_diag (a b : ℝ) : LinearMap.trace ℝ Plane (diag a b) = a + b := by
  rw [trace_eq_sum_coord (ref 2) 0, Fin.sum_univ_three]
  simp

/-- **The flux of a linear field**, `(a x, b y)`, in dimension two. -/
theorem flux_diag (a b : ℝ) :
    ∑ i, simplexAverage (ref 2 ∘ i.succAbove)
      (fun x => -((ref 2).coord i).linear (diag a b x)) = (a + b) / 2 := by
  have h := simplexAverage_trace_fderiv (ref 2) (v := diag a b) (v' := fun _ => diag a b)
    (fun x _ => (diag a b).hasFDerivWithinAt) continuousOn_const
  rw [trace_diag, simplexAverage_const] at h
  norm_num at h
  linarith

/-- The outward normals are unit vectors. -/
theorem norm_outwardNormal_ref (s : Affine.Simplex ℝ Plane 2) :
    ∑ i, ‖outwardNormal s i‖ ^ 2 = 3 := by
  simp [norm_outwardNormal]

/-- **The normal of the hypotenuse** has equal components: on the vectors `(t, -t)` it is zero. -/
theorem outwardNormal_hypotenuse (s : Affine.Simplex ℝ Plane 2) (hs : ⇑(ref 2) = s.points)
    (t : ℝ) : ⟪(!₂[t, -t] : Plane), outwardNormal s 0⟫_ℝ = 0 := by
  have h := coord_linear_eq_inner_outwardNormal s (ref 2) hs 0 (!₂[t, -t])
  rw [linear_coord_ref_zero, Fin.sum_univ_two] at h
  have h1 := s.height_pos 0
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, add_neg_cancel, neg_zero] at h
  exact (div_eq_zero_iff.1 h.symm).resolve_right h1.ne'

/-- **The theorem of the divergence** for a constant field: no flux through the boundary. -/
theorem flux_const (s : Affine.Simplex ℝ Plane 2) (c : Plane) :
    ∑ i, ∫ _ in (s.faceOpposite i).closedInterior, ⟪c, outwardNormal s i⟫_ℝ ∂μHE[1] = 0 := by
  have h := integral_trace_fderiv_simplex (n := 1) (by simp) s (v := fun _ => c)
    (v' := fun _ => 0) (fun x _ => hasFDerivWithinAt_const c x _) continuousOn_const
  rw [← h]
  simp

/-- For the identity the flux is twice the area. -/
theorem flux_identity (s : Affine.Simplex ℝ Plane 2) :
    ∑ i, ∫ x in (s.faceOpposite i).closedInterior, ⟪x, outwardNormal s i⟫_ℝ ∂μHE[1] =
      volume.real s.closedInterior * 2 := by
  have h := integral_trace_fderiv_simplex (n := 1) (by simp) s (v := fun x => x)
    (v' := fun _ => .id ℝ _) (fun x _ => hasFDerivWithinAt_id x _) continuousOn_const
  rw [← h, ContinuousLinearMap.coe_id, LinearMap.trace_id, setIntegral_const]
  simp

/-! ## Stokes -/

/-- A number as a form of degree zero. -/
noncomputable abbrev constant : ℝ ≃ₗᵢ[ℝ] Plane [⋀^Fin 0]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.constOfIsEmptyLIE ℝ Plane ℝ (Fin 0)

/-- **Integration on a segment**: the differential of `f` is the difference of its values. -/
theorem formIntegral_segment (f : Plane → ℝ) (hf : ContDiff ℝ 1 f) (p : Fin 2 → Plane) :
    formIntegral p (extDeriv fun x => constant (f x)) = f (p 1) - f (p 0) := by
  have h (q : Fin 1 → Plane) : formIntegral q (fun x => constant (f x)) = f (q 0) := by
    have hq : Set.range q = {q 0} := by
      ext x
      simp [Fin.exists_fin_one, eq_comm]
    rw [formIntegral, simplexAverage_congr (g := fun _ => f (q 0)) fun x hx => ?_,
      simplexAverage_const]
    · simp
    · rw [hq, convexHull_singleton, Set.mem_singleton_iff] at hx
      rw [hx]
      rfl
  have h1 := formIntegral_extDeriv p (ω := fun x => constant (f x)) (constant.contDiff.comp hf)
  rw [h1, Fin.sum_univ_two, h, h]
  simp [Fin.succAbove]
  ring

/-- **A closed path**: the integral of a differential on the boundary of a triangle is zero. -/
theorem formIntegral_boundary (ω : Plane → Plane [⋀^Fin 1]→L[ℝ] ℝ) (hω : ContDiff ℝ 1 ω)
    (h0 : ∀ x, extDeriv ω x = 0) (p : Fin 3 → Plane) :
    formIntegral (p ∘ Fin.succAbove 0) ω - formIntegral (p ∘ Fin.succAbove 1) ω +
      formIntegral (p ∘ Fin.succAbove 2) ω = 0 := by
  have h := formIntegral_extDeriv p hω
  rw [Fin.sum_univ_three] at h
  have h1 : formIntegral p (extDeriv ω) = 0 := by
    rw [formIntegral, simplexAverage_congr (g := fun _ => 0) fun x _ => by rw [h0]; rfl,
      simplexAverage_const, smul_zero]
  rw [h1] at h
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_smul, neg_smul,
    even_two, Even.neg_pow, one_pow] at h
  rw [h]
  abel

/-- The orientation: with two vertices exchanged the integral has the other sign. -/
theorem formIntegral_swap (ω : Plane → Plane [⋀^Fin 2]→L[ℝ] ℝ) (p : Fin 3 → Plane) :
    formIntegral (p ∘ Equiv.swap 0 1) ω = -formIntegral p ω := by
  rw [formIntegral_comp_perm, Equiv.Perm.sign_swap (by decide)]
  simp

/-- The cone on a form of degree one: its values at the vertices of a segment. -/
theorem coneMap_one (f : Plane [⋀^Fin 1]→ₗ[ℝ] ℝ) (u v : Plane) :
    coneMap f (fun i => (![u, v] i, 1)) = f (fun _ => v) - f fun _ => u := by
  rw [coneMap_apply, Fin.sum_univ_two]
  have h1 : Fin.removeNth 0 ![u, v] = fun _ => v := by
    ext i : 1
    fin_cases i
    rfl
  have h2 : Fin.removeNth 1 ![u, v] = fun _ => u := by
    ext i : 1
    fin_cases i
    rfl
  rw [h1, h2]
  simp
  ring

/-- It is the value on the difference, so it does not change with a translation. -/
theorem coneMap_translate (f : Plane [⋀^Fin 1]→ₗ[ℝ] ℝ) (u v w : Plane) :
    coneMap f (fun i => (![u + w, v + w] i, 1)) = coneMap f fun i => (![u, v] i, 1) := by
  rw [coneMap_eq_map_sub, coneMap_eq_map_sub]
  congr 1
  ext i : 1
  fin_cases i
  simp

/-! ## The inequality of Poincaré -/

theorem poincareConstant_plane : poincareConstant 2 = 1 := by
  rw [poincareConstant_eq 0]
  norm_num

theorem poincareConstant_space : poincareConstant 3 = 3 / 2 := by
  rw [poincareConstant_eq 1]
  norm_num

/-- On the line the constant is the logarithm of two. -/
theorem poincareConstant_line : poincareConstant 1 = Real.log 2 := by
  have h : ∫ t in (0 : ℝ)..1 / 2, ((1 - t) ^ 1)⁻¹ = ∫ t in (1 - 1 / 2 : ℝ)..1 - 0, t⁻¹ := by
    rw [← intervalIntegral.integral_comp_sub_left fun t : ℝ => t⁻¹]
    simp
  rw [poincareConstant, h, integral_inv_of_pos (by norm_num) (by norm_num)]
  norm_num

/-- **Poincaré on the reference triangle** for `x`: the variance `1 / 18` is less than `2`. -/
theorem poincare_triangle :
    simplexAverage (ref 2) (fun x => ‖x 0 - 1 / 3‖ ^ 2) ≤ poincareConstant 2 * √2 ^ 2 *
      ‖(EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ)‖ ^ 2 := by
  have h := poincare_simplex (ref 2) (u := fun x => x 0)
    (fun x _ => (hasFDerivAt_coe 0 x).hasFDerivWithinAt) continuousOn_const norm_ref_sub_le
  have h1 : simplexAverage (ref 2) (fun x => x 0) = 1 / 3 := by
    simpa using average_quadratic 0 1 0 0 0 0
  rwa [h1, simplexAverage_const] at h

/-- **A function with derivative zero is constant**, on a convex set. -/
theorem const_of_poincare {u : ℝ → ℝ} (hu : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      HasFDerivWithinAt u (0 : ℝ →L[ℝ] ℝ) (Set.Icc 0 1) x) :
    ∫ x in Set.Icc (0 : ℝ) 1, ‖u x - ⨍ y in Set.Icc (0 : ℝ) 1, u y‖ ^ 2 ≤ 0 := by
  have h := poincare_convex (μ := volume) (convex_Icc (0 : ℝ) 1) isCompact_Icc (u' := fun _ => 0) hu
    continuousOn_const (h := 1) fun x hx y hy => by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  simpa using h

/-- **Two separate intervals**: a function with derivative zero that is not constant. The set has
to be convex. -/
theorem poincare_needs_convex : ∃ u : ℝ → ℝ,
    (∀ x ∈ Set.Icc (0 : ℝ) 1 ∪ Set.Icc 2 3,
      HasFDerivWithinAt u (0 : ℝ →L[ℝ] ℝ) (Set.Icc (0 : ℝ) 1 ∪ Set.Icc 2 3) x) ∧ u 0 ≠ u 3 := by
  refine ⟨fun x => if x < 3 / 2 then 0 else 1, fun x hx => ?_, by norm_num⟩
  refine HasFDerivAt.hasFDerivWithinAt ?_
  rcases hx with hx | hx
  · refine (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds (show x < 3 / 2 by linarith [hx.2])] with y hy
    exact ite_eq_left hy
  · refine (hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (show 3 / 2 < x by linarith [hx.1])] with y hy
    exact ite_eq_right (not_lt.2 (le_of_lt hy))

end NumericalAnalysis.Test
