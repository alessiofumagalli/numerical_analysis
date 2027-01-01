/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FiniteElement.Regge
public import NumericalAnalysisTest.Mesh
public import NumericalAnalysisTest.Reference

/-!
# Tests of the element of Regge

* The squares of the lengths of the edges give the Euclidean metric, on every simplex.
* On the reference triangle the form is the one of the law of cosines, and the interpolant of a
  conformal metric is computed by hand.
* On two simplices the tangential part on the common face is the same.
* The interpolant of a rigid motion is zero.
-/

@[expose] public section

open Finset
open scoped InnerProductSpace

namespace NumericalAnalysis.Test

attribute [-simp] AffineBasis.linear_eq_sumCoords

section Euclidean

variable {n : ℕ} {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Fintype ι]

/-- **The flat metric**: the squares of the lengths of the edges give the inner product. -/
theorem reggeForm_euclidean (b : AffineBasis ι ℝ V) :
    reggeForm b (fun i j => ‖b i - b j‖ ^ 2) = innerSL ℝ := by
  refine (congrArg (reggeForm b) (funext₂ fun i j => ?_)).trans
    (eq_reggeForm (b := b) (g := innerSL ℝ) fun u v => real_inner_comm v u).symm
  rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, norm_sub_rev]

omit [Fintype ι] in
/-- The only metric with those lengths. -/
theorem euclidean_of_lengths [Finite ι] (b : AffineBasis ι ℝ V) {g : V →L[ℝ] V →L[ℝ] ℝ}
    (hg : ∀ u v, g u v = g v u) (h : ∀ i j, g (b j - b i) (b j - b i) = ‖b i - b j‖ ^ 2) :
    g = innerSL ℝ := by
  obtain ⟨g₀, -, h1⟩ := existsUnique_regge b (m := fun i j => ‖b i - b j‖ ^ 2) (by simp)
    fun i j => by rw [norm_sub_rev]
  rw [h1 g ⟨hg, h⟩, h1 (innerSL ℝ) ⟨fun u v => real_inner_comm v u, fun i j => by
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, norm_sub_rev]⟩]

omit [FiniteDimensional ℝ V] in
/-- On one edge: a metric that gives its length is Euclidean along it. -/
theorem euclidean_on_edge {g : V →L[ℝ] V →L[ℝ] ℝ} (hg : ∀ u v, g u v = g v u) (p : Fin 2 → V)
    (h : g (p 1 - p 0) (p 1 - p 0) = ‖p 1 - p 0‖ ^ 2) (r s : ℝ) :
    g (r • (p 1 - p 0)) (s • (p 1 - p 0)) = r * s * ‖p 1 - p 0‖ ^ 2 := by
  have h1 : p 1 - p 0 ∈ vectorSpan ℝ (Set.range p) :=
    vsub_mem_vectorSpan ℝ (Set.mem_range_self 1) (Set.mem_range_self 0)
  rw [eq_of_edges (p := p) (g' := innerSL ℝ) hg (fun u v => real_inner_comm v u) (fun i j => ?_)
    (Submodule.smul_mem _ r h1) (Submodule.smul_mem _ s h1), innerSL_apply_apply,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
  · ring
  · rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]
    fin_cases i <;> fin_cases j
    · simp
    · exact h
    · change g (p 0 - p 1) (p 0 - p 1) = ‖p 0 - p 1‖ ^ 2
      rw [hg, ← neg_sub, map_neg, hg, map_neg, neg_neg, norm_neg, h]
    · simp

/-- The constant metrics are preserved, and the interpolant of `2 ⟪u, v⟫` is the same form. -/
theorem reggeInterp_two (b : AffineBasis ι ℝ V) (u v : V) :
    reggeInterp b (fun _ => (2 : ℝ) • innerSL ℝ) u v = 2 * ⟪u, v⟫_ℝ := by
  rw [reggeInterp_const fun u v => congrArg (2 * ·) (real_inner_comm v u)]
  rfl

/-- **A rigid motion** has no strain: the interpolant is zero. -/
theorem reggeInterp_rigid (b : AffineBasis ι ℝ V) {A : V →L[ℝ] V →L[ℝ] ℝ}
    (hA : ∀ u v, A u v = -A v u) :
    reggeInterp b (fun _ => (2⁻¹ : ℝ) • (A + A.flip)) = 0 := by
  rw [show (2⁻¹ : ℝ) • (A + A.flip) = 0 by ext u v; simp [hA u v]]
  exact reggeInterp_const fun _ _ => rfl

/-- **On two simplices** the interpolants of a continuous metric agree on the common face. -/
theorem reggeInterp_twoMesh (c : AffineBasis (Fin (n + 2)) ℝ V) (g : V → V →L[ℝ] V →L[ℝ] ℝ)
    {u : V} (hu : u ∈ vectorSpan ℝ (meshFace (twoMesh c) false 0)) :
    reggeInterp (twoMesh c false) g u u = reggeInterp (twoMesh c true) g u u := by
  refine reggeInterp_trace_eq (s := Fin.succAbove 0) (s' := Fin.succAbove 0) (fun i => ?_)
    (fun _ _ _ _ => rfl) hu hu
  rw [twoMesh_of_ne c false (Fin.succAbove_ne _ i), twoMesh_of_ne c true (Fin.succAbove_ne _ i)]

/-- **The tangential part is enough**: two metrics that differ by a multiple of the product of the
normal components have interpolants with the same values on the common face. -/
theorem reggeInterp_normal (c : AffineBasis (Fin (n + 2)) ℝ V) (g : V → V →L[ℝ] V →L[ℝ] ℝ)
    (t : V → ℝ) {u : V} (hu : u ∈ vectorSpan ℝ (meshFace (twoMesh c) false 0)) :
    reggeInterp (twoMesh c false) g u u = reggeInterp (twoMesh c true) (fun x => g x + t x •
      (c.coord 0).linear.toContinuousLinearMap.smulRight
        (c.coord 0).linear.toContinuousLinearMap) u u := by
  have h0 : ∀ v ∈ vectorSpan ℝ (meshFace (twoMesh c) false 0), (c.coord 0).linear v = 0 := by
    intro v hv
    refine (Submodule.span_le (p := LinearMap.ker (c.coord 0).linear)).2 ?_ hv
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    have h1 (i : Fin (n + 1)) : c.coord 0 ((twoMesh c false ∘ Fin.succAbove 0) i) = 0 := by
      rw [Function.comp_apply, twoMesh_of_ne c false (Fin.succAbove_ne _ i)]
      exact c.coord_apply_ne (Fin.succAbove_ne _ i).symm
    change (c.coord 0).linear _ = 0
    rw [AffineMap.linear_apply_vsub, h1, h1, vsub_self]
  refine reggeInterp_trace_eq (s := Fin.succAbove 0) (s' := Fin.succAbove 0) (fun i => ?_)
    (fun x _ v hv => ?_) hu hu
  · rw [twoMesh_of_ne c false (Fin.succAbove_ne _ i), twoMesh_of_ne c true (Fin.succAbove_ne _ i)]
  · have h2 : (c.coord 0).linear.toContinuousLinearMap v = 0 := h0 v hv
    simp [h2]

/-- The conformal metric `⟪a, x⟫ ⟪u, v⟫`. -/
noncomputable def conformalAlong (a x : V) : V →L[ℝ] V →L[ℝ] ℝ := ⟪a, x⟫_ℝ • innerSL ℝ

/-- **The error on every simplex**: the Lipschitz constant is `‖a‖`. -/
theorem reggeInterp_along_error (b : AffineBasis ι ℝ V) (a : V) {h : ℝ}
    (hh : ∀ i j, ‖b i - b j‖ ≤ h) {x : V} (hx : x ∈ convexHull ℝ (Set.range b)) :
    ‖reggeInterp b (conformalAlong a) - conformalAlong a x‖ ≤
      ‖a‖ * h ^ 3 / 2 * (∑ i, ‖(b.coord i).linear.toContinuousLinearMap‖) ^ 2 := by
  refine norm_reggeInterp_sub_le (fun x u v => ?_) hh (norm_nonneg a) (fun y _ z _ => ?_) hx
  · exact congrArg (⟪a, x⟫_ℝ * ·) (real_inner_comm v u)
  · rw [conformalAlong, conformalAlong, ← sub_smul, norm_smul, ← inner_sub_right]
    refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (norm_inner_le_norm a (y - z))
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
      rw [innerSL_apply_norm, one_mul]

/-- **The strain of a linear displacement** is its own interpolant. -/
theorem reggeInterp_linear_strain (b : AffineBasis ι ℝ V) (A : V →L[ℝ] V →L[ℝ] ℝ) (x : V) :
    (2⁻¹ : ℝ) • (fderiv ℝ (p1Interp b A) x + (fderiv ℝ (p1Interp b A) x).flip) =
      (2⁻¹ : ℝ) • (A + A.flip) := by
  rw [← reggeInterp_strain (E := A) (E' := fun _ => A) (fun _ _ => A.hasFDerivAt)
    continuousOn_const x]
  exact reggeInterp_const fun u v => by simp [add_comm]

end Euclidean

/-! ## The reference triangle -/

/-- **The law of cosines**: the products of the two sides from the squares of the lengths. -/
theorem reggeForm_plane {m : Fin 3 → Fin 3 → ℝ} (h0 : ∀ i, m i i = 0)
    (hm : ∀ i j, m i j = m j i) (u v : Space 2) : reggeForm (ref 2) m u v =
      m 0 1 * (u 0 * v 0) + m 0 2 * (u 1 * v 1) +
        (m 0 1 + m 0 2 - m 1 2) / 2 * (u 0 * v 1 + u 1 * v 0) := by
  rw [reggeForm, smul_apply, smul_apply, edgeFieldDeriv_apply]
  change -2⁻¹ * ∑ i : Fin 3, ((ref 2).coord i).linear u *
    ∑ j : Fin 3, m i j * ((ref 2).coord j).linear v = _
  simp only [Fin.sum_univ_three, h0, hm 1 0, hm 2 0, hm 2 1, linear_coord_ref_zero,
    linear_coord_ref_one, linear_coord_ref_two, Fin.sum_univ_two]
  ring

/-- The conformal metric `x₀ ⟪u, v⟫`. -/
noncomputable def conformal (x : Space 2) : Space 2 →L[ℝ] Space 2 →L[ℝ] ℝ := x 0 • innerSL ℝ

/-- The mean values of the metric on the three edges. -/
theorem reggeDof_conformal : reggeDof (ref 2) conformal 0 1 = 1 / 2 ∧
    reggeDof (ref 2) conformal 0 2 = 0 ∧ reggeDof (ref 2) conformal 1 2 = 1 := by
  have h (x u : Space 2) : conformal x u u = x 0 * (u 0 ^ 2 + u 1 ^ 2) := by
    rw [conformal, smul_apply, smul_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, smul_eq_mul]
  simp only [reggeDof, edgeTrace, h]
  refine ⟨?_, ?_, ?_⟩
  · simp
  · simp
  · have h1 (t : ℝ) : (ref 2 1 + t • (ref 2 2 - ref 2 1)) 0 *
        ((ref 2 2 - ref 2 1) 0 ^ 2 + (ref 2 2 - ref 2 1) 1 ^ 2) = 2 - 2 * t := by
      simp
      ring
    simp only [h1]
    rw [intervalIntegral.integral_sub (by simp) (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, integral_id]
    norm_num

/-- **The interpolant by hand.** -/
theorem reggeInterp_conformal (u v : Space 2) : reggeInterp (ref 2) conformal u v =
    1 / 2 * (u 0 * v 0) - 1 / 4 * (u 0 * v 1 + u 1 * v 0) := by
  rw [reggeInterp, reggeForm_plane reggeDof_self reggeDof_symm, reggeDof_conformal.1,
    reggeDof_conformal.2.1, reggeDof_conformal.2.2]
  ring

/-- It is symmetric, and it has the mean value on the edges. -/
theorem reggeInterp_conformal_edge (u v : Space 2) :
    reggeInterp (ref 2) conformal u v = reggeInterp (ref 2) conformal v u ∧
      reggeInterp (ref 2) conformal (ref 2 2 - ref 2 1) (ref 2 2 - ref 2 1) = 1 :=
  ⟨reggeInterp_symm u v, (reggeInterp_edge 1 2).trans reggeDof_conformal.2.2⟩

/-- **The error**, with the Lipschitz constant one and the diameter `√2`. -/
theorem reggeInterp_conformal_error {x : Space 2} (hx : x ∈ convexHull ℝ (Set.range (ref 2))) :
    ‖reggeInterp (ref 2) conformal - conformal x‖ ≤ 1 * √2 ^ 3 / 2 *
      (∑ i, ‖((ref 2).coord i).linear.toContinuousLinearMap‖) ^ 2 := by
  refine norm_reggeInterp_sub_le (fun x u v => ?_) norm_ref_sub_le zero_le_one
    (fun y _ z _ => ?_) hx
  · exact congrArg (x 0 * ·) (real_inner_comm v u)
  · rw [conformal, conformal, ← sub_smul, norm_smul, one_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (PiLp.norm_apply_le (y - z) 0)
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
      rw [innerSL_apply_norm, one_mul]

/-- The bound of the form with the edge values. -/
theorem norm_reggeForm_plane : ‖(innerSL ℝ : Space 2 →L[ℝ] Space 2 →L[ℝ] ℝ)‖ ≤
    2 / 2 * (∑ i, ‖((ref 2).coord i).linear.toContinuousLinearMap‖) ^ 2 := by
  rw [← reggeForm_euclidean (ref 2)]
  refine norm_reggeForm_le fun i j => ?_
  rw [abs_of_nonneg (sq_nonneg _), ← Real.sq_sqrt zero_le_two]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_ref_sub_le i j) 2

/-- **The strain of a quadratic displacement** `(x₀ ^ 2, 0)`: the interpolant is the strain of its
linear interpolant `(x₀, 0)`. -/
theorem reggeInterp_quadratic (x : Space 2) :
    reggeInterp (ref 2) (fun y => (2⁻¹ : ℝ) •
      (((2 * y 0) • (EuclideanSpace.proj 0 : Space 2 →L[ℝ] ℝ)).smulRight
          (EuclideanSpace.proj 0 : Space 2 →L[ℝ] ℝ) +
        (((2 * y 0) • (EuclideanSpace.proj 0 : Space 2 →L[ℝ] ℝ)).smulRight
          (EuclideanSpace.proj 0 : Space 2 →L[ℝ] ℝ)).flip)) =
      (2⁻¹ : ℝ) • (fderiv ℝ (p1Interp (ref 2) fun y : Space 2 =>
          (y 0 ^ 2) • (EuclideanSpace.proj 0 : Space 2 →L[ℝ] ℝ)) x +
        (fderiv ℝ (p1Interp (ref 2) fun y : Space 2 =>
          (y 0 ^ 2) • (EuclideanSpace.proj 0 : Space 2 →L[ℝ] ℝ)) x).flip) := by
  refine reggeInterp_strain (fun y _ => ?_) ?_ x
  · have h : HasFDerivAt (fun y : Space 2 => y 0 ^ 2)
        ((2 * y 0) • (EuclideanSpace.proj 0 : Space 2 →L[ℝ] ℝ)) y := by
      simpa using ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := y)).pow 2
    exact h.smul_const _
  · have h : Continuous fun y : Space 2 => 2 * y 0 := by fun_prop
    exact (((StrongDual.smulRightL ℝ (Space 2) (Space 2 →L[ℝ] ℝ)).flip
      (EuclideanSpace.proj 0)).continuous.comp (h.smul continuous_const)).continuousOn

/-- **Unisolvence**: a symmetric form that is zero on the three sides of the triangle is zero. -/
theorem regge_unisolvent {g : Space 2 →L[ℝ] Space 2 →L[ℝ] ℝ} (hg : ∀ u v, g u v = g v u)
    (h : ∀ i j, g (ref 2 j - ref 2 i) (ref 2 j - ref 2 i) = 0) : g = 0 :=
  (existsUnique_regge (ref 2) (m := fun _ _ => 0) (fun _ => rfl) fun _ _ => rfl).unique ⟨hg, h⟩
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩

end NumericalAnalysis.Test
