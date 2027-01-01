/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysisTest.EdgeElements
public import NumericalAnalysisTest.FaceElements
public import NumericalAnalysisTest.Quadrilaterals
public import NumericalAnalysisTest.ScalarElements
public import NumericalAnalysis.FiniteElement.MimeticSimplex

/-!
# Averages and elements, second cases

The function `x ^ 2` on the reference triangle, where the first cases are on the interval, and
general functions on the interval, where the first cases are on the triangle.
-/

@[expose] public section

open Finset MeasureTheory
open scoped Nat InnerProductSpace

namespace NumericalAnalysis.Test

attribute [-simp] AffineBasis.linear_eq_sumCoords

/-! ## Averages -/

/-- **Cauchy-Schwarz on the interval** for a function and the constant. -/
theorem sq_integral_le_unit {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ t in (0 : ℝ)..1, f t) ^ 2 ≤ ∫ t in (0 : ℝ)..1, f t ^ 2 := by
  have h := simplexAverage_mul_sq_le (p := unitSeg) (f := f) (g := fun _ => 1) hf.continuousOn
    continuousOn_const
  have h2 : simplexAverage unitSeg (fun x => f x ^ 2) = ∫ t in (0 : ℝ)..1, f t ^ 2 :=
    average_unitSeg (by fun_prop)
  simpa [average_unitSeg hf, h2, simplexAverage_const] using h

/-- The covariance of `t` and `1 - t`. -/
theorem covariance_unit :
    simplexAverage unitSeg (fun x => (x - 1 / 2) * ((1 - x) - 1 / 2)) = -(1 / 12) := by
  rw [average_unitSeg (by fun_prop)]
  have h (x : ℝ) : (x - 1 / 2) * ((1 - x) - 1 / 2) = -(x - 1 / 2) ^ 2 := by ring
  simp only [h]
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_right fun x : ℝ => x ^ 2,
    integral_pow]
  norm_num

theorem covariance_formula {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    simplexAverage unitSeg (fun x => (f x - simplexAverage unitSeg f) *
      (g x - simplexAverage unitSeg g)) = (∫ t in (0 : ℝ)..1, f t * g t) -
        (∫ t in (0 : ℝ)..1, f t) * ∫ t in (0 : ℝ)..1, g t := by
  rw [simplexAverage_sub_mul_sub hf.continuousOn hg.continuousOn, average_unitSeg hf,
    average_unitSeg hg, average_unitSeg (f := fun x => f x * g x) (by fun_prop)]

/-- **The estimate of the square of a sum is attained** for equal functions. -/
theorem average_add_sq (c : ℝ) :
    simplexAverage (ref 2) (fun _ => ‖c + c‖ ^ 2) ≤ 4 * c ^ 2 ∧
      simplexAverage (ref 2) (fun _ => ‖c + c‖ ^ 2) = 4 * c ^ 2 := by
  constructor
  · have h := simplexAverage_norm_add_sq_le (p := ref 2) (f := fun _ => c) (g := fun _ => c)
      continuousOn_const continuousOn_const
    rw [simplexAverage_const (ref 2) (‖c‖ ^ 2), Real.norm_eq_abs c, sq_abs] at h
    exact h.trans_eq (by ring)
  · rw [simplexAverage_const, Real.norm_eq_abs, sq_abs]
    ring

/-- For `t` and `1 - t`: `1 ≤ 2 / 3 + 2 / 3`. -/
theorem average_add_sq_unit :
    (1 : ℝ) ≤ 2 * (∫ t in (0 : ℝ)..1, t ^ 2) + 2 * ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 := by
  have h := simplexAverage_norm_add_sq_le (p := unitSeg) (f := fun t : ℝ => t)
    (g := fun t => 1 - t) continuousOn_id (by fun_prop)
  simp only [add_sub_cancel, norm_one, one_pow, Real.norm_eq_abs, sq_abs, simplexAverage_const] at h
  rwa [average_unitSeg (by fun_prop), average_unitSeg (by fun_prop)] at h

/-- **The norm of an average**: `0 ≤ 1 / 2` for `1 - 2 t`, and an equality for the constants. -/
theorem norm_average_const (c : Plane) : ‖simplexAverage (ref 2) fun _ => c‖ = ‖c‖ ∧
    ‖simplexAverage (ref 2) fun _ => c‖ ≤ simplexAverage (ref 2) fun _ => ‖c‖ :=
  ⟨by rw [simplexAverage_const], norm_simplexAverage_le_average _ _⟩

theorem norm_average_unit {f : ℝ → Plane} (hf : Continuous f) :
    ‖simplexAverage unitSeg f‖ ≤ ∫ t in (0 : ℝ)..1, ‖f t‖ ∧
      ‖simplexAverage unitSeg f‖ ^ 2 ≤ ∫ t in (0 : ℝ)..1, ‖f t‖ ^ 2 := by
  rw [← average_unitSeg hf.norm, ← average_unitSeg (f := fun t => ‖f t‖ ^ 2) (by fun_prop)]
  exact ⟨norm_simplexAverage_le_average _ _, norm_simplexAverage_sq_le hf.continuousOn⟩

theorem norm_average_sq_ref (c : ℝ) :
    ‖simplexAverage (ref 2) fun x => c * x 0‖ ^ 2 ≤ simplexAverage (ref 2) fun x => ‖c * x 0‖ ^ 2 :=
  norm_simplexAverage_sq_le (Continuous.continuousOn (by fun_prop))

/-- The values of a function in the plane at the vertices of an interval. -/
theorem vertexAffine_bound_plane {a b y : Plane} {R : ℝ} (ha : ‖y - a‖ ≤ R) (hb : ‖y - b‖ ≤ R)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : ‖y - vertexAffine unitSeg ![a, b] t‖ ≤ R :=
  norm_map_sub_vertexAffine_le (b := unitSeg) (LinearMap.id : Plane →ₗ[ℝ] Plane)
    (fun i => by fin_cases i; exacts [ha, hb]) (mem_unitSeg_iff.2 ht)

/-! ## Traces and Poincaré on the interval -/

/-- **The value in the endpoint** and the integrals of the function and of its derivative. -/
theorem trace_unit {f f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : Continuous f') :
    |f 1 - ∫ t in (0 : ℝ)..1, f t| ≤ ∫ t in (0 : ℝ)..1, |f' t| ∧
      f 1 ^ 2 ≤ 2 * (∫ t in (0 : ℝ)..1, f t ^ 2) + ∫ t in (0 : ℝ)..1, f' t ^ 2 := by
  have hc : Continuous f := continuous_iff_continuousAt.2 fun t => (hf t).continuousAt
  have hd : Continuous fun t => ContinuousLinearMap.toSpanSingleton ℝ (f' t) :=
    (ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).continuous.comp hf'
  have h1 := norm_simplexAverage_face_sub_le unitSeg 0 (f := f)
    (f' := fun t => ContinuousLinearMap.toSpanSingleton ℝ (f' t))
    (fun t _ => (hf t).hasFDerivAt.hasFDerivWithinAt) hd.continuousOn
    fun j => norm_unitSeg_sub_le j 0
  have h2 := simplexAverage_face_norm_sq_le' unitSeg 0 (u := f)
    (u' := fun t => ContinuousLinearMap.toSpanSingleton ℝ (f' t))
    (fun t _ => (hf t).hasFDerivAt.hasFDerivWithinAt) hd.continuousOn
    fun j => norm_unitSeg_sub_le j 0
  have h3 : simplexAverage (unitSeg ∘ Fin.succAbove 0) f = f 1 := (faceAverage_unitSeg f).1
  have h4 : simplexAverage (unitSeg ∘ Fin.succAbove 0) (fun x => ‖f x‖ ^ 2) = f 1 ^ 2 :=
    (faceAverage_unitSeg fun x => ‖f x‖ ^ 2).1.trans (by rw [Real.norm_eq_abs, sq_abs])
  simp only [ContinuousLinearMap.norm_toSpanSingleton] at h1 h2
  rw [h3, average_unitSeg hc, average_unitSeg hf'.norm] at h1
  rw [h4, average_unitSeg (f := fun x => ‖f x‖ ^ 2) (by fun_prop),
    average_unitSeg (f := fun x => ‖f' x‖ ^ 2) (by fun_prop)] at h2
  simp only [Real.norm_eq_abs, sq_abs] at h1 h2
  constructor
  · simpa using h1
  · norm_num at h2
    exact h2

theorem poincareConstant_point : 0 ≤ poincareConstant 0 ∧ poincareConstant 0 = 1 / 2 :=
  ⟨poincareConstant_nonneg 0, by simp [poincareConstant]⟩

/-- **Poincaré on the interval**, for a general function: the constant is `log 2`, and the best one
is `1 / π²`. -/
theorem poincare_unit {f f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : Continuous f') :
    ∫ t in (0 : ℝ)..1, (f t - ∫ s in (0 : ℝ)..1, f s) ^ 2 ≤
      Real.log 2 * ∫ t in (0 : ℝ)..1, f' t ^ 2 := by
  have hc : Continuous f := continuous_iff_continuousAt.2 fun t => (hf t).continuousAt
  have hd : Continuous fun t => ContinuousLinearMap.toSpanSingleton ℝ (f' t) :=
    (ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).continuous.comp hf'
  have h := poincare_simplex unitSeg (u := f)
    (u' := fun t => ContinuousLinearMap.toSpanSingleton ℝ (f' t))
    (fun t _ => (hf t).hasFDerivAt.hasFDerivWithinAt) hd.continuousOn norm_unitSeg_sub_le
  simp only [ContinuousLinearMap.norm_toSpanSingleton, Real.norm_eq_abs, sq_abs] at h
  rwa [average_unitSeg hc, average_unitSeg (by fun_prop), average_unitSeg (by fun_prop),
    poincareConstant_line, one_pow, mul_one] at h

/-- The normals of a tetrahedron. -/
theorem norm_outwardNormal_space (s : Affine.Simplex ℝ (Space 3) 3) (i : Fin 4) :
    ‖(2 : ℝ) • outwardNormal s i‖ = 2 := by
  rw [norm_smul, norm_outwardNormal, mul_one, Real.norm_ofNat]

/-! ## Scalar elements -/

/-- The derivative of `x ^ 2` in the plane is Lipschitz continuous with constant two. -/
theorem lipschitz_sq (x y : Plane) : ‖(2 * y 0) • dx 0 - (2 * x 0) • dx 0‖ ≤ 2 * ‖y - x‖ := by
  have h1 : ‖dx 0‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]
    exact PiLp.norm_apply_le x 0
  have h2 : ‖y 0 - x 0‖ ≤ ‖y - x‖ := PiLp.norm_apply_le (y - x) 0
  rw [← sub_smul, norm_smul, ← mul_sub, norm_mul, Real.norm_ofNat]
  nlinarith [norm_nonneg (y 0 - x 0), norm_nonneg (dx 0)]

/-- **The errors of degree one on the triangle** for `x ^ 2`. -/
theorem p1Interp_error_plane {x : Plane} (hx : x ∈ convexHull ℝ (Set.range (ref 2))) (v : Plane) :
    ‖p1Interp (ref 2) (fun x => x 0 ^ 2) x - x 0 ^ 2‖ ≤
      2 / 4 * (1 - 1 / Fintype.card (Fin 3)) * √2 ^ 2 ∧
    ‖∑ i, ((ref 2).coord i).linear v • (ref 2 i) 0 ^ 2 - ((2 * x 0) • dx 0) v‖ ≤
      2 / 2 * √2 ^ 2 * ∑ i, |((ref 2).coord i).linear v| :=
  ⟨norm_sub_p1Interp_le zero_le_two (fun x _ => (hasFDerivAt_sq 0 x).hasFDerivWithinAt)
      (fun x _ y _ => lipschitz_sq x y) norm_ref_sub_le hx,
    norm_fderiv_sub_p1Interp_le (g := fun x : Plane => x 0 ^ 2) zero_le_two
      (fun x _ => (hasFDerivAt_sq 0 x).hasFDerivWithinAt) (fun x _ y _ => lipschitz_sq x y)
      norm_ref_sub_le hx v⟩

theorem p1Interp_at_vertex (g : Plane → ℝ) :
    p1Interp (ref 2) g 0 = g 0 ∧ p1Interp unitSeg (fun x => x ^ 5) 1 = 1 := by
  refine ⟨p1Interp_vertex (ref 2) g 0, ?_⟩
  have h := p1Interp_vertex unitSeg (fun x : ℝ => x ^ 5) 1
  simpa using h

/-- **The variance of a linear function** on an interval of length `h` is `h² / 12`. -/
theorem average_linear_sq (c : ℝ) : simplexAverage unitSeg (fun x => (c * x) ^ 2) = c ^ 2 / 3 := by
  rw [average_unitSeg (by fun_prop)]
  simp only [mul_pow]
  rw [intervalIntegral.integral_const_mul, integral_pow]
  norm_num
  ring

/-- The products of the coordinates. -/
theorem average_coords : simplexAverage (ref 2) (fun x => (ref 2).coord 0 x * (ref 2).coord 0 x) =
    1 / 6 ∧ simplexAverage (ref 2) (fun x => (ref 2).coord 0 x * (ref 2).coord 1 x) = 1 / 12 := by
  rw [simplexAverage_coord_mul_coord, simplexAverage_coord_mul_coord]
  norm_num

theorem average_coords_unit :
    simplexAverage unitSeg (fun x => unitSeg.coord 0 x * unitSeg.coord 1 x) = 1 / 6 := by
  rw [simplexAverage_coord_mul_coord]
  norm_num

/-- **The maximum of the bubble of the interval** is `1 / 4`. -/
theorem bubble_max_unit {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ bubble unitSeg x ∧
    bubble unitSeg x ≤ 1 / 4 := by
  have h := bubble_le (mem_unitSeg_iff.2 hx)
  norm_num at h ⊢
  exact h

theorem miniCorrection_boundary (v : ℝ → ℝ) :
    miniCorrection unitSeg v 0 = 0 ∧ miniCorrection unitSeg v 1 = 0 :=
  ⟨miniCorrection_eq_zero v (i := 1) (by simp), miniCorrection_eq_zero v (i := 0) (by simp)⟩

theorem miniCorrection_orthogonal_plane (v : Plane → Plane) (hv : Continuous v) :
    simplexAverage (ref 2) (fun x => dx 1 (v x - miniCorrection (ref 2) v x)) = 0 :=
  simplexAverage_clm_miniCorrection (dx 1) hv.continuousOn

/-- The derivative of the correction of a constant. -/
theorem lineDeriv_miniCorrection (c x : ℝ) :
    lineDeriv ℝ (miniCorrection unitSeg fun _ => c) x 1 = 6 * (1 - 2 * x) * c := by
  rw [(hasLineDerivAt_miniCorrection _ x 1).lineDeriv, bubbleDeriv_unitSeg, average_bubble.2,
    simplexAverage_const, smul_eq_mul]
  ring

/-- **The sum of the gradients of the coordinates**, the number of the shape of the triangle. -/
theorem sum_gradients : ∑ k, ∑ i, ((ref 2).coord i).linear
    (EuclideanSpace.basisFun (Fin 2) ℝ k) ^ 2 = 4 := by
  simp [Fin.sum_univ_two, Fin.sum_univ_three]
  norm_num

theorem sum_gradients_comm : ∑ i, ∑ k, ((ref 2).coord i).linear
    (EuclideanSpace.basisFun (Fin 2) ℝ k) ^ 2 = 4 := by
  rw [sum_comm, sum_gradients]

/-- **The energy of the correction on the triangle**, with the constant `20 * 4`. -/
theorem miniCorrection_energy_plane {v : Plane → ℝ} (hv : Continuous v) :
    ∑ k, simplexAverage (ref 2) (fun x => ‖lineDeriv ℝ (miniCorrection (ref 2) v) x
      (EuclideanSpace.basisFun (Fin 2) ℝ k)‖ ^ 2) ≤
        80 * simplexAverage (ref 2) fun x => ‖v x‖ ^ 2 := by
  have h := miniCorrection_energy_le (ref 2) (EuclideanSpace.basisFun (Fin 2) ℝ) hv.continuousOn
  rw [miniConstant_values.2, sum_gradients_comm] at h
  exact h.trans_eq (by norm_num)

/-- The same on a mesh of two equal triangles, with weights `1 / 2`. -/
theorem sum_miniCorrection_energy {v : Plane → ℝ} (hv : Continuous v) :
    ∑ _ : Bool, 1 / 2 * ∑ k, simplexAverage (ref 2) (fun x =>
      ‖lineDeriv ℝ (miniCorrection (ref 2) v) x (EuclideanSpace.basisFun (Fin 2) ℝ k)‖ ^ 2) ≤
        20 * (2 ^ 2 * simplexAverage (ref 2) fun x => ‖v x‖ ^ 2) := by
  have h := sum_miniCorrection_energy_le (𝒯 := Bool) (b := fun _ => ref 2)
    (EuclideanSpace.basisFun (Fin 2) ℝ) (ω := fun _ => 1 / 2) (fun _ => by norm_num)
    (r := fun _ => v) (fun _ => hv.continuousOn) (c := 2)
    (A := simplexAverage (ref 2) fun x => ‖v x‖ ^ 2) (by
      rw [sum_gradients_comm, Fintype.sum_bool]
      exact le_of_eq (by ring))
  rwa [miniConstant_values.2] at h

theorem sum_miniCorrection_energy_unit (c : ℝ) :
    ∑ _ : Unit, 1 * ∑ k, simplexAverage unitSeg (fun x =>
      ‖lineDeriv ℝ (miniCorrection unitSeg fun _ => c) x
        (OrthonormalBasis.singleton (Fin 1) ℝ k)‖ ^ 2) ≤ 6 * (√2 ^ 2 * c ^ 2) := by
  have h := sum_miniCorrection_energy_le (𝒯 := Unit) (b := fun _ => unitSeg)
    (OrthonormalBasis.singleton (Fin 1) ℝ) (ω := fun _ => 1) (fun _ => zero_le_one)
    (r := fun _ _ => c) (fun _ => continuousOn_const) (c := √2) (A := c ^ 2) (by
      simp [simplexAverage_const, Fin.sum_univ_two]
      norm_num)
  rwa [miniConstant_values.1] at h

/-! ## Lagrange and Hermite -/

theorem lagrangeInterp_node_plane (f : Plane → ℝ) :
    lagrangeInterp (ref 2) 3 f (!₂[1 / 3, 2 / 3]) = f (!₂[1 / 3, 2 / 3]) := by
  have h := lagrangeInterp_node (b := ref 2) three_ne_zero f ⟨![0, 1, 2], rfl⟩
  rwa [lagrangeNode_plane] at h

theorem lagrangeNode_mem_plane (α : MultiIndex (Fin 3) 4) :
    lagrangeNode (ref 2) α ∈ convexHull ℝ (Set.range (ref 2)) := lagrangeNode_mem four_ne_zero α

/-- **The estimate for the sine**, with degree one on the unit interval: `1 / 2`. -/
theorem lagrangeInterp_sin {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |lagrangeInterp unitSeg 1 Real.sin x - Real.sin x| ≤ 1 / 2 := by
  refine (abs_lagrangeInterp_sub_le (M := 1) one_ne_zero (fun y _ => Real.contDiff_sin.contDiffAt)
    (fun y _ => ?_) norm_unitSeg_sub_le (mem_unitSeg_iff.2 hx)).trans_eq (by norm_num)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  exact Real.abs_iteratedDeriv_sin_le_one _ _

/-- **All the values in the nodes are possible**, on a tetrahedron with twenty nodes. -/
theorem lagrange_exists (c : MultiIndex (Fin 4) 3 → ℝ) :
    ∃! p, p ∈ polySimplex (ref 3) 3 ∧ ∀ α, p (lagrangeNode (ref 3) α) = c α :=
  existsUnique_lagrange (ref 3) three_ne_zero c

/-- The traces on a common face, in any dimension. -/
theorem lagrange_conforming_any {n k : ℕ} (b : AffineBasis (Fin (n + 2)) ℝ (Space (n + 1)))
    (hk : k ≠ 0) {p : Space (n + 1) → ℝ} (hp : p ∈ polySimplex b k)
    (h : ∀ α : MultiIndex (Fin (n + 2)) k, α.val 0 = 0 → p (lagrangeNode b α) = 0)
    {y : Space (n + 1)} (hy : b.coord 0 y = 0) : p y = 0 :=
  (lagrange_trace_eq (b' := b) (p := 0) (p' := p) (fun _ _ => rfl) hk (Submodule.zero_mem _) hp
    (fun α h0 => h α h0) hy).trans rfl

/-- A polynomial that is zero on a triangle is zero everywhere. -/
theorem zero_of_zero_on_triangle {p : Plane → ℝ} (hp : p ∈ polySimplex (ref 2) 5)
    (h : ∀ x ∈ convexHull ℝ (Set.range (ref 2)), p x = 0) : p (!₂[10, -7]) = 0 := by
  rw [eq_zero_of_mem_polySimplex hp h]
  rfl

/-- The square is not affine, on the interval. -/
theorem sq_notMem_linear : (fun x : ℝ => x ^ 2) ∉ polySimplex unitSeg 1 := fun h => by
  obtain ⟨g, hg⟩ := exists_affineMap_eq h
  have h1 := affine_apply_eq_sum unitSeg g 2
  have k (x : ℝ) : g x = x ^ 2 := congrFun hg x
  norm_num [k, Fin.sum_univ_two] at h1

/-- The polynomials do not depend on the simplex: a triangle and its mirror image. -/
theorem polySimplex_mirror (k : ℕ) :
    polySimplex (ref 2) k = polySimplex (mirror (ref 2)) k :=
  le_antisymm (polySimplex_le _ _ k) (polySimplex_le _ _ k)

/-- **The dimension of a space with two conditions**: the polynomials of degree two on the interval
that are zero at the endpoints. -/
theorem finrank_bubbles_pos : FiniteDimensional ℝ (polySimplex unitSeg 2 →ₗ[ℝ] ℝ × ℝ) ∧
    Module.finrank ℝ (polySimplex unitSeg 2) = 3 :=
  ⟨inferInstance, by rw [finrank_polySimplex _ two_ne_zero (d := 1) (by simp)]; rfl⟩

theorem injective_of_surjective_poly (L : polySimplex (ref 2) 3 →ₗ[ℝ] polySimplex (ref 2) 3)
    (h : Function.Surjective L) : Function.Injective L :=
  LinearMap.injective_iff_surjective.2 h

/-- **The Hermite interpolation of the sine** on the unit interval. -/
theorem hermiteInterp_sin {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |hermiteInterp unitSeg Real.sin x - Real.sin x| ≤ 1 / 2 := by
  refine (abs_hermiteInterp_sub_le (M := 1) (fun y _ => Real.contDiff_sin.contDiffAt)
    (fun y _ => ?_) norm_unitSeg_sub_le (mem_unitSeg_iff.2 hx)).trans_eq (by norm_num)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  exact Real.abs_iteratedDeriv_sin_le_one _ _

/-- **The norm of the basis of Hermite**: data at most one give values at most nine. -/
theorem abs_hermite_le {F : Fin 3 → ℝ} {G : Fin 3 → Fin 3 → ℝ} {H : Finset (Fin 3) → ℝ}
    (hG : ∀ i, G i i = 0) (h1 : ∀ i, |F i| ≤ 1) (h2 : ∀ i j, |G i j| ≤ 1) (h3 : ∀ s, |H s| ≤ 1)
    {x : Plane} (hx : x ∈ convexHull ℝ (Set.range (ref 2))) :
    |hermiteSimplex (ref 2) F G H x| ≤ 9 :=
  (abs_hermiteSimplex_le hG h1 h2 zero_le_one (fun s _ => h3 s) hx).trans_eq (by norm_num)

/-- The partition of unity. -/
theorem hermite_partition (x : ℝ) : (1 - x) ^ 2 * (3 - 2 * (1 - x)) + x ^ 2 * (3 - 2 * x) = 1 := by
  have h := sum_hermite_eq_one (b := unitSeg) x
  have h1 : powersetCard 3 (univ : Finset (Fin 2)) = ∅ := by decide
  simpa [h1, Fin.sum_univ_two] using h

theorem hermite_partition_plane (x : Plane) :
    ∑ i, (ref 2).coord i x ^ 2 * (3 - 2 * (ref 2).coord i x) =
      1 - 6 * ∑ s ∈ powersetCard 3 univ, ∏ i ∈ s, (ref 2).coord i x := by
  linarith [sum_hermite_eq_one (b := ref 2) x]

/-- On an edge the function is the cubic of Hermite. -/
theorem hermite_edge_cubic (F : Fin 3 → ℝ) {G : Fin 3 → Fin 3 → ℝ} (hG : ∀ i, G i i = 0)
    (H : Finset (Fin 3) → ℝ) (t : ℝ) :
    hermiteSimplex (ref 2) F G H (ref 2 1 + t • (ref 2 2 - ref 2 1)) =
      (hermiteCubic 0 1 (F 1) (F 2) (G 1 2) (-G 2 1)).eval t :=
  hermiteSimplex_edge_eq_eval hG (by decide) t

theorem hermite_edge_cubic_unit (F : Fin 2 → ℝ) (a b t : ℝ) (H : Finset (Fin 2) → ℝ) :
    hermiteSimplex unitSeg F ![![0, a], ![b, 0]] H t =
      (hermiteCubic 0 1 (F 0) (F 1) a (-b)).eval t := by
  have h := hermiteSimplex_edge_eq_eval (b := unitSeg) (F := F) (G := ![![0, a], ![b, 0]]) (H := H)
    (fun i => by fin_cases i <;> rfl) (i := 0) (j := 1) (by decide) t
  simpa using h

/-- **Continuity between two triangles** with the same data on the common edge. -/
theorem hermite_conforming {p p' : Plane → ℝ} (hp : p ∈ polySimplex (ref 2) 3)
    (hp' : p' ∈ polySimplex (mirror (ref 2)) 3) (hF : ∀ i ≠ 0, p' (ref 2 i) = p (ref 2 i))
    (hG : ∀ i j, i ≠ 0 → j ≠ 0 → lineDeriv ℝ p' (ref 2 i) (ref 2 j - ref 2 i) =
      lineDeriv ℝ p (ref 2 i) (ref 2 j - ref 2 i)) : p' (!₂[1 / 2, 1 / 2]) = p (!₂[1 / 2, 1 / 2]) :=
  hermite_trace_eq (fun i hi => mirror_of_ne (ref 2) hi) hp hp' hF hG (fun s hs h0 => by
    have h1 : s = univ := (card_eq_iff_eq_univ s).1 (by rw [hs]; rfl)
    exact absurd (h1 ▸ mem_univ 0) h0) (by norm_num [Fin.sum_univ_two])

/-- On the interval only the value in the point counts. -/
theorem hermite_trace_unit {p p' : ℝ → ℝ} (hp : p ∈ polySimplex unitSeg 3)
    (hp' : p' ∈ polySimplex unitSeg 3) (h : p' 1 = p 1)
    (hd : lineDeriv ℝ p' 1 0 = lineDeriv ℝ p 1 0) : p' 1 = p 1 :=
  hermite_trace_eq (b := unitSeg) (b' := unitSeg) (l := 0) (fun _ _ => rfl) hp hp'
    (fun i hi => by fin_cases i; exacts [absurd rfl hi, h])
    (fun i j hi hj => by
      fin_cases i <;> fin_cases j
      · exact absurd rfl hi
      · exact absurd rfl hi
      · exact absurd rfl hj
      · simpa using hd)
    (fun s hs _ => absurd (card_le_univ s) (by rw [hs]; decide)) (by simp)

theorem hermite_exists (F : Fin 3 → ℝ) (H : Finset (Fin 3) → ℝ) :
    ∃! p, p ∈ polySimplex (ref 2) 3 ∧ (∀ i, p (ref 2 i) = F i) ∧
      (∀ i j, lineDeriv ℝ p (ref 2 i) (ref 2 j - ref 2 i) = (fun _ _ => 0) i j) ∧
      ∀ s : Finset (Fin 3), s.card = 3 → p (faceBarycentre (ref 2) s) = H s :=
  existsUnique_hermite (ref 2) F (G := fun _ _ => 0) (fun _ => rfl) H

theorem faceBarycentre_mem_plane : faceBarycentre (ref 2) univ ∈
    convexHull ℝ (Set.range (ref 2)) ∧
      faceBarycentre (ref 3) {1, 2, 3} ∈ convexHull ℝ (Set.range (ref 3)) :=
  ⟨faceBarycentre_mem (by simp), faceBarycentre_mem (by decide)⟩

end NumericalAnalysis.Test
