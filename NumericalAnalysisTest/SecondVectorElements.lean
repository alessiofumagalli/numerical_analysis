/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysisTest.SecondElements

/-!
# Vector elements, second cases

General functions on the interval, where every interpolation has a formula, a bilinear map on the
square, a rotation, and the tetrahedron.
-/

@[expose] public section

open Finset MeasureTheory
open scoped Nat InnerProductSpace

namespace NumericalAnalysis.Test

attribute [-simp] AffineBasis.linear_eq_sumCoords

/-! ## Crouzeix-Raviart -/

/-- The mean value of the affine function is the one of the values on the faces. -/
theorem average_crAffine (a b c : ℝ) : simplexAverage unitSeg (crAffine unitSeg ![a, b]) =
    (a + b) / 2 ∧ simplexAverage (ref 2) (crAffine (ref 2) ![a, b, c]) = (a + b + c) / 3 := by
  rw [simplexAverage_crAffine, simplexAverage_crAffine]
  simp only [Fin.sum_univ_succ, smul_eq_mul]
  constructor <;> simp <;> ring

/-- **The fundamental theorem of calculus**: the slope of the interpolation is the mean value of
the derivative. -/
theorem crInterp_slope {f f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : Continuous f') :
    (crInterp unitSeg f).linear 1 = ∫ t in (0 : ℝ)..1, f' t := by
  rw [crInterp_linear (u' := fun t => toMap (f' t))
    (fun t _ => (hf t).hasFDerivAt.hasFDerivWithinAt) (continuous_toMap hf').continuousOn]
  simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  exact average_unitSeg hf'

/-- **The Lebesgue constant of the triangle** is three, attained at the vertices. -/
theorem sum_abs_cr_plane {x : Plane} (hx : x ∈ convexHull ℝ (Set.range (ref 2))) :
    ∑ i, |1 - ((1 : ℕ) + 1) * (ref 2).coord i x| ≤ 3 ∧
      ∑ i, |1 - ((1 : ℕ) + 1) * (ref 2).coord i (ref 2 1)| = 3 := by
  constructor
  · exact (sum_abs_cr_le hx).trans_eq (by norm_num)
  · simp only [AffineBasis.coord_apply, Fin.sum_univ_succ]
    norm_num

/-- **The linear interpolation of a function with a Lipschitz continuous derivative.** -/
theorem crInterp_error_unit {f f' : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hf : ∀ t, HasDerivAt f (f' t) t)
    (hf' : Continuous f') (hL : ∀ s t, |f' s - f' t| ≤ M * |s - t|) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |x * f 1 + (1 - x) * f 0 - f x| ≤ M / 2 ∧ |(crInterp unitSeg f).linear 1 - f' x| ≤ M := by
  have h (s t : ℝ) : ‖toMap (f' t) - toMap (f' s)‖ ≤ M * ‖t - s‖ := by
    rw [norm_toMap_sub]
    exact hL t s
  constructor
  · rw [← crInterp_unitSeg]
    exact (norm_crInterp_sub_le hM (fun t _ => (hf t).hasFDerivAt) (fun s _ t _ => h s t)
      norm_unitSeg_sub_le (mem_unitSeg_iff.2 hx)).trans_eq (by norm_num)
  · have h1 := norm_crInterp_linear_sub_le hM
      (fun t _ => (hf t).hasFDerivAt.hasFDerivWithinAt) (continuous_toMap hf').continuousOn
      (fun s _ t _ => h s t) norm_unitSeg_sub_le (mem_unitSeg_iff.2 hx) 1
    simpa using h1

/-- **Fortin's property on two intervals** with weights: the energy is that of the increments. -/
theorem cr_fortin_unit {f f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : Continuous f') :
    (f 1 - f 0) ^ 2 ≤ ∫ t in (0 : ℝ)..1, f' t ^ 2 := by
  have h := (cr_fortin (𝒯 := Unit) (b := fun _ => unitSeg) (ω := fun _ => 1) (u := f)
    (u' := fun _ t => toMap (f' t)) (fun _ => zero_le_one) (OrthonormalBasis.singleton (Fin 1) ℝ)
    (fun _ t _ => (hf t).hasFDerivAt.hasFDerivWithinAt)
    (fun _ => (continuous_toMap hf').continuousOn) fun _ => 1).2
  have h1 : simplexAverage unitSeg (fun t => f' t ^ 2) = ∫ t in (0 : ℝ)..1, f' t ^ 2 :=
    average_unitSeg (by fun_prop)
  have h2 : (crInterp unitSeg f).linear 1 = f 1 - f 0 := by
    rw [crInterp_slope hf hf', intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hf t)
      (hf'.intervalIntegrable _ _)]
  simpa [h1, h2] using h

/-- **The inf-sup condition on the interval** with a boundary condition in one point: the constant
is one. -/
theorem cr_infsup_unit : ∃ g : Unit → ℝ →ᵃ[ℝ] ℝ, IsCRFamily (fun _ => unitSeg) {{0}} g ∧
    (∀ K, LinearMap.trace ℝ ℝ (g K).linear = 1) ∧
      1 ^ 2 * ∑ K, 1 * ∑ k, ‖(g K).linear (OrthonormalBasis.singleton (Fin 1) ℝ k)‖ ^ 2 ≤
        ∑ _ : Unit, 1 * (1 : ℝ) ^ 2 := by
  refine cr_inf_sup (𝒯 := Unit) (ω := fun _ => 1) (u := fun x => x) (u' := fun _ _ => .id ℝ _)
    (q := fun _ => 1) (fun _ => zero_le_one) _ ?_ (fun _ x _ => hasFDerivWithinAt_id x _)
    (fun _ => continuousOn_const) (fun _ => ?_) ?_
  · rintro s rfl x hx
    simpa using hx
  · simp [simplexAverage_const]
  · have h : ‖OrthonormalBasis.singleton (Fin 1) ℝ 0‖ ^ 2 = 1 := by
      rw [OrthonormalBasis.norm_eq_one, one_pow]
    simp only [simplexAverage_const, Finset.univ_unique, sum_singleton, one_mul, one_pow]
    exact h.le

/-! ## BDM on the square -/

/-- The identity has the fluxes zero and one. -/
theorem bdm1Square_identity :
    bdm1Square ![0, 0] ![1, 1] ![0, 0] ![1, 1] = fun p => p := by
  ext p <;> simp [bdm1Square, edgeLine]

theorem isBDM1Square_identity : IsBDM1Square fun p => p :=
  bdm1Square_identity ▸ isBDM1Square_bdm1Square ![0, 0] ![1, 1] ![0, 0] ![1, 1]

/-- **The field with all the normal components equal to one is constant.** -/
theorem bdm1Square_constant {v : ℝ × ℝ → ℝ × ℝ} (hv : IsBDM1Square v)
    (h : ∀ t, (v (0, t)).1 = 1 ∧ (v (1, t)).1 = 1 ∧ (v (t, 0)).2 = 1 ∧ (v (t, 1)).2 = 1) :
    v = fun _ => (1, 1) := by
  refine (existsUnique_bdm1Square ![1, 1] ![1, 1] ![1, 1] ![1, 1]).unique ⟨hv, fun t => ?_⟩
    ⟨⟨1, 0, 0, 1, 0, 0, 0, 0, fun x y => by ext <;> simp⟩, fun t => ?_⟩
  · simpa [edgeLine] using h t
  · simp [edgeLine]

/-- **The maximum of the interpolation** of a field with values at most one. -/
theorem bdm1SquareInterp_bound {f : ℝ × ℝ → ℝ} (hf : ∀ p, |f p| ≤ 1) {p : ℝ × ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ × ℝ) 1) : ‖bdm1SquareInterp (fun p => (f p, 0)) p‖ ≤ 3 := by
  refine (norm_bdm1SquareInterp_le (C := 1) (fun q _ => ?_) hp).trans_eq (mul_one 3)
  simp [Prod.norm_def, hf q]

theorem bdm1SquareInterp_bound_identity {p : ℝ × ℝ} (hp : p ∈ Set.Icc (0 : ℝ × ℝ) 1) :
    bdm1SquareInterp (fun p => p) p = p ∧ ‖bdm1SquareInterp (fun p => p) p‖ ≤ 3 * 1 := by
  refine ⟨by rw [bdm1SquareInterp_eq_self isBDM1Square_identity],
    norm_bdm1SquareInterp_le (fun q hq => ?_) hp⟩
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq
  exact max_le (abs_le.2 ⟨by linarith [h1, (Prod.fst_zero : (0 : ℝ × ℝ).1 = 0)], h3⟩)
    (abs_le.2 ⟨by linarith [h2, (Prod.snd_zero : (0 : ℝ × ℝ).2 = 0)], h4⟩)

/-- **A linear field has no error**: the estimate with the Lipschitz constant zero. -/
theorem bdm1SquareInterp_linear (A : ℝ × ℝ →L[ℝ] ℝ × ℝ) {p : ℝ × ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ × ℝ) 1) : bdm1SquareInterp (fun p => A p) p = A p := by
  have h := norm_bdm1SquareInterp_sub_le (v := fun p => A p) (v' := fun _ => A) le_rfl
    (fun _ _ => A.hasFDerivAt) (fun _ _ _ _ => by simp) hp
  rw [mul_zero] at h
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h)

/-! ## A bilinear map -/

/-- **The square with a side stretched**: a bilinear map, not affine, whose image is a trapezium. -/
def trapezium (p : ℝ × ℝ) : ℝ × ℝ := (p.1 * (1 + p.2), p.2)

/-- The variable part of its derivative. -/
noncomputable def trapeziumSecond : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
      ((ContinuousLinearMap.inl ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) +
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
      ((ContinuousLinearMap.inl ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ ℝ))

/-- Its derivative. -/
noncomputable def trapeziumDeriv (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  ContinuousLinearMap.id ℝ _ + trapeziumSecond p

theorem trapeziumDeriv_apply (p v : ℝ × ℝ) :
    trapeziumDeriv p v = ((1 + p.2) * v.1 + p.1 * v.2, v.2) := by
  ext <;> simp [trapeziumDeriv, trapeziumSecond]
  ring

theorem hasFDerivAt_trapezium (p : ℝ × ℝ) : HasFDerivAt trapezium (trapeziumDeriv p) p := by
  have h := ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).mul
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).const_add 1)).prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
  refine h.congr_fderiv ?_
  ext <;> simp [trapeziumDeriv, trapeziumSecond]

theorem hasFDerivAt_trapeziumDeriv (p : ℝ × ℝ) :
    HasFDerivAt trapeziumDeriv trapeziumSecond p :=
  trapeziumSecond.hasFDerivAt.const_add _

/-- **The jacobian** is the length of the horizontal section. -/
theorem jacobian_trapezium (p : ℝ × ℝ) :
    cross (trapeziumDeriv p (1, 0)) (trapeziumDeriv p (0, 1)) = 1 + p.2 := by
  simp [trapeziumDeriv_apply, cross]

theorem apply_piola_trapezium (u : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) :
    trapeziumDeriv p (piola trapezium trapeziumDeriv u p) = (1 + p.2) • u (trapezium p) := by
  rw [apply_piola, jacobian_trapezium]

/-- **The flux through the oblique side** of the field `(1, 0)` is one, its height; through the
lower side it is zero. -/
theorem flux_piola_trapezium :
    ∫ t in (0 : ℝ)..1, (piola trapezium trapeziumDeriv (fun _ => (1, 0)) (1, t)).1 = 1 ∧
      ∫ t in (0 : ℝ)..1, (piola trapezium trapeziumDeriv (fun _ => (1, 0)) (t, 0)).2 = 0 := by
  have h := integral_piola_edge (u := fun _ => (1, 0)) hasFDerivAt_trapezium 1 0
  have h1 (t : ℝ) : deriv (fun t => trapezium (1, t)) t = (1, 1) := by
    have h2 : HasDerivAt (fun t : ℝ => ((1 : ℝ) * (1 + t), t)) (1, 1) t :=
      HasDerivAt.prodMk (by simpa using (hasDerivAt_id t).const_add 1) (hasDerivAt_id t)
    exact h2.deriv
  have h3 (t : ℝ) : deriv (fun t => trapezium (t, 0)) t = (1, 0) := by
    have h2 : HasDerivAt (fun t : ℝ => (t * (1 + 0), (0 : ℝ))) (1, 0) t :=
      HasDerivAt.prodMk (by simpa using (hasDerivAt_id t).mul_const (1 + 0)) (hasDerivAt_const t _)
    exact h2.deriv
  rw [h.1, h.2]
  simp [h1, h3, cross]

/-- **The divergence on the trapezium**: twice the area `3 / 2`, for the field `(x, y)`. -/
theorem divergence_bdm1_trapezium (x y : ℝ) :
    deriv (fun x => (bdm1SquareInterp (piola trapezium trapeziumDeriv fun p => p) (x, y)).1) x +
      deriv (fun y => (bdm1SquareInterp (piola trapezium trapeziumDeriv fun p => p) (x, y)).2) y =
        3 := by
  rw [integral_divergence_bdm1_piola hasFDerivAt_trapezium (F'' := fun _ => trapeziumSecond)
    hasFDerivAt_trapeziumDeriv continuous_const (u := fun p => p) (u' := fun _ => .id ℝ _)
    (fun p => hasFDerivAt_id p) continuous_const]
  simp only [jacobian_trapezium]
  norm_num
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  norm_num

/-- Its jacobian is positive, from the values at the vertices. -/
theorem jacobian_trapezium_pos {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) : 0 < cross ((1, 0) + y • (1, 0)) ((0, 1) + x • (1, 0)) :=
  bilinear_jacobian_pos (by norm_num [cross]) (by norm_num [cross]) (by norm_num [cross])
    (by norm_num [cross]) hx hy

/-! ## Raviart-Thomas and BDM -/

theorem rt0Interp_space : rt0Interp (ref 3) (fun i => simplexMeasure (ref 3 ∘ i.succAbove))
    (fun x => x) = fun x => x :=
  rt0Interp_eq_self (isFaceMeasure_simplexMeasure (ref 3)) ⟨0, 1, by ext x; simp⟩

/-- **The field of BDM on a tetrahedron** with one normal component different from zero. -/
theorem bdm1Field_space : bdm1Field (ref 3) (Pi.single 1 (Pi.single 0 1)) (ref 3 0) =
    ref 3 0 - ref 3 1 ∧ bdm1Field (ref 3) (Pi.single 1 (Pi.single 0 1)) (ref 3 2) = 0 := by
  rw [bdm1Field_vertex, bdm1Field_vertex]
  simp [Pi.single_apply, ite_apply]

/-- The normal component on a face is the one given, linear. -/
theorem bdm1_normal_plane (τ : Fin 3 → Fin 3 → ℝ) (t : ℝ) :
    -((ref 2).coord 1).linear (bdm1Field (ref 2) τ (!₂[0, t])) = (1 - t) * τ 1 0 + t * τ 1 2 := by
  have h := bdm1_normal_eq (b := ref 2) τ (i := 1) (y := !₂[0, t]) (by simp)
  rw [h]
  simp [Fin.sum_univ_succ]

theorem bdm1_normal_unitSeg (s t : ℝ) :
    -(unitSeg.coord 0).linear (bdm1Field unitSeg ![![0, s], ![t, 0]] 1) = s := by
  have h := bdm1_normal_eq (b := unitSeg) ![![0, s], ![t, 0]] (i := 0) (y := 1) (by simp)
  rw [h]
  simp [Fin.sum_univ_two]

/-- The values in the vertices, with the moments of the endpoints. -/
theorem bdm1Dof_const (c : ℝ) : bdm1Dof unitSeg ![.dirac 1, .dirac 0] (fun _ => c) 0 1 = c ∧
    bdm1Dof unitSeg ![.dirac 1, .dirac 0] (fun _ => c) 1 0 = -c := bdm1Dof_unitSeg fun _ => c

/-- **The two interpolations have the same divergence.** -/
theorem divergence_bdm1Interp (v : Plane → Plane) (hv : Continuous v) (x : Plane) :
    LinearMap.trace ℝ Plane (fderiv ℝ (bdm1Interp (ref 2)
      (fun i => simplexMeasure (ref 2 ∘ i.succAbove)) v) x) =
    LinearMap.trace ℝ Plane (fderiv ℝ (rt0Interp (ref 2)
      (fun i => simplexMeasure (ref 2 ∘ i.succAbove)) v) x) :=
  trace_fderiv_bdm1Interp isFaceMeasure_plane hv.continuousOn x

theorem derivative_bdm1Interp (v : ℝ → ℝ) (hv : Continuous v) (x : ℝ) :
    LinearMap.trace ℝ ℝ (fderiv ℝ (bdm1Interp unitSeg ![.dirac 1, .dirac 0] v) x) = v 1 - v 0 := by
  rw [trace_fderiv_bdm1Interp isFaceMeasure_dirac hv.continuousOn]
  have h : rt0Interp unitSeg ![.dirac 1, .dirac 0] v = fun x => v 0 + (v 1 - v 0) * x := by
    ext x
    rw [rt0Interp_unitSeg]
    ring
  have h1 : HasFDerivAt (fun x => v 0 + (v 1 - v 0) * x)
      ((v 1 - v 0) • ContinuousLinearMap.id ℝ ℝ) x :=
    ((hasFDerivAt_id x).const_mul (v 1 - v 0)).const_add _
  rw [h, h1.fderiv]
  simp

/-- The sum of the norms of the derivatives of the coordinates of the interval. -/
theorem sum_norm_coord_unitSeg :
    ∑ i, ‖(unitSeg.coord i).linear.toContinuousLinearMap‖ = 2 := by
  have h (i : Fin 2) : (unitSeg.coord i).linear.toContinuousLinearMap = toMap (![-1, 1] i) := by
    ext
    fin_cases i <;> simp
  simp only [h, ContinuousLinearMap.norm_toSpanSingleton]
  rw [Fin.sum_univ_two]
  norm_num

/-- **The errors on the interval** of a function with Lipschitz constant `L`: `2 L`. -/
theorem rt0Interp_error_unit {v : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hv : ∀ s t, |v s - v t| ≤ L * |s - t|) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |(1 - x) * v 0 + x * v 1 - v x| ≤ 2 * L := by
  have h := norm_rt0Interp_sub_le isFaceMeasure_dirac norm_unitSeg_sub_le hL
    (fun s _ t _ => hv s t) (mem_unitSeg_iff.2 hx)
  rw [rt0Interp_unitSeg, sum_norm_coord_unitSeg] at h
  exact h.trans_eq (by ring)

theorem bdm1Interp_bound_unit {v : ℝ → ℝ} (hv : ∀ t, |v t| ≤ 1) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) : ‖bdm1Interp unitSeg ![.dirac 1, .dirac 0] v x‖ ≤ 2 := by
  refine (norm_bdm1Interp_le (C := 1) isFaceMeasure_dirac norm_unitSeg_sub_le (fun t _ => hv t)
    (mem_unitSeg_iff.2 hx)).trans_eq ?_
  rw [sum_norm_coord_unitSeg]
  norm_num

theorem bdm1Interp_bound_plane {v : Plane → Plane} (hv : ∀ x, ‖v x‖ ≤ 1) :
    ‖bdm1Interp (ref 2) (fun i => simplexMeasure (ref 2 ∘ i.succAbove)) v 0‖ ≤
      (Fintype.card (Fin 3) - 1) ^ 2 * 1 * √2 *
        ∑ i, ‖((ref 2).coord i).linear.toContinuousLinearMap‖ :=
  norm_bdm1Interp_le isFaceMeasure_plane norm_ref_sub_le (fun x _ => hv x)
    (subset_convexHull ℝ _ ⟨0, rfl⟩)

/-- **The linear fields have no error**: the estimate with the constant zero. -/
theorem bdm1Interp_linear (A : Plane →L[ℝ] Plane) :
    bdm1Interp (ref 2) (fun i => simplexMeasure (ref 2 ∘ i.succAbove)) (fun x => A x) 0 = 0 := by
  have h := norm_bdm1Interp_sub_le (v := fun x => A x) isFaceMeasure_plane norm_ref_sub_le
    (v' := fun _ => A) le_rfl (fun _ _ => A.hasFDerivAt) (fun _ _ _ _ => by simp)
    (subset_convexHull ℝ _ ⟨0, rfl⟩)
  simpa using h

/-- **Conservation on the interval.** -/
theorem conservation_unit {v v' : ℝ → ℝ} (hv : ∀ t, HasDerivAt v (v' t) t) (hv' : Continuous v') :
    ∫ x in convexHull ℝ (Set.range unitSeg), LinearMap.trace ℝ ℝ (fderiv ℝ (rt0Interp unitSeg
      (fun i => simplexMeasure (unitSeg ∘ i.succAbove)) v) x) =
        ∫ x in convexHull ℝ (Set.range unitSeg), v' x := by
  have h := (integral_trace_fderiv_interp unitSeg volume (v' := fun t => toMap (v' t))
    (fun t _ => (hv t).hasFDerivAt.hasFDerivWithinAt) (continuous_toMap hv').continuousOn).1
  have h1 (c : ℝ) : LinearMap.trace ℝ ℝ (toMap c) = c := by
    rw [show toMap c = c • ContinuousLinearMap.id ℝ ℝ by ext; simp]
    simp
  rw [h]
  simp only [h1]

/-! ## Boxes -/

theorem fderiv_boxRT0 (m p x : Fin 2 → ℝ) (v : Fin 2 → ℝ) :
    fderiv ℝ (boxRT0 0 ![2, 3] m p 1) x v = (p 1 - m 1) / 3 * v 1 := by
  rw [(hasFDerivAt_boxRT0 m p 1 x).fderiv]
  simp

theorem fderiv_boxRT0_cube (x : Fin 3 → ℝ) :
    fderiv ℝ (boxRT0 0 1 0 (fun _ => 1) 2) x (Pi.single 2 1) = 1 := by
  rw [(hasFDerivAt_boxRT0 _ _ 2 x).fderiv]
  simp

/-- **The divergence on a cube** of `(x, y, z)`. -/
theorem divergence_boxRT0_cube (x : Fin 3 → ℝ) :
    ∑ k, fderiv ℝ (boxRT0Interp (0 : Fin 3 → ℝ) 1 (fun k x => x k) k) x (Pi.single k 1) = 3 := by
  have h := integral_divergence_boxRT0 (a := (0 : Fin 3 → ℝ)) (b := 1) (fun _ => one_pos)
    (v := fun k x => x k) (v' := fun k _ => ContinuousLinearMap.proj k)
    (fun k => (continuous_apply k).continuousOn)
    (fun x _ k => hasFDerivAt_apply k x)
    (by simpa using isCompact_Icc.measure_lt_top) x
  simpa [Fin.sum_univ_succ, volume_box] using h

/-- **The mean on a face is between the values.** -/
theorem faceMean_bound {f : (Fin 2 → ℝ) → ℝ} (hf : Continuous f) (h : ∀ x, |f x - 1| ≤ 1 / 2) :
    |faceMean (0 : Fin 2 → ℝ) 1 0 0 f - 1| ≤ 1 / 2 :=
  abs_faceMean_sub_le (fun _ => one_pos) 0 ⟨le_rfl, zero_le_one⟩ hf.continuousOn fun x _ => h x

theorem faceMean_bound_cube {f : (Fin 3 → ℝ) → ℝ} (hf : Continuous f) (h : ∀ x, |f x| ≤ 2) :
    |faceMean (0 : Fin 3 → ℝ) 1 1 1 f| ≤ 2 := by
  have h1 := abs_faceMean_sub_le (a := (0 : Fin 3 → ℝ)) (b := 1) (r := 0) (fun _ => one_pos) 1
    (c := 1) ⟨zero_le_one, le_rfl⟩ hf.continuousOn fun x _ => by simpa using h x
  simpa using h1

theorem boxRT0_error_cube {x : Fin 3 → ℝ} (hx : x ∈ Set.Icc 0 (fun _ => 2)) :
    |boxRT0Interp (0 : Fin 3 → ℝ) (fun _ => 2) (fun _ x => 5 * x 0) 1 x - 5 * x 0| ≤ 5 * 2 :=
  abs_boxRT0_interp_sub_le (a := (0 : Fin 3 → ℝ)) (b := fun _ => 2) (v := fun _ x => 5 * x 0)
    (fun _ => two_pos) (fun _ => by simp) (by norm_num) (by fun_prop)
    (fun x _ y _ => by
      rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
      gcongr
      exact norm_le_pi_norm (y - x) 0) hx

/-! ## Nédélec -/

/-- On the interval the field is affine, with the derivative `-(a + b)`. -/
theorem edgeFieldDeriv_unitSeg (a b : ℝ) (x : ℝ) :
    fderiv ℝ (edgeField unitSeg ![![0, a], ![b, 0]]) x 1 1 = -(a + b) := by
  rw [(hasFDerivAt_edgeField _ x).fderiv]
  simp [edgeFieldDeriv_apply, Fin.sum_univ_two]
  ring

theorem fderiv_edgeField_rot (x u v : Plane) :
    fderiv ℝ (edgeField (ref 2) ![![0, 0, 0], ![0, 0, 1], ![0, -1, 0]]) x u v = rotation u v := by
  rw [(hasFDerivAt_edgeField _ x).fderiv, rot_apply]
  simp [edgeFieldDeriv_apply, Fin.sum_univ_three]
  ring

/-- **The circulation on a face of a tetrahedron.** -/
theorem circulation_space (τ : Fin 4 → Fin 4 → ℝ) (h : ∀ i j, τ i j = 1) :
    edgeFieldDeriv (ref 3) τ (ref 3 2 - ref 3 1) (ref 3 3 - ref 3 1) -
      edgeFieldDeriv (ref 3) τ (ref 3 3 - ref 3 1) (ref 3 2 - ref 3 1) = 0 := by
  rw [edgeFieldDeriv_circulation]
  simp [h]

/-- **The tangential components on the common face** of two tetrahedra are equal. -/
theorem edgeField_conforming_space (τ : Fin 4 → Fin 4 → ℝ) {y v : Space 3}
    (hy : y 0 + y 1 + y 2 = 1) (hv : v 0 + v 1 + v 2 = 0) :
    edgeField (mirror (ref 3)) τ y v = edgeField (ref 3) τ y v :=
  edgeField_trace_eq (fun i hi => mirror_of_ne (ref 3) hi) (fun _ _ _ _ => rfl)
    (by simp [Fin.sum_univ_three, hy]) (by simp [Fin.sum_univ_three, hv])

/-- The interpolation is in the space, and it is a projection. -/
theorem nedelecInterp_projection (E : Plane → Plane →L[ℝ] ℝ) :
    nedelecInterp (ref 2) (nedelecInterp (ref 2) E) = nedelecInterp (ref 2) E :=
  nedelecInterp_eq_self nedelecInterp_mem

/-- **The estimates on the interval** of a function with Lipschitz constant `L`. -/
theorem nedelecInterp_error_unit {f : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ s t, |f s - f t| ≤ L * |s - t|) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |(∫ t in (0 : ℝ)..1, f t) - f x| ≤ 2 * L := by
  have h := norm_nedelecInterp_sub_le (E := fun x => f x • ContinuousLinearMap.id ℝ ℝ)
    norm_unitSeg_sub_le hL (fun s _ t _ => by
      rw [← sub_smul, norm_smul, ContinuousLinearMap.norm_id, mul_one]
      exact hf s t) (mem_unitSeg_iff.2 hx)
  rw [sum_norm_coord_unitSeg] at h
  have h1 := (ContinuousLinearMap.le_opNorm _ (1 : ℝ)).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  rw [sub_apply, nedelecInterp_unitSeg] at h1
  simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one, norm_one,
    Real.norm_eq_abs, one_pow] at h1
  linarith

/-- The second kind, on the triangle: `x dx` has no error, and the estimate is positive. -/
theorem nedelec2Interp_error_plane {x : Plane} (hx : x ∈ convexHull ℝ (Set.range (ref 2))) :
    ‖nedelec2Interp (ref 2) (fun x => xdx x) x - xdx x‖ ≤
      2 * ‖xdx‖ * √2 ^ 2 * ∑ j, ‖((ref 2).coord j).linear.toContinuousLinearMap‖ :=
  norm_nedelec2Interp_sub_le (E := fun x => xdx x) norm_ref_sub_le (norm_nonneg _)
    (fun x _ y _ => by rw [← map_sub]; exact xdx.le_opNorm _) hx

/-- The same curl for `x dx`, zero. -/
theorem curl_interp_xdx (u v : Plane) :
    edgeFieldDeriv (ref 2)
        (fun i j => edgeDof (edgeTrace (ref 2) (fun x => xdx x) i j) 0) u v -
      edgeFieldDeriv (ref 2)
        (fun i j => edgeDof (edgeTrace (ref 2) (fun x => xdx x) i j) 0) v u = 0 := by
  rw [curl_nedelec2Interp xdx.continuous.continuousOn, curl_nedelecInterp_const, xdx_apply,
    xdx_apply]
  ring

/-- **The curl of a field on the tetrahedron** with a constant curl. -/
theorem curl_nedelecInterp_space (B : Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ) (hB : ∀ u v, B u v = B v u)
    (u v : Space 3) :
    edgeFieldDeriv (ref 3) (fun i j => ∫ t in (0 : ℝ)..1,
        edgeTrace (ref 3) (fun x => B x) i j t) u v =
      edgeFieldDeriv (ref 3) (fun i j => ∫ t in (0 : ℝ)..1,
        edgeTrace (ref 3) (fun x => B x) i j t) v u := by
  have h := abs_curl_nedelecInterp_sub_le (b := ref 3) norm_ref_sub_le (E' := fun _ => B)
    (fun _ _ => B.hasFDerivWithinAt) continuousOn_const le_rfl
    (fun _ _ _ _ _ _ => by simp) (subset_convexHull ℝ _ ⟨0, rfl⟩) u v
  rw [hB u v, sub_self, sub_zero] at h
  simp only [zero_mul] at h
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h)

/-! ## Whitney forms -/

/-- The derivative of the form of an edge with a vertex in the origin: `dx ∧ dy` has no part
there. -/
theorem whitneyFormDeriv_origin (x v : Plane) :
    whitneyFormDeriv (ref 2) ![0, 1] x ![v] = x 0 * v 1 * 0 + (-(x 0 + x 1) * v 0 +
      x 0 * (v 0 + v 1)) := by
  have h1 : whitneyFormDeriv (ref 2) ![0, 1] x ![v] = (1 ! : ℝ) *
      detForm 2 fun i => coordDeriv (ref 2) ![0, 1] (![x, v] i) := rfl
  rw [h1, detForm_apply, Matrix.det_fin_two, Nat.factorial_one, Nat.cast_one, one_mul]
  simp [coordDeriv, Fin.sum_univ_two]
  ring

/-- **The field with the data of a function** on the interval is its interpolation. -/
theorem whitneyField_unitSeg (f : ℝ → ℝ) (x : ℝ) :
    whitneyField (k := 0) unitSeg (fun σ => f (unitSeg (σ 0))) x ![] = (1 - x) * f 0 + x * f 1 := by
  have h (σ : Fin 1 → Fin 2) : whitneyForm unitSeg σ x ![] = unitSeg.coord (σ 0) x := by
    rw [whitneyForm_apply, Matrix.det_fin_one, Nat.factorial_zero, Nat.cast_one, one_mul]
    rfl
  have h1 : whitneyField (k := 0) unitSeg (fun σ => f (unitSeg (σ 0))) x ![] =
      (1 ! : ℝ)⁻¹ * ∑ σ : Fin 1 → Fin 2, f (unitSeg (σ 0)) * whitneyForm unitSeg σ x ![] := by
    simp [whitneyField]
  rw [h1, Nat.factorial_one, Nat.cast_one, inv_one, one_mul]
  simp only [h]
  refine (Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2)) _
    (fun i => f (unitSeg i) * unitSeg.coord i x) fun _ => rfl).trans ?_
  rw [Fin.sum_univ_two]
  simp
  ring

/-- **Unisolvence on the tetrahedron**, for the forms of degree two: the fluxes. -/
theorem whitney_unisolvent_space {ω : Space 3 → Space 3 [⋀^Fin 2]→L[ℝ] ℝ}
    (hω : ω ∈ whitneySpace (ref 3) 2)
    (h : ∀ σ : Fin 3 → Fin 4, formIntegral (ref 3 ∘ σ) ω = 0) : ω = 0 :=
  (existsUnique_whitneyForm (b := ref 3) (c := fun _ : Fin 3 → Fin 4 => (0 : ℝ))
    fun _ _ => (smul_zero _).symm).unique ⟨hω, h⟩
      ⟨Submodule.zero_mem _, fun σ => by simp [formIntegral, simplexAverage]⟩

end NumericalAnalysis.Test
