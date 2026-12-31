/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FiniteElement.Nedelec

/-!
# Interpolation in Nédélec's edge elements

The degrees of freedom are the circulation on every edge for the first kind, and two moments of the
tangential component for the second kind.

## Main results

* `norm_nedelecInterp_sub_le`, `norm_nedelec2Interp_sub_le`: first order convergence in the maximum
  norm, with explicit constants.
* `nedelecInterp_gradient`: the interpolant of a gradient is the gradient of the linear interpolant.
* `whitneyInterp_ofSubsingleton`: the interpolant of the first kind is that of the Whitney forms.
* `abs_curl_nedelecInterp_sub_le`, `curl_nedelec2Interp`: error of the curl, the same for the two
  kinds.
-/

@[expose] public section

open Finset MeasureTheory
open scoped Nat

namespace NumericalAnalysis

variable {ι X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [Fintype ι]

/-- The tangential component on the edge from `i` to `j`, parametrized by `[0, 1]`. -/
def edgeTrace (b : AffineBasis ι ℝ X) (E : X → X →L[ℝ] ℝ) (i j : ι) (t : ℝ) : ℝ :=
  E (b i + t • (b j - b i)) (b j - b i)

/-- The interpolant of the first kind: the same circulation on every edge. -/
noncomputable def nedelecInterp (b : AffineBasis ι ℝ X) (E : X → X →L[ℝ] ℝ) : X → X →L[ℝ] ℝ :=
  edgeField b fun i j => ∫ t in (0 : ℝ)..1, edgeTrace b E i j t

/-- The interpolant of the second kind: the same projection on affine functions of the tangential
component on every edge. -/
noncomputable def nedelec2Interp (b : AffineBasis ι ℝ X) (E : X → X →L[ℝ] ℝ) : X → X →L[ℝ] ℝ :=
  edgeField b fun i j => edgeDof (edgeTrace b E i j) 0

variable {b : AffineBasis ι ℝ X} {E : X → X →L[ℝ] ℝ}

omit [Fintype ι] [FiniteDimensional ℝ X] in
theorem edge_mem (i j : ι) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    b i + t • (b j - b i) ∈ convexHull ℝ (Set.range b) :=
  (convex_convexHull ℝ _).add_smul_sub_mem (subset_convexHull ℝ _ (Set.mem_range_self i))
    (subset_convexHull ℝ _ (Set.mem_range_self j)) ht

omit [Fintype ι] [FiniteDimensional ℝ X] in
/-- The edge in the opposite direction. -/
theorem edgeTrace_symm (i j : ι) (t : ℝ) : edgeTrace b E j i t = -edgeTrace b E i j (1 - t) := by
  rw [edgeTrace, edgeTrace, ← map_neg, neg_sub]
  congr 2
  module

omit [Fintype ι] [FiniteDimensional ℝ X] in
theorem continuousOn_edgeTrace (hE : ContinuousOn E (convexHull ℝ (Set.range b))) (i j : ι) :
    ContinuousOn (edgeTrace b E i j) (Set.uIcc 0 1) := by
  rw [Set.uIcc_of_le zero_le_one]
  have h1 : ContinuousOn (fun t : ℝ => b i + t • (b j - b i)) (Set.Icc 0 1) := by fun_prop
  exact (hE.comp h1 fun t ht => edge_mem i j ht).clm_apply continuousOn_const

omit [Fintype ι] [FiniteDimensional ℝ X] in
theorem integral_edgeTrace_symm (i j : ι) :
    ∫ t in (0 : ℝ)..1, edgeTrace b E j i t = -∫ t in (0 : ℝ)..1, edgeTrace b E i j t := by
  simp only [edgeTrace_symm i j, intervalIntegral.integral_neg]
  rw [intervalIntegral.integral_comp_sub_left (fun t => edgeTrace b E i j t) 1, sub_self, sub_zero]

theorem nedelecInterp_mem : nedelecInterp b E ∈ nedelec X :=
  edgeField_mem_nedelec fun i j => integral_edgeTrace_symm i j

/-- The interpolant is exact on the space of the first kind. -/
theorem nedelecInterp_eq_self (hE : E ∈ nedelec X) : nedelecInterp b E = E := by
  ext1 x
  rw [eq_edgeField_of_mem_nedelec (b := b) hE x, nedelecInterp]
  simp only [edgeTrace, nedelec_tangent hE, intervalIntegral.integral_const, sub_zero, one_smul]

/-- The interpolant of the second kind is exact on the affine fields. -/
theorem nedelec2Interp_eq_self (E : X →ᵃ[ℝ] X →L[ℝ] ℝ) : nedelec2Interp b E = E := by
  ext1 x
  rw [eq_edgeField (b := b) E x, nedelec2Interp]
  congr 1
  ext i j
  have h1 : edgeTrace b E i j = edgeLine ![E (b i) (b j - b i), E (b j) (b j - b i)] := by
    ext t
    have h2 : E (b i + t • (b j - b i)) = (1 - t) • E (b i) + t • E (b j) := by
      have h3 := affine_sum_smul E (s := univ) (t := ![1 - t, t]) (by simp) ![b i, b j]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h3
      rw [← h3]
      congr 1
      module
    rw [edgeTrace, h2]
    simp [edgeLine]
  rw [h1, edgeDof_edgeLine]
  rfl

/-- Bound with the degrees of freedom. -/
theorem norm_edgeField_le {τ : ι → ι → ℝ} {K : ℝ} (hτ : ∀ i j, |τ i j| ≤ K) {x : X}
    (hx : x ∈ convexHull ℝ (Set.range b)) :
    ‖edgeField b τ x‖ ≤ K * ∑ j, ‖(b.coord j).linear.toContinuousLinearMap‖ := by
  rw [b.convexHull_eq_nonneg_coord] at hx
  rw [edgeField]
  calc _ ≤ ∑ i, b.coord i x * (K * ∑ j, ‖(b.coord j).linear.toContinuousLinearMap‖) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
        rw [norm_smul, Real.norm_of_nonneg (hx i), mul_sum]
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)) (hx i)
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hτ i j) (norm_nonneg _)
    _ = _ := by rw [← sum_mul, b.sum_coord_apply_eq_one, one_mul]

/-- The error is a field with the errors of the degrees of freedom. -/
theorem norm_edgeField_sub_le {τ : ι → ι → ℝ} {K : ℝ} {x : X}
    (hτ : ∀ i j, |τ i j - E x (b j - b i)| ≤ K) (hx : x ∈ convexHull ℝ (Set.range b)) :
    ‖edgeField b τ x - E x‖ ≤ K * ∑ j, ‖(b.coord j).linear.toContinuousLinearMap‖ := by
  have h1 : E x = edgeField b (fun i j => E x (b j - b i)) x :=
    eq_edgeField (AffineMap.const ℝ X (E x)) x
  have h2 : edgeField b τ x - E x = edgeField b (fun i j => τ i j - E x (b j - b i)) x := by
    conv_lhs => rw [h1]
    ext v
    simp only [sub_apply, edgeField_apply, sub_mul, mul_sub, sum_sub_distrib]
  rw [h2]
  exact norm_edgeField_le hτ hx

variable {h L : ℝ}

omit [Fintype ι] [FiniteDimensional ℝ X] in
theorem abs_edgeTrace_sub_le (hh : ∀ i j, ‖b i - b j‖ ≤ h) (hL0 : 0 ≤ L)
    (hL : ∀ x ∈ convexHull ℝ (Set.range b), ∀ y ∈ convexHull ℝ (Set.range b),
      ‖E x - E y‖ ≤ L * ‖x - y‖) {x : X} (hx : x ∈ convexHull ℝ (Set.range b)) (i j : ι) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : |edgeTrace b E i j t - E x (b j - b i)| ≤ L * h ^ 2 := by
  have h0 : 0 ≤ h := (norm_nonneg _).trans (hh i i)
  have hy := edge_mem (b := b) i j ht
  rw [edgeTrace, ← sub_apply, ← Real.norm_eq_abs]
  calc _ ≤ ‖E (b i + t • (b j - b i)) - E x‖ * ‖b j - b i‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ L * h * h := by
        gcongr
        · exact (hL _ hy x hx).trans (by gcongr; exact norm_sub_le_of_mem_convexHull hh hy hx)
        · exact hh j i
    _ = _ := by ring

omit [Fintype ι] [FiniteDimensional ℝ X] in
theorem continuousOn_of_lipschitz (hL0 : 0 ≤ L)
    (hL : ∀ x ∈ convexHull ℝ (Set.range b), ∀ y ∈ convexHull ℝ (Set.range b),
      ‖E x - E y‖ ≤ L * ‖x - y‖) : ContinuousOn E (convexHull ℝ (Set.range b)) :=
  (LipschitzOnWith.of_dist_le_mul (K := L.toNNReal) fun x hx y hy => by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal L hL0]
    exact hL x hx y hy).continuousOn

/-- **Interpolation error of the first kind**, for a field with Lipschitz constant `L` on a simplex
of diameter `h`. -/
theorem norm_nedelecInterp_sub_le (hh : ∀ i j, ‖b i - b j‖ ≤ h) (hL0 : 0 ≤ L)
    (hL : ∀ x ∈ convexHull ℝ (Set.range b), ∀ y ∈ convexHull ℝ (Set.range b),
      ‖E x - E y‖ ≤ L * ‖x - y‖) {x : X} (hx : x ∈ convexHull ℝ (Set.range b)) :
    ‖nedelecInterp b E x - E x‖ ≤
      L * h ^ 2 * ∑ j, ‖(b.coord j).linear.toContinuousLinearMap‖ := by
  refine norm_edgeField_sub_le (fun i j => ?_) hx
  have h1 := (continuousOn_edgeTrace (continuousOn_of_lipschitz hL0 hL) i j).intervalIntegrable
    (μ := volume)
  have h2 : (∫ t in (0 : ℝ)..1, edgeTrace b E i j t) - E x (b j - b i) =
      ∫ t in (0 : ℝ)..1, (edgeTrace b E i j t - E x (b j - b i)) := by
    rw [intervalIntegral.integral_sub h1 intervalIntegrable_const, intervalIntegral.integral_const,
      sub_zero, one_smul]
  rw [h2, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_).trans
    (le_of_eq (by rw [sub_zero, abs_one, mul_one]))
  rw [Set.uIoc_of_le zero_le_one] at ht
  exact abs_edgeTrace_sub_le hh hL0 hL hx i j ⟨ht.1.le, ht.2⟩

/-- **Interpolation error of the second kind**, for a field with Lipschitz constant `L`. -/
theorem norm_nedelec2Interp_sub_le (hh : ∀ i j, ‖b i - b j‖ ≤ h) (hL0 : 0 ≤ L)
    (hL : ∀ x ∈ convexHull ℝ (Set.range b), ∀ y ∈ convexHull ℝ (Set.range b),
      ‖E x - E y‖ ≤ L * ‖x - y‖) {x : X} (hx : x ∈ convexHull ℝ (Set.range b)) :
    ‖nedelec2Interp b E x - E x‖ ≤
      2 * L * h ^ 2 * ∑ j, ‖(b.coord j).linear.toContinuousLinearMap‖ := by
  refine norm_edgeField_sub_le (fun i j => ?_) hx
  have hc := continuousOn_edgeTrace (continuousOn_of_lipschitz hL0 hL) i j
  have h2 : edgeDof (edgeTrace b E i j) 0 - E x (b j - b i) =
      edgeDof (fun t => edgeTrace b E i j t - E x (b j - b i)) 0 := by
    have h3 := congrFun (edgeDof_edgeLine fun _ => E x (b j - b i)) 0
    have h4 : edgeLine (fun _ => E x (b j - b i)) = fun _ => E x (b j - b i) := by
      ext t; simp only [edgeLine]; ring
    rw [h4] at h3
    conv_lhs => rw [← h3]
    simp only [edgeDof, sub_mul]
    have h5 : IntervalIntegrable (fun t => edgeTrace b E i j t * edgeDual 0 t) volume 0 1 :=
      (hc.mul (continuous_edgeDual 0).continuousOn).intervalIntegrable
    have h6 : IntervalIntegrable (fun t => E x (b j - b i) * edgeDual 0 t) volume 0 1 :=
      (continuous_const.mul (continuous_edgeDual 0)).intervalIntegrable _ _
    exact (intervalIntegral.integral_sub h5 h6).symm
  rw [h2, mul_assoc]
  exact abs_edgeDof_le (fun t ht => abs_edgeTrace_sub_le hh hL0 hL hx i j ht) 0

/-! ### Commuting diagrams -/

/-- **The interpolant of a gradient** is the gradient of the linear interpolant. -/
theorem nedelecInterp_gradient {g : X → ℝ} {g' : X → X →L[ℝ] ℝ}
    (hg : ∀ x ∈ convexHull ℝ (Set.range b), HasFDerivAt g (g' x) x)
    (hg' : ContinuousOn g' (convexHull ℝ (Set.range b))) (x : X) :
    HasFDerivAt (p1Interp b g) (nedelecInterp b g' x) x := by
  have h1 : ∀ i j, ∫ t in (0 : ℝ)..1, edgeTrace b g' i j t = g (b j) - g (b i) := fun i j => by
    have h2 : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => g (b i + t • (b j - b i)))
        (edgeTrace b g' i j t) t := fun t ht => by
      rw [Set.uIcc_of_le zero_le_one] at ht
      have h3 : HasDerivAt (fun t : ℝ => b i + t • (b j - b i)) (b j - b i) t := by
        simpa using ((hasDerivAt_id t).smul_const (b j - b i)).const_add (b i)
      exact (hg _ (edge_mem i j ht)).comp_hasDerivAt t h3
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h2
      (continuousOn_edgeTrace hg' i j).intervalIntegrable]
    simp
  rw [nedelecInterp]
  simp only [h1]
  exact edgeField_gradient g x

/-- The exterior derivative of `edgeField` depends only on the circulations. -/
theorem edgeFieldDeriv_sub_eq (τ : ι → ι → ℝ) (u v : X) :
    edgeFieldDeriv b τ u v - edgeFieldDeriv b τ v u =
      ∑ i, ∑ j, (τ i j - τ j i) * ((b.coord i).linear u * (b.coord j).linear v) := by
  have h1 : edgeFieldDeriv b τ v u =
      ∑ i, ∑ j, τ j i * ((b.coord i).linear u * (b.coord j).linear v) := by
    rw [edgeFieldDeriv_apply]
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [h1, edgeFieldDeriv_apply, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by ring

/-- **The two interpolants have the same curl.** -/
theorem curl_nedelec2Interp (hE : ContinuousOn E (convexHull ℝ (Set.range b))) (u v : X) :
    edgeFieldDeriv b (fun i j => edgeDof (edgeTrace b E i j) 0) u v -
        edgeFieldDeriv b (fun i j => edgeDof (edgeTrace b E i j) 0) v u =
      edgeFieldDeriv b (fun i j => ∫ t in (0 : ℝ)..1, edgeTrace b E i j t) u v -
        edgeFieldDeriv b (fun i j => ∫ t in (0 : ℝ)..1, edgeTrace b E i j t) v u := by
  rw [edgeFieldDeriv_sub_eq, edgeFieldDeriv_sub_eq]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  congr 1
  have h1 : edgeDof (edgeTrace b E j i) 0 = -edgeDof (edgeTrace b E i j) 1 := by
    rw [edgeDof, edgeDof, ← intervalIntegral.integral_neg]
    have h2 := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
      (fun t => -(edgeTrace b E i j t * edgeDual 1 t)) 1
    rw [sub_self, sub_zero] at h2
    rw [← h2]
    congr 1
    ext t
    rw [edgeTrace_symm i j]
    simp only [edgeDual, ite_true, one_ne_zero, ite_false]
    ring
  rw [h1, sub_neg_eq_add, edgeDof_add (continuousOn_edgeTrace hE i j), integral_edgeTrace_symm]
  ring

/-- **The interpolant of the first kind is that of the Whitney forms** of degree one. -/
theorem whitneyInterp_ofSubsingleton (hE : ContinuousOn E (convexHull ℝ (Set.range b))) (x : X) :
    whitneyInterp b (fun y => ContinuousAlternatingMap.ofSubsingleton ℝ X ℝ (0 : Fin 1) (E y)) x =
      ContinuousAlternatingMap.ofSubsingleton ℝ X ℝ (0 : Fin 1) (nedelecInterp b E x) := by
  set ω : X → X [⋀^Fin 1]→L[ℝ] ℝ :=
    fun y => ContinuousAlternatingMap.ofSubsingleton ℝ X ℝ (0 : Fin 1) (E y)
  set c : ι → ι → ℝ := fun i j => ∫ t in (0 : ℝ)..1, edgeTrace b E i j t with hc
  have h1 : ∀ τ : Fin 2 → ι, formIntegral (b ∘ τ) ω = c (τ 0) (τ 1) := fun τ => by
    have h2 : ContinuousOn (fun x => ω x fun j : Fin 1 => (b ∘ τ) j.succ - (b ∘ τ) 0)
        (convexHull ℝ (Set.range (b ∘ τ))) :=
      (hE.mono (convexHull_mono (Set.range_comp_subset_range _ _))).clm_apply continuousOn_const
    have h3 := simplexAverage_segment (b ∘ τ) h2
    rw [formIntegral]
    refine (congrArg _ h3).trans ?_
    simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_smul]
    rfl
  have h4 : ∀ (τ : Fin 2 → ι) (v : Fin 1 → X), whitneyForm b τ x v =
      b.coord (τ 0) x * (b.coord (τ 1)).linear (v 0) -
        b.coord (τ 1) x * (b.coord (τ 0)).linear (v 0) := fun τ v => by
    rw [whitneyForm_apply, Matrix.det_fin_two]
    simp
  ext v
  have h5 : whitneyInterp b ω x v = (2 : ℝ)⁻¹ * ∑ τ : Fin 2 → ι, c (τ 0) (τ 1) *
      (b.coord (τ 0) x * (b.coord (τ 1)).linear (v 0) -
        b.coord (τ 1) x * (b.coord (τ 0)).linear (v 0)) := by
    simp only [← h4, ← h1]
    simp [whitneyInterp, whitneyField, sum_apply, Finset.sum_apply]
  have h6 : nedelecInterp b E x (v 0) =
      ∑ i, ∑ j, c i j * (b.coord i x * (b.coord j).linear (v 0)) := by
    rw [nedelecInterp, edgeField_apply]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by rw [hc]; ring
  have h7 : ∑ i, ∑ j, c i j * (b.coord j x * (b.coord i).linear (v 0)) =
      -∑ i, ∑ j, c i j * (b.coord i x * (b.coord j).linear (v 0)) := by
    rw [sum_comm, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [show c j i = -c i j from integral_edgeTrace_symm i j]
    ring
  change _ = nedelecInterp b E x (v 0)
  rw [h5, h6, ← (finTwoArrowEquiv ι).symm.sum_comp, Fintype.sum_prod_type]
  simp only [finTwoArrowEquiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_sub,
    sum_sub_distrib, h7]
  ring

/-- The exterior derivative of a form of degree one. -/
theorem alternatizeUncurryFin_ofSubsingleton {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : Y →L[ℝ] Y →L[ℝ] ℝ) (w : Fin 2 → Y) :
    ContinuousAlternatingMap.alternatizeUncurryFin
      ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := Y) (F := ℝ)
        (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap.comp A) w =
      A (w 0) (w 1) - A (w 1) (w 0) := by
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, ← sub_eq_add_neg]
  rfl

/-- **Error of the curl of the interpolants**: only the Lipschitz constant of the curl enters. -/
theorem abs_curl_nedelecInterp_sub_le (hh : ∀ i j, ‖b i - b j‖ ≤ h)
    {E' : X → X →L[ℝ] X →L[ℝ] ℝ} (hE : ∀ x ∈ convexHull ℝ (Set.range b),
      HasFDerivWithinAt E (E' x) (convexHull ℝ (Set.range b)) x)
    (hE' : ContinuousOn E' (convexHull ℝ (Set.range b))) (hL0 : 0 ≤ L)
    (hL : ∀ x ∈ convexHull ℝ (Set.range b), ∀ y ∈ convexHull ℝ (Set.range b), ∀ u v,
      |(E' x u v - E' x v u) - (E' y u v - E' y v u)| ≤ L * ‖x - y‖ * (‖u‖ * ‖v‖)) {x : X}
    (hx : x ∈ convexHull ℝ (Set.range b)) (u v : X) :
    |(edgeFieldDeriv b (fun i j => ∫ t in (0 : ℝ)..1, edgeTrace b E i j t) u v -
        edgeFieldDeriv b (fun i j => ∫ t in (0 : ℝ)..1, edgeTrace b E i j t) v u) -
        (E' x u v - E' x v u)| ≤
      L * h * (h * ∑ i, ‖(b.coord i).linear.toContinuousLinearMap‖) ^ 2 * (‖u‖ * ‖v‖) := by
  let J := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := X) (F := ℝ)
    (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap
  set τ : ι → ι → ℝ := fun i j => ∫ t in (0 : ℝ)..1, edgeTrace b E i j t
  have h1 := norm_extDeriv_whitneyInterp_sub_le (b := b) hh (ω := fun y => J (E y))
    (ω' := fun y => J.comp (E' y)) (fun y hy => J.hasFDerivAt.comp_hasFDerivWithinAt y (hE y hy))
    (continuousOn_const.clm_comp hE') hL0 (fun y hy z hz => by
      have h0 : 0 ≤ L * ‖y - z‖ := by positivity
      refine ContinuousAlternatingMap.opNorm_le_bound _ h0 fun w => ?_
      rw [sub_apply, alternatizeUncurryFin_ofSubsingleton, alternatizeUncurryFin_ofSubsingleton,
        Fin.prod_univ_two]
      exact hL y hy z hz (w 0) (w 1)) hx
  have h2 : whitneyInterp b (fun y => J (E y)) = fun y => J (edgeField b τ y) :=
    funext fun y => whitneyInterp_ofSubsingleton (fun y hy => (hE y hy).continuousWithinAt) y
  have h3 : HasFDerivAt (fun y => J (edgeField b τ y)) (J.comp (edgeFieldDeriv b τ)) x :=
    J.hasFDerivAt.comp x (hasFDerivAt_edgeField τ x)
  rw [h2, extDeriv, h3.fderiv] at h1
  have h4 := (ContinuousAlternatingMap.le_opNorm _ ![u, v]).trans
    (mul_le_mul_of_nonneg_right h1 (prod_nonneg fun _ _ => norm_nonneg _))
  rw [sub_apply, alternatizeUncurryFin_ofSubsingleton, alternatizeUncurryFin_ofSubsingleton,
    Fin.prod_univ_two] at h4
  exact h4

end NumericalAnalysis
