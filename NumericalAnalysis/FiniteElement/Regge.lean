/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FiniteElement.NedelecInterpolation

/-!
# Regge elements of lowest order on simplices

A symmetric bilinear form is determined by its values on the edges of a simplex, and its tangential
part on a face by the values on the edges of the face. The results hold at each point, so they also
apply to the fields of any degree.

## Main results

* `eq_of_edges`: the tangential part on a face depends only on the edges of the face.
* `existsUnique_regge`: unisolvence, with the basis `reggeForm`.
* `reggeInterp_trace_eq`: conformity of the interpolant.
* `norm_reggeInterp_sub_le`: first order convergence, with explicit constant.
* `reggeInterp_strain`: the interpolant of a strain is the strain of the linear interpolant.
-/

@[expose] public section

open Finset MeasureTheory

namespace NumericalAnalysis

variable {ι κ X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Tangential part on a face.** Two symmetric forms with the same values on the edges that join
the points `p` are equal on the vectors tangent to the plane of the points. -/
theorem eq_of_edges {p : κ → X} {g g' : X →L[ℝ] X →L[ℝ] ℝ} (hg : ∀ u v, g u v = g v u)
    (hg' : ∀ u v, g' u v = g' v u)
    (h : ∀ i j, g (p j - p i) (p j - p i) = g' (p j - p i) (p j - p i)) {u v : X}
    (hu : u ∈ vectorSpan ℝ (Set.range p)) (hv : v ∈ vectorSpan ℝ (Set.range p)) :
    g u v = g' u v := by
  have h1 : ∀ i j k l, g (p i - p j) (p k - p l) = g' (p i - p j) (p k - p l) := fun i j k l => by
    have e1 := h j k
    have e2 := h i l
    have e3 := h j l
    have e4 := h i k
    have s1 := hg (p i) (p k)
    have s2 := hg (p i) (p l)
    have s3 := hg (p j) (p k)
    have s4 := hg (p j) (p l)
    have s1' := hg' (p i) (p k)
    have s2' := hg' (p i) (p l)
    have s3' := hg' (p j) (p k)
    have s4' := hg' (p j) (p l)
    simp only [map_sub, _root_.sub_apply] at e1 e2 e3 e4 ⊢
    linarith
  induction hu, hv using Submodule.span_induction₂ with
  | mem_mem u v hu hv =>
    obtain ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩ := hu
    obtain ⟨_, ⟨k, rfl⟩, _, ⟨l, rfl⟩, rfl⟩ := hv
    exact h1 i j k l
  | zero_left v _ => simp
  | zero_right u _ => simp
  | add_left u v w _ _ _ h h' => simp only [map_add, _root_.add_apply, h, h']
  | add_right u v w _ _ _ h h' => simp only [map_add, h, h']
  | smul_left r u v _ _ h => simp only [map_smul, _root_.smul_apply, h]
  | smul_right r u v _ _ h => simp only [map_smul, h]

variable [FiniteDimensional ℝ X] [Fintype ι]

/-- The symmetric form with the value `m i j` on the edge from `i` to `j`. -/
noncomputable def reggeForm (b : AffineBasis ι ℝ X) (m : ι → ι → ℝ) : X →L[ℝ] X →L[ℝ] ℝ :=
  (-2⁻¹ : ℝ) • edgeFieldDeriv b m

variable {b : AffineBasis ι ℝ X} {m : ι → ι → ℝ}

theorem reggeForm_symm (hm : ∀ i j, m i j = m j i) (u v : X) :
    reggeForm b m u v = reggeForm b m v u := by
  have h1 := edgeFieldDeriv_sub_eq (b := b) m u v
  simp only [hm _ _, sub_self, zero_mul, sum_const_zero] at h1
  simp only [reggeForm, _root_.smul_apply, sub_eq_zero.1 h1]

theorem reggeForm_edge (h0 : ∀ i, m i i = 0) (hm : ∀ i j, m i j = m j i) (i j : ι) :
    reggeForm b m (b j - b i) (b j - b i) = m i j := by
  classical
  simp only [reggeForm, _root_.smul_apply, edgeFieldDeriv_apply, coord_linear_sub, b.coord_apply,
    mul_sub, sub_mul, sum_sub_distrib, smul_eq_mul]
  simp [h0, hm j i]
  ring

theorem eq_reggeForm {g : X →L[ℝ] X →L[ℝ] ℝ} (hg : ∀ u v, g u v = g v u) :
    g = reggeForm b fun i j => g (b j - b i) (b j - b i) := by
  have h1 : ∀ i j, g (b j - b i) (b j - b i) = g (b i - b j) (b i - b j) := fun i j => by
    rw [← neg_sub, map_neg, map_neg, _root_.neg_apply, neg_neg]
  ext u v
  refine eq_of_edges (p := b) hg (reggeForm_symm h1) (fun i j => ?_) ?_ ?_
  · rw [reggeForm_edge (fun i => by rw [sub_self, map_zero]) h1]
  all_goals rw [AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top ℝ X X b.tot]; trivial

omit [Fintype ι] in
/-- **Unisolvence**: one and only one symmetric form has given values on the edges. -/
theorem existsUnique_regge [Finite ι] (b : AffineBasis ι ℝ X) (h0 : ∀ i, m i i = 0)
    (hm : ∀ i j, m i j = m j i) :
    ∃! g : X →L[ℝ] X →L[ℝ] ℝ, (∀ u v, g u v = g v u) ∧
      ∀ i j, g (b j - b i) (b j - b i) = m i j := by
  cases nonempty_fintype ι
  refine ⟨reggeForm b m, ⟨reggeForm_symm hm, reggeForm_edge h0 hm⟩, fun g ⟨h1, h2⟩ => ?_⟩
  rw [eq_reggeForm (b := b) h1]
  simp only [h2]

/-! ### Interpolation -/

/-- The mean value of the tangential component on the edge from `i` to `j`. -/
noncomputable def reggeDof (b : AffineBasis ι ℝ X) (g : X → X →L[ℝ] X →L[ℝ] ℝ) (i j : ι) : ℝ :=
  ∫ t in (0 : ℝ)..1, edgeTrace b (fun x => g x (b j - b i)) i j t

/-- **The interpolant**: the same mean value of the tangential component on each edge. -/
noncomputable def reggeInterp (b : AffineBasis ι ℝ X) (g : X → X →L[ℝ] X →L[ℝ] ℝ) :
    X →L[ℝ] X →L[ℝ] ℝ :=
  reggeForm b (reggeDof b g)

variable {g : X → X →L[ℝ] X →L[ℝ] ℝ}

omit [FiniteDimensional ℝ X] [Fintype ι] in
theorem reggeDof_self (i : ι) : reggeDof b g i i = 0 := by
  simp [reggeDof, edgeTrace]

omit [FiniteDimensional ℝ X] [Fintype ι] in
theorem reggeDof_symm (i j : ι) : reggeDof b g i j = reggeDof b g j i := by
  rw [reggeDof, reggeDof, integral_edgeTrace_symm i j, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [edgeTrace]
  rw [← neg_sub (b i) (b j), map_neg, map_neg, _root_.neg_apply, map_neg, neg_neg]

theorem reggeInterp_symm (u v : X) : reggeInterp b g u v = reggeInterp b g v u :=
  reggeForm_symm reggeDof_symm u v

theorem reggeInterp_edge (i j : ι) :
    reggeInterp b g (b j - b i) (b j - b i) = reggeDof b g i j :=
  reggeForm_edge reggeDof_self reggeDof_symm i j

/-- The constant forms are preserved. -/
theorem reggeInterp_const {A : X →L[ℝ] X →L[ℝ] ℝ} (hA : ∀ u v, A u v = A v u) :
    reggeInterp b (fun _ => A) = A := by
  rw [eq_reggeForm (b := b) hA, reggeInterp]
  congr 1
  ext i j
  rw [← eq_reggeForm hA]
  simp [reggeDof, edgeTrace]

/-- **Conformity**: on a common face of two simplices, with vertices `p`, the interpolants of a
field with continuous tangential part have the same tangential part. -/
theorem reggeInterp_trace_eq {ι' : Type*} [Fintype ι'] {b' : AffineBasis ι' ℝ X}
    {g' : X → X →L[ℝ] X →L[ℝ] ℝ} {s : κ → ι} {s' : κ → ι'} (hs : ∀ i, b (s i) = b' (s' i))
    (h : ∀ x ∈ convexHull ℝ (Set.range (b ∘ s)), ∀ u ∈ vectorSpan ℝ (Set.range (b ∘ s)),
      g x u u = g' x u u) {u v : X} (hu : u ∈ vectorSpan ℝ (Set.range (b ∘ s)))
    (hv : v ∈ vectorSpan ℝ (Set.range (b ∘ s))) :
    reggeInterp b g u v = reggeInterp b' g' u v := by
  refine eq_of_edges (p := b ∘ s) reggeInterp_symm reggeInterp_symm (fun i j => ?_) hu hv
  have h1 : reggeInterp b' g' ((b ∘ s) j - (b ∘ s) i) ((b ∘ s) j - (b ∘ s) i) =
      reggeDof b' g' (s' i) (s' j) := by
    rw [← reggeInterp_edge]
    simp only [Function.comp_apply, hs]
  rw [h1, Function.comp_apply, Function.comp_apply, reggeInterp_edge]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le zero_le_one] at ht
  simp only [edgeTrace, ← hs]
  refine h _ ?_ _ (vsub_mem_vectorSpan ℝ (Set.mem_range_self j) (Set.mem_range_self i))
  exact (convex_convexHull ℝ _).add_smul_sub_mem
    (subset_convexHull ℝ _ (Set.mem_range_self i)) (subset_convexHull ℝ _ (Set.mem_range_self j)) ht

/-! ### Error -/

theorem norm_reggeForm_le {K : ℝ} (hm : ∀ i j, |m i j| ≤ K) :
    ‖reggeForm b m‖ ≤ K / 2 * (∑ i, ‖(b.coord i).linear.toContinuousLinearMap‖) ^ 2 := by
  have h1 : ‖edgeFieldDeriv b m‖ ≤
      K * (∑ i, ‖(b.coord i).linear.toContinuousLinearMap‖) ^ 2 := by
    rw [sq, mul_left_comm, sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    rw [ContinuousLinearMap.norm_smulRight_apply, mul_sum]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_))
      (norm_nonneg _)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hm i j) (norm_nonneg _)
  rw [reggeForm, norm_smul, norm_neg, norm_inv, Real.norm_two]
  linarith

/-- **Interpolation error**, for a symmetric field with Lipschitz constant `L` on a simplex of
diameter `h`. -/
theorem norm_reggeInterp_sub_le {h L : ℝ} (hg : ∀ x u v, g x u v = g x v u)
    (hh : ∀ i j, ‖b i - b j‖ ≤ h) (hL0 : 0 ≤ L)
    (hL : ∀ x ∈ convexHull ℝ (Set.range b), ∀ y ∈ convexHull ℝ (Set.range b),
      ‖g x - g y‖ ≤ L * ‖x - y‖) {x : X} (hx : x ∈ convexHull ℝ (Set.range b)) :
    ‖reggeInterp b g - g x‖ ≤
      L * h ^ 3 / 2 * (∑ i, ‖(b.coord i).linear.toContinuousLinearMap‖) ^ 2 := by
  have h2 : reggeInterp b g - g x =
      reggeForm b fun i j => reggeDof b g i j - g x (b j - b i) (b j - b i) := by
    conv_lhs => rw [eq_reggeForm (b := b) (hg x), reggeInterp]
    ext u v
    simp only [reggeForm, _root_.sub_apply, _root_.smul_apply, edgeFieldDeriv_apply, sub_mul,
      mul_sub, sum_sub_distrib, smul_eq_mul]
  rw [h2]
  refine norm_reggeForm_le fun i j => ?_
  have hE : ∀ y ∈ convexHull ℝ (Set.range b), ∀ z ∈ convexHull ℝ (Set.range b),
      ‖g y (b j - b i) - g z (b j - b i)‖ ≤ L * h * ‖y - z‖ := fun y hy z hz => by
    rw [← _root_.sub_apply]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [mul_right_comm]
    gcongr
    · exact hL y hy z hz
    · exact hh j i
  have h0 : 0 ≤ h := (norm_nonneg _).trans (hh i i)
  have hc := (continuousOn_edgeTrace (continuousOn_of_lipschitz (mul_nonneg hL0 h0) hE) i
    j).intervalIntegrable (μ := volume)
  have h3 : reggeDof b g i j - g x (b j - b i) (b j - b i) =
      ∫ t in (0 : ℝ)..1, (edgeTrace b (fun x => g x (b j - b i)) i j t -
        g x (b j - b i) (b j - b i)) := by
    rw [intervalIntegral.integral_sub hc intervalIntegrable_const, intervalIntegral.integral_const,
      sub_zero, one_smul, reggeDof]
  rw [h3, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_).trans
    (le_of_eq (by rw [sub_zero, abs_one, mul_one]))
  rw [Set.uIoc_of_le zero_le_one] at ht
  exact (abs_edgeTrace_sub_le hh (mul_nonneg hL0 h0) hE hx i j ⟨ht.1.le, ht.2⟩).trans_eq (by ring)

/-! ### Strains -/

/-- **The interpolant of a strain** is the strain of the linear interpolant of the displacement. The
displacement is a covector field. -/
theorem reggeInterp_strain {E : X → X →L[ℝ] ℝ} {E' : X → X →L[ℝ] X →L[ℝ] ℝ}
    (hE : ∀ x ∈ convexHull ℝ (Set.range b), HasFDerivAt E (E' x) x)
    (hE' : ContinuousOn E' (convexHull ℝ (Set.range b))) (x : X) :
    reggeInterp b (fun y => (2⁻¹ : ℝ) • (E' y + (E' y).flip)) =
      (2⁻¹ : ℝ) • (fderiv ℝ (p1Interp b E) x + (fderiv ℝ (p1Interp b E) x).flip) := by
  have h1 : ∀ u v, fderiv ℝ (p1Interp b E) x (b v - b u) = E (b v) - E (b u) := fun i j => by
    have h2 : p1Interp b E = vertexAffine b fun i => E (b i) :=
      funext fun y => (vertexAffine_apply b _ y).symm
    rw [h2, fderiv_affineMap, ← vsub_eq_sub (b j),
      AffineMap.linear_apply_vsub, vertexAffine_vertex, vertexAffine_vertex, vsub_eq_sub]
  have h3 : ∀ (A : X →L[ℝ] X →L[ℝ] ℝ) u v, ((2⁻¹ : ℝ) • (A + A.flip)) u v =
      ((2⁻¹ : ℝ) • (A + A.flip)) v u := fun A u v => by
    simp only [_root_.smul_apply, _root_.add_apply, ContinuousLinearMap.flip_apply, add_comm]
  have h4 : ∀ (A : X →L[ℝ] X →L[ℝ] ℝ) u, ((2⁻¹ : ℝ) • (A + A.flip)) u u = A u u := fun A u => by
    simp only [_root_.smul_apply, _root_.add_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]
    ring
  rw [eq_reggeForm (b := b) (h3 (fderiv ℝ (p1Interp b E) x)), reggeInterp]
  congr 1
  ext i j
  rw [h4, h1, reggeDof]
  have h5 : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => E (b i + t • (b j - b i)) (b j - b i))
        (edgeTrace b (fun y => ((2⁻¹ : ℝ) • (E' y + (E' y).flip)) (b j - b i)) i j t) t :=
    fun t ht => by
      rw [Set.uIcc_of_le zero_le_one] at ht
      have h6 : HasDerivAt (fun t : ℝ => b i + t • (b j - b i)) (b j - b i) t := by
        simpa using ((hasDerivAt_id t).smul_const (b j - b i)).const_add (b i)
      rw [edgeTrace, h4]
      exact (ContinuousLinearMap.apply ℝ ℝ (b j - b i)).hasFDerivAt.comp_hasDerivAt t
        ((hE _ (edge_mem i j ht)).comp_hasDerivAt t h6)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h5]
  · simp
  · refine (continuousOn_edgeTrace ?_ i j).intervalIntegrable
    have h6 := (ContinuousLinearMap.flipₗᵢ ℝ X X ℝ).continuous.comp_continuousOn hE'
    exact ((hE'.add h6).const_smul (2⁻¹ : ℝ)).clm_apply continuousOn_const

end NumericalAnalysis
