/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Analysis.ConvexCombination

/-!
# The elements RT0 and BDM1 on a simplex

The simplex has any dimension `d`, and its `d + 1` vertices are an affine basis `b`. The gradient of
the barycentric coordinate `b.coord i` is normal to the face opposite to the vertex `i`, points
inwards, and has length one over the height `H i`. Hence `-(b.coord i).linear w` is the outward
normal component of `w` on that face divided by `H i`. All the degrees of freedom are written in
this way.
Multiplied by `d |T|` it is the flux of `w` through the face, since `|T| = |F i| H i / d`.

## Main results

* `existsUnique_rt0`, `existsUnique_bdm1`: unisolvence.
* `rt0_normal_eq`, `bdm1_normal_eq`: the normal component on a face depends only on the degrees of
  freedom of that face.
* `trace_fderiv_rt0Interp`, `trace_fderiv_bdm1Interp`: the divergence of both interpolants is given
  by the mean normal components of the field on the faces.
* `isFaceMeasure_segment`: on triangles the uniform measure on an edge is a face measure.
* `norm_rt0Interp_sub_le`, `norm_bdm1Interp_sub_le`: interpolation errors of order one and two.
-/

@[expose] public section

open Finset MeasureTheory

namespace NumericalAnalysis

variable {ι X : Type*} [Fintype ι] [NormedAddCommGroup X] [NormedSpace ℝ X]

section Coordinates

variable (b : AffineBasis ι ℝ X)

omit [Fintype ι] in
theorem coord_linear_sub (i : ι) (x y : X) :
    (b.coord i).linear (x - y) = b.coord i x - b.coord i y :=
  (b.coord i).linear_apply_vsub x y

theorem sum_coord_linear (w : X) : ∑ i, (b.coord i).linear w = 0 := by
  have h := fun i => coord_linear_sub b i w 0
  simp only [sub_zero] at h
  simp only [h, sum_sub_distrib, b.sum_coord_apply_eq_one, sub_self]

/-- A vector is recovered from its derivatives along the barycentric coordinates. -/
theorem sum_coord_linear_smul_sub (w p : X) : ∑ i, (b.coord i).linear w • (b i - p) = w := by
  have h := fun i => coord_linear_sub b i w 0
  simp only [sub_zero] at h
  simp only [smul_sub, sum_sub_distrib, ← sum_smul, sum_coord_linear, zero_smul, sub_zero]
  simp only [h, sub_smul, sum_sub_distrib, b.linear_combination_coord_eq_self, sub_zero]

/-- An affine map is the combination of its values at the vertices. -/
theorem affine_apply_eq_sum {Y : Type*} [AddCommGroup Y] [Module ℝ Y] (f : X →ᵃ[ℝ] Y) (x : X) :
    f x = ∑ j, b.coord j x • f (b j) := by
  have h : ∀ y, f y = f.linear y + f 0 := fun y => congrFun f.decomp y
  simp only [h (b _), smul_add, sum_add_distrib, ← sum_smul, b.sum_coord_apply_eq_one, one_smul,
    ← map_smul, ← map_sum, b.linear_combination_coord_eq_self]
  exact h x

end Coordinates

/-! ### The space RT0 -/

/-- The fields `x ↦ a + c x`. -/
def rt0 (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Submodule ℝ (X → X) where
  carrier := {v | ∃ (a : X) (c : ℝ), v = fun x => a + c • x}
  add_mem' := by
    rintro _ _ ⟨a, c, rfl⟩ ⟨a', c', rfl⟩
    exact ⟨a + a', c + c', by ext x; simp only [Pi.add_apply]; module⟩
  zero_mem' := ⟨0, 0, by ext x; simp⟩
  smul_mem' := by
    rintro r _ ⟨a, c, rfl⟩
    exact ⟨r • a, r * c, by ext x; simp only [Pi.smul_apply]; module⟩

/-- The field with normal components `σ` on the faces, divided by the heights. -/
def rt0Field (b : AffineBasis ι ℝ X) (σ : ι → ℝ) (x : X) : X := ∑ i, σ i • (x - b i)

variable {b : AffineBasis ι ℝ X}

theorem rt0Field_mem (b : AffineBasis ι ℝ X) (σ : ι → ℝ) : rt0Field b σ ∈ rt0 X :=
  ⟨-∑ i, σ i • b i, ∑ i, σ i, by
    ext x; simp only [rt0Field, smul_sub, sum_sub_distrib, sum_smul]; abel⟩

/-- **The normal component** of `rt0Field b σ` on the face `i` is the constant `σ i`. -/
theorem rt0_normal_eq (σ : ι → ℝ) {i : ι} {y : X} (hy : b.coord i y = 0) :
    -(b.coord i).linear (rt0Field b σ y) = σ i := by
  classical
  simp only [rt0Field, map_sum, map_smul, coord_linear_sub, hy, b.coord_apply, smul_eq_mul]
  simp

/-- A field of RT0 is determined by its normal component at one point of each face. -/
theorem eq_rt0Field {v : X → X} (hv : v ∈ rt0 X) {y : ι → X} (hy : ∀ i, b.coord i (y i) = 0) :
    v = rt0Field b fun i => -(b.coord i).linear (v (y i)) := by
  obtain ⟨a, c, rfl⟩ := hv
  ext x
  have h1 : ∀ i, (b.coord i).linear (a + c • y i) =
      (b.coord i).linear (a + c • x) - c * b.coord i x := fun i => by
    have h2 : a + c • y i = (a + c • x) + c • (y i - x) := by module
    rw [h2, map_add, map_smul, coord_linear_sub, hy, smul_eq_mul]
    ring
  have h3 : ∑ i, b.coord i x • (b i - x) = 0 := by
    simp only [smul_sub, sum_sub_distrib, ← sum_smul, b.sum_coord_apply_eq_one, one_smul,
      b.linear_combination_coord_eq_self, sub_self]
  have h4 : ∀ i, -(b.coord i).linear (a + c • y i) • (x - b i) =
      (b.coord i).linear (a + c • x) • (b i - x) - c • b.coord i x • (b i - x) := fun i => by
    rw [h1]; module
  simp only [rt0Field, h4, sum_sub_distrib, sum_coord_linear_smul_sub, ← smul_sum, h3, smul_zero,
    sub_zero]

omit [Fintype ι] in
/-- **Unisolvence of RT0** in dimension at least one: the `d + 1` normal components on the faces
determine the field. -/
theorem existsUnique_rt0 [Finite ι] [Nontrivial ι] (b : AffineBasis ι ℝ X) (σ : ι → ℝ) :
    ∃! v, v ∈ rt0 X ∧ ∀ i y, b.coord i y = 0 → -(b.coord i).linear (v y) = σ i := by
  cases nonempty_fintype ι
  refine ⟨rt0Field b σ, ⟨rt0Field_mem b σ, fun i y hy => rt0_normal_eq σ hy⟩, fun v hv => ?_⟩
  choose j hj using fun i : ι => exists_ne i
  have hy : ∀ i, b.coord i (b (j i)) = 0 := fun i => b.coord_apply_ne (hj i).symm
  rw [eq_rt0Field hv.1 hy]
  congr 1
  exact funext fun i => hv.2 i _ (hy i)

/-- The divergence of a field of RT0. -/
theorem trace_fderiv_rt0Field [FiniteDimensional ℝ X] (σ : ι → ℝ) (x : X) :
    LinearMap.trace ℝ X (fderiv ℝ (rt0Field b σ) x) = Module.finrank ℝ X * ∑ i, σ i := by
  have h : HasFDerivAt (rt0Field b σ) (∑ i, σ i • ContinuousLinearMap.id ℝ X) x :=
    HasFDerivAt.fun_sum fun i _ => ((hasFDerivAt_id x).sub_const (b i)).const_smul (σ i)
  rw [h.fderiv, ← sum_smul]
  simp [mul_comm]

/-! ### The space BDM1 -/

/-- The affine field with normal components `τ i j` on the face `i` at its vertex `j`, divided by
the heights. The values `τ i i` have no role. -/
noncomputable def bdm1Field (b : AffineBasis ι ℝ X) (τ : ι → ι → ℝ) (x : X) : X :=
  ∑ j, b.coord j x • ∑ i, τ i j • (b j - b i)

theorem bdm1Field_vertex (τ : ι → ι → ℝ) (j : ι) :
    bdm1Field b τ (b j) = ∑ i, τ i j • (b j - b i) := by
  classical
  simp [bdm1Field, b.coord_apply]

/-- **The normal component** of `bdm1Field b τ` on the face `i` is the affine function with the
values `τ i j` at the vertices of the face. -/
theorem bdm1_normal_eq (τ : ι → ι → ℝ) {i : ι} {y : X} (hy : b.coord i y = 0) :
    -(b.coord i).linear (bdm1Field b τ y) = ∑ j, b.coord j y * τ i j := by
  classical
  have h : ∀ j, b.coord j y * ∑ k, τ k j * (b.coord i (b j) - b.coord i (b k)) =
      -(b.coord j y * τ i j) := fun j => by
    rcases eq_or_ne j i with rfl | hj
    · rw [hy]; ring
    · simp only [b.coord_apply, hj.symm, ite_false, zero_sub, mul_neg, sum_neg_distrib, mul_ite,
        mul_one, mul_zero, sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [bdm1Field, map_sum, map_smul, coord_linear_sub, smul_eq_mul, h, sum_neg_distrib,
    neg_neg]

/-- An affine field is determined by its normal components at the vertices of the faces. -/
theorem eq_bdm1Field (v : X →ᵃ[ℝ] X) :
    ⇑v = bdm1Field b fun i j => -(b.coord i).linear (v (b j)) := by
  ext x
  rw [affine_apply_eq_sum b v x, bdm1Field]
  refine sum_congr rfl fun j _ => ?_
  congr 1
  conv_lhs => rw [← sum_coord_linear_smul_sub b (v (b j)) (b j)]
  exact sum_congr rfl fun i _ => by module

omit [Fintype ι] in
/-- **Unisolvence of BDM1**: the `d (d + 1)` normal components at the vertices of the faces
determine the affine field. -/
theorem existsUnique_bdm1 [Finite ι] (b : AffineBasis ι ℝ X) (τ : ι → ι → ℝ) :
    ∃! v : X →ᵃ[ℝ] X, ∀ i j, i ≠ j → -(b.coord i).linear (v (b j)) = τ i j := by
  cases nonempty_fintype ι
  let v : X →ᵃ[ℝ] X :=
    { toFun := bdm1Field b τ
      linear := ∑ j, (b.coord j).linear.smulRight (∑ i, τ i j • (b j - b i))
      map_vadd' := fun p w => by
        have h : ∀ j, b.coord j (w + p) = (b.coord j).linear w + b.coord j p := fun j =>
          (b.coord j).map_vadd p w
        simp only [bdm1Field, vadd_eq_add, h, add_smul, sum_add_distrib, LinearMap.sum_apply,
          LinearMap.smulRight_apply] }
  have hv : ⇑v = bdm1Field b τ := rfl
  refine ⟨v, fun i j hij => ?_, fun u hu => ?_⟩
  · classical
    rw [hv, bdm1_normal_eq τ (b.coord_apply_ne hij)]
    simp [b.coord_apply]
  · refine DFunLike.coe_injective ?_
    rw [hv, eq_bdm1Field (b := b) u]
    ext x
    refine sum_congr rfl fun j _ => ?_
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp only [hu i j hij]

/-- The divergence of a field of BDM1. -/
theorem trace_fderiv_bdm1Field [FiniteDimensional ℝ X] [DecidableEq ι] (τ : ι → ι → ℝ) (x : X) :
    LinearMap.trace ℝ X (fderiv ℝ (bdm1Field b τ) x) =
      ∑ i, ∑ j ∈ univ.erase i, τ i j := by
  have h : HasFDerivAt (bdm1Field b τ) (∑ j, (b.coord j).linear.toContinuousLinearMap.smulRight
      (∑ i, τ i j • (b j - b i))) x := by
    refine HasFDerivAt.fun_sum fun j _ => ?_
    have h1 : HasFDerivAt (b.coord j) (b.coord j).linear.toContinuousLinearMap x := by
      have h2 := (b.coord j).linear.toContinuousLinearMap.hasFDerivAt (x := x) |>.add_const
        (b.coord j 0)
      refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
      exact congrFun (b.coord j).decomp y
    exact h1.smul_const _
  have h2 : ∀ j, LinearMap.trace ℝ X ((b.coord j).linear.smulRight (∑ i, τ i j • (b j - b i))) =
      ∑ i ∈ univ.erase j, τ i j := fun j => by
    rw [LinearMap.trace_smulRight]
    simp only [map_sum, map_smul, coord_linear_sub, b.coord_apply, smul_eq_mul]
    rw [← add_sum_erase _ _ (mem_univ j)]
    simp only [ite_true, sub_self, mul_zero, zero_add]
    exact sum_congr rfl fun i hi => by simp [(ne_of_mem_erase hi).symm]
  rw [h.fderiv]
  have h3 : ((∑ j, (b.coord j).linear.toContinuousLinearMap.smulRight
      (∑ i, τ i j • (b j - b i)) : X →L[ℝ] X) : X →ₗ[ℝ] X) =
      ∑ j, (b.coord j).linear.smulRight (∑ i, τ i j • (b j - b i)) := by
    ext y; simp
  rw [h3, map_sum, sum_congr rfl fun j _ => h2 j]
  exact sum_comm' fun i j => by simp [ne_comm]

/-! ### Interpolation -/

variable [MeasurableSpace X] [BorelSpace X]

/-- The properties of the normalized surface measure of the face `i` that are used here: it is a
probability on the face, with the second moments of the barycentric coordinates
`(1 + δ) / (d (d + 1))`. -/
structure IsFaceMeasure [DecidableEq ι] (b : AffineBasis ι ℝ X) (i : ι) (μ : Measure X) : Prop where
  prob : IsProbabilityMeasure μ
  mem : ∀ᵐ y ∂μ, y ∈ convexHull ℝ (Set.range b) ∧ b.coord i y = 0
  moment (j k : ι) (hj : j ≠ i) (hk : k ≠ i) : ∫ y, b.coord j y * b.coord k y ∂μ =
    (if j = k then 2 else 1) / ((Fintype.card ι - 1) * Fintype.card ι)

/-- On a triangle the uniform measure on the edge between `b j` and `b k` satisfies the
hypotheses. -/
theorem isFaceMeasure_segment [FiniteDimensional ℝ X] [DecidableEq ι] (b : AffineBasis ι ℝ X)
    {i j k : ι} (hι : univ = {i, j, k}) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    IsFaceMeasure b i ((volume.restrict (Set.Icc (0 : ℝ) 1)).map
      fun t => AffineMap.lineMap (b j) (b k) t) := by
  have hγ : Measurable fun t : ℝ => (AffineMap.lineMap (b j) (b k) t : X) :=
    AffineMap.lineMap_continuous.measurable
  have hprob : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
  have hc : ∀ (l : ι) (t : ℝ), b.coord l (AffineMap.lineMap (b j) (b k) t) =
      (1 - t) * b.coord l (b j) + t * b.coord l (b k) := fun l t => by
    rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul]
  have hcard : (Fintype.card ι : ℝ) = 3 := by
    rw [← card_univ, hι, card_insert_of_notMem (by simp [hij, hik]), card_pair hjk]; norm_num
  have hI : ∀ α β γ : ℝ, ∫ t in Set.Icc (0 : ℝ) 1, (α + β * t + γ * t ^ 2) =
      α + β / 2 + γ / 3 := fun α β γ => by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id,
      integral_pow, intervalIntegral.integral_const]
    norm_num
    ring
  refine ⟨⟨by rw [Measure.map_apply hγ MeasurableSet.univ]; simp⟩, ?_, fun l m hl hm => ?_⟩
  · have hcl : IsClosed {y | y ∈ convexHull ℝ (Set.range b) ∧ b.coord i y = 0} :=
      ((Set.finite_range b).isCompact_convexHull ℝ).isClosed.inter
        (isClosed_eq (AffineMap.continuous_of_finiteDimensional (b.coord i)) continuous_const)
    rw [ae_map_iff hγ.aemeasurable hcl.measurableSet]
    refine (ae_restrict_iff' measurableSet_Icc).mpr
      (Filter.Eventually.of_forall fun t ht => ⟨?_, ?_⟩)
    · exact (convex_convexHull ℝ _).lineMap_mem (subset_convexHull ℝ _ (Set.mem_range_self j))
        (subset_convexHull ℝ _ (Set.mem_range_self k)) ht
    · rw [hc, b.coord_apply_ne hij, b.coord_apply_ne hik]; ring
  · have hcont : ∀ l, Continuous (b.coord l) := fun l =>
      AffineMap.continuous_of_finiteDimensional (b.coord l)
    have hlm : Continuous fun y => b.coord l y * b.coord m y := (hcont l).mul (hcont m)
    rw [integral_map hγ.aemeasurable hlm.aestronglyMeasurable, hcard]
    have hmem : ∀ l, l ≠ i → l = j ∨ l = k := fun l hl => by
      have := mem_univ l
      rw [hι] at this
      simpa [hl] using this
    have e1 : ∀ t : ℝ, (1 - t) * (1 - t) = 1 + -2 * t + 1 * t ^ 2 := fun t => by ring
    have e2 : ∀ t : ℝ, (1 - t) * t = 0 + 1 * t + -1 * t ^ 2 := fun t => by ring
    have e3 : ∀ t : ℝ, t * (1 - t) = 0 + 1 * t + -1 * t ^ 2 := fun t => by ring
    have e4 : ∀ t : ℝ, t * t = 0 + 0 * t + 1 * t ^ 2 := fun t => by ring
    rcases hmem l hl with rfl | rfl <;> rcases hmem m hm with rfl | rfl <;>
      simp only [hc, b.coord_apply_eq, b.coord_apply_ne hjk, b.coord_apply_ne hjk.symm, mul_one,
        mul_zero, add_zero, zero_add, e1, e2, e3, e4, hjk, hjk.symm, ite_true, ite_false]
    · exact (hI 1 (-2) 1).trans (by norm_num)
    · simpa using (hI 0 1 (-1)).trans (by norm_num)
    · simpa using (hI 0 1 (-1)).trans (by norm_num)
    · simpa using (hI 0 0 1).trans (by norm_num)

/-- Mean on the face `i` of the normal component of `v`, divided by the height. -/
noncomputable def rt0Dof (b : AffineBasis ι ℝ X) (μ : ι → Measure X) (v : X → X) (i : ι) : ℝ :=
  -∫ y, (b.coord i).linear (v y) ∂μ i

/-- The value at the vertex `j` of the projection on affine functions, in `L²` of the face `i`, of
the normal component of `v`, divided by the height. -/
noncomputable def bdm1Dof (b : AffineBasis ι ℝ X) (μ : ι → Measure X) (v : X → X) (i j : ι) : ℝ :=
  -∫ y, (Fintype.card ι - 1) * (Fintype.card ι * b.coord j y - 1) * (b.coord i).linear (v y) ∂μ i

/-- The interpolant in RT0. -/
noncomputable def rt0Interp (b : AffineBasis ι ℝ X) (μ : ι → Measure X) (v : X → X) : X → X :=
  rt0Field b (rt0Dof b μ v)

/-- The interpolant in BDM1. -/
noncomputable def bdm1Interp (b : AffineBasis ι ℝ X) (μ : ι → Measure X) (v : X → X) : X → X :=
  bdm1Field b (bdm1Dof b μ v)

variable [DecidableEq ι] {μ : ι → Measure X} {v : X → X}

omit [Fintype ι] [MeasurableSpace X] [BorelSpace X] [DecidableEq ι] in
theorem continuous_coord_linear [FiniteDimensional ℝ X] (b : AffineBasis ι ℝ X) (i : ι) :
    Continuous (b.coord i).linear := LinearMap.continuous_of_finiteDimensional _

omit [Fintype ι] [MeasurableSpace X] [BorelSpace X] [DecidableEq ι] in
theorem continuous_coord [FiniteDimensional ℝ X] (b : AffineBasis ι ℝ X) (i : ι) :
    Continuous (b.coord i) :=
  AffineMap.continuous_of_finiteDimensional _

variable [FiniteDimensional ℝ X]

/-- Continuous functions on the simplex are integrable on the faces. -/
theorem IsFaceMeasure.integrable {i : ι} {ν : Measure X} (hν : IsFaceMeasure b i ν) {f : X → ℝ}
    (hf : ContinuousOn f (convexHull ℝ (Set.range b))) : Integrable f ν := by
  have := hν.prob
  have hK : IsCompact (convexHull ℝ (Set.range b)) := (Set.finite_range b).isCompact_convexHull ℝ
  have h := hf.integrableOn_compact (μ := ν) hK
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (hν.mem.mono fun _ h => h.1)] at h

omit [BorelSpace X] [FiniteDimensional ℝ X] in
/-- The interpolant reproduces the fields of RT0. -/
theorem rt0Interp_eq_self [Nontrivial ι] (hμ : ∀ i, IsFaceMeasure b i (μ i)) (hv : v ∈ rt0 X) :
    rt0Interp b μ v = v := by
  choose j hj using fun i : ι => exists_ne i
  have hy : ∀ i, b.coord i (b (j i)) = 0 := fun i => b.coord_apply_ne (hj i).symm
  have h1 := eq_rt0Field hv hy
  rw [rt0Interp]
  conv_rhs => rw [h1]
  congr 1
  ext i
  have := (hμ i).prob
  have h2 : ∀ᵐ y ∂μ i, (b.coord i).linear (v y) = (b.coord i).linear (v (b (j i))) :=
    (hμ i).mem.mono fun y hy' => by
      have h3 := rt0_normal_eq (b := b) (fun i => -(b.coord i).linear (v (b (j i)))) hy'.2
      rw [← h1] at h3
      linarith
  rw [rt0Dof, integral_congr_ae h2]
  simp

/-- The first moment of the dual functions against an affine function on the face. -/
theorem IsFaceMeasure.integral_dual_mul {i j : ι} {ν : Measure X} (hν : IsFaceMeasure b i ν)
    (hj : j ≠ i) (c : ι → ℝ) :
    ∫ y, (Fintype.card ι - 1) * (Fintype.card ι * b.coord j y - 1) *
      (∑ k, b.coord k y * c k) ∂ν = c j := by
  have := hν.prob
  set n : ℝ := (Fintype.card ι : ℝ) with hndef
  have hn : 1 < Fintype.card ι := Fintype.one_lt_card_iff.mpr ⟨j, i, hj⟩
  have hn1 : (1 : ℝ) < n := by rw [hndef]; exact_mod_cast hn
  have hn0 : n ≠ 0 := by positivity
  have hd : n - 1 ≠ 0 := by linarith
  have hint : ∀ k l, Integrable (fun y => b.coord k y * b.coord l y) ν := fun k l =>
    hν.integrable ((continuous_coord b k).mul (continuous_coord b l)).continuousOn
  -- on the face the coordinates different from `i` have sum one
  have hae : ∀ᵐ y ∂ν, (n - 1) * (n * b.coord j y - 1) * (∑ k, b.coord k y * c k) =
      ∑ k ∈ univ.erase i, ((n - 1) * c k * (n * (b.coord j y * b.coord k y) -
        ∑ l ∈ univ.erase i, b.coord l y * b.coord k y)) := by
    filter_upwards [hν.mem] with y hy
    have h1 : ∑ l ∈ univ.erase i, b.coord l y = 1 := by
      have h2 := add_sum_erase univ (fun l => b.coord l y) (mem_univ i)
      rw [b.sum_coord_apply_eq_one, hy.2, zero_add] at h2
      exact h2
    rw [← add_sum_erase univ (fun k => b.coord k y * c k) (mem_univ i), hy.2, zero_mul, zero_add,
      mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [← sum_mul, h1]
    ring
  have hint2 : ∀ k ∈ univ.erase i, Integrable (fun y => (n - 1) * c k *
      (n * (b.coord j y * b.coord k y) - ∑ l ∈ univ.erase i, b.coord l y * b.coord k y)) ν :=
    fun k _ => (((hint j k).const_mul n).sub
      (integrable_finsetSum _ fun l _ => hint l k)).const_mul _
  rw [integral_congr_ae hae, integral_finsetSum _ hint2]
  have h3 : ∀ k ∈ univ.erase i, ∫ y, (n - 1) * c k * (n * (b.coord j y * b.coord k y) -
      ∑ l ∈ univ.erase i, b.coord l y * b.coord k y) ∂ν = if j = k then c k else 0 := fun k hk => by
    have hki := ne_of_mem_erase hk
    rw [integral_const_mul, integral_sub ((hint j k).const_mul n)
      (integrable_finsetSum _ fun l _ => hint l k), integral_const_mul, integral_finsetSum _
      fun l _ => hint l k, hν.moment j k hj hki,
      sum_congr rfl fun l hl => hν.moment l k (ne_of_mem_erase hl) hki, ← sum_div]
    have h4 : ∑ l ∈ univ.erase i, (if l = k then (2 : ℝ) else 1) = n := by
      have h5 : ∀ l, (if l = k then (2 : ℝ) else 1) = 1 + if l = k then 1 else 0 := fun l => by
        split_ifs <;> norm_num
      simp only [h5, sum_add_distrib, sum_ite_eq', hk, ite_true, sum_const, nsmul_eq_mul, mul_one]
      rw [card_erase_of_mem (mem_univ i), card_univ, Nat.cast_sub hn.le]
      rw [hndef]; push_cast; ring
    rw [h4, ← hndef]
    split_ifs <;> field_simp <;> ring
  rw [sum_congr rfl h3, sum_ite_eq, ite_eq_left (mem_erase.mpr ⟨hj, mem_univ j⟩)]

/-- The interpolant reproduces the affine fields. -/
theorem bdm1Interp_eq_self (hμ : ∀ i, IsFaceMeasure b i (μ i)) (v : X →ᵃ[ℝ] X) :
    bdm1Interp b μ v = v := by
  conv_rhs => rw [eq_bdm1Field (b := b) v]
  ext x
  refine sum_congr rfl fun j _ => ?_
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rcases eq_or_ne j i with rfl | hji
  · simp
  congr 1
  rw [bdm1Dof]
  congr 1
  rw [← (hμ i).integral_dual_mul hji fun k => (b.coord i).linear (v (b k))]
  congr 1
  ext y
  congr 1
  rw [affine_apply_eq_sum b v y]
  simp

omit [BorelSpace X] [DecidableEq ι] in
/-- **Divergence of the interpolant in RT0**: `d` times the sum of the mean normal components of
`v`, each divided by the height. Multiplied by `|T|` it is the total flux of `v` through the
boundary, hence the integral of the divergence of `v`. -/
theorem trace_fderiv_rt0Interp (x : X) :
    LinearMap.trace ℝ X (fderiv ℝ (rt0Interp b μ v) x) =
      Module.finrank ℝ X * ∑ i, rt0Dof b μ v i :=
  trace_fderiv_rt0Field _ x

/-- **The interpolants in BDM1 and RT0 have the same divergence.** -/
theorem trace_fderiv_bdm1Interp (hμ : ∀ i, IsFaceMeasure b i (μ i))
    (hv : ContinuousOn v (convexHull ℝ (Set.range b))) (x : X) :
    LinearMap.trace ℝ X (fderiv ℝ (bdm1Interp b μ v) x) =
      LinearMap.trace ℝ X (fderiv ℝ (rt0Interp b μ v) x) := by
  rw [trace_fderiv_rt0Interp, bdm1Interp, trace_fderiv_bdm1Field, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hd : (Module.finrank ℝ X : ℝ) = Fintype.card ι - 1 := by
    rw [b.card_eq_finrank_add_one]; push_cast; ring
  have hcv : ContinuousOn (fun y => (b.coord i).linear (v y)) (convexHull ℝ (Set.range b)) :=
    (continuous_coord_linear b i).comp_continuousOn hv
  have hint : ∀ j, Integrable (fun y => (Fintype.card ι - 1) * (Fintype.card ι * b.coord j y - 1) *
      (b.coord i).linear (v y)) (μ i) := fun j => (hμ i).integrable
    (((continuous_const.mul ((continuous_const.mul (continuous_coord b j)).sub
      continuous_const)).continuousOn).mul hcv)
  simp only [bdm1Dof, rt0Dof, sum_neg_distrib, mul_neg]
  rw [← integral_finsetSum _ fun j _ => hint j, ← integral_const_mul]
  congr 1
  refine integral_congr_ae ((hμ i).mem.mono fun y hy => ?_)
  have h1 : ∑ l ∈ univ.erase i, b.coord l y = 1 := by
    have h2 := add_sum_erase univ (fun l => b.coord l y) (mem_univ i)
    rw [b.sum_coord_apply_eq_one, hy.2, zero_add] at h2
    exact h2
  have h3 : ((univ.erase i).card : ℝ) = Fintype.card ι - 1 := by
    rw [card_erase_of_mem (mem_univ i), card_univ,
      Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨i⟩), Nat.cast_one]
  simp only
  rw [← sum_mul, ← mul_sum, sum_sub_distrib, ← mul_sum, h1, sum_const, nsmul_eq_mul, h3, hd]
  ring

variable {h : ℝ}

omit [Fintype ι] [MeasurableSpace X] [BorelSpace X] [DecidableEq ι] [FiniteDimensional ℝ X] in
theorem norm_sub_le_of_mem_convexHull (hh : ∀ i j, ‖b i - b j‖ ≤ h) {x y : X}
    (hx : x ∈ convexHull ℝ (Set.range b)) (hy : y ∈ convexHull ℝ (Set.range b)) : ‖x - y‖ ≤ h := by
  have h1 : ∀ i, ∀ x ∈ convexHull ℝ (Set.range b), x ∈ Metric.closedBall (b i) h := fun i x hx => by
    refine convexHull_min ?_ (convex_closedBall _ _) hx
    rintro _ ⟨j, rfl⟩
    exact mem_closedBall_iff_norm.mpr (hh j i)
  refine mem_closedBall_iff_norm.mp (convexHull_min ?_ (convex_closedBall y h) hx)
  rintro _ ⟨i, rfl⟩
  have := h1 i y hy
  rwa [Metric.mem_closedBall, dist_comm] at this

/-- **Interpolation error of RT0**, for a field with Lipschitz constant `L` on a simplex of diameter
`h`. The norm of `(b.coord i).linear` is one over the height of the vertex `i`. -/
theorem norm_rt0Interp_sub_le (hμ : ∀ i, IsFaceMeasure b i (μ i)) (hh : ∀ i j, ‖b i - b j‖ ≤ h)
    {L : ℝ} (hL0 : 0 ≤ L) (hL : ∀ x ∈ convexHull ℝ (Set.range b), ∀ y ∈ convexHull ℝ (Set.range b),
      ‖v x - v y‖ ≤ L * ‖x - y‖) {x : X} (hx : x ∈ convexHull ℝ (Set.range b)) :
    ‖rt0Interp b μ v x - v x‖ ≤
      L * h ^ 2 * ∑ i, ‖(b.coord i).linear.toContinuousLinearMap‖ := by
  have hvc : ContinuousOn v (convexHull ℝ (Set.range b)) :=
    (LipschitzOnWith.of_dist_le_mul (K := L.toNNReal) fun x hx y hy => by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal L hL0]
      exact hL x hx y hy).continuousOn
  have h1 : rt0Interp b μ v x - v x =
      ∑ i, (rt0Dof b μ v i + (b.coord i).linear (v x)) • (x - b i) := by
    have h2 := sum_coord_linear_smul_sub b (v x) x
    have h3 : ∀ i, (rt0Dof b μ v i + (b.coord i).linear (v x)) • (x - b i) =
        rt0Dof b μ v i • (x - b i) - (b.coord i).linear (v x) • (b i - x) := fun i => by module
    simp only [h3, sum_sub_distrib, h2]
    rfl
  rw [h1, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  have := (hμ i).prob
  have h0 : 0 ≤ h := (norm_nonneg _).trans (hh i i)
  have h4 : |rt0Dof b μ v i + (b.coord i).linear (v x)| ≤
      ‖(b.coord i).linear.toContinuousLinearMap‖ * (L * h) := by
    have h5 : rt0Dof b μ v i + (b.coord i).linear (v x) =
        ∫ y, (b.coord i).linear (v x - v y) ∂μ i := by
      simp only [map_sub]
      have h6 : Integrable (fun y => (b.coord i).linear (v y)) (μ i) :=
        (hμ i).integrable ((continuous_coord_linear b i).comp_continuousOn hvc)
      rw [integral_sub (integrable_const _) h6, integral_const, probReal_univ,
        one_smul, rt0Dof]
      ring
    rw [h5, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const ((hμ i).mem.mono fun y hy => ?_)).trans
      (le_of_eq (by rw [probReal_univ, mul_one]))
    refine ((b.coord i).linear.toContinuousLinearMap.le_opNorm (v x - v y)).trans ?_
    gcongr
    refine (hL x hx y hy.1).trans ?_
    gcongr
    exact norm_sub_le_of_mem_convexHull hh hx hy.1
  rw [norm_smul, Real.norm_eq_abs]
  calc _ ≤ ‖(b.coord i).linear.toContinuousLinearMap‖ * (L * h) * h := by
        gcongr
        exact norm_sub_le_of_mem_convexHull hh hx
          (subset_convexHull ℝ _ (Set.mem_range_self i))
    _ = _ := by ring

omit [BorelSpace X] in
/-- Stability of the interpolant in BDM1 in the maximum norm. -/
theorem norm_bdm1Interp_le [Nontrivial ι] (hμ : ∀ i, IsFaceMeasure b i (μ i))
    (hh : ∀ i j, ‖b i - b j‖ ≤ h) {C : ℝ}
    (hC : ∀ y ∈ convexHull ℝ (Set.range b), ‖v y‖ ≤ C) {x : X}
    (hx : x ∈ convexHull ℝ (Set.range b)) :
    ‖bdm1Interp b μ v x‖ ≤ (Fintype.card ι - 1) ^ 2 * C * h *
      ∑ i, ‖(b.coord i).linear.toContinuousLinearMap‖ := by
  have hcoord : ∀ y ∈ convexHull ℝ (Set.range b), ∀ i, 0 ≤ b.coord i y := fun y hy => by
    rw [AffineBasis.convexHull_eq_nonneg_coord] at hy
    exact hy
  set n : ℝ := (Fintype.card ι : ℝ) with hndef
  have hn2 : (2 : ℝ) ≤ n := by
    rw [hndef]; exact_mod_cast Fintype.one_lt_card (α := ι)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC x hx)
  have hdof : ∀ i j, |bdm1Dof b μ v i j| ≤
      (n - 1) ^ 2 * (‖(b.coord i).linear.toContinuousLinearMap‖ * C) := fun i j => by
    have := (hμ i).prob
    rw [bdm1Dof, abs_neg, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const ((hμ i).mem.mono fun y hy => ?_)).trans
      (le_of_eq (by rw [probReal_univ, mul_one]))
    have h1 := hcoord y hy.1 j
    have h2 : b.coord j y ≤ 1 := by
      rw [← b.sum_coord_apply_eq_one y]
      exact single_le_sum (fun k _ => hcoord y hy.1 k) (mem_univ j)
    have h3 : |(n - 1) * (n * b.coord j y - 1)| ≤ (n - 1) ^ 2 := by
      rw [abs_le]
      constructor <;> nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ n - 1)
        (mul_nonneg (by linarith : (0 : ℝ) ≤ n) h1), mul_nonneg (by linarith : (0 : ℝ) ≤ n - 1)
        (mul_nonneg (by linarith : (0 : ℝ) ≤ n) (sub_nonneg.mpr h2))]
    rw [norm_mul, Real.norm_eq_abs]
    refine mul_le_mul h3 ?_ (norm_nonneg _) (sq_nonneg _)
    refine ((b.coord i).linear.toContinuousLinearMap.le_opNorm (v y)).trans ?_
    gcongr
    exact hC y hy.1
  have hj : ∀ j, ‖∑ i, bdm1Dof b μ v i j • (b j - b i)‖ ≤ (n - 1) ^ 2 * C * h *
      ∑ i, ‖(b.coord i).linear.toContinuousLinearMap‖ := fun j => by
    rw [mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    calc _ ≤ (n - 1) ^ 2 * (‖(b.coord i).linear.toContinuousLinearMap‖ * C) * h :=
          mul_le_mul (hdof i j) (hh j i) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  rw [bdm1Interp, bdm1Field]
  calc _ ≤ ∑ j, b.coord j x * ((n - 1) ^ 2 * C * h *
        ∑ i, ‖(b.coord i).linear.toContinuousLinearMap‖) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
        rw [norm_smul, Real.norm_of_nonneg (hcoord x hx j)]
        exact mul_le_mul_of_nonneg_left (hj j) (hcoord x hx j)
    _ = _ := by rw [← sum_mul, b.sum_coord_apply_eq_one, one_mul]

/-- **Interpolation error of BDM1**, of order two on shape regular simplices: `M` is a Lipschitz
constant of the derivative and the dimension is `card ι - 1`. -/
theorem norm_bdm1Interp_sub_le [Nontrivial ι] (hμ : ∀ i, IsFaceMeasure b i (μ i))
    (hh : ∀ i j, ‖b i - b j‖ ≤ h) {v' : X → X →L[ℝ] X} {M : ℝ} (hM0 : 0 ≤ M)
    (hv : ∀ x ∈ convexHull ℝ (Set.range b), HasFDerivAt v (v' x) x)
    (hM : ∀ x ∈ convexHull ℝ (Set.range b), ∀ y ∈ convexHull ℝ (Set.range b),
      ‖v' y - v' x‖ ≤ M * ‖y - x‖) {x : X} (hx : x ∈ convexHull ℝ (Set.range b)) :
    ‖bdm1Interp b μ v x - v x‖ ≤ (Fintype.card ι - 1) ^ 2 * (M / 2) * h ^ 3 *
      ∑ i, ‖(b.coord i).linear.toContinuousLinearMap‖ := by
  -- the Taylor polynomial at `x`
  let t : X →ᵃ[ℝ] X := (v' x).toLinearMap.toAffineMap + AffineMap.const ℝ X (v x - v' x x)
  have ht : ∀ y, t y = v x + v' x (y - x) := fun y => by simp [t, map_sub]; abel
  have hvc : ContinuousOn v (convexHull ℝ (Set.range b)) := fun y hy =>
    (hv y hy).continuousAt.continuousWithinAt
  have htc : Continuous t := AffineMap.continuous_of_finiteDimensional t
  have hdof : ∀ i j, bdm1Dof b μ v i j = bdm1Dof b μ (fun y => v y - t y) i j + bdm1Dof b μ t i j :=
    fun i j => by
    have hint : ∀ {w : X → X}, ContinuousOn w (convexHull ℝ (Set.range b)) → Integrable (fun y =>
        (Fintype.card ι - 1) * (Fintype.card ι * b.coord j y - 1) * (b.coord i).linear (w y))
        (μ i) := fun hw => (hμ i).integrable (((continuous_const.mul ((continuous_const.mul
      (continuous_coord b j)).sub continuous_const)).continuousOn).mul
      ((continuous_coord_linear b i).comp_continuousOn hw))
    simp only [bdm1Dof, map_sub, mul_sub]
    rw [integral_sub (by simpa only [mul_sub] using hint hvc)
      (by simpa only [mul_sub] using hint htc.continuousOn)]
    ring
  have hsplit : bdm1Interp b μ v x - v x = bdm1Interp b μ (fun y => v y - t y) x := by
    have h1 : bdm1Interp b μ v x = bdm1Interp b μ (fun y => v y - t y) x + bdm1Interp b μ t x := by
      simp only [bdm1Interp, bdm1Field, hdof, add_smul, sum_add_distrib, smul_add]
    rw [h1, bdm1Interp_eq_self hμ t, ht, sub_self, map_zero, add_zero, add_sub_cancel_right]
  rw [hsplit]
  refine (norm_bdm1Interp_le hμ hh (C := M / 2 * h ^ 2) (fun y hy => ?_) hx).trans
    (le_of_eq (by ring))
  rw [ht, ← sub_sub]
  refine (norm_sub_sub_fderiv_le (convex_convexHull ℝ _) hv hM hx hy).trans ?_
  gcongr
  exact norm_sub_le_of_mem_convexHull hh hy hx

end NumericalAnalysis
