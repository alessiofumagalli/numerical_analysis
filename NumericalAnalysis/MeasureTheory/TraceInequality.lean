/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.MeasureTheory.DivergenceSimplex

/-!
# Trace inequality on a simplex

The divergence theorem for the field `f x • (x - b i)`, whose normal component is zero on all the
faces but the one opposite to `b i`, compares the average on a face with that on the simplex.

## Main results

* `simplexAverage_face_eq`, `simplexAverage_face_eq_smul`: **the trace identity**.
* `norm_simplexAverage_face_sub_le`: the averages on a simplex and on a face.
* `simplexAverage_face_norm_sq_le`: the trace inequality in multiplicative form.
* `simplexAverage_face_norm_sq_le'`: the trace inequality with constants `1 + 1 / d` and `1 / d`.
-/

@[expose] public section

open Finset

namespace NumericalAnalysis

variable {n : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem coord_eq_zero_of_mem_face (b : AffineBasis (Fin (n + 2)) ℝ X) {i : Fin (n + 2)} {x : X}
    (hx : x ∈ convexHull ℝ (Set.range (b ∘ i.succAbove))) : b.coord i x = 0 := by
  have h : convexHull ℝ (Set.range (b ∘ i.succAbove)) ⊆ b.coord i ⁻¹' {0} := by
    refine convexHull_min ?_ ((convex_singleton 0).affine_preimage _)
    rintro _ ⟨j, rfl⟩
    exact b.coord_apply_ne (Fin.succAbove_ne i j).symm
  exact h hx

theorem finrank_eq_of_affineBasis (b : AffineBasis (Fin (n + 2)) ℝ X) :
    Module.finrank ℝ X = n + 1 := by
  have h := b.card_eq_finrank_add_one
  rw [Fintype.card_fin] at h
  lia

/-- **The trace identity**, in dimension `n + 1`. -/
theorem simplexAverage_face_eq (b : AffineBasis (Fin (n + 2)) ℝ X) (i : Fin (n + 2)) {f : X → ℝ}
    {f' : X → X →L[ℝ] ℝ} (hf : ∀ x ∈ convexHull ℝ (Set.range b),
      HasFDerivWithinAt f (f' x) (convexHull ℝ (Set.range b)) x)
    (hf' : ContinuousOn f' (convexHull ℝ (Set.range b))) :
    simplexAverage (b ∘ i.succAbove) f = simplexAverage b f +
      1 / (n + 1 : ℝ) * simplexAverage b fun x => f' x (x - b i) := by
  have := b.finiteDimensional
  set K := convexHull ℝ (Set.range b)
  have hfc : ContinuousOn f K := fun x hx => (hf x hx).continuousWithinAt
  have h1 := simplexAverage_trace_fderiv b (v := fun x => f x • (x - b i))
    (v' := fun x => f x • ContinuousLinearMap.id ℝ X + (f' x).smulRight (x - b i))
    (fun x hx => (hf x hx).smul ((hasFDerivWithinAt_id x K).sub_const (b i)))
    ((hfc.smul continuousOn_const).add (((StrongDual.smulRightL ℝ X X).continuous
      |>.comp_continuousOn hf').clm_apply (continuousOn_id.sub continuousOn_const)))
  have h2 : ∀ x, LinearMap.trace ℝ X
      (f x • ContinuousLinearMap.id ℝ X + (f' x).smulRight (x - b i) : X →L[ℝ] X) =
      ((n + 1 : ℕ) : ℝ) • f x + f' x (x - b i) := fun x => by
    have h3 : ((f x • ContinuousLinearMap.id ℝ X + (f' x).smulRight (x - b i) : X →L[ℝ] X) :
        X →ₗ[ℝ] X) = f x • LinearMap.id + (f' x : X →ₗ[ℝ] ℝ).smulRight (x - b i) := by
      ext w
      simp
    rw [h3, map_add, map_smul, LinearMap.trace_id, LinearMap.trace_smulRight,
      finrank_eq_of_affineBasis b, smul_eq_mul, smul_eq_mul, mul_comm]
    rfl
  have h4 : ∀ k, simplexAverage (b ∘ k.succAbove) (fun x => -(b.coord k).linear (f x • (x - b i))) =
      if k = i then simplexAverage (b ∘ i.succAbove) f else 0 := fun k => by
    have h5 : ∀ x ∈ convexHull ℝ (Set.range (b ∘ k.succAbove)),
        -(b.coord k).linear (f x • (x - b i)) = if k = i then f x else 0 := fun x hx => by
      rw [map_smul, coord_linear_sub, coord_eq_zero_of_mem_face b hx, b.coord_apply, smul_eq_mul]
      split_ifs <;> ring
    rw [simplexAverage_congr h5]
    split_ifs with h
    · rw [h]
    · exact simplexAverage_const _ _
  simp only [h2, h4, sum_ite_eq', mem_univ, ite_true] at h1
  have hX : ContinuousOn (fun x => f' x (x - b i)) K :=
    hf'.clm_apply (continuousOn_id.sub continuousOn_const)
  have hX' : ContinuousOn (fun x => ((n + 1 : ℕ) : ℝ) • f x) K := hfc.fun_const_smul _
  rw [simplexAverage_add hX' hX,
    simplexAverage_smul, smul_eq_mul] at h1
  push_cast at h1
  field_simp
  linarith

/-- **The trace identity** for functions with values in a Banach space. -/
theorem simplexAverage_face_eq_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (b : AffineBasis (Fin (n + 2)) ℝ X) (i : Fin (n + 2)) {f : X → E}
    {f' : X → X →L[ℝ] E} (hf : ∀ x ∈ convexHull ℝ (Set.range b),
      HasFDerivWithinAt f (f' x) (convexHull ℝ (Set.range b)) x)
    (hf' : ContinuousOn f' (convexHull ℝ (Set.range b))) :
    simplexAverage (b ∘ i.succAbove) f = simplexAverage b f +
      (1 / (n + 1 : ℝ)) • simplexAverage b fun x => f' x (x - b i) := by
  have hfc : ContinuousOn f (convexHull ℝ (Set.range b)) := fun x hx =>
    (hf x hx).continuousWithinAt
  refine SeparatingDual.eq_iff_forall_dual_eq (R := ℝ).2 fun φ => ?_
  have h1 := simplexAverage_face_eq b i (f' := fun x => φ.comp (f' x))
    (fun x hx => φ.hasFDerivAt.comp_hasFDerivWithinAt x (hf x hx)) (continuousOn_const.clm_comp hf')
  have h2 : ContinuousOn (fun x => f' x (x - b i)) (convexHull ℝ (Set.range b)) :=
    hf'.clm_apply (continuousOn_id.sub continuousOn_const)
  rw [map_add, map_smul, smul_eq_mul, ← simplexAverage_clm φ hfc, ← simplexAverage_clm φ h2,
    ← simplexAverage_clm φ (hfc.mono (convexHull_mono (Set.range_comp_subset_range _ _)))]
  exact h1

/-- **The averages on a simplex and on a face**: `h` bounds the edges from the opposite vertex. -/
theorem norm_simplexAverage_face_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (b : AffineBasis (Fin (n + 2)) ℝ X) (i : Fin (n + 2)) {f : X → E}
    {f' : X → X →L[ℝ] E} (hf : ∀ x ∈ convexHull ℝ (Set.range b),
      HasFDerivWithinAt f (f' x) (convexHull ℝ (Set.range b)) x)
    (hf' : ContinuousOn f' (convexHull ℝ (Set.range b))) {h : ℝ} (hh : ∀ j, ‖b j - b i‖ ≤ h) :
    ‖simplexAverage (b ∘ i.succAbove) f - simplexAverage b f‖ ≤
      h / (n + 1) * simplexAverage b fun x => ‖f' x‖ := by
  have := b.finiteDimensional
  have h1 : ContinuousOn (fun x => f' x (x - b i)) (convexHull ℝ (Set.range b)) :=
    hf'.clm_apply (continuousOn_id.sub continuousOn_const)
  rw [simplexAverage_face_eq_smul b i hf hf', add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg (by positivity), show h / (n + 1 : ℝ) = 1 / (n + 1) * h by ring, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((norm_simplexAverage_le_average _ _).trans ?_) (by positivity)
  rw [← smul_eq_mul, ← simplexAverage_smul]
  refine simplexAverage_mono h1.norm (hf'.norm.fun_const_smul h) fun x hx => ?_
  have h2 : ‖x - b i‖ ≤ h := by
    have h3 : convexHull ℝ (Set.range b) ⊆ Metric.closedBall (b i) h := convexHull_min
      (by rintro _ ⟨j, rfl⟩; exact mem_closedBall_iff_norm.2 (hh j)) (convex_closedBall _ _)
    exact mem_closedBall_iff_norm.1 (h3 hx)
  rw [smul_eq_mul, mul_comm h]
  exact ((f' x).le_opNorm _).trans (by gcongr)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **The trace inequality**, in multiplicative form. -/
theorem simplexAverage_face_norm_sq_le (b : AffineBasis (Fin (n + 2)) ℝ X) (i : Fin (n + 2))
    {u : X → H} {u' : X → X →L[ℝ] H} (hu : ∀ x ∈ convexHull ℝ (Set.range b),
      HasFDerivWithinAt u (u' x) (convexHull ℝ (Set.range b)) x)
    (hu' : ContinuousOn u' (convexHull ℝ (Set.range b))) {h : ℝ} (hh : ∀ j, ‖b j - b i‖ ≤ h) :
    simplexAverage (b ∘ i.succAbove) (fun x => ‖u x‖ ^ 2) ≤ simplexAverage b (fun x => ‖u x‖ ^ 2) +
      2 * h / (n + 1) * simplexAverage b fun x => ‖u x‖ * ‖u' x‖ := by
  have := b.finiteDimensional
  set K := convexHull ℝ (Set.range b)
  have huc : ContinuousOn u K := fun x hx => (hu x hx).continuousWithinAt
  rw [simplexAverage_face_eq b i (f' := fun x => 2 • (innerSL ℝ (u x)).comp (u' x))
    (fun x hx => (hu x hx).norm_sq) (((innerSL ℝ).continuous.comp_continuousOn huc |>.clm_comp
      hu').const_smul 2)]
  refine add_le_add_right ?_ _
  have h1 := simplexAverage_smul b (2 * h) fun x => ‖u x‖ * ‖u' x‖
  rw [show 2 * h / (n + 1 : ℝ) = 1 / (n + 1) * (2 * h) by ring, mul_assoc, ← smul_eq_mul (2 * h),
    ← h1]
  refine mul_le_mul_of_nonneg_left (simplexAverage_mono ?_ ?_ fun x hx => ?_) (by positivity)
  · exact (((innerSL ℝ).continuous.comp_continuousOn huc |>.clm_comp hu').const_smul 2).clm_apply
      (continuousOn_id.sub continuousOn_const)
  · exact (huc.norm.fun_mul hu'.norm).fun_const_smul (2 * h)
  · have h2 : ‖x - b i‖ ≤ h := by
      have h3 : K ⊆ Metric.closedBall (b i) h := convexHull_min
        (by rintro _ ⟨j, rfl⟩; exact mem_closedBall_iff_norm.2 (hh j)) (convex_closedBall _ _)
      exact mem_closedBall_iff_norm.1 (h3 hx)
    have h4 : ‖u' x (x - b i)‖ ≤ ‖u' x‖ * h := ((u' x).le_opNorm _).trans (by gcongr)
    have h5 := (real_inner_le_norm (u x) (u' x (x - b i))).trans
      (mul_le_mul_of_nonneg_left h4 (norm_nonneg (u x)))
    change 2 • inner ℝ (u x) (u' x (x - b i)) ≤ 2 * h * (‖u x‖ * ‖u' x‖)
    rw [two_nsmul]
    linarith

/-- **The trace inequality**: by Young's inequality. -/
theorem simplexAverage_face_norm_sq_le' (b : AffineBasis (Fin (n + 2)) ℝ X) (i : Fin (n + 2))
    {u : X → H} {u' : X → X →L[ℝ] H} (hu : ∀ x ∈ convexHull ℝ (Set.range b),
      HasFDerivWithinAt u (u' x) (convexHull ℝ (Set.range b)) x)
    (hu' : ContinuousOn u' (convexHull ℝ (Set.range b))) {h : ℝ} (hh : ∀ j, ‖b j - b i‖ ≤ h) :
    simplexAverage (b ∘ i.succAbove) (fun x => ‖u x‖ ^ 2) ≤
      (1 + 1 / (n + 1 : ℝ)) * simplexAverage b (fun x => ‖u x‖ ^ 2) +
        h ^ 2 / (n + 1) * simplexAverage b fun x => ‖u' x‖ ^ 2 := by
  have huc : ContinuousOn u (convexHull ℝ (Set.range b)) := fun x hx =>
    (hu x hx).continuousWithinAt
  have h1 : 2 * h * simplexAverage b (fun x => ‖u x‖ * ‖u' x‖) ≤
      simplexAverage b (fun x => ‖u x‖ ^ 2) + h ^ 2 * simplexAverage b fun x => ‖u' x‖ ^ 2 := by
    have h2 := simplexAverage_smul b (2 * h) fun x => ‖u x‖ * ‖u' x‖
    have h3 := simplexAverage_smul b (h ^ 2) fun x => ‖u' x‖ ^ 2
    have h4 : ContinuousOn (fun x => ‖u x‖ ^ 2) (convexHull ℝ (Set.range b)) := huc.norm.pow 2
    have h5 : ContinuousOn (fun x => h ^ 2 • ‖u' x‖ ^ 2) (convexHull ℝ (Set.range b)) :=
      (hu'.norm.fun_pow 2).fun_const_smul (h ^ 2)
    rw [← smul_eq_mul (2 * h), ← h2, ← smul_eq_mul (h ^ 2), ← h3, ← simplexAverage_add h4 h5]
    refine simplexAverage_mono ((huc.norm.fun_mul hu'.norm).fun_const_smul (2 * h)) (h4.add h5)
      fun x _ => ?_
    simp only [smul_eq_mul]
    nlinarith [sq_nonneg (‖u x‖ - h * ‖u' x‖)]
  refine (simplexAverage_face_norm_sq_le b i hu hu' hh).trans ?_
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 / (n + 1 : ℝ) by positivity)
  refine le_of_eq_of_le ?_ ((add_le_add_right h2 (simplexAverage b fun x => ‖u x‖ ^ 2)).trans_eq ?_)
  <;> ring

end NumericalAnalysis
