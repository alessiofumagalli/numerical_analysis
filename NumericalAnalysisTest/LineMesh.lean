/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FiniteElement.StokesStability
public import NumericalAnalysisTest.MeshFixtures

/-!
# The meshes of the line, and the inf-sup condition of the continuous problem

The two intervals are `(0, 1)` and `(1, 2)`. The hypothesis `HasInfSup` of the theorems on the
stable pairs is proved for them, with the constant one: the velocity is the primitive of the
pressure. Thus on the line these theorems have no hypothesis left.
-/

@[expose] public section

open Finset MeasureTheory

namespace NumericalAnalysis.Test

attribute [-simp] AffineBasis.linear_eq_sumCoords

/-! ## The mesh of the interval `(0, 2)` -/

theorem mirror_unitSeg : mirror unitSeg 0 = 2 ∧ mirror unitSeg 1 = 1 := by
  constructor
  · rw [mirror_apply, fold_apply]
    simp
  · rw [mirror_of_ne _ one_ne_zero, unitSeg_one]

/-- The average on the second interval. -/
theorem average_mirror {f : ℝ → ℝ} (hf : Continuous f) :
    simplexAverage (mirror unitSeg) f = ∫ t in (0 : ℝ)..1, f (2 - t) := by
  rw [simplexAverage_segment _ hf.continuousOn, mirror_unitSeg.1, mirror_unitSeg.2]
  congr 1
  ext t
  congr 1
  simp
  ring

theorem volume_unitSeg : volume.real (convexHull ℝ (Set.range unitSeg)) = 1 := by
  rw [show convexHull ℝ (Set.range unitSeg) = Set.Icc 0 1 from Set.ext fun _ => mem_unitSeg_iff]
  simp

theorem volume_two (K : Bool) : volume.real (convexHull ℝ (Set.range (twoMesh unitSeg K))) = 1 := by
  rw [volume_twoMesh, volume_unitSeg]

theorem zero_on_oneBoundary : ∀ s ∈ oneBoundary unitSeg, ∀ x ∈ convexHull ℝ s, x * (1 - x) = 0 := by
  rintro _ ⟨i, rfl⟩ x hx
  have h := coord_eq_zero_of_mem_meshFace hx
  fin_cases i
  · rw [show (1 : ℝ) - x = 0 by simpa using h, mul_zero]
  · rw [show x = 0 by simpa using h, zero_mul]

theorem zero_on_twoBoundary : ∀ s ∈ twoBoundary unitSeg, ∀ x ∈ convexHull ℝ s, x * (2 - x) = 0 := by
  rintro _ ⟨K, i, hi, rfl⟩ x hx
  have h := coord_eq_zero_of_mem_meshFace hx
  have h1 : i = 1 := by
    fin_cases i
    · exact absurd rfl hi
    · rfl
  subst h1
  cases K
  · rw [show x = 0 by simpa [twoMesh] using h, zero_mul]
  · have h2 : (mirror unitSeg).coord 1 x = 0 := h
    have h3 := (mirror unitSeg).sum_coord_apply_eq_one x
    rw [Fin.sum_univ_two, h2, coord_mirror_zero, coord_unitSeg_zero] at h3
    rw [show 2 - x = 0 by linarith, mul_zero]

/-- The fluxes of the coordinates of the two intervals. -/
theorem norm_coord_two (K : Bool) (i : Fin 2) :
    ‖((twoMesh unitSeg K).coord i).linear.toContinuousLinearMap‖ = 1 := by
  have h (b : AffineBasis (Fin 2) ℝ ℝ) (i : Fin 2) :
      ‖(b.coord i).linear.toContinuousLinearMap‖ = |(b.coord i).linear 1| := by
    rw [show (b.coord i).linear.toContinuousLinearMap = toMap ((b.coord i).linear 1) by ext; simp,
      ContinuousLinearMap.norm_toSpanSingleton, Real.norm_eq_abs]
  have h1 : ((mirror unitSeg).coord 1).linear 1 = -((mirror unitSeg).coord 0).linear 1 := by
    have h2 := sum_coord_linear (mirror unitSeg) (1 : ℝ)
    rw [Fin.sum_univ_two] at h2
    linarith
  rw [h]
  cases K <;> fin_cases i
  · simp [twoMesh]
  · simp [twoMesh]
  · change |((mirror unitSeg).coord 0).linear 1| = 1
    rw [linear_coord_mirror_zero]
    simp
  · change |((mirror unitSeg).coord 1).linear 1| = 1
    rw [h1, linear_coord_mirror_zero]
    simp

theorem norm_twoMesh_sub_le (K : Bool) (i j : Fin 2) :
    ‖twoMesh unitSeg K i - twoMesh unitSeg K j‖ ≤ 1 := by
  cases K
  · exact norm_unitSeg_sub_le i j
  · change ‖mirror unitSeg i - mirror unitSeg j‖ ≤ 1
    fin_cases i <;> fin_cases j <;> simp [mirror_unitSeg.1, mirror_unitSeg.2] <;> norm_num

theorem average_mirror_id : simplexAverage (mirror unitSeg) (fun x => x) = 3 / 2 := by
  rw [average_mirror (f := fun x => x) (by fun_prop),
    intervalIntegral.integral_comp_sub_left (fun x => x) 2, integral_id]
  norm_num

/-- **A primitive** of a function continuous on an interval. -/
theorem exists_primitive {a b : ℝ} (hab : a ≤ b) {q : ℝ → ℝ} (hq : ContinuousOn q (Set.Icc a b)) :
    ∃ U : ℝ → ℝ, (∀ x ∈ Set.Icc a b, HasDerivWithinAt U (q x) (Set.Icc a b) x) ∧ U a = 0 ∧
      U b = ∫ t in a..b, q t := by
  have h1 : Continuous (Set.IccExtend hab ((Set.Icc a b).domRestrict q)) :=
    (continuousOn_iff_continuous_domRestrict.1 hq).Icc_extend'
  have h2 : ∀ x ∈ Set.Icc a b, Set.IccExtend hab ((Set.Icc a b).domRestrict q) x = q x :=
    fun x hx => Set.IccExtend_of_mem hab _ hx
  refine ⟨fun x => ∫ t in a..x, Set.IccExtend hab ((Set.Icc a b).domRestrict q) t, fun x hx => ?_,
    intervalIntegral.integral_same, intervalIntegral.integral_congr fun x hx => ?_⟩
  · rw [← h2 x hx]
    exact (h1.integral_hasStrictDerivAt a x).hasDerivAt.hasDerivWithinAt
  · exact h2 x (Set.uIcc_of_le hab ▸ hx)

theorem hull_two (K : Bool) : convexHull ℝ (Set.range (twoMesh unitSeg K)) =
    if K then Set.Icc 1 2 else Set.Icc 0 1 := by
  cases K
  · exact Set.ext fun _ => mem_unitSeg_iff
  · have h : Set.range (twoMesh unitSeg true) = {2, 1} := by
      have h1 : twoMesh unitSeg true 0 = 2 := by
        change mirror unitSeg 0 = 2
        rw [mirror_apply, fold_apply]
        simp
      have h2 : twoMesh unitSeg true 1 = 1 := by
        rw [twoMesh_of_ne _ _ one_ne_zero, unitSeg_one]
      ext x
      simp [Fin.exists_fin_two, h1, h2, eq_comm]
    rw [h, convexHull_pair, segment_symm, segment_eq_Icc one_le_two]
    rfl

/-- The averages are integrals. -/
theorem average_two_false {q : ℝ → ℝ} (hq : ContinuousOn q (Set.Icc 0 1)) :
    simplexAverage (twoMesh unitSeg false) q = ∫ t in (0 : ℝ)..1, q t := by
  rw [simplexAverage_segment _ (by rw [hull_two]; exact hq)]
  simp [twoMesh]

theorem average_two_true {q : ℝ → ℝ} (hq : ContinuousOn q (Set.Icc 1 2)) :
    simplexAverage (twoMesh unitSeg true) q = ∫ t in (1 : ℝ)..2, q t := by
  rw [simplexAverage_segment _ (by rw [hull_two]; exact hq)]
  have h (t : ℝ) : twoMesh unitSeg true 0 + t • (twoMesh unitSeg true 1 - twoMesh unitSeg true 0) =
      2 - t := by
    change mirror unitSeg 0 + t • (mirror unitSeg 1 - mirror unitSeg 0) = _
    rw [mirror_unitSeg.1, mirror_unitSeg.2, smul_eq_mul]
    ring
  simp only [h]
  rw [intervalIntegral.integral_comp_sub_left q 2]
  norm_num

/-- **The inf-sup condition of the continuous problem** holds on the two intervals, with the
constant one. -/
theorem hasInfSup_two : HasInfSup volume (twoMesh unitSeg) (twoBoundary unitSeg) ⊤ 1 := by
  intro q _ hq
  have h0 : ContinuousOn (q.val false) (Set.Icc 0 1) := by
    have h := q.property false
    rwa [hull_two] at h
  have h1 : ContinuousOn (q.val true) (Set.Icc 1 2) := by
    have h := q.property true
    rwa [hull_two] at h
  obtain ⟨U, hU, hU0, hU1⟩ := exists_primitive zero_le_one h0
  obtain ⟨W, hW, hW0, hW1⟩ := exists_primitive one_le_two h1
  have hm : (∫ t in (1 : ℝ)..2, q.val true t) + ∫ t in (0 : ℝ)..1, q.val false t = 0 := by
    have h : ∑ K, volume.real (convexHull ℝ (Set.range (twoMesh unitSeg K))) *
        simplexAverage (twoMesh unitSeg K) (q.val K) = 0 := hq
    rwa [Fintype.sum_bool, volume_two, volume_two, one_mul, one_mul, average_two_false h0,
      average_two_true h1] at h
  -- the velocity
  set u : ℝ → ℝ := fun x => if x ≤ 1 then U x else W x - W 2
  have hu0 : ∀ x ∈ Set.Icc (0 : ℝ) 1, u x = U x := fun x hx => ite_eq_left hx.2
  have hu1 : ∀ x ∈ Set.Icc (1 : ℝ) 2, u x = W x - W 2 := fun x hx => by
    rcases hx.1.eq_or_lt with h | h
    · rw [← h, hu0 1 ⟨zero_le_one, le_rfl⟩, hW0, hW1, hU1]
      linarith
    · exact ite_eq_right h.not_ge
  refine ⟨u, fun K x => toMap (q.val K x), ⟨fun K x hx => ?_, fun K => ?_⟩, ?_, ?_, ?_⟩
  · rw [hull_two] at hx ⊢
    cases K
    · exact ((hU x hx).congr hu0 (hu0 x hx)).hasFDerivWithinAt
    · exact (((hW x hx).sub_const (W 2)).congr hu1 (hu1 x hx)).hasFDerivWithinAt
  · exact (ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).continuous.comp_continuousOn (q.property K)
  · rintro _ ⟨K, i, hi, rfl⟩ x hx
    have h : x = if K then 2 else 0 := by
      have h2 := zero_on_twoBoundary _ ⟨K, i, hi, rfl⟩ x hx
      have h3 := convexHull_mono (Set.range_comp_subset_range i.succAbove (twoMesh unitSeg K)) hx
      rw [hull_two] at h3
      cases K
      · simp only [Bool.false_eq_true, ite_false] at h3 ⊢
        nlinarith [h3.1, h3.2]
      · simp only [ite_true] at h3 ⊢
        nlinarith [h3.1, h3.2]
    subst h
    cases K
    · exact (hu0 0 ⟨le_rfl, zero_le_one⟩).trans hU0
    · exact (hu1 2 ⟨one_le_two, le_rfl⟩).trans (sub_self _)
  · refine sum_congr rfl fun K _ => ?_
    have h (c : ℝ) : LinearMap.trace ℝ ℝ (toMap c) = c := by
      rw [show toMap c = c • ContinuousLinearMap.id ℝ ℝ by ext; simp]
      simp
    simp only [h, sq]
  · rw [one_pow, one_mul]
    refine le_of_eq (sum_congr rfl fun K _ => ?_)
    simp only [ContinuousLinearMap.norm_toSpanSingleton, Real.norm_eq_abs, sq_abs]

end NumericalAnalysis.Test
