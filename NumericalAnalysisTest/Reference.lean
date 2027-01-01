/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FiniteElement.Bubble
public import NumericalAnalysis.MeasureTheory.TraceInequality
public import NumericalAnalysisTest.Plane

/-!
# The reference simplex

The simplex whose vertices are the origin and the vectors of the canonical basis, in any dimension:
its barycentric coordinates and its averages are known, so the results of the library can be
compared with exact numbers.
-/

@[expose] public section

open Finset
open scoped Nat InnerProductSpace

namespace NumericalAnalysis.Test

attribute [-simp] AffineBasis.linear_eq_sumCoords

variable {n : ℕ}

/-- The Euclidean space. -/
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The origin and the canonical basis. -/
noncomputable def refPoint (n : ℕ) : Fin (n + 1) → Space n :=
  Fin.cons 0 fun i => EuclideanSpace.single i 1

theorem refPoint_zero : refPoint n 0 = 0 := rfl

theorem refPoint_succ (i : Fin n) : refPoint n i.succ = EuclideanSpace.single i 1 := rfl

theorem sum_smul_refPoint (w : Fin (n + 1) → ℝ) (i : Fin n) :
    (∑ j, w j • refPoint n j) i = w i.succ := by
  rw [Fin.sum_univ_succ, refPoint_zero, smul_zero, zero_add, WithLp.ofLp_sum, Finset.sum_apply]
  simp [refPoint_succ]

theorem affineIndependent_refPoint : AffineIndependent ℝ (refPoint n) := by
  rw [affineIndependent_iff_of_fintype]
  intro w h0 h1 i
  rw [univ.weightedVSub_eq_linear_combination h0] at h1
  have h2 : ∀ i : Fin n, w i.succ = 0 := fun i => by rw [← sum_smul_refPoint w i, h1]; rfl
  refine Fin.cases ?_ h2 i
  rwa [Fin.sum_univ_succ, sum_eq_zero fun i _ => h2 i, add_zero] at h0

/-- **The reference simplex.** -/
noncomputable def ref (n : ℕ) : AffineBasis (Fin (n + 1)) ℝ (Space n) where
  toFun := refPoint n
  ind' := affineIndependent_refPoint
  tot' := affineIndependent_refPoint.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp)

@[simp] theorem ref_zero : ref n 0 = 0 := rfl

@[simp] theorem ref_succ (i : Fin n) : ref n i.succ = EuclideanSpace.single i 1 := rfl

/-- The coordinates after the first one are the Cartesian ones. -/
@[simp] theorem coord_ref_succ (i : Fin n) (x : Space n) : (ref n).coord i.succ x = x i := by
  conv_rhs => rw [← (ref n).linear_combination_coord_eq_self x]
  exact (sum_smul_refPoint (fun j => (ref n).coord j x) i).symm

@[simp] theorem coord_ref_zero (x : Space n) : (ref n).coord 0 x = 1 - ∑ i, x i := by
  have h := (ref n).sum_coord_apply_eq_one x
  rw [Fin.sum_univ_succ] at h
  simp only [coord_ref_succ] at h
  linarith

@[simp] theorem linear_coord_ref_succ (i : Fin n) (w : Space n) :
    ((ref n).coord i.succ).linear w = w i := by
  have h := coord_linear_sub (ref n) i.succ w 0
  rwa [sub_zero, coord_ref_succ, coord_ref_succ, PiLp.zero_apply, sub_zero] at h

@[simp] theorem linear_coord_ref_zero (w : Space n) :
    ((ref n).coord 0).linear w = -∑ i, w i := by
  have h := coord_linear_sub (ref n) 0 w 0
  rw [sub_zero, coord_ref_zero, coord_ref_zero] at h
  simpa using h

/-- The coordinates in the plane. -/
@[simp] theorem coord_ref_one (x : Space (n + 1)) : (ref (n + 1)).coord 1 x = x 0 :=
  coord_ref_succ 0 x

@[simp] theorem coord_ref_two (x : Space 2) : (ref 2).coord 2 x = x 1 := coord_ref_succ 1 x

@[simp] theorem linear_coord_ref_one (w : Space (n + 1)) :
    ((ref (n + 1)).coord 1).linear w = w 0 := linear_coord_ref_succ 0 w

@[simp] theorem linear_coord_ref_two (w : Space 2) : ((ref 2).coord 2).linear w = w 1 :=
  linear_coord_ref_succ 1 w

@[simp] theorem ref_one : ref (n + 1) 1 = EuclideanSpace.single 0 1 := rfl

@[simp] theorem ref_two : ref 2 2 = EuclideanSpace.single 1 1 := rfl

/-- The edges of the reference simplex are at most `√2` long, in any dimension. -/
theorem norm_ref_sub_le (i j : Fin (n + 1)) : ‖ref n i - ref n j‖ ≤ √2 := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [norm_sub_sq_real]
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · simp
  · simp
  · simp
  · simp only [ref_succ, PiLp.norm_single, EuclideanSpace.inner_single_left, PiLp.single_apply]
    split_ifs <;> norm_num

theorem mem_ref_iff {x : Space n} :
    x ∈ convexHull ℝ (Set.range (ref n)) ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1 := by
  rw [AffineBasis.convexHull_eq_nonneg_coord, Set.mem_ofPred_eq, Fin.forall_fin_succ,
    coord_ref_zero, sub_nonneg, and_comm]
  simp only [coord_ref_succ]

/-- **The average of a monomial** in the Cartesian coordinates, in any dimension. -/
theorem average_monomial (α : Fin n → ℕ) :
    simplexAverage (ref n) (fun x => ∏ i, x i ^ α i) =
      n ! * (∏ i, ((α i)! : ℝ)) / (n + ∑ i, α i)! := by
  have h := simplexAverage_prod_coord (ref n) (Fin.cons 0 α)
  simpa [Fin.prod_univ_succ, Fin.sum_univ_succ] using h

/-- In the plane. -/
theorem average_plane (a b : ℕ) : simplexAverage (ref 2) (fun x => x 0 ^ a * x 1 ^ b) =
    2 * (a ! * b !) / (2 + (a + b))! := by
  have h := average_monomial ![a, b]
  simpa [Fin.prod_univ_two, Fin.sum_univ_two] using h

theorem continuous_coe (i : Fin n) : Continuous fun x : Space n => x i := by fun_prop

/-- **The average of a polynomial of degree two** on the reference triangle. -/
theorem average_quadratic (c a b p q r : ℝ) :
    simplexAverage (ref 2) (fun x => c + a * x 0 + b * x 1 + p * x 0 ^ 2 + q * (x 0 * x 1) +
      r * x 1 ^ 2) = c + (a + b) / 3 + (p + r) / 6 + q / 12 := by
  have h1 := average_plane 1 0
  have h2 := average_plane 0 1
  have h3 := average_plane 2 0
  have h4 := average_plane 1 1
  have h5 := average_plane 0 2
  norm_num [Nat.factorial] at h1 h2 h3 h4 h5
  have k (i : Fin 2) := continuous_coe i
  simp only [← smul_eq_mul (_ : ℝ)] at *
  rw [simplexAverage_add, simplexAverage_add, simplexAverage_add, simplexAverage_add,
    simplexAverage_add, simplexAverage_const, simplexAverage_smul, simplexAverage_smul,
    simplexAverage_smul, simplexAverage_smul, simplexAverage_smul, h1, h2, h3, h4, h5]
  · simp only [smul_eq_mul]
    ring
  all_goals exact Continuous.continuousOn (by fun_prop)

/-! ## The unit interval -/

/-- The interval between `0` and `1`, in the real line. -/
noncomputable def unitSeg : AffineBasis (Fin 2) ℝ ℝ where
  toFun := ![0, 1]
  ind' := affineIndependent_of_ne ℝ zero_ne_one
  tot' := (affineIndependent_of_ne ℝ zero_ne_one).affineSpan_eq_top_iff_card_eq_finrank_add_one.2
    (by simp)

@[simp] theorem unitSeg_zero : unitSeg 0 = 0 := rfl

@[simp] theorem unitSeg_one : unitSeg 1 = 1 := rfl

@[simp] theorem coord_unitSeg_one (x : ℝ) : unitSeg.coord 1 x = x := by
  have h := unitSeg.linear_combination_coord_eq_self x
  rw [Fin.sum_univ_two, unitSeg_zero, unitSeg_one, smul_zero, zero_add, smul_eq_mul, mul_one] at h
  exact h

@[simp] theorem coord_unitSeg_zero (x : ℝ) : unitSeg.coord 0 x = 1 - x := by
  have h := unitSeg.sum_coord_apply_eq_one x
  rw [Fin.sum_univ_two, coord_unitSeg_one] at h
  linarith

@[simp] theorem linear_coord_unitSeg_one (w : ℝ) : (unitSeg.coord 1).linear w = w := by
  simpa using coord_linear_sub unitSeg 1 w 0

@[simp] theorem linear_coord_unitSeg_zero (w : ℝ) : (unitSeg.coord 0).linear w = -w := by
  simpa using coord_linear_sub unitSeg 0 w 0

theorem mem_unitSeg_iff {x : ℝ} : x ∈ convexHull ℝ (Set.range unitSeg) ↔ x ∈ Set.Icc 0 1 := by
  rw [AffineBasis.convexHull_eq_nonneg_coord, Set.mem_ofPred_eq, Fin.forall_fin_two,
    coord_unitSeg_zero, coord_unitSeg_one, sub_nonneg, and_comm, Set.mem_Icc]

theorem norm_unitSeg_sub_le (i j : Fin 2) : ‖unitSeg i - unitSeg j‖ ≤ 1 := by
  fin_cases i <;> fin_cases j <;> simp

/-- The averages are integrals. -/
theorem average_unitSeg {f : ℝ → ℝ} (hf : Continuous f) :
    simplexAverage unitSeg f = ∫ t in (0 : ℝ)..1, f t := by
  rw [simplexAverage_segment _ hf.continuousOn]
  simp

/-- The derivative of a function of one variable, as a map. -/
noncomputable abbrev toMap (c : ℝ) : ℝ →L[ℝ] ℝ := ContinuousLinearMap.toSpanSingleton ℝ c

theorem continuous_toMap {f : ℝ → ℝ} (hf : Continuous f) : Continuous fun t => toMap (f t) :=
  (ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).continuous.comp hf

theorem norm_toMap_sub (a b : ℝ) : ‖toMap a - toMap b‖ = |a - b| := by
  rw [show toMap a - toMap b = toMap (a - b) by ext; simp, ContinuousLinearMap.norm_toSpanSingleton,
    Real.norm_eq_abs]

end NumericalAnalysis.Test
