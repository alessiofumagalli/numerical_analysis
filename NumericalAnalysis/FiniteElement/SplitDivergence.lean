/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FiniteElement.BarycentricSplit
public import NumericalAnalysis.FiniteElement.Bubble
public import NumericalAnalysis.FiniteElement.Equilibrium
public import NumericalAnalysis.FiniteElement.Lagrange

/-!
# The divergence on the split of a simplex

Every piecewise affine function with mean zero on the split of a simplex is the divergence of a
continuous field, piecewise of degree two and zero on the boundary of the simplex.

## Main results

* `splitVelocity`: the field, with an explicit formula.
* `trace_fderiv_splitVelocity`: its divergence.
* `splitVelocity_eq`, `splitVelocity_eq_zero`: it is continuous, and zero on the boundary.
* `norm_splitVelocityDeriv_le`: bound of the gradient, with explicit constant.
-/

@[expose] public section

open Finset MeasureTheory

namespace NumericalAnalysis

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (b : AffineBasis (Fin (n + 2)) ℝ V) (q : Fin (n + 2) → V →ᵃ[ℝ] ℝ)

/-- The value in the vertex `m` of the linear part of the field. -/
noncomputable def splitEdge (m : Fin (n + 2)) : V :=
  ((n : ℝ) + 2)⁻¹ • ∑ l, q l (b m) • (b l - b m)

/-- The coefficients of the quadratic part of the field. -/
noncomputable def splitCoef (i : Fin (n + 2)) : ℝ :=
  2 * ∑ m, q i (b m) - ∑ l, q l (b i) - (∑ m, q m (b m) - ∑ l, ∑ m, q l (b m))

/-- The quadratic part of the field. -/
noncomputable def splitShift : V :=
  (2 * ((n : ℝ) + 2) ^ 2)⁻¹ • ∑ i, splitCoef b q i • (b i - b 0)

/-- **The field with divergence `q`**: on the simplex `i` of the split the function
`(n + 2) * b.coord i` is one in the barycentre and zero on the boundary. -/
noncomputable def splitVelocity (i : Fin (n + 2)) (x : V) : V :=
  ((n + 2) * b.coord i x) • ∑ m, (b.coord m x - b.coord i x) • splitEdge b q m +
    ((n + 2) * b.coord i x) ^ 2 • splitShift b q

/-- **The field is continuous**: two pieces are equal where their coordinates are equal. -/
theorem splitVelocity_eq {i j : Fin (n + 2)} {x : V} (h : b.coord i x = b.coord j x) :
    splitVelocity b q i x = splitVelocity b q j x := by
  rw [splitVelocity, splitVelocity, h]

theorem splitVelocity_eq_zero {i : Fin (n + 2)} {x : V} (h : b.coord i x = 0) :
    splitVelocity b q i x = 0 := by
  rw [splitVelocity, h, mul_zero, zero_smul, zero_pow two_ne_zero, zero_smul, add_zero]

/-- The derivative of the field. -/
noncomputable def splitVelocityDeriv [FiniteDimensional ℝ V] (i : Fin (n + 2)) (x : V) :
    V →L[ℝ] V :=
  (b.coord i).linear.toContinuousLinearMap.smulRight
      (((n : ℝ) + 2) • ∑ m, (b.coord m x - b.coord i x) • splitEdge b q m) +
    ∑ m, ((b.coord m).linear - (b.coord i).linear).toContinuousLinearMap.smulRight
      (((n + 2) * b.coord i x) • splitEdge b q m) +
    (b.coord i).linear.toContinuousLinearMap.smulRight
      ((2 * (n + 2) ^ 2 * b.coord i x) • splitShift b q)

variable [FiniteDimensional ℝ V]

theorem hasFDerivAt_splitVelocity (i : Fin (n + 2)) (x : V) :
    HasFDerivAt (splitVelocity b q i) (splitVelocityDeriv b q i x) x := by
  have h1 : ∀ m, HasFDerivAt (b.coord m) (b.coord m).linear.toContinuousLinearMap x := fun m => by
    have h2 : (b.coord m : V → ℝ) = fun x => (b.coord m).linear.toContinuousLinearMap x +
        b.coord m 0 := (b.coord m).decomp
    rw [h2]
    exact (ContinuousLinearMap.hasFDerivAt _).add_const _
  have h2 := (h1 i).const_mul ((n : ℝ) + 2)
  have h3 : HasFDerivAt (fun x => ∑ m, (b.coord m x - b.coord i x) • splitEdge b q m) _ x :=
    HasFDerivAt.fun_sum fun m _ => ((h1 m).fun_sub (h1 i)).smul_const (splitEdge b q m)
  refine ((h2.fun_smul h3).fun_add ((h2.pow 2).smul_const (splitShift b q))).congr_fderiv ?_
  ext w
  simp only [splitVelocityDeriv, _root_.add_apply, _root_.sum_apply, _root_.smul_apply,
    ContinuousLinearMap.smulRight_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.sub_apply,
    _root_.sub_apply, smul_sum, smul_smul, smul_eq_mul, nsmul_eq_mul]
  rw [add_comm (∑ m, _) (∑ m, _)]
  refine congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_
  · exact sum_congr rfl fun m _ => by congr 1; ring
  · exact sum_congr rfl fun m _ => by congr 1; ring
  · congr 1
    push_cast
    ring

omit [FiniteDimensional ℝ V] in
theorem coord_splitEdge (i m : Fin (n + 2)) : (b.coord i).linear (splitEdge b q m) =
    ((n : ℝ) + 2)⁻¹ * (q i (b m) - if i = m then ∑ l, q l (b m) else 0) := by
  rw [splitEdge, map_smul, smul_eq_mul, coord_linear_sum_smul_sub, b.coord_apply, ite_mul, one_mul,
    zero_mul]

omit [FiniteDimensional ℝ V] in
theorem coord_splitShift (h : ∑ i, splitCoef b q i = 0) (i : Fin (n + 2)) :
    (b.coord i).linear (splitShift b q) = (2 * ((n : ℝ) + 2) ^ 2)⁻¹ * splitCoef b q i := by
  rw [splitShift, map_smul, smul_eq_mul, coord_linear_sum_smul_sub, h, mul_zero, sub_zero]

omit [FiniteDimensional ℝ V] in
theorem sum_splitCoef (h : ∑ i, simplexAverage (splitBasis b i) (q i) = 0) :
    ∑ i, splitCoef b q i = 0 := by
  have h0 : ((n : ℝ) + 2) ≠ 0 := by positivity
  -- the values in the barycentre and in the vertices
  have h1 : ∀ i, q i (univ.centroid ℝ b) = ((n : ℝ) + 2)⁻¹ * ∑ m, q i (b m) := fun i => by
    rw [affine_apply_eq_sum b, mul_sum]
    simp only [coord_centroid, smul_eq_mul]
  have h2 : ∀ i, simplexAverage (splitBasis b i) (q i) = ((n : ℝ) + 2)⁻¹ *
      (((n : ℝ) + 2)⁻¹ * ∑ m, q i (b m) + ∑ m, q i (b m) - q i (b i)) := fun i => by
    rw [simplexAverage_affine, smul_eq_mul, one_div, ← h1, ← add_sum_erase _ _ (mem_univ i),
      splitBasis_self, ← add_sum_erase _ (fun m => q i (b m)) (mem_univ i),
      sum_congr rfl fun m hm => congrArg (q i) (splitBasis_of_ne b (ne_of_mem_erase hm))]
    push_cast
    ring
  simp only [h2, ← mul_sum, sum_sub_distrib, sum_add_distrib] at h
  simp only [splitCoef, sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [sum_comm (f := fun i l => q l (b i))]
  have h3 := (mul_eq_zero.1 h).resolve_left (inv_ne_zero h0)
  field_simp at h3
  push_cast
  linear_combination h3

/-- **The divergence of the field** is the given function. -/
theorem trace_splitVelocityDeriv (h : ∑ i, simplexAverage (splitBasis b i) (q i) = 0)
    (i : Fin (n + 2)) (x : V) : LinearMap.trace ℝ V (splitVelocityDeriv b q i x) = q i x := by
  have h0 : ((n : ℝ) + 2) ≠ 0 := by positivity
  have ht : ∀ (φ : V →ₗ[ℝ] ℝ) (u : V), traceL V (φ.toContinuousLinearMap.smulRight u) = φ u :=
    fun φ u => LinearMap.trace_smulRight φ u
  change traceL V (splitVelocityDeriv b q i x) = _
  rw [splitVelocityDeriv, map_add, map_add, map_sum, ht, ht]
  simp only [ht, map_smul, map_sum, LinearMap.sub_apply, smul_eq_mul, coord_splitEdge,
    coord_splitShift b q (sum_splitCoef b q h)]
  have h1 := affine_apply_eq_sum b (q i) x
  simp only [smul_eq_mul] at h1
  have h3 : ∑ m, (b.coord m x - b.coord i x) * (((n : ℝ) + 2)⁻¹ *
      (q i (b m) - if i = m then ∑ l, q l (b m) else 0)) =
      ((n : ℝ) + 2)⁻¹ * (q i x - b.coord i x * ∑ m, q i (b m)) := by
    rw [h1, mul_sum, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun m _ => ?_
    rcases eq_or_ne i m with rfl | hm
    · ring
    · rw [ite_eq_right hm]
      ring
  have h4 : ∑ m, (n + 2) * b.coord i x * (((n : ℝ) + 2)⁻¹ *
      (q m (b m) - if True then ∑ l, q l (b m) else 0) -
        ((n : ℝ) + 2)⁻¹ * (q i (b m) - if i = m then ∑ l, q l (b m) else 0)) =
      b.coord i x * (∑ m, q m (b m) - ∑ m, ∑ l, q l (b m) - ∑ m, q i (b m) + ∑ l, q l (b i)) := by
    have h5 : ∑ l, q l (b i) = ∑ m, if i = m then ∑ l, q l (b m) else 0 := by
      rw [sum_ite_eq, ite_eq_left (mem_univ i)]
    rw [h5, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun m _ => ?_
    rw [ite_eq_left trivial]
    field_simp
    ring
  rw [h3, h4, splitCoef, sum_comm (f := fun l m => q l (b m))]
  field_simp
  ring

omit [FiniteDimensional ℝ V] in
/-- The components of the field have degree two. -/
theorem splitVelocity_mem (i : Fin (n + 2)) (φ : V →ₗ[ℝ] ℝ) :
    (fun x => φ (splitVelocity b q i x)) ∈ polySimplex (splitBasis b i) 2 := by
  have h1 : ((((n : ℝ) + 2) • b.coord i : V →ᵃ[ℝ] ℝ) : V → ℝ) ∈ polySimplex (splitBasis b i) 1 :=
    affineMap_mem_polySimplex _
  have h2 := mul_mem_polySimplex h1 (add_mem (sum_mem fun m (_ : m ∈ univ) => Submodule.smul_mem _
    (φ (splitEdge b q m)) (affineMap_mem_polySimplex (b := splitBasis b i)
      (b.coord m - b.coord i))) (Submodule.smul_mem _ (φ (splitShift b q)) h1))
  refine (congrArg (· ∈ polySimplex (splitBasis b i) 2) (funext fun x => ?_)).mpr h2
  rw [splitVelocity, map_add, map_smul, map_smul, map_sum]
  simp only [map_smul, smul_eq_mul, Pi.mul_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
  change _ = (n + 2) * b.coord i x * (∑ m, φ (splitEdge b q m) * (b.coord m x - b.coord i x) +
    φ (splitShift b q) * ((n + 2) * b.coord i x))
  rw [mul_add]
  refine congrArg₂ _ (congrArg _ (sum_congr rfl fun m _ => mul_comm _ _)) ?_
  ring

/-! ### Bound of the gradient -/

omit [FiniteDimensional ℝ V] in
/-- The values of an affine function at the vertices are bounded by its norm. -/
theorem sum_vertex_sq_le (g : V →ᵃ[ℝ] ℝ) :
    ∑ i, g (b i) ^ 2 ≤ ((n : ℝ) + 2) * (n + 3) * simplexAverage b fun x => g x ^ 2 := by
  rw [simplexAverage_affine_sq, ← mul_assoc]
  push_cast
  rw [show ((n : ℝ) + 2) * (n + 3) * (((n : ℝ) + 1 + 1) * (n + 1 + 2))⁻¹ = 1 by field_simp; ring,
    one_mul]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- The sum of the squares of the values of the pieces at the vertices of the split. -/
noncomputable def splitSum : ℝ := ∑ i, ∑ j, q i (splitBasis b i j) ^ 2

variable {h : ℝ}

omit [FiniteDimensional ℝ V] in
theorem splitSum_le : splitSum b q ≤
    ((n : ℝ) + 2) * (n + 3) * ∑ i, simplexAverage (splitBasis b i) fun x => q i x ^ 2 := by
  rw [mul_sum]
  exact sum_le_sum fun i _ => sum_vertex_sq_le (splitBasis b i) (q i)

omit [FiniteDimensional ℝ V] in
theorem abs_le_sqrt_splitSum (i j : Fin (n + 2)) :
    |q i (splitBasis b i j)| ≤ √(splitSum b q) :=
  Real.abs_le_sqrt ((single_le_sum (f := fun j => q i (splitBasis b i j) ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ j)).trans
      (single_le_sum (f := fun i => ∑ j, q i (splitBasis b i j) ^ 2)
        (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i)))

omit [FiniteDimensional ℝ V] in
theorem norm_splitEdge_le (hh : ∀ i j, ‖b i - b j‖ ≤ h) (m : Fin (n + 2)) :
    ‖splitEdge b q m‖ ≤ h * √(splitSum b q) := by
  have h0 : 0 ≤ h := (norm_nonneg _).trans (hh 0 0)
  rw [splitEdge, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity)]
  rw [inv_mul_le_iff₀ (by positivity)]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun l _ =>
    (?_ : _ ≤ h * √(splitSum b q))).trans_eq ?_)
  · rw [norm_smul, mul_comm h]
    rcases eq_or_ne l m with rfl | hl
    · rw [sub_self, norm_zero, mul_zero]
      positivity
    · refine mul_le_mul ?_ (hh l m) (norm_nonneg _) (Real.sqrt_nonneg _)
      have h1 := abs_le_sqrt_splitSum b q l m
      rwa [splitBasis_of_ne b hl.symm] at h1
  · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rfl

omit [FiniteDimensional ℝ V] in
theorem abs_splitCoef_le (i : Fin (n + 2)) :
    |splitCoef b q i| ≤ 4 * (n + 2) * √(splitSum b q) := by
  set A := √(splitSum b q)
  set a : Fin (n + 2) → Fin (n + 2) → ℝ := fun l m => q l (splitBasis b l m)
  have hN : (Fintype.card (Fin (n + 2)) : ℝ) = n + 2 := by
    rw [Fintype.card_fin]
    push_cast
    rfl
  have ha : ∀ l m, |a l m| ≤ A := abs_le_sqrt_splitSum b q
  -- the values in the vertices of the simplex
  have h1 : ∀ l m, m ≠ l → q l (b m) = a l m := fun l m hm => by
    simp only [a, splitBasis_of_ne b hm]
  have h2 : ∀ l, ∑ m, q l (b m) = (n + 2) * a l l := fun l => by
    simp only [a, splitBasis_self, affine_apply_eq_sum b (q l) (univ.centroid ℝ b), coord_centroid,
      smul_eq_mul, ← mul_sum]
    rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  have h3 : ∀ l, q l (b l) = (n + 2) * a l l - ∑ m ∈ univ.erase l, a l m := fun l => by
    rw [← h2, ← add_sum_erase _ _ (mem_univ l),
      sum_congr rfl fun m hm => h1 l m (ne_of_mem_erase hm), add_sub_cancel_right]
  have h4 : ∑ l, q l (b i) = q i (b i) + ∑ l ∈ univ.erase i, a l i := by
    rw [← add_sum_erase _ _ (mem_univ i),
      sum_congr rfl fun l hl => h1 l i (ne_of_mem_erase hl).symm]
  have h5 : splitCoef b q i = (n + 2) * a i i + ∑ m ∈ univ.erase i, a i m -
      ∑ l ∈ univ.erase i, a l i + ∑ l, ∑ m ∈ univ.erase l, a l m := by
    rw [splitCoef, h4, h3 i, h2 i, ← sum_sub_distrib]
    have h6 : ∀ l, q l (b l) - ∑ m, q l (b m) = -∑ m ∈ univ.erase l, a l m := fun l => by
      rw [h2, h3]
      ring
    simp only [h6, sum_neg_distrib]
    ring
  have hr : ∀ (s : Finset (Fin (n + 2))) (c : Fin (n + 2) → ℝ), (∀ m, |c m| ≤ A) →
      |∑ m ∈ s, c m| ≤ (n + 2) * A := fun s c hc => by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum_of_subset_of_nonneg (subset_univ s)
      fun _ _ _ => abs_nonneg _).trans ((sum_le_sum fun m _ => hc m).trans_eq ?_))
    rw [sum_const, card_univ, nsmul_eq_mul, hN]
  have hc : ∀ s : Finset (Fin (n + 2)), (#s : ℝ) ≤ n + 2 := fun s =>
    (Nat.cast_le.2 (card_le_univ s)).trans_eq hN
  have h7 : |∑ l, ∑ m ∈ univ.erase l, a l m| ≤ (n + 2) * A := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    have h8 : ∀ l, (∑ m ∈ univ.erase l, a l m) ^ 2 ≤ (n + 2) * ∑ m, a l m ^ 2 := fun l =>
      sq_sum_le_card_mul_sum_sq.trans (mul_le_mul (hc _)
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _)
        (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
    calc _ ≤ ((n : ℝ) + 2) * ∑ l, (n + 2) * ∑ m, a l m ^ 2 := sq_sum_le_card_mul_sum_sq.trans
          (mul_le_mul (hc _) (sum_le_sum fun l _ => h8 l) (sum_nonneg fun _ _ => sq_nonneg _)
            (by positivity))
      _ = _ := by
        have h10 : A ^ 2 = ∑ l, ∑ m, a l m ^ 2 := Real.sq_sqrt (sum_nonneg fun _ _ =>
          sum_nonneg fun _ _ => sq_nonneg _)
        rw [← mul_sum, mul_pow, h10]
        ring
  have h8 : |((n : ℝ) + 2) * a i i| ≤ (n + 2) * A := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < n + 2)]
    exact mul_le_mul_of_nonneg_left (ha i i) (by positivity)
  have h9 := hr (univ.erase i) (fun m => a i m) fun m => ha i m
  have h10 := hr (univ.erase i) (fun l => a l i) fun l => ha l i
  rw [h5]
  rw [abs_le] at h7 h8 h9 h10 ⊢
  constructor <;> linarith [h7.1, h7.2, h8.1, h8.2, h9.1, h9.2, h10.1, h10.2]

omit [FiniteDimensional ℝ V] in
theorem norm_splitShift_le (hh : ∀ i j, ‖b i - b j‖ ≤ h) :
    ‖splitShift b q‖ ≤ 2 * h * √(splitSum b q) := by
  have h0 : 0 ≤ h := (norm_nonneg _).trans (hh 0 0)
  rw [splitShift, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity)]
  rw [inv_mul_le_iff₀ (by positivity)]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun l _ =>
    (?_ : _ ≤ 4 * (n + 2) * √(splitSum b q) * h)).trans_eq ?_)
  · rw [norm_smul]
    exact mul_le_mul (abs_splitCoef_le b q l) (hh l 0) (norm_nonneg _) (by positivity)
  · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring

theorem norm_splitVelocityDeriv_le (hh : ∀ i j, ‖b i - b j‖ ≤ h) {i : Fin (n + 2)} {x : V}
    (hx : x ∈ convexHull ℝ (Set.range (splitBasis b i))) (w : V) :
    ‖splitVelocityDeriv b q i x w‖ ^ 2 ≤
      49 * (n + 2) ^ 2 * h ^ 2 * splitSum b q * ∑ m, (b.coord m).linear w ^ 2 := by
  have h0 : 0 ≤ h := (norm_nonneg _).trans (hh 0 0)
  have hS : 0 ≤ splitSum b q := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hL0 : 0 ≤ ∑ m, (b.coord m).linear w ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  set B := h * √(splitSum b q) with hB
  set L := √(∑ m, (b.coord m).linear w ^ 2) with hL
  have hB0 : 0 ≤ B := by positivity
  have hLm : ∀ m, |(b.coord m).linear w| ≤ L := fun m => Real.abs_le_sqrt
    (single_le_sum (f := fun m => (b.coord m).linear w ^ 2) (fun _ _ => sq_nonneg _) (mem_univ m))
  rw [mem_convexHull_splitBasis] at hx
  have hN : (0 : ℝ) < n + 2 := by positivity
  have h1 : ∑ m, (b.coord m x - b.coord i x) = 1 - (n + 2) * b.coord i x := by
    rw [sum_sub_distrib, b.sum_coord_apply_eq_one, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    rfl
  have h2 : (n + 2) * b.coord i x ≤ 1 :=
    sub_nonneg.1 (h1 ▸ sum_nonneg fun m _ => sub_nonneg.2 (hx.2 m))
  have h2' : 0 ≤ (n + 2) * b.coord i x := mul_nonneg hN.le hx.1
  have hW := norm_splitEdge_le b q hh
  have e1 : ‖∑ m, (b.coord m x - b.coord i x) • splitEdge b q m‖ ≤ B := by
    refine (norm_sum_le _ _).trans ((sum_le_sum fun m _ =>
      (?_ : _ ≤ (b.coord m x - b.coord i x) * B)).trans ?_)
    · rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 (hx.2 m))]
      exact mul_le_mul_of_nonneg_left (hW m) (sub_nonneg.2 (hx.2 m))
    · rw [← sum_mul, h1]
      exact mul_le_of_le_one_left hB0 (sub_le_self _ h2')
  have e2 : ‖∑ m, ((b.coord m).linear w - (b.coord i).linear w) •
      ((n + 2) * b.coord i x) • splitEdge b q m‖ ≤ (n + 2) * (2 * L * B) := by
    refine (norm_sum_le _ _).trans ((sum_le_sum fun m _ =>
      (?_ : _ ≤ 2 * L * B)).trans_eq ?_)
    · rw [norm_smul, norm_smul, Real.norm_of_nonneg h2']
      refine mul_le_mul ?_ ((mul_le_of_le_one_left (norm_nonneg _) h2).trans (hW m))
        (by positivity) (by positivity)
      exact (abs_sub _ _).trans ((add_le_add (hLm m) (hLm i)).trans_eq (two_mul L).symm)
    · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      rfl
  have e3 : ‖(2 * ((n : ℝ) + 2) ^ 2 * b.coord i x) • splitShift b q‖ ≤ (n + 2) * (4 * B) := by
    have h4 : 2 * ((n : ℝ) + 2) ^ 2 * b.coord i x = 2 * (n + 2) * ((n + 2) * b.coord i x) := by
      ring
    rw [h4, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc _ ≤ 2 * ((n : ℝ) + 2) * 1 * (2 * h * √(splitSum b q)) := by
          gcongr
          exact norm_splitShift_le b q hh
      _ = _ := by rw [hB]; ring
  have h3 : ‖splitVelocityDeriv b q i x w‖ ≤ 7 * (n + 2) * B * L := by
    have h4 : splitVelocityDeriv b q i x w = (b.coord i).linear w •
          (((n : ℝ) + 2) • ∑ m, (b.coord m x - b.coord i x) • splitEdge b q m) +
        ∑ m, ((b.coord m).linear w - (b.coord i).linear w) •
          ((n + 2) * b.coord i x) • splitEdge b q m +
        (b.coord i).linear w • (2 * ((n : ℝ) + 2) ^ 2 * b.coord i x) • splitShift b q := by
      simp only [splitVelocityDeriv, _root_.add_apply, _root_.sum_apply,
        ContinuousLinearMap.smulRight_apply, LinearMap.coe_toContinuousLinearMap',
        LinearMap.sub_apply]
    rw [h4]
    refine (norm_add₃_le ..).trans ?_
    rw [norm_smul, norm_smul, norm_smul _ ((2 * ((n : ℝ) + 2) ^ 2 * b.coord i x) • _),
      Real.norm_of_nonneg hN.le]
    calc _ ≤ L * ((n + 2) * B) + (n + 2) * (2 * L * B) + L * ((n + 2) * (4 * B)) := by
          gcongr
          · exact hLm i
          · exact hLm i
      _ = _ := by ring
  calc _ ≤ (7 * (n + 2) * B * L) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
    _ = _ := by
      rw [mul_pow, hL, Real.sq_sqrt hL0, hB, mul_pow, mul_pow h, Real.sq_sqrt hS]
      ring

end NumericalAnalysis
