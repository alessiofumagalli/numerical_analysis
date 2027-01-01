/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FiniteElement.Hermite
public import NumericalAnalysis.FiniteElement.Simplex
public import NumericalAnalysisTest.Mesh
public import NumericalAnalysisTest.Reference

/-!
# Lagrange and bubble elements with exact numbers

Interpolation of degree one, Lagrange elements of degree two and three, bubbles and their averages,
on the unit interval and on the reference triangle.
-/

@[expose] public section

open Finset
open scoped Nat InnerProductSpace

namespace NumericalAnalysis.Test

attribute [-simp] AffineBasis.linear_eq_sumCoords

/-! ## Affine maps with given values at the vertices -/

theorem vertexAffine_sum (x : Plane) : vertexAffine (ref 2) ![(0 : ℝ), 1, 1] x = x 0 + x 1 := by
  simp [vertexAffine_apply, Fin.sum_univ_three]

theorem vertexAffine_unitSeg (a b x : ℝ) : vertexAffine unitSeg ![a, b] x = a + (b - a) * x := by
  simp [vertexAffine_apply, Fin.sum_univ_two]
  ring

/-- The slope. -/
theorem vertexAffine_slope (a b w : ℝ) :
    (vertexAffine unitSeg ![a, b]).linear w = (b - a) * w := by
  simp [vertexAffine_linear, Fin.sum_univ_two]
  ring

/-- **Values between zero and one** are at most `1 / 2` far from `1 / 2`. -/
theorem vertexAffine_bound {x : Plane} (hx : x ∈ convexHull ℝ (Set.range (ref 2))) :
    |1 / 2 - (x 0 + x 1)| ≤ 1 / 2 := by
  have h := norm_map_sub_vertexAffine_le (b := ref 2) (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
    (c := ![(0 : ℝ), 1, 1]) (y := 1 / 2) (R := 1 / 2)
    (fun i => by fin_cases i <;> norm_num [Real.norm_eq_abs, abs_le]) hx
  rwa [vertexAffine_sum] at h

/-- **The gradients of the coordinates** of the reference triangle. -/
theorem affineGrad_ref : affineGrad ((ref 2).coord 0) = !₂[-1, -1] ∧
    affineGrad ((ref 2).coord 1) = !₂[1, 0] ∧ affineGrad ((ref 2).coord 2) = !₂[0, 1] := by
  refine ⟨?_, ?_, ?_⟩ <;> refine ext_inner_right ℝ fun v => ?_ <;>
    rw [inner_affineGrad, inner_plane] <;> simp [Fin.sum_univ_two]
  ring

/-- Their sum is zero. -/
theorem sum_affineGrad_ref : affineGrad ((ref 2).coord 0) + affineGrad ((ref 2).coord 1) +
    affineGrad ((ref 2).coord 2) = 0 := by
  have h := sum_affineGrad_coord (ref 2)
  rwa [Fin.sum_univ_three] at h

/-- The derivative of an affine function. -/
theorem fderiv_coord (x v : Plane) : fderiv ℝ (fun x => (ref 2).coord 0 x) x v = -(v 0 + v 1) := by
  rw [fderiv_affineMap]
  simp [Fin.sum_univ_two]

/-- **The coordinates on a common face** do not depend on the simplex. -/
theorem coord_mirror_ref {y : Plane} (hy : (ref 2).coord 0 y = 0) :
    (mirror (ref 2)).coord 1 y = y 0 := by
  rw [coord_eq_of_common_face (fun i hi => mirror_of_ne (ref 2) hi) hy, coord_ref_one]

/-- Two affine functions equal on the vertices of an edge are equal on the edge. -/
theorem affine_eq_on_edge (f g : Plane →ᵃ[ℝ] ℝ) (h0 : f (ref 2 0) = g (ref 2 0))
    (h1 : f (ref 2 1) = g (ref 2 1)) : f (!₂[1 / 2, 0]) = g (!₂[1 / 2, 0]) := by
  refine affine_eqOn_convexHull (s := {ref 2 0, ref 2 1}) ?_ ?_
  · rintro x (rfl | rfl)
    exacts [h0, h1]
  rw [convexHull_pair]
  refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ext_plane ?_ ?_⟩ <;> simp

/-! ## Interpolation of degree one -/

theorem p1Interp_sq (x : ℝ) : p1Interp unitSeg (fun x : ℝ => x ^ 2) x = x := by
  simp [p1Interp_apply, Fin.sum_univ_two]

/-- **The constant of the interpolation error is attained** by `x ^ 2` in the midpoint. -/
theorem p1Interp_error : ‖p1Interp unitSeg (fun x : ℝ => x ^ 2) (1 / 2) - (1 / 2 : ℝ) ^ 2‖ = 1 / 4 ∧
    ‖p1Interp unitSeg (fun x : ℝ => x ^ 2) (1 / 2) - (1 / 2 : ℝ) ^ 2‖ ≤
      2 / 4 * (1 - 1 / Fintype.card (Fin 2)) * 1 ^ 2 := by
  refine ⟨by rw [p1Interp_sq]; norm_num, ?_⟩
  refine norm_sub_p1Interp_le (g' := fun x => (2 * x) • ContinuousLinearMap.id ℝ ℝ) zero_le_two
    (fun x _ => ?_) (fun x _ y _ => ?_) norm_unitSeg_sub_le
    (mem_unitSeg_iff.2 ⟨by norm_num, by norm_num⟩)
  · simpa using ((hasFDerivAt_id x).pow 2).hasFDerivWithinAt
  · rw [← sub_smul, norm_smul, ContinuousLinearMap.norm_id, mul_one, ← mul_sub, norm_mul]
    norm_num

/-- **The error of the derivative** of `x ^ 2` in the endpoint is half of the estimate. -/
theorem p1Interp_deriv_error : ‖∑ i, (unitSeg.coord i).linear 1 • (unitSeg i) ^ 2 -
    ((2 * 0 : ℝ) • ContinuousLinearMap.id ℝ ℝ) 1‖ ≤
      2 / 2 * 1 ^ 2 * ∑ i, |(unitSeg.coord i).linear 1| ∧
    ‖∑ i, (unitSeg.coord i).linear 1 • (unitSeg i) ^ 2 -
      ((2 * 0 : ℝ) • ContinuousLinearMap.id ℝ ℝ) 1‖ = 1 := by
  refine ⟨norm_fderiv_sub_p1Interp_le (g := fun x : ℝ => x ^ 2)
    (g' := fun x => (2 * x) • ContinuousLinearMap.id ℝ ℝ) zero_le_two
    (fun x _ => ?_) (fun x _ y _ => ?_) norm_unitSeg_sub_le
    (mem_unitSeg_iff.2 ⟨le_rfl, zero_le_one⟩) 1, by simp [Fin.sum_univ_two]⟩
  · simpa using ((hasFDerivAt_id x).pow 2).hasFDerivWithinAt
  · rw [← sub_smul, norm_smul, ContinuousLinearMap.norm_id, mul_one, ← mul_sub, norm_mul]
    norm_num

/-- On the triangle: `|x|²` in the barycentre, with error `4 / 9 ≤ 2 / 3`. -/
theorem p1Interp_plane :
    ‖p1Interp (ref 2) (fun x => ‖x‖ ^ 2) (!₂[1 / 3, 1 / 3]) - ‖(!₂[1 / 3, 1 / 3] : Plane)‖ ^ 2‖ =
      4 / 9 := by
  simp [p1Interp_apply, Fin.sum_univ_three, Fin.sum_univ_two, norm_sq_plane]
  norm_num

/-! ## Lagrange elements -/

theorem baryMonomial_plane (x : Plane) : baryMonomial (ref 2) ![0, 2, 1] x = x 0 ^ 2 * x 1 := by
  simp [baryMonomial, Fin.prod_univ_three]

theorem baryMonomial_unitSeg (x : ℝ) : baryMonomial unitSeg ![1, 1] x = (1 - x) * x := by
  simp [baryMonomial, Fin.prod_univ_two]

/-- **The number of degrees of freedom** on triangles and tetrahedra. -/
theorem finrank_lagrange : Module.finrank ℝ (polySimplex (ref 2) 1) = 3 ∧
    Module.finrank ℝ (polySimplex (ref 2) 2) = 6 ∧ Module.finrank ℝ (polySimplex (ref 2) 3) = 10 ∧
    Module.finrank ℝ (polySimplex (ref 3) 2) = 10 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [finrank_polySimplex _ (by norm_num) (by simp; rfl)] <;> rfl

theorem mul_mem_quadratic : (fun x : Plane => x 0 * x 1) ∈ polySimplex (ref 2) 2 := by
  have h := prod_coord_mem_polySimplex (b := ref 2) ![1, 2]
  simpa [Fin.prod_univ_two] using h

/-- **A product of two coordinates is not affine.** -/
theorem mul_notMem_linear : (fun x : Plane => x 0 * x 1) ∉ polySimplex (ref 2) 1 := fun h => by
  obtain ⟨g, hg⟩ := exists_affineMap_eq h
  have k (x : Plane) : g x = x 0 * x 1 := congrFun hg x
  have h2 := affine_apply_eq_sum (ref 2) g (!₂[1, 1])
  simp [k, Fin.sum_univ_succ] at h2

/-- The midpoint of an edge, and the basis function of that node. -/
theorem lagrangeNode_midpoint : lagrangeNode unitSeg (⟨![1, 1], rfl⟩ : MultiIndex (Fin 2) 2) =
    1 / 2 := by
  simp [lagrangeNode, Fin.sum_univ_two]

theorem lagrangeNode_plane : lagrangeNode (ref 2) (⟨![0, 1, 2], rfl⟩ : MultiIndex (Fin 3) 3) =
    !₂[1 / 3, 2 / 3] := by
  ext i
  fin_cases i <;> simp [lagrangeNode, Fin.sum_univ_three]

theorem lagrangeBasis_midpoint (x : ℝ) :
    lagrangeBasis unitSeg (⟨![1, 1], rfl⟩ : MultiIndex (Fin 2) 2) x = 4 * x * (1 - x) := by
  simp [lagrangeBasis, Fin.prod_univ_two]
  ring

theorem lagrangeBasis_vertex (x : ℝ) :
    lagrangeBasis unitSeg (⟨![2, 0], rfl⟩ : MultiIndex (Fin 2) 2) x = (1 - x) * (1 - 2 * x) := by
  simp [lagrangeBasis, Fin.prod_univ_two, prod_range_succ]
  ring

/-- **The parabola of the cubic**: the interpolation of `x ^ 3` in `0`, `1 / 2`, `1`. -/
theorem lagrangeInterp_cubic :
    lagrangeInterp unitSeg 2 (fun x => x ^ 3) = fun x => (3 * x ^ 2 - x) / 2 := by
  have h1 : (fun x : ℝ => (3 * x ^ 2 - x) / 2) ∈ polySimplex unitSeg 2 := by
    have h2 := prod_coord_mem_polySimplex (b := unitSeg) ![1, 1]
    have h3 := polySimplex_mono (b := unitSeg) one_le_two
      (prod_coord_mem_polySimplex (b := unitSeg) ![1])
    convert (polySimplex unitSeg 2).add_mem ((polySimplex unitSeg 2).smul_mem (3 / 2) h2)
      ((polySimplex unitSeg 2).smul_mem (-1 / 2) h3) using 1
    ext x
    simp [Fin.prod_univ_two]
    ring
  rw [← lagrangeInterp_eq_self two_ne_zero h1]
  ext x
  refine sum_congr rfl fun α _ => ?_
  congr 1
  have h4 := α.property
  rw [Fin.sum_univ_two] at h4
  have h5 : lagrangeNode unitSeg α = α.val 1 / 2 := by simp [lagrangeNode, Fin.sum_univ_two]
  have h6 : α.val 1 ≤ 2 := by lia
  rw [h5]
  interval_cases α.val 1 <;> norm_num

/-- **The estimate of the error** for `x ^ 3` in `1 / 4`: the error is `3 / 64`. -/
theorem lagrangeInterp_cubic_error : |lagrangeInterp unitSeg 2 (fun x => x ^ 3) (1 / 4) -
    (1 / 4 : ℝ) ^ 3| = 3 / 64 ∧
    |lagrangeInterp unitSeg 2 (fun x => x ^ 3) (1 / 4) - (1 / 4 : ℝ) ^ 3| ≤
      (2 * 2 - 1).choose 2 * (6 * 1 ^ (2 + 1) / (2 + 1)!) := by
  refine ⟨by rw [lagrangeInterp_cubic]; norm_num [abs_of_neg], ?_⟩
  refine abs_lagrangeInterp_sub_le (f := fun x : ℝ => x ^ 3) two_ne_zero (fun y _ => by fun_prop)
    (fun y _ => ?_) norm_unitSeg_sub_le (mem_unitSeg_iff.2 ⟨by norm_num, by norm_num⟩)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, iter_deriv_pow]
  norm_num [Nat.descFactorial]

/-- Polynomials are interpolated exactly, so the interpolation in the nodes is a projection. -/
theorem lagrangeInterp_idem (f : ℝ → ℝ) : lagrangeInterp unitSeg 3 (lagrangeInterp unitSeg 3 f) =
    lagrangeInterp unitSeg 3 f := by
  refine lagrangeInterp_eq_self three_ne_zero ?_
  have h : lagrangeInterp unitSeg 3 f =
      ∑ α : MultiIndex (Fin 2) 3, f (lagrangeNode unitSeg α) • lagrangeBasis unitSeg α := by
    ext x
    simp [lagrangeInterp, Finset.sum_apply]
  rw [h]
  exact Submodule.sum_mem _ fun α _ => Submodule.smul_mem _ _ (lagrangeBasis_mem α)

/-- The value of the interpolation in the midpoint. -/
theorem lagrangeInterp_midpoint (f : ℝ → ℝ) :
    lagrangeInterp unitSeg 2 f (1 / 2) = f (1 / 2) := by
  have h := lagrangeInterp_node (b := unitSeg) two_ne_zero f ⟨![1, 1], rfl⟩
  rwa [lagrangeNode_midpoint] at h

/-- **Unisolvence**: a polynomial of degree two that is zero in the six nodes is zero. -/
theorem lagrange_unisolvent {p : Plane → ℝ} (hp : p ∈ polySimplex (ref 2) 2)
    (h : ∀ α : MultiIndex (Fin 3) 2, p (lagrangeNode (ref 2) α) = 0) : p = 0 :=
  (existsUnique_lagrange (ref 2) two_ne_zero 0).unique ⟨hp, h⟩
    ⟨Submodule.zero_mem _, fun _ => rfl⟩

/-- With a smaller number of nodes it is not true: `x (1 - x)` is zero at the vertices. -/
theorem lagrange_vertices_not_enough : ∃ p ∈ polySimplex unitSeg 2, p ≠ 0 ∧ p 0 = 0 ∧ p 1 = 0 := by
  refine ⟨_, prod_coord_mem_polySimplex ![0, 1], fun h => ?_, by simp [Fin.prod_univ_two],
    by simp [Fin.prod_univ_two]⟩
  have h1 := congrFun h (1 / 2)
  norm_num [Fin.prod_univ_two] at h1

/-- **The basis is a partition of unity at the nodes**, and the Lebesgue constant of the
elements of degree one is one. -/
theorem lebesgue_one {x : Plane} (hx : x ∈ convexHull ℝ (Set.range (ref 2))) :
    ∑ α : MultiIndex (Fin 3) 1, |lagrangeBasis (ref 2) α x| ≤ 1 := by
  have h := sum_abs_lagrangeBasis_le (k := 1) hx
  norm_num at h ⊢
  exact h

/-- **Continuity between two triangles**: the traces on the common edge are equal. -/
theorem lagrange_conforming {k : ℕ} (hk : k ≠ 0) {p p' : Plane → ℝ} (hp : p ∈ polySimplex (ref 2) k)
    (hp' : p' ∈ polySimplex (mirror (ref 2)) k)
    (h : ∀ α : MultiIndex (Fin 3) k, α.val 0 = 0 →
      p' (lagrangeNode (ref 2) α) = p (lagrangeNode (ref 2) α)) :
    p' (!₂[1 / 4, 3 / 4]) = p (!₂[1 / 4, 3 / 4]) :=
  lagrange_trace_eq (fun i hi => mirror_of_ne (ref 2) hi) hk hp hp' h
    (by norm_num [Fin.sum_univ_two])

/-- The definition does not depend on the simplex: on `ℝ²` these are the polynomials. -/
theorem mem_polySimplex_mul (b : AffineBasis (Fin 3) ℝ (Fin 2 → ℝ)) :
    (fun x => x 0 * x 1 + 3) ∈ polySimplex b 2 := by
  rw [mem_polySimplex_iff]
  refine ⟨.X 0 * .X 1 + .C 3, ?_, fun x => by simp⟩
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by simp))
  exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)

theorem mem_polySimplex_comm (b b' : AffineBasis (Fin 3) ℝ (Fin 2 → ℝ)) (k : ℕ) :
    polySimplex b k = polySimplex b' k :=
  Submodule.ext fun f => by rw [mem_polySimplex_iff, mem_polySimplex_iff]

/-- The derivative has a smaller degree. -/
theorem fderiv_mem_linear (w : Plane) :
    (fun x => fderiv ℝ (fun x : Plane => x 0 * x 1) x w) ∈ polySimplex (ref 2) 1 :=
  fderiv_mem_polySimplex mul_mem_quadratic w

/-! ## Bubbles -/

theorem bubble_plane (x : Plane) : bubble (ref 2) x = (1 - (x 0 + x 1)) * x 0 * x 1 := by
  simp [bubble, Fin.prod_univ_three, Fin.sum_univ_two]

theorem bubble_unitSeg (x : ℝ) : bubble unitSeg x = (1 - x) * x := by
  simp [bubble, Fin.prod_univ_succ]

/-- **The maximum of the bubble** is in the barycentre. -/
theorem bubble_max : bubble (ref 2) (!₂[1 / 3, 1 / 3]) = 1 / 27 ∧
    ∀ x ∈ convexHull ℝ (Set.range (ref 2)), bubble (ref 2) x ≤ 1 / 27 := by
  refine ⟨by rw [bubble_plane]; norm_num, fun x hx => (bubble_le hx).2.trans_eq ?_⟩
  norm_num

theorem average_bubble : simplexAverage (ref 2) (bubble (ref 2)) = 1 / 60 ∧
    simplexAverage unitSeg (bubble unitSeg) = 1 / 6 := by
  rw [simplexAverage_bubble, simplexAverage_bubble]
  norm_num [Nat.factorial]

/-- The derivative of `x (1 - x)`. -/
theorem bubbleDeriv_unitSeg (w x : ℝ) : bubbleDeriv unitSeg w x = w * (1 - 2 * x) := by
  have h0 : univ.erase (0 : Fin 2) = {1} := by decide
  have h1 : univ.erase (1 : Fin 2) = {0} := by decide
  simp [bubbleDeriv, Fin.sum_univ_two, h0, h1]
  ring

/-- It is the derivative. -/
theorem lineDeriv_bubble_unitSeg (x : ℝ) : lineDeriv ℝ (bubble unitSeg) x 1 = 1 - 2 * x := by
  rw [(hasLineDerivAt_bubble x 1).lineDeriv, bubbleDeriv_unitSeg, one_mul]

/-- **The energy of the bubble** of the interval: the integral of `(1 - 2 x) ^ 2` is `1 / 3`. -/
theorem energy_bubble : simplexAverage unitSeg (fun x => bubbleDeriv unitSeg 1 x ^ 2) = 1 / 3 := by
  have h : ∑ i : Fin 2, (unitSeg.coord i).linear (1 : ℝ) ^ 2 = 2 := by
    norm_num [Fin.sum_univ_two]
  refine (simplexAverage_bubbleDeriv_sq unitSeg 1).trans ((congrArg _ h).trans ?_)
  norm_num [Nat.factorial]

/-- The same number, from the integral. -/
theorem energy_bubble_integral :
    simplexAverage unitSeg (fun x => bubbleDeriv unitSeg 1 x ^ 2) =
      ∫ t in (0 : ℝ)..1, (1 - 2 * t) ^ 2 := by
  simp only [bubbleDeriv_unitSeg, one_mul]
  exact average_unitSeg (by fun_prop)

theorem eraseExponent_values : eraseExponent (0 : Fin 3) 1 = ![1, 1, 2] ∧
    eraseExponent (0 : Fin 3) 0 = ![0, 2, 2] := by
  constructor <;> ext j <;> fin_cases j <;> rfl

theorem sum_eraseExponent_plane (i k : Fin 3) : ∑ j, eraseExponent i k j = 4 :=
  sum_eraseExponent i k

/-- **The constants of the MINI element** in dimension one and two. -/
theorem miniConstant_values : miniConstant 0 = 6 ∧ miniConstant 1 = 20 := by
  norm_num [miniConstant, Nat.factorial]

/-- The correction of a constant on the interval: `6 x (1 - x) c`. -/
theorem miniCorrection_const (c x : ℝ) :
    miniCorrection unitSeg (fun _ => c) x = 6 * (x * (1 - x)) * c := by
  rw [miniCorrection, average_bubble.2, simplexAverage_const, smul_eq_mul]
  rw [bubble_unitSeg]
  ring

/-- It has the same average, and it is zero on the boundary. -/
theorem miniCorrection_plane (v : Plane → ℝ) :
    simplexAverage (ref 2) (miniCorrection (ref 2) v) = simplexAverage (ref 2) v ∧
      miniCorrection (ref 2) v (!₂[1 / 2, 1 / 2]) = 0 :=
  ⟨simplexAverage_miniCorrection v, miniCorrection_eq_zero v (i := 0)
    (by norm_num [Fin.sum_univ_two])⟩

/-- **The constant `6` of the energy is almost attained** for a constant on the interval: `12`,
with estimate `6 * 2`. -/
theorem miniCorrection_energy (c : ℝ) :
    ∑ k, simplexAverage unitSeg (fun x => ‖lineDeriv ℝ (miniCorrection unitSeg fun _ => c) x
      (OrthonormalBasis.singleton (Fin 1) ℝ k)‖ ^ 2) = 12 * c ^ 2 ∧
    ∑ k, simplexAverage unitSeg (fun x => ‖lineDeriv ℝ (miniCorrection unitSeg fun _ => c) x
      (OrthonormalBasis.singleton (Fin 1) ℝ k)‖ ^ 2) ≤ miniConstant 0 *
        (∑ i, ∑ k, (unitSeg.coord i).linear (OrthonormalBasis.singleton (Fin 1) ℝ k) ^ 2) *
          simplexAverage unitSeg fun _ => ‖c‖ ^ 2 := by
  refine ⟨?_, miniCorrection_energy_le unitSeg _ continuousOn_const⟩
  have h (x : ℝ) : ‖lineDeriv ℝ (miniCorrection unitSeg fun _ => c) x 1‖ ^ 2 =
      (36 * c ^ 2) • bubbleDeriv unitSeg 1 x ^ 2 := by
    rw [(hasLineDerivAt_miniCorrection _ x 1).lineDeriv, average_bubble.2, simplexAverage_const,
      Real.norm_eq_abs, sq_abs, smul_eq_mul, smul_eq_mul]
    ring
  simp only [Fin.sum_univ_one, OrthonormalBasis.singleton_apply, h]
  rw [simplexAverage_smul, energy_bubble, smul_eq_mul]
  ring

/-- **Unisolvence of the MINI element**: the zero vertex values and the zero average give zero. -/
theorem mini_unisolvent (p : Plane →ᵃ[ℝ] ℝ) (m : ℝ)
    (h0 : ∀ i, p (ref 2 i) + bubble (ref 2) (ref 2 i) • m = 0)
    (h1 : simplexAverage (ref 2) (fun x => p x + bubble (ref 2) x • m) = 0) : p = 0 ∧ m = 0 := by
  have h := (existsUnique_mini (ref 2) (fun _ => (0 : ℝ)) 0).unique
    (y₁ := (p, m)) (y₂ := (0, 0)) ⟨h0, h1⟩
    ⟨fun _ => by simp, by simp [simplexAverage_const]⟩
  exact Prod.mk.inj h

/-- The bubble alone: vertex values zero and average one, so the coefficient is `60`. -/
theorem mini_bubble : ∃! p : (Plane →ᵃ[ℝ] ℝ) × ℝ,
    (∀ i, p.1 (ref 2 i) + bubble (ref 2) (ref 2 i) • p.2 = 0) ∧
      simplexAverage (ref 2) (fun x => p.1 x + bubble (ref 2) x • p.2) = 1 :=
  existsUnique_mini (ref 2) (fun _ => 0) 1

/-- The residual of the correction has no mean value. -/
theorem miniCorrection_orthogonal :
    simplexAverage unitSeg (fun x => (ContinuousLinearMap.id ℝ ℝ)
      (x - miniCorrection unitSeg (fun x => x) x)) = 0 :=
  simplexAverage_clm_miniCorrection (.id ℝ ℝ) continuousOn_id

end NumericalAnalysis.Test
