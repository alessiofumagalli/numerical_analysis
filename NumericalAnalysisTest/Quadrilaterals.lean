/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FiniteElement.BDMQuadrilateral
public import NumericalAnalysis.FiniteElement.Hermite
public import NumericalAnalysisTest.Reference

/-!
# BDM elements on quadrilaterals and Hermite elements with exact numbers
-/

@[expose] public section

open Finset
open scoped Nat

namespace NumericalAnalysis.Test

attribute [-simp] AffineBasis.linear_eq_sumCoords

/-! ## BDM on the square -/

/-- **A quadratic field of the space**, with divergence zero. -/
theorem isBDM1Square_sq : IsBDM1Square fun p => (p.1 ^ 2, -2 * p.1 * p.2) :=
  ⟨0, 0, 0, 0, 0, 0, 1, 0, fun x y => by ext <;> simp⟩

/-- The square of `x` alone is not in the space. -/
theorem not_isBDM1Square_sq : ¬ IsBDM1Square fun p => (p.1 ^ 2, 0) := by
  rintro ⟨a₀, a₁, a₂, b₀, b₁, b₂, r, s, h⟩
  have k1 (x y : ℝ) := congrArg Prod.fst (h x y)
  have k2 (x y : ℝ) := congrArg Prod.snd (h x y)
  dsimp only at k1 k2
  linarith [k1 0 0, k1 1 0, k1 (-1) 0, k2 0 0, k2 1 1, k2 1 (-1), k2 (-1) 1, k2 (-1) (-1)]

theorem edgeLine_values (a b : ℝ) : edgeLine ![a, b] 0 = a ∧ edgeLine ![a, b] 1 = b ∧
    edgeLine ![a, b] (1 / 2) = (a + b) / 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [edgeLine]
  ring

/-- **The field with zero fluxes but on one edge**, where it is linear: the quadratic term is
needed. -/
theorem bdm1Square_example (x y : ℝ) :
    bdm1Square ![0, 0] ![0, 1] ![0, 0] ![0, 0] (x, y) = (x * y, y * (1 - y) / 2) := by
  ext <;> simp [bdm1Square, edgeLine]
  ring

theorem divergence_bdm1Square_example (x y : ℝ) :
    deriv (fun x => (bdm1Square ![0, 0] ![0, 1] ![0, 0] ![0, 0] (x, y)).1) x +
      deriv (fun y => (bdm1Square ![0, 0] ![0, 1] ![0, 0] ![0, 0] (x, y)).2) y = 1 / 2 := by
  rw [divergence_bdm1Square]
  simp

/-- **Unisolvence**: a field of the space without normal components on the boundary is zero. -/
theorem bdm1Square_unisolvent {v : ℝ × ℝ → ℝ × ℝ} (hv : IsBDM1Square v)
    (h : ∀ t, (v (0, t)).1 = 0 ∧ (v (1, t)).1 = 0 ∧ (v (t, 0)).2 = 0 ∧ (v (t, 1)).2 = 0) :
    v = 0 := by
  refine (existsUnique_bdm1Square 0 0 0 0).unique ⟨hv, fun t => ?_⟩ ⟨?_, fun t => ?_⟩
  · simpa [edgeLine] using h t
  · exact ⟨0, 0, 0, 0, 0, 0, 0, 0, fun x y => by ext <;> simp⟩
  · simp [edgeLine]

/-- The dual functions: their moments with `1` and `t`. -/
theorem edgeDual_moments : edgeDof (fun _ => 1) 0 = 1 ∧ edgeDof (fun _ => 1) 1 = 1 ∧
    edgeDof (fun t => t) 0 = 0 ∧ edgeDof (fun t => t) 1 = 1 := by
  have h1 := edgeDof_edgeLine ![1, 1]
  have h2 := edgeDof_edgeLine ![0, 1]
  have h3 : edgeLine ![1, 1] = fun _ => 1 := by ext t; simp [edgeLine]
  have h4 : edgeLine ![0, 1] = fun t => t := by ext t; simp [edgeLine]
  rw [h3] at h1
  rw [h4] at h2
  exact ⟨congrFun h1 0, congrFun h1 1, congrFun h2 0, congrFun h2 1⟩

theorem edgeDual_values : edgeDual 0 0 = 4 ∧ edgeDual 0 1 = -2 ∧ edgeDual 1 0 = -2 ∧
    edgeDual 1 1 = 4 := by
  norm_num [edgeDual]

/-- **The moments of `t ^ 2`**: `-1 / 6` and `5 / 6`, whose sum is twice the integral. -/
theorem edgeDof_sq : edgeDof (fun t => t ^ 2) 0 = -1 / 6 ∧ edgeDof (fun t => t ^ 2) 1 = 5 / 6 := by
  have h0 : edgeDof (fun t => t ^ 2) 0 = -1 / 6 := by
    have h (t : ℝ) : t ^ 2 * edgeDual 0 t = 4 * t ^ 2 - 6 * t ^ 3 := by simp [edgeDual]; ring
    simp only [edgeDof, h]
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow,
      integral_pow]
    norm_num
  have h1 := edgeDof_add (f := fun t => t ^ 2) (by fun_prop)
  rw [h0, integral_pow] at h1
  refine ⟨h0, ?_⟩
  norm_num at h1
  linarith

theorem bdm1SquareInterp_sq : bdm1SquareInterp (fun p => (p.1 ^ 2, -2 * p.1 * p.2)) =
    fun p => (p.1 ^ 2, -2 * p.1 * p.2) :=
  bdm1SquareInterp_eq_self isBDM1Square_sq

/-- The derivative of `(x ^ 2, 0)`. -/
theorem hasFDerivAt_sq_zero (p : ℝ × ℝ) : HasFDerivAt (fun p : ℝ × ℝ => (p.1 ^ 2, (0 : ℝ)))
    (((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod 0) p := by
  have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).pow 2
  simp only [Nat.add_one_sub_one, pow_one] at h
  exact HasFDerivAt.prodMk (by simpa using h) (hasFDerivAt_const _ _)

/-- **The divergence of the interpolation** of `(x ^ 2, 0)` is the mean value of `2 x`. -/
theorem divergence_bdm1SquareInterp (x y : ℝ) :
    deriv (fun x => (bdm1SquareInterp (fun p => (p.1 ^ 2, 0)) (x, y)).1) x +
      deriv (fun y => (bdm1SquareInterp (fun p => (p.1 ^ 2, 0)) (x, y)).2) y = 1 := by
  have h : Continuous fun p : ℝ × ℝ =>
      ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (0 : ℝ × ℝ →L[ℝ] ℝ) :=
    (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp
      (f := fun p : ℝ × ℝ => ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ, (0 : ℝ × ℝ →L[ℝ] ℝ)))
      (by fun_prop)
  rw [integral_divergence_bdm1Square hasFDerivAt_sq_zero h]
  norm_num
  rw [intervalIntegral.integral_const_mul, integral_id]
  norm_num

/-- **The estimate of the error** for `(x ^ 2, 0)`. -/
theorem bdm1SquareInterp_error {p : ℝ × ℝ} (hp : p ∈ Set.Icc (0 : ℝ × ℝ) 1) :
    ‖bdm1SquareInterp (fun p => (p.1 ^ 2, 0)) p - (p.1 ^ 2, 0)‖ ≤ 3 / 2 * 2 := by
  refine norm_bdm1SquareInterp_sub_le (v := fun p => (p.1 ^ 2, 0)) zero_le_two
    (fun p _ => hasFDerivAt_sq_zero p) (fun p _ q _ => ?_) hp
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  have h1 : |q.1 - p.1| ≤ ‖q - p‖ := norm_fst_le (q - p)
  have h2 : |w.1| ≤ ‖w‖ := norm_fst_le w
  simp only [sub_apply, ContinuousLinearMap.prod_apply, smul_apply, ContinuousLinearMap.coe_fst',
    zero_apply, smul_eq_mul, Prod.mk_sub_mk, sub_zero, Prod.norm_mk, norm_zero, ← sub_mul,
    ← mul_sub, norm_mul, Real.norm_ofNat, Real.norm_eq_abs]
  refine max_le ?_ (by positivity)
  gcongr

/-! ## The Piola transform -/

theorem cross_values : cross (1, 0) (0, 1) = 1 ∧ cross (2, 3) (4, 6) = 0 := by
  norm_num [cross]

/-- A rectangle with sides `2` and `3`. -/
def scale (p : ℝ × ℝ) : ℝ × ℝ := (2 * p.1, 3 * p.2)

/-- Its derivative. -/
def scaleDeriv (_ : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  ((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((3 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem hasFDerivAt_scale (p : ℝ × ℝ) : HasFDerivAt scale (scaleDeriv p) p :=
  (scaleDeriv p).hasFDerivAt

/-- **The components are multiplied by the lengths of the edges.** -/
theorem piola_scale (u : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) :
    piola scale scaleDeriv u p = (3 * (u (scale p)).1, 2 * (u (scale p)).2) := by
  simp [piola, scaleDeriv, cross, mul_comm]

/-- The inverse formula: the field is the image divided by the area. -/
theorem apply_piola_scale (u : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) :
    scaleDeriv p (piola scale scaleDeriv u p) = (6 : ℝ) • u (scale p) := by
  rw [apply_piola]
  norm_num [scaleDeriv, cross]

/-- **The flux through an edge** of the rectangle, for the field `(x, 0)`: `2 * 3`. -/
theorem flux_piola_scale :
    ∫ t in (0 : ℝ)..1, (piola scale scaleDeriv (fun p => (p.1, 0)) (1, t)).1 = 6 := by
  rw [(integral_piola_edge hasFDerivAt_scale 1 0).1]
  have h (t : ℝ) : deriv (fun t => scale (1, t)) t = (0, 3) := by
    have h1 : HasDerivAt (fun t : ℝ => ((2 * 1 : ℝ), 3 * t)) (0, 3) t :=
      (hasDerivAt_const t _).prodMk (by simpa using (hasDerivAt_id t).const_mul 3)
    exact h1.deriv
  simp only [h]
  norm_num [cross, scale]

/-- The divergence is multiplied by the area. -/
theorem divergence_piola_scale (x y : ℝ) :
    deriv (fun x => (piola scale scaleDeriv (fun p => p) (x, y)).1) x +
      deriv (fun y => (piola scale scaleDeriv (fun p => p) (x, y)).2) y = 12 := by
  rw [divergence_piola hasFDerivAt_scale (F'' := 0) (u := fun p => p) (hasFDerivAt_const _ _)
    (hasFDerivAt_id _)]
  norm_num [scaleDeriv, cross]

/-- **The divergence of the interpolation on the rectangle** is the integral of the one of the
field. -/
theorem divergence_bdm1_scale (x y : ℝ) :
    deriv (fun x => (bdm1SquareInterp (piola scale scaleDeriv fun p => p) (x, y)).1) x +
      deriv (fun y => (bdm1SquareInterp (piola scale scaleDeriv fun p => p) (x, y)).2) y = 12 := by
  rw [integral_divergence_bdm1_piola hasFDerivAt_scale (F'' := fun _ => 0)
    (fun _ => hasFDerivAt_const _ _) continuous_const (u := fun p => p) (u' := fun _ => .id ℝ _)
    (fun p => hasFDerivAt_id p) continuous_const]
  norm_num [scaleDeriv, cross]

/-- **A convex quadrilateral** with the vertex `(2, 2)` in the place of `(1, 1)`. -/
theorem jacobian_convex {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    0 < cross ((1, 0) + y • (1, 1)) ((0, 1) + x • (1, 1)) :=
  bilinear_jacobian_pos (by norm_num [cross]) (by norm_num [cross]) (by norm_num [cross])
    (by norm_num [cross]) hx hy

/-- With the last vertex in `(1 / 4, 1 / 4)` it is not convex, and the jacobian changes its
sign. -/
theorem jacobian_not_convex : 0 < cross (1, 0) (0, 1) ∧
    cross ((1, 0) + (1 : ℝ) • (-3 / 4, -3 / 4)) ((0, 1) + (1 : ℝ) • (-3 / 4, -3 / 4)) < 0 := by
  norm_num [cross]

/-! ## Hermite elements -/

/-- On the interval there are no faces: the cubic with given values and derivatives. -/
theorem hermiteSimplex_unitSeg (F : Fin 2 → ℝ) (a b : ℝ) (H : Finset (Fin 2) → ℝ) (x : ℝ) :
    hermiteSimplex unitSeg F ![![0, a], ![b, 0]] H x =
      F 0 * ((1 - x) ^ 2 * (1 + 2 * x)) + F 1 * (x ^ 2 * (3 - 2 * x)) + a * ((1 - x) ^ 2 * x) +
        b * (x ^ 2 * (1 - x)) := by
  have h := hermiteSimplex_edge (b := unitSeg) (F := F) (G := ![![0, a], ![b, 0]]) (H := H)
    (fun i => by fin_cases i <;> rfl) (i := 0) (j := 1) (by decide) x
  simpa using h

/-- The values at the vertices, the derivatives and the value in the barycentre of a triangle. -/
theorem hermiteSimplex_plane (F : Fin 3 → ℝ) {G : Fin 3 → Fin 3 → ℝ} (hG : ∀ i, G i i = 0)
    (H : Finset (Fin 3) → ℝ) : hermiteSimplex (ref 2) F G H 0 = F 0 ∧
      lineDeriv ℝ (hermiteSimplex (ref 2) F G H) 0 (EuclideanSpace.single 0 1) = G 0 1 ∧
      hermiteSimplex (ref 2) F G H (!₂[1 / 3, 1 / 3]) = H univ := by
  refine ⟨hermiteSimplex_vertex hG 0, ?_, ?_⟩
  · simpa using lineDeriv_hermiteSimplex (b := ref 2) (F := F) (H := H) hG 0 1
  · have h : faceBarycentre (ref 2) univ = !₂[1 / 3, 1 / 3] := by
      ext i
      fin_cases i <;> simp [faceBarycentre, Fin.sum_univ_three]
    rw [← h, hermiteSimplex_barycentre (by simp)]

/-- The barycentre of a face of a tetrahedron. -/
theorem faceBarycentre_space :
    faceBarycentre (ref 3) {1, 2, 3} = !₂[1 / 3, 1 / 3, 1 / 3] := by
  ext i
  have h1 : ref 3 1 = EuclideanSpace.single 0 1 := rfl
  have h2 : ref 3 2 = EuclideanSpace.single 1 1 := rfl
  have h3 : ref 3 3 = EuclideanSpace.single 2 1 := rfl
  rw [faceBarycentre, sum_insert (by decide), sum_insert (by decide), sum_singleton, h1, h2, h3]
  fin_cases i <;> simp

/-- **The barycentre is not determined by the vertices**: the bubble has values and derivatives
zero at the vertices. -/
theorem hermite_bubble (x : Plane) :
    hermiteSimplex (ref 2) 0 0 (fun _ => 1) x = 27 * ((1 - (x 0 + x 1)) * (x 0 * x 1)) := by
  have h : powersetCard 3 (univ : Finset (Fin 3)) = {univ} := by decide
  simp [hermiteSimplex, h, Fin.prod_univ_three, Fin.sum_univ_two]
  ring

/-- **Unisolvence**: ten degrees of freedom on the triangle. -/
theorem hermite_unisolvent {p : Plane → ℝ} (hp : p ∈ polySimplex (ref 2) 3)
    (hF : ∀ i, p (ref 2 i) = 0)
    (hG : ∀ i j, lineDeriv ℝ p (ref 2 i) (ref 2 j - ref 2 i) = 0)
    (hH : ∀ s : Finset (Fin 3), s.card = 3 → p (faceBarycentre (ref 2) s) = 0) : p = 0 :=
  (existsUnique_hermite (ref 2) (fun _ => 0) (G := fun _ _ => 0) (fun _ => rfl) fun _ => 0).unique
    ⟨hp, hF, hG, hH⟩ ⟨Submodule.zero_mem _, fun _ => rfl, fun i j => by
      change lineDeriv ℝ (fun _ => (0 : ℝ)) _ _ = 0
      simp [lineDeriv], fun _ _ => rfl⟩

/-- The linear map of the degrees of freedom is zero only in zero. -/
theorem hermiteMap_value (D : HermiteData (Fin 2)) (x : ℝ) :
    (hermiteMap unitSeg D).val x = hermiteSimplex unitSeg D.1
      (fun i j => Function.extend Subtype.val D.2.1 0 (i, j))
      (Function.extend Subtype.val D.2.2 0) x := rfl

theorem hermiteMap_linear (D E : HermiteData (Fin 3)) (x : Plane) :
    (hermiteMap (ref 2) ((2 : ℝ) • D - E)).val x =
      2 * (hermiteMap (ref 2) D).val x - (hermiteMap (ref 2) E).val x := by
  rw [map_sub, map_smul]
  rfl

/-- **The interpolation of `x ^ 3` is exact**, and the one of `x ^ 4` is `2 x ^ 3 - x ^ 2`. -/
theorem hermiteInterp_pow (x : ℝ) : hermiteInterp unitSeg (fun x => x ^ 3) x = x ^ 3 ∧
    hermiteInterp unitSeg (fun x => x ^ 4) x = 2 * x ^ 3 - x ^ 2 := by
  have h (n : ℕ) : (fun i j => lineDeriv ℝ (fun x : ℝ => x ^ (n + 2)) (unitSeg i)
      (unitSeg j - unitSeg i)) = ![![0, 0], ![-((n : ℝ) + 2), 0]] := by
    ext i j
    have h1 (y w : ℝ) : lineDeriv ℝ (fun x : ℝ => x ^ (n + 2)) y w = (n + 2) * y ^ (n + 1) * w := by
      have h2 := (hasDerivAt_pow (n + 2) y).hasFDerivAt.hasLineDerivAt w
      rw [h2.lineDeriv]
      simp
      ring
    rw [h1]
    fin_cases i <;> fin_cases j <;> simp
  constructor
  · rw [hermiteInterp, h 1, hermiteSimplex_unitSeg]
    norm_num
    ring
  · rw [hermiteInterp, h 2, hermiteSimplex_unitSeg]
    norm_num
    ring

/-- **The estimate of the error** for `x ^ 4` in the midpoint: `1 / 16 ≤ 12`. -/
theorem hermiteInterp_error :
    |hermiteInterp unitSeg (fun x => x ^ 4) (1 / 2) - (1 / 2 : ℝ) ^ 4| = 1 / 16 ∧
    |hermiteInterp unitSeg (fun x => x ^ 4) (1 / 2) - (1 / 2 : ℝ) ^ 4| ≤ 24 / 2 * 1 ^ 4 := by
  refine ⟨by rw [(hermiteInterp_pow _).2]; norm_num [abs_of_neg], ?_⟩
  refine abs_hermiteInterp_sub_le (u := fun x : ℝ => x ^ 4) (fun y _ => by fun_prop)
    (fun y _ => ?_) norm_unitSeg_sub_le (mem_unitSeg_iff.2 ⟨by norm_num, by norm_num⟩)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, iter_deriv_pow]
  norm_num [Nat.descFactorial]

end NumericalAnalysis.Test
