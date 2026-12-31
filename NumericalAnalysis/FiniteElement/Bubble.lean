/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.MeasureTheory.DivergenceSimplex

/-!
# Bubble functions and the MINI element

The bubble of a simplex is the product of the barycentric coordinates. It vanishes on the boundary.
In the MINI element for the Stokes problem it corrects the average of the velocity.

## Main results

* `simplexAverage_prod_coord`: the average of a monomial in the barycentric coordinates.
* `simplexAverage_bubble`, `bubble_le`: average `d! / (2 d + 1)!`, maximum `1 / (d + 1) ^ (d + 1)`.
* `simplexAverage_bubbleDeriv_sq`: **the energy of the bubble**, an exact formula.
* `simplexAverage_miniCorrection`, `simplexAverage_clm_miniCorrection`: the correction has the same
  average of the field, so that the gradients of the affine functions do not see the difference.
* `existsUnique_mini`: **unisolvence of the MINI element**.
* `miniCorrection_energy_le`: its energy is at most a constant times the sum of the squares of the
  inverse heights times the average of the square of the field.
-/

@[expose] public section

open Finset
open scoped Nat

namespace NumericalAnalysis

variable {n : ℕ} {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E]

theorem coord_simplexPoint (b : AffineBasis (Fin (n + 1)) ℝ X) (y : Fin n → ℝ) (i : Fin (n + 1)) :
    b.coord i (simplexPoint b y) = bary y i := by
  rw [simplexPoint, affine_sum_smul _ (sum_bary y)]
  simp [b.coord_apply]

/-- **The average of a monomial in the barycentric coordinates**, in dimension `n`. -/
theorem simplexAverage_prod_coord (b : AffineBasis (Fin (n + 1)) ℝ X) (α : Fin (n + 1) → ℕ) :
    simplexAverage b (fun x => ∏ i, b.coord i x ^ α i) =
      n ! * (∏ i, ((α i)! : ℝ)) / (n + ∑ i, α i)! := by
  simp only [simplexAverage, coord_simplexPoint, integral_prod_bary_pow, smul_eq_mul]
  rw [mul_div_assoc]

/-- The bubble function of a simplex. -/
noncomputable def bubble (b : AffineBasis (Fin (n + 1)) ℝ X) (x : X) : ℝ := ∏ i, b.coord i x

variable {b : AffineBasis (Fin (n + 1)) ℝ X}

theorem bubble_eq_zero {x : X} {i : Fin (n + 1)} (hx : b.coord i x = 0) : bubble b x = 0 :=
  prod_eq_zero (mem_univ i) hx

theorem simplexAverage_bubble : simplexAverage b (bubble b) = n ! / (2 * n + 1)! := by
  have h1 := simplexAverage_prod_coord b fun _ => 1
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, prod_const_one, mul_one, sum_const,
    card_univ, Fintype.card_fin, smul_eq_mul] at h1
  rw [show 2 * n + 1 = n + (n + 1) by ring, ← h1]
  rfl

/-- The bubble is nonnegative, with maximum in the barycentre. -/
theorem bubble_le {x : X} (hx : x ∈ convexHull ℝ (Set.range b)) :
    0 ≤ bubble b x ∧ bubble b x ≤ (1 / (n + 1 : ℝ)) ^ (n + 1) := by
  have h0 : ∀ i, 0 ≤ b.coord i x := by
    rw [AffineBasis.convexHull_eq_nonneg_coord] at hx
    exact hx
  refine ⟨prod_nonneg fun i _ => h0 i, ?_⟩
  -- arithmetic and geometric mean
  have h1 := Real.geom_mean_le_arith_mean_weighted univ (fun _ : Fin (n + 1) => ((n + 1 : ℕ) : ℝ)⁻¹)
    (fun i => b.coord i x) (fun _ _ => by positivity) (by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ (by positivity)])
    fun i _ => h0 i
  rw [Real.finsetProd_rpow _ _ fun i _ => h0 i, ← mul_sum, b.sum_coord_apply_eq_one, mul_one] at h1
  have h2 := pow_le_pow_left₀ (Real.rpow_nonneg (prod_nonneg fun i _ => h0 i) _) h1 (n + 1)
  rw [Real.rpow_inv_natCast_pow (prod_nonneg fun i _ => h0 i) (Nat.succ_ne_zero n)] at h2
  refine h2.trans (le_of_eq ?_)
  push_cast
  rw [one_div]

/-- The derivative of the bubble in the direction `w`. -/
noncomputable def bubbleDeriv (b : AffineBasis (Fin (n + 1)) ℝ X) (w x : X) : ℝ :=
  ∑ i, (b.coord i).linear w * ∏ j ∈ univ.erase i, b.coord j x

theorem hasLineDerivAt_bubble (x w : X) :
    HasLineDerivAt ℝ (bubble b) (bubbleDeriv b w x) x w := by
  have h1 : ∀ i (t : ℝ), b.coord i (x + t • w) = b.coord i x + t * (b.coord i).linear w :=
    fun i t => by
      have h2 := coord_linear_sub b i (x + t • w) x
      rw [add_sub_cancel_left, map_smul, smul_eq_mul] at h2
      linarith
  have h2 : ∀ i ∈ (univ : Finset (Fin (n + 1))),
      HasDerivAt (fun t : ℝ => b.coord i (x + t • w)) ((b.coord i).linear w) 0 := fun i _ => by
    simp only [h1]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ((b.coord i).linear w)).const_add (b.coord i x)
  have h3 := HasDerivAt.fun_finsetProd h2
  refine h3.congr_deriv ?_
  simp only [zero_smul, add_zero, smul_eq_mul, bubbleDeriv]
  exact sum_congr rfl fun i _ => mul_comm _ _

/-- The averages of the products of the faces' bubbles, in dimension `d = n + 1`. -/
theorem simplexAverage_prod_erase_mul (b : AffineBasis (Fin (n + 2)) ℝ X) (i k : Fin (n + 2)) :
    simplexAverage b (fun x =>
        (∏ j ∈ univ.erase i, b.coord j x) * ∏ j ∈ univ.erase k, b.coord j x) =
      (n + 1)! * 2 ^ n / (3 * (n + 1))! * (1 + if i = k then 1 else 0) := by
  have h1 : ∀ (i : Fin (n + 2)) (f : Fin (n + 2) → ℝ),
      ∏ j ∈ univ.erase i, f j = ∏ j, f j ^ (if j = i then 0 else 1) := fun i f => by
    rw [← mul_prod_erase univ (fun j => f j ^ (if j = i then 0 else 1)) (mem_univ i)]
    simp only [ite_true, pow_zero, one_mul]
    exact prod_congr rfl fun j hj => by rw [ite_eq_right (ne_of_mem_erase hj), pow_one]
  simp only [h1, ← prod_mul_distrib, ← pow_add]
  rw [simplexAverage_prod_coord]
  have h2 : ∀ i : Fin (n + 2), ∑ j, (if j = i then 0 else 1) = n + 1 := fun i => by
    rw [sum_ite, sum_const_zero, zero_add, sum_const, filter_ne' univ i, card_erase_of_mem
      (mem_univ i), card_univ, Fintype.card_fin]
    simp
  have h3 : ∏ j, (((if j = i then 0 else 1) + if j = k then 0 else 1)! : ℝ) =
      2 ^ n * (1 + if i = k then 1 else 0) := by
    have h4 : ∀ j, (((if j = i then 0 else 1) + if j = k then 0 else 1)! : ℝ) =
        if j ∈ (univ.erase i).erase k then 2 else 1 := fun j => by
      by_cases hi : j = i <;> by_cases hk : j = k <;> simp [hi, hk] <;> split_ifs <;> simp
    rw [prod_congr rfl fun j _ => h4 j, prod_ite_mem, univ_inter, prod_const]
    split_ifs with hik
    · subst hik
      rw [erase_eq_of_notMem (notMem_erase i _), card_erase_of_mem (mem_univ i), card_univ,
        Fintype.card_fin]
      simp
      ring
    · rw [card_erase_of_mem (mem_erase.2 ⟨Ne.symm hik, mem_univ k⟩), card_erase_of_mem (mem_univ i),
        card_univ, Fintype.card_fin]
      simp
  rw [h3, sum_add_distrib, h2, h2, show n + 1 + (n + 1 + (n + 1)) = 3 * (n + 1) by ring]
  ring

/-- **The energy of the bubble**, in dimension `d = n + 1`. -/
theorem simplexAverage_bubbleDeriv_sq (b : AffineBasis (Fin (n + 2)) ℝ X) (w : X) :
    simplexAverage b (fun x => bubbleDeriv b w x ^ 2) =
      (n + 1)! * 2 ^ n / (3 * (n + 1))! * ∑ i, (b.coord i).linear w ^ 2 := by
  have := b.finiteDimensional
  have hc : ∀ i, Continuous (b.coord i) := fun i => (b.coord i).continuous_of_finiteDimensional
  have hP : ∀ i, Continuous fun x => ∏ j ∈ univ.erase i, b.coord j x := fun i =>
    continuous_finsetProd _ fun j _ => hc j
  have h1 : ∀ x, bubbleDeriv b w x ^ 2 = ∑ i, ∑ k, ((b.coord i).linear w * (b.coord k).linear w) •
      ((∏ j ∈ univ.erase i, b.coord j x) * ∏ j ∈ univ.erase k, b.coord j x) := fun x => by
    rw [sq, bubbleDeriv, sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by rw [smul_eq_mul]; ring
  have h2 : ∀ i k, Continuous fun x => ((b.coord i).linear w * (b.coord k).linear w) •
      ((∏ j ∈ univ.erase i, b.coord j x) * ∏ j ∈ univ.erase k, b.coord j x) := fun i k => by
    have h := hP i
    have h' := hP k
    fun_prop
  simp only [h1]
  rw [simplexAverage_sum univ (f := fun i x => ∑ k, ((b.coord i).linear w * (b.coord k).linear w) •
      ((∏ j ∈ univ.erase i, b.coord j x) * ∏ j ∈ univ.erase k, b.coord j x))
    fun i _ => (continuous_finsetSum _ fun k _ => h2 i k).continuousOn]
  have h3 : ∀ i, simplexAverage b (fun x => ∑ k, ((b.coord i).linear w * (b.coord k).linear w) •
      ((∏ j ∈ univ.erase i, b.coord j x) * ∏ j ∈ univ.erase k, b.coord j x)) =
        (n + 1)! * 2 ^ n / (3 * (n + 1))! * (b.coord i).linear w ^ 2 := fun i => by
    rw [simplexAverage_sum univ fun k _ => (h2 i k).continuousOn]
    simp only [simplexAverage_smul, simplexAverage_prod_erase_mul]
    simp only [smul_eq_mul]
    have h4 : ∀ k, (b.coord i).linear w * (b.coord k).linear w *
        ((n + 1)! * 2 ^ n / (3 * (n + 1))! * (1 + if i = k then 1 else 0)) =
        (n + 1)! * 2 ^ n / (3 * (n + 1))! * (b.coord i).linear w * ((b.coord k).linear w +
          if i = k then (b.coord k).linear w else 0) := fun k => by split_ifs <;> ring
    simp only [h4]
    rw [← mul_sum, sum_add_distrib, sum_coord_linear, sum_ite_eq, ite_eq_left (mem_univ i)]
    ring
  simp only [h3, ← mul_sum]

/-! ### The MINI element -/

variable [NormedSpace ℝ E] [CompleteSpace E]

/-- The multiple of the bubble with the same average as `v`. -/
noncomputable def miniCorrection (b : AffineBasis (Fin (n + 1)) ℝ X) (v : X → E) (x : X) : E :=
  (bubble b x / simplexAverage b (bubble b)) • simplexAverage b v

omit [CompleteSpace E] in
/-- The correction vanishes on the boundary. -/
theorem miniCorrection_eq_zero (v : X → E) {x : X} {i : Fin (n + 1)} (hx : b.coord i x = 0) :
    miniCorrection b v x = 0 := by
  rw [miniCorrection, bubble_eq_zero hx, zero_div, zero_smul]

theorem continuous_bubble : Continuous (bubble b) := by
  have := b.finiteDimensional
  exact continuous_finsetProd _ fun i _ => (b.coord i).continuous_of_finiteDimensional

/-- **The correction preserves the average.** -/
theorem simplexAverage_miniCorrection (v : X → E) :
    simplexAverage b (miniCorrection b v) = simplexAverage b v := by
  have h1 : simplexAverage b (bubble b) ≠ 0 := by
    rw [simplexAverage_bubble]
    positivity
  have h2 := simplexAverage_clm (p := b)
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (simplexAverage b v))
    ((continuous_bubble (b := b)).div_const (simplexAverage b (bubble b))).continuousOn
  refine h2.trans ?_
  have h3 := simplexAverage_smul b (simplexAverage b (bubble b))⁻¹ (bubble b)
  simp only [smul_eq_mul, inv_mul_eq_div] at h3
  rw [h3, div_self h1]
  simp

/-- The affine pressures do not see the difference: `L` is the product with a constant gradient. -/
theorem simplexAverage_clm_miniCorrection (L : E →L[ℝ] ℝ) {v : X → E}
    (hv : ContinuousOn v (convexHull ℝ (Set.range b))) :
    simplexAverage b (fun x => L (v x - miniCorrection b v x)) = 0 := by
  have h1 : ContinuousOn (miniCorrection b v) (convexHull ℝ (Set.range b)) :=
    ((continuous_bubble.div_const _).smul continuous_const).continuousOn
  rw [simplexAverage_clm L (f := fun x => v x - miniCorrection b v x) (hv.sub h1),
    simplexAverage_sub hv h1, simplexAverage_miniCorrection, sub_self, map_zero]

/-- **Unisolvence of the MINI element**: an affine function plus a multiple of the bubble is
determined by the values at the vertices and by the average, which can be prescribed. -/
theorem existsUnique_mini (b : AffineBasis (Fin (n + 2)) ℝ X) (c : Fin (n + 2) → E) (m : E) :
    ∃! p : (X →ᵃ[ℝ] E) × E, (∀ i, p.1 (b i) + bubble b (b i) • p.2 = c i) ∧
      simplexAverage b (fun x => p.1 x + bubble b x • p.2) = m := by
  have := b.finiteDimensional
  have h1 : simplexAverage b (bubble b) ≠ 0 := by
    rw [simplexAverage_bubble]
    positivity
  have h2 : ∀ i, bubble b (b i) = 0 := fun i => by
    obtain ⟨j, hj⟩ := exists_ne i
    exact bubble_eq_zero (i := j) (b.coord_apply_ne hj)
  have h3 : ∀ p : (X →ᵃ[ℝ] E) × E, simplexAverage b (fun x => p.1 x + bubble b x • p.2) =
      simplexAverage b p.1 + simplexAverage b (bubble b) • p.2 := fun p => by
    rw [simplexAverage_add p.1.continuous_of_finiteDimensional.continuousOn
      (g := fun x => bubble b x • p.2) (continuous_bubble.smul continuous_const).continuousOn]
    congr 1
    exact simplexAverage_clm (p := b) ((ContinuousLinearMap.id ℝ ℝ).smulRight p.2)
      (continuous_bubble (b := b)).continuousOn
  simp only [h2, h3, zero_smul, add_zero]
  refine ⟨(vertexAffine b c, (simplexAverage b (bubble b))⁻¹ •
    (m - simplexAverage b (vertexAffine b c))), ⟨vertexAffine_vertex b c, ?_⟩, ?_⟩
  · rw [smul_inv_smul₀ h1, add_sub_cancel]
  · rintro ⟨g, e⟩ ⟨hg, he⟩
    have h4 : g = vertexAffine b c := affine_ext b fun i => by rw [hg, vertexAffine_vertex]
    subst h4
    rw [← he, add_sub_cancel_left, inv_smul_smul₀ h1]

omit [CompleteSpace E] in
theorem hasLineDerivAt_miniCorrection (v : X → E) (x w : X) :
    HasLineDerivAt ℝ (miniCorrection b v)
      ((bubbleDeriv b w x / simplexAverage b (bubble b)) • simplexAverage b v) x w :=
  HasDerivAt.smul_const (HasDerivAt.div_const (hasLineDerivAt_bubble x w) _) _

/-- The constant of the energy of the correction, in dimension `d = n + 1`:
`2 ^ (d - 1) (2 d + 1)!² / (d! (3 d)!)`. -/
noncomputable def miniConstant (n : ℕ) : ℝ :=
  2 ^ n * (2 * (n + 1) + 1)! ^ 2 / ((n + 1)! * (3 * (n + 1))!)

/-- **Energy of the correction**: `|∇ λ i|` is the inverse of a height, and `e` is an orthonormal
basis. -/
theorem miniCorrection_energy_le {V H κ : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Fintype κ]
    (b : AffineBasis (Fin (n + 2)) ℝ V) (e : OrthonormalBasis κ ℝ V) {v : V → H}
    (hv : ContinuousOn v (convexHull ℝ (Set.range b))) :
    ∑ k, simplexAverage b (fun x => ‖lineDeriv ℝ (miniCorrection b v) x (e k)‖ ^ 2) ≤
      miniConstant n * (∑ i, ∑ k, (b.coord i).linear (e k) ^ 2) *
        simplexAverage b fun x => ‖v x‖ ^ 2 := by
  have h1 : ∀ w x, ‖lineDeriv ℝ (miniCorrection b v) x w‖ ^ 2 =
      (‖simplexAverage b v‖ ^ 2 / simplexAverage b (bubble b) ^ 2) • bubbleDeriv b w x ^ 2 :=
    fun w x => by
      rw [(hasLineDerivAt_miniCorrection v x w).lineDeriv, norm_smul, mul_pow, Real.norm_eq_abs,
        sq_abs, div_pow, smul_eq_mul]
      ring
  have h2 : ‖simplexAverage b v‖ ^ 2 ≤ simplexAverage b fun x => ‖v x‖ ^ 2 := by
    have h3 := simplexAverage_norm_sub_sq hv 0
    simp only [sub_zero] at h3
    rw [h3, le_add_iff_nonneg_left, ← simplexAverage_const b (0 : ℝ)]
    exact simplexAverage_mono continuousOn_const ((hv.sub continuousOn_const).norm.pow 2)
      fun x _ => by positivity
  simp only [h1, simplexAverage_smul, simplexAverage_bubbleDeriv_sq]
  simp only [smul_eq_mul]
  rw [← mul_sum, ← mul_sum, sum_comm (γ := Fin (n + 2)), simplexAverage_bubble]
  have h3 : ‖simplexAverage b v‖ ^ 2 / ((n + 1)! / (2 * (n + 1) + 1)! : ℝ) ^ 2 *
      ((n + 1)! * 2 ^ n / (3 * (n + 1))! * ∑ k, ∑ i, (b.coord i).linear (e k) ^ 2) =
      miniConstant n * (∑ k, ∑ i, (b.coord i).linear (e k) ^ 2) * ‖simplexAverage b v‖ ^ 2 := by
    rw [miniConstant]
    field_simp
  rw [h3]
  exact mul_le_mul_of_nonneg_left h2 (mul_nonneg (by unfold miniConstant; positivity)
    (sum_nonneg fun i _ => sum_nonneg fun k _ => sq_nonneg _))

/-- **The correction on a mesh**, with volumes `ω K`. If `r` is the error of a stable operator, with
the square of its norm weighted by the inverse squares of the heights at most `c ^ 2 A`, the energy
of the correction of `r` is at most `miniConstant * c ^ 2 A`. -/
theorem sum_miniCorrection_energy_le {𝒯 V H κ : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [Fintype κ] [Fintype 𝒯] {b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V} (e : OrthonormalBasis κ ℝ V)
    {ω : 𝒯 → ℝ} (hω : ∀ K, 0 ≤ ω K) {r : 𝒯 → V → H}
    (hr : ∀ K, ContinuousOn (r K) (convexHull ℝ (Set.range (b K)))) {c A : ℝ}
    (hc : ∑ K, ω K * ((∑ i, ∑ k, ((b K).coord i).linear (e k) ^ 2) *
      simplexAverage (b K) fun x => ‖r K x‖ ^ 2) ≤ c ^ 2 * A) :
    ∑ K, ω K * ∑ k, simplexAverage (b K)
        (fun x => ‖lineDeriv ℝ (miniCorrection (b K) (r K)) x (e k)‖ ^ 2) ≤
      miniConstant n * (c ^ 2 * A) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hc (by unfold miniConstant; positivity))
  rw [mul_sum]
  refine sum_le_sum fun K _ => ?_
  rw [mul_left_comm, ← mul_assoc (miniConstant n)]
  exact mul_le_mul_of_nonneg_left (miniCorrection_energy_le (b K) e (hr K)) (hω K)

end NumericalAnalysis
