/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FiniteElement.RaviartThomas
public import NumericalAnalysis.FiniteElement.WhitneyForms

/-!
# Interpolation error of the Whitney forms

One estimate for all the degrees and all the dimensions: linear elements, edge elements,
Raviart-Thomas elements, constants. The shape of the simplex enters through
`D = ∑ i, ‖dλ_i‖`, the sum of the inverses of the heights.

## Main results

* `norm_whitneyInterp_le`: stability in the maximum norm, with constant `(h D) ^ k`.
* `norm_whitneyInterp_sub_le`: first order convergence, with error `L h (h D) ^ k`.
* `norm_extDeriv_whitneyInterp_sub_le`: the same for the exterior derivative.
-/

@[expose] public section

open Finset
open scoped Nat

namespace NumericalAnalysis

variable {ι X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] {k : ℕ}

/-- A determinant with entries bounded by products. -/
theorem abs_det_le_prod_mul_prod {A : Matrix (Fin k) (Fin k) ℝ} {g w : Fin k → ℝ}
    (h : ∀ j i, |A j i| ≤ g i * w j) : |A.det| ≤ k ! * ((∏ i, g i) * ∏ j, w j) := by
  rw [Matrix.det_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h1 : ∀ π ∈ (univ : Finset (Equiv.Perm (Fin k))),
      |Equiv.Perm.sign π • ∏ i, A (π i) i| ≤ (∏ i, g i) * ∏ j, w j := fun π _ => by
    rw [Units.smul_def, zsmul_eq_mul, abs_mul, ← Int.cast_abs, Int.isUnit_iff_abs_eq.1
      (Equiv.Perm.sign π).isUnit, Int.cast_one, one_mul, abs_prod, ← Equiv.prod_comp π w,
      ← prod_mul_distrib]
    exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => h _ _
  refine (sum_le_card_nsmul _ _ _ h1).trans (le_of_eq ?_)
  rw [card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-- The norm of a Whitney form in a point. -/
theorem norm_whitneyForm_le (b : AffineBasis ι ℝ X) (σ : Fin (k + 1) → ι) (x : X) :
    ‖whitneyForm b σ x‖ ≤ k ! * k ! * ∑ i, |b.coord (σ i) x| *
      ∏ j, ‖(b.coord (σ (i.succAbove j))).linear.toContinuousLinearMap‖ := by
  refine ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [whitneyForm_apply, Real.norm_eq_abs, abs_mul, Nat.abs_cast, mul_assoc (k ! : ℝ),
    mul_assoc (k ! : ℝ)]
  gcongr
  rw [Matrix.det_succ_row_zero, mul_assoc, sum_mul, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have h1 := abs_det_le_prod_mul_prod (A := (Matrix.of (Fin.cons (fun i => b.coord (σ i) x)
      fun j i => (b.coord (σ i)).linear (v j) : Fin (k + 1) → Fin (k + 1) → ℝ)).submatrix
        Fin.succ i.succAbove)
    (g := fun j => ‖(b.coord (σ (i.succAbove j))).linear.toContinuousLinearMap‖)
    (w := fun j => ‖v j‖) fun j i' =>
      (b.coord (σ (i.succAbove i'))).linear.toContinuousLinearMap.le_opNorm (v j)
  calc _ ≤ |b.coord (σ i) x| * _ := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ = _ := by ring

variable [Fintype ι]

/-- The Whitney form with integrals at most `K` on the faces. -/
theorem norm_whitneyField_le (b : AffineBasis ι ℝ X) {c : (Fin (k + 1) → ι) → ℝ} {K : ℝ}
    (hc : ∀ τ, |c τ| ≤ K) (x : X) :
    ‖whitneyField b c x‖ ≤ k ! * K * (∑ i, |b.coord i x|) *
      (∑ i, ‖(b.coord i).linear.toContinuousLinearMap‖) ^ k := by
  classical
  set G : ι → ℝ := fun i => ‖(b.coord i).linear.toContinuousLinearMap‖
  have hK : 0 ≤ K := by
    obtain ⟨i⟩ := b.nonempty
    exact (abs_nonneg _).trans (hc fun _ => i)
  -- the sum on the lists of vertices is a product of sums
  have h1 : ∀ i : Fin (k + 1), ∑ τ : Fin (k + 1) → ι, |b.coord (τ i) x| *
      ∏ j, G (τ (i.succAbove j)) = (∑ i, |b.coord i x|) * (∑ i, G i) ^ k := fun i => by
    let f : Fin (k + 1) → ι → ℝ := fun m l => if m = i then |b.coord l x| else G l
    have h2 := (Fintype.prod_sum f).symm
    rw [Fin.prod_univ_succAbove _ i] at h2
    simp only [f, ite_true, Fin.succAbove_ne, ite_false, prod_const, card_univ,
      Fintype.card_fin] at h2
    rw [← h2]
    refine sum_congr rfl fun τ _ => ?_
    rw [Fin.prod_univ_succAbove _ i]
    simp [Fin.succAbove_ne]
  have h3 : whitneyField b c x = ((k + 1)! : ℝ)⁻¹ • ∑ τ, c τ • whitneyForm b τ x := by
    rw [whitneyField, Pi.smul_apply, Finset.sum_apply]
    rfl
  rw [h3, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc _ ≤ ((k + 1)! : ℝ)⁻¹ * ∑ τ : Fin (k + 1) → ι, K * (k ! * k ! * ∑ i, |b.coord (τ i) x| *
        ∏ j, G (τ (i.succAbove j))) := by
        gcongr
        refine (norm_sum_le _ _).trans (sum_le_sum fun τ _ => ?_)
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hc τ) (norm_whitneyForm_le b τ x) (norm_nonneg _) hK
    _ = ((k + 1)! : ℝ)⁻¹ * (K * (k ! * k ! * ((k + 1) *
        ((∑ i, |b.coord i x|) * (∑ i, G i) ^ k)))) := by
        rw [← mul_sum, ← mul_sum, sum_comm]
        simp only [h1, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
    _ = _ := by
        rw [Nat.factorial_succ]
        push_cast
        field_simp

variable {b : AffineBasis ι ℝ X} {h : ℝ}

omit [Fintype ι] [FiniteDimensional ℝ X] in
/-- The integral of a bounded form on a face of a simplex of diameter `h`. -/
theorem abs_formIntegral_le (hh : ∀ i j, ‖b i - b j‖ ≤ h) {ω : X → X [⋀^Fin k]→L[ℝ] ℝ} {C : ℝ}
    (hC : ∀ x ∈ convexHull ℝ (Set.range b), ‖ω x‖ ≤ C) (τ : Fin (k + 1) → ι) :
    |formIntegral (b ∘ τ) ω| ≤ (k ! : ℝ)⁻¹ * (C * h ^ k) := by
  rw [formIntegral, smul_eq_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k ! : ℝ)⁻¹)]
  gcongr
  refine norm_simplexAverage_le (f := fun x => ω x fun j : Fin k => (b ∘ τ) j.succ - (b ∘ τ) 0)
    fun x hx => ?_
  have h1 := hC x (convexHull_mono (Set.range_comp_subset_range _ _) hx)
  refine ((ω x).le_opNorm _).trans (mul_le_mul h1 ?_ (by positivity) ((norm_nonneg _).trans h1))
  refine (prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => hh (τ j.succ) (τ 0)).trans ?_
  simp

/-- **Stability of the interpolant** in the maximum norm. -/
theorem norm_whitneyInterp_le (hh : ∀ i j, ‖b i - b j‖ ≤ h) {ω : X → X [⋀^Fin k]→L[ℝ] ℝ} {C : ℝ}
    (hC : ∀ x ∈ convexHull ℝ (Set.range b), ‖ω x‖ ≤ C) {x : X}
    (hx : x ∈ convexHull ℝ (Set.range b)) :
    ‖whitneyInterp b ω x‖ ≤
      C * (h * ∑ i, ‖(b.coord i).linear.toContinuousLinearMap‖) ^ k := by
  have h1 : ∑ i, |b.coord i x| = 1 := by
    rw [← b.sum_coord_apply_eq_one x]
    rw [b.convexHull_eq_nonneg_coord] at hx
    exact sum_congr rfl fun i _ => abs_of_nonneg (hx i)
  refine (norm_whitneyField_le b (abs_formIntegral_le hh hC) x).trans (le_of_eq ?_)
  rw [h1, mul_pow]
  field_simp

/-- **Interpolation error of the Whitney forms**, for a form with Lipschitz constant `L` on a
simplex of diameter `h`. -/
theorem norm_whitneyInterp_sub_le (hh : ∀ i j, ‖b i - b j‖ ≤ h) {ω : X → X [⋀^Fin k]→L[ℝ] ℝ}
    {L : ℝ} (hL0 : 0 ≤ L) (hL : ∀ x ∈ convexHull ℝ (Set.range b), ∀ y ∈ convexHull ℝ (Set.range b),
      ‖ω x - ω y‖ ≤ L * ‖x - y‖) {x : X} (hx : x ∈ convexHull ℝ (Set.range b)) :
    ‖whitneyInterp b ω x - ω x‖ ≤
      L * h * (h * ∑ i, ‖(b.coord i).linear.toContinuousLinearMap‖) ^ k := by
  have hωc : ContinuousOn ω (convexHull ℝ (Set.range b)) :=
    (LipschitzOnWith.of_dist_le_mul (K := L.toNNReal) fun x hx y hy => by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal L hL0]
      exact hL x hx y hy).continuousOn
  set α := ω x with hα
  -- the interpolant is exact for the constant form `α`
  have h1 : whitneyInterp b (fun _ => α) = fun _ => α :=
    whitneyInterp_eq_self (mem_whitneySpace_iff.2 ⟨α, 0, by ext; simp⟩)
  have h2 : ∀ τ : Fin (k + 1) → ι, formIntegral (b ∘ τ) (fun y => ω y - α) =
      formIntegral (b ∘ τ) ω - formIntegral (b ∘ τ) fun _ => α := fun τ => by
    let ev := ContinuousAlternatingMap.apply ℝ X ℝ fun j : Fin k => (b ∘ τ) j.succ - (b ∘ τ) 0
    have h3 := simplexAverage_add (p := b ∘ τ) (f := fun y => ω y fun j => (b ∘ τ) j.succ -
      (b ∘ τ) 0) (g := fun _ => -α fun j => (b ∘ τ) j.succ - (b ∘ τ) 0)
      (ev.continuous.comp_continuousOn
        (hωc.mono (convexHull_mono (Set.range_comp_subset_range _ _)))) continuousOn_const
    rw [formIntegral, formIntegral, formIntegral, ← smul_sub, simplexAverage_const, sub_eq_add_neg]
    rw [simplexAverage_const] at h3
    rw [← h3]
    rfl
  have h4 : whitneyInterp b (fun y => ω y - α) x = whitneyInterp b ω x - α := by
    conv_rhs => rw [← congrFun h1 x]
    simp only [whitneyInterp, whitneyField, h2, sub_smul, sum_sub_distrib, smul_sub]
    rfl
  rw [← h4]
  refine norm_whitneyInterp_le hh (fun y hy => (hL y hy x hx).trans ?_) hx
  gcongr
  exact norm_sub_le_of_mem_convexHull hh hy hx

/-- **Error of the exterior derivative of the interpolant**, for a form with derivative `ω'`. Only
the Lipschitz constant of the exterior derivative enters. -/
theorem norm_extDeriv_whitneyInterp_sub_le (hh : ∀ i j, ‖b i - b j‖ ≤ h)
    {ω : X → X [⋀^Fin k]→L[ℝ] ℝ} {ω' : X → X →L[ℝ] X [⋀^Fin k]→L[ℝ] ℝ}
    (hω : ∀ x ∈ convexHull ℝ (Set.range b),
      HasFDerivWithinAt ω (ω' x) (convexHull ℝ (Set.range b)) x)
    (hω' : ContinuousOn ω' (convexHull ℝ (Set.range b))) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ x ∈ convexHull ℝ (Set.range b), ∀ y ∈ convexHull ℝ (Set.range b),
      ‖ContinuousAlternatingMap.alternatizeUncurryFin (ω' x) -
        ContinuousAlternatingMap.alternatizeUncurryFin (ω' y)‖ ≤ L * ‖x - y‖) {x : X}
    (hx : x ∈ convexHull ℝ (Set.range b)) :
    ‖extDeriv (whitneyInterp b ω) x - ContinuousAlternatingMap.alternatizeUncurryFin (ω' x)‖ ≤
      L * h * (h * ∑ i, ‖(b.coord i).linear.toContinuousLinearMap‖) ^ (k + 1) := by
  rw [extDeriv_whitneyInterp hω hω']
  exact norm_whitneyInterp_sub_le hh hL0 hL hx

end NumericalAnalysis
