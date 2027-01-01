/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import Mathlib

/-!
# Integrals on simplices

A simplex of dimension `n` is given by its vertices `p : Fin (n + 1) → X` in a normed space of any
dimension, and it is parametrized by the corner simplex `{y | 0 ≤ y i, ∑ i, y i ≤ 1}` of `ℝⁿ`.

## Main results

* `integral_one_sub_sum_pow`: `∫ (1 - ∑ i, y i) ^ k = k ! / (n + k)!`, hence the volume `1 / n !`.
* `simplexAverage_comp_perm`: the average does not depend on the order of the vertices.
* `simplexAverage_bary`, `simplexAverage_bary_mul`: first and second moments of the barycentric
  coordinates.
* `integral_simplexMeasure`: the average as an integral for the uniform measure.
* `simplexAverage_fderiv_sub`: the average of the derivative along the edge from `p b` to `p a` is
  `n + 1` times the difference of the averages on the two faces opposite to `b` and to `a`.
-/

@[expose] public section

open Finset MeasureTheory
open scoped Nat

namespace NumericalAnalysis

variable {n : ℕ}

/-- The simplex of `ℝⁿ` with vertices the origin and the unit vectors. -/
def cornerSimplex (n : ℕ) : Set (Fin n → ℝ) := {y | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ 1}

/-- The barycentric coordinates of a point of the corner simplex; the first one is that of the
origin. -/
def bary (y : Fin n → ℝ) : Fin (n + 1) → ℝ := Fin.cons (1 - ∑ i, y i) y

theorem sum_bary (y : Fin n → ℝ) : ∑ i, bary y i = 1 := by
  simp [bary, Fin.sum_univ_succ]

theorem mem_cornerSimplex_iff {y : Fin n → ℝ} : y ∈ cornerSimplex n ↔ ∀ i, 0 ≤ bary y i := by
  simp [cornerSimplex, bary, Fin.forall_fin_succ, and_comm]

theorem continuous_bary : Continuous (bary : (Fin n → ℝ) → Fin (n + 1) → ℝ) := by
  refine continuous_pi fun i => ?_
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [bary, Fin.cons_zero]; fun_prop
  · simp only [bary, Fin.cons_succ]; fun_prop

theorem isCompact_cornerSimplex (n : ℕ) : IsCompact (cornerSimplex n) := by
  refine (isCompact_Icc (a := (0 : Fin n → ℝ)) (b := 1)).of_isClosed_subset ?_ fun y hy =>
    ⟨hy.1, fun i => (single_le_sum (fun j _ => hy.1 j) (mem_univ i)).trans hy.2⟩
  have h : cornerSimplex n = ⋂ i, {y | 0 ≤ bary y i} := by
    ext y; simp [mem_cornerSimplex_iff]
  rw [h]
  exact isClosed_iInter fun i =>
    isClosed_le continuous_const ((continuous_apply i).comp continuous_bary)

theorem cons_mem_cornerSimplex_iff {t : ℝ} {y : Fin n → ℝ} :
    (Fin.cons t y : Fin (n + 1) → ℝ) ∈ cornerSimplex (n + 1) ↔
      y ∈ cornerSimplex n ∧ t ∈ Set.Icc 0 (1 - ∑ i, y i) := by
  simp only [cornerSimplex, Set.mem_ofPred_eq, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.sum_univ_succ, Set.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h2, by linarith⟩, h1, by linarith⟩
  · rintro ⟨⟨h2, _⟩, h1, h3⟩
    exact ⟨⟨h1, h2⟩, by linarith⟩

section Integrals

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Integration on the corner simplex along the first variable. -/
theorem integral_cornerSimplex_succ {g : (Fin (n + 1) → ℝ) → E}
    (hg : ContinuousOn g (cornerSimplex (n + 1))) :
    ∫ x in cornerSimplex (n + 1), g x =
      ∫ y in cornerSimplex n, ∫ t in (0 : ℝ)..(1 - ∑ i, y i), g (Fin.cons t y) := by
  have hS := (isCompact_cornerSimplex (n + 1)).measurableSet
  have hS' := (isCompact_cornerSimplex n).measurableSet
  set e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
  have he : MeasurePreserving e := (volume_preserving_piFinSuccAbove (fun _ => ℝ) 0).symm _
  have hea : ∀ z : ℝ × (Fin n → ℝ), e z = Fin.cons z.1 z.2 := fun z => by
    simp [e, MeasurableEquiv.piFinSuccAbove]
  have hint : Integrable ((cornerSimplex (n + 1)).indicator g) :=
    (integrable_indicator_iff hS).mpr (hg.integrableOn_compact (isCompact_cornerSimplex _))
  have hint' : Integrable (fun z => (cornerSimplex (n + 1)).indicator g (e z))
      ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) :=
    (he.integrable_comp_emb e.measurableEmbedding).mpr hint
  rw [← integral_indicator hS, ← he.integral_comp e.measurableEmbedding, Measure.volume_eq_prod,
    integral_prod_symm _ hint',
    ← integral_indicator hS']
  congr 1
  ext y
  by_cases hy : y ∈ cornerSimplex n
  · rw [Set.indicator_of_mem hy, intervalIntegral.integral_of_le (sub_nonneg.mpr hy.2),
      ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
    congr 1
    ext t
    rw [hea]
    by_cases ht : t ∈ Set.Icc 0 (1 - ∑ i, y i)
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem (cons_mem_cornerSimplex_iff.mpr ⟨hy, ht⟩)]
    · rw [Set.indicator_of_notMem ht,
        Set.indicator_of_notMem fun h => ht (cons_mem_cornerSimplex_iff.mp h).2]
  · rw [Set.indicator_of_notMem hy]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only [hea]
    exact Set.indicator_of_notMem (fun h => hy (cons_mem_cornerSimplex_iff.mp h).1) _

end Integrals

/-- The integral of Euler's Beta function for integer exponents. -/
theorem integral_pow_mul_sub_pow (a b : ℕ) (S : ℝ) :
    ∫ t in (0 : ℝ)..S, t ^ a * (S - t) ^ b = (a ! * b ! : ℝ) / (a + b + 1)! * S ^ (a + b + 1) := by
  induction b generalizing a with
  | zero =>
    have h1 : (a ! : ℝ) ≠ 0 := by positivity
    simp only [pow_zero, mul_one, integral_pow, Nat.factorial_zero, add_zero, Nat.factorial_succ]
    push_cast
    field_simp
    ring
  | succ b ih =>
    -- integration by parts
    have h1 : ∀ t ∈ Set.uIcc 0 S, HasDerivAt (fun t : ℝ => t ^ (a + 1) * (S - t) ^ (b + 1))
        ((a + 1) * (t ^ a * (S - t) ^ (b + 1)) - (b + 1) * (t ^ (a + 1) * (S - t) ^ b)) t :=
      fun t _ => by
        refine ((hasDerivAt_pow (a + 1) t).mul
          (((hasDerivAt_id t).const_sub S).pow (b + 1))).congr_deriv ?_
        simp
        ring
    have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt h1
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, ih, show a + 1 + b + 1 = a + (b + 1) + 1 by ring] at h2
    simp only [sub_self, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
      zero_pow, mul_zero, zero_mul] at h2
    have h3 : (a + 1 : ℝ) ≠ 0 := by positivity
    rw [sub_eq_zero] at h2
    refine mul_left_cancel₀ h3 (h2.trans ?_)
    rw [Nat.factorial_succ a, Nat.factorial_succ b]
    push_cast
    ring

/-- **The integral of a monomial in the barycentric coordinates.** -/
theorem integral_prod_bary_pow (α : Fin (n + 1) → ℕ) :
    ∫ y in cornerSimplex n, ∏ i, bary y i ^ α i = (∏ i, ((α i)! : ℝ)) / (n + ∑ i, α i)! := by
  induction n with
  | zero =>
    have h : cornerSimplex 0 = Set.univ := by ext y; simp [cornerSimplex]
    have h1 : ((α 0)! : ℝ) ≠ 0 := by positivity
    simp [h, bary, h1, Measure.volume_pi_eq_dirac 0]
  | succ n ih =>
    have hc : ∀ i, Continuous fun y : Fin (n + 1) → ℝ => bary y i := fun i =>
      (continuous_apply i).comp continuous_bary
    have hcp : Continuous fun y : Fin (n + 1) → ℝ => ∏ i, bary y i ^ α i :=
      continuous_finsetProd _ fun i _ => (hc i).pow _
    rw [integral_cornerSimplex_succ hcp.continuousOn]
    have h1 : ∀ y : Fin n → ℝ, ∫ t in (0 : ℝ)..(1 - ∑ i, y i),
        ∏ i, bary (Fin.cons t y : Fin (n + 1) → ℝ) i ^ α i = ((α 1)! * (α 0)! : ℝ) /
          (α 1 + α 0 + 1)! * ∏ i, bary y i ^ (Fin.cons (α 1 + α 0 + 1) fun i => α i.succ.succ :
            Fin (n + 1) → ℕ) i := fun y => by
      have h2 : ∀ t : ℝ, ∏ i, bary (Fin.cons t y : Fin (n + 1) → ℝ) i ^ α i =
          t ^ α 1 * ((1 - ∑ i, y i) - t) ^ α 0 * ∏ i, y i ^ α i.succ.succ := fun t => by
        rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
        simp only [bary, Fin.cons_zero, Fin.cons_succ, Fin.sum_univ_succ]
        simp only [Fin.succ_zero_eq_one]
        ring
      simp only [h2]
      rw [intervalIntegral.integral_mul_const, integral_pow_mul_sub_pow, Fin.prod_univ_succ]
      simp only [bary, Fin.cons_zero, Fin.cons_succ]
      ring
    simp only [h1]
    rw [integral_const_mul, ih, Fin.prod_univ_succ (n := n), Fin.sum_univ_succ (n := n),
      Fin.prod_univ_succ (n := n + 1), Fin.prod_univ_succ (n := n), Fin.sum_univ_succ (n := n + 1),
      Fin.sum_univ_succ (n := n)]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.succ_zero_eq_one]
    rw [show n + 1 + (α 0 + (α 1 + ∑ i : Fin n, α i.succ.succ)) =
      n + (α 1 + α 0 + 1 + ∑ i : Fin n, α i.succ.succ) by ring]
    have h3 : ((α 1 + α 0 + 1)! : ℝ) ≠ 0 := by positivity
    field_simp

/-- Powers of the first barycentric coordinate. -/
theorem integral_one_sub_sum_pow (n k : ℕ) :
    ∫ y in cornerSimplex n, (1 - ∑ i, y i) ^ k = (k ! : ℝ) / (n + k)! := by
  have h1 := integral_prod_bary_pow (Fin.cons k fun _ => 0 : Fin (n + 1) → ℕ)
  simpa [Fin.prod_univ_succ, Fin.sum_univ_succ, bary] using h1

/-- The volume of the corner simplex is `1 / n !`. -/
theorem volume_real_cornerSimplex (n : ℕ) : volume.real (cornerSimplex n) = (n ! : ℝ)⁻¹ := by
  have h := integral_one_sub_sum_pow n 0
  simpa using h

/-! ### Permutations of the vertices -/

/-- The affine map of `ℝⁿ` that permutes the vertices of the corner simplex. -/
def permCorner (π : Equiv.Perm (Fin (n + 1))) (y : Fin n → ℝ) : Fin n → ℝ :=
  fun i => bary y (π i.succ)

theorem bary_permCorner (π : Equiv.Perm (Fin (n + 1))) (y : Fin n → ℝ) :
    bary (permCorner π y) = bary y ∘ π := by
  have h := (Equiv.sum_comp π (bary y)).trans (sum_bary y)
  rw [Fin.sum_univ_succ] at h
  ext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [bary, permCorner, Fin.cons_zero, Function.comp_apply] at h ⊢
    linarith
  · rw [bary, Fin.cons_succ]
    rfl

theorem permCorner_symm (π : Equiv.Perm (Fin (n + 1))) (y : Fin n → ℝ) :
    permCorner π.symm (permCorner π y) = y := by
  ext i
  rw [permCorner, bary_permCorner]
  simp [bary]

/-- It preserves the measure: it is affine and maps to itself a set of positive finite measure. -/
theorem measurePreserving_permCorner (π : Equiv.Perm (Fin (n + 1))) :
    MeasurePreserving (permCorner π) := by
  -- the linear part
  have hlin : ∀ i : Fin (n + 1), ∃ l : (Fin n → ℝ) →ₗ[ℝ] ℝ, ∀ y, bary y i = l y + bary 0 i := by
    refine Fin.cases ⟨-∑ i, LinearMap.proj i, fun y => ?_⟩ fun i => ⟨LinearMap.proj i, fun y => ?_⟩
    · simp [bary]; ring
    · simp [bary]
  choose l hl using hlin
  set L : Equiv.Perm (Fin (n + 1)) → (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    fun π => LinearMap.pi fun i => l (π i.succ)
  have hL : ∀ π y, permCorner π y = L π y + permCorner π 0 := fun π y => by
    ext i; exact hl _ _
  have hinj : Function.Injective (L π) := fun x y h => by
    have h1 : permCorner π x = permCorner π y := by rw [hL π x, hL π y, h]
    rw [← permCorner_symm π x, h1, permCorner_symm]
  have hdet : LinearMap.det (L π) ≠ 0 := by
    have h := LinearEquiv.isUnit_det' (LinearEquiv.ofInjectiveEndo (L π) hinj)
    exact h.ne_zero
  have hmeas : Measurable (permCorner π) := by
    have : Continuous (permCorner π) :=
      continuous_pi fun i => (continuous_apply _).comp continuous_bary
    exact this.measurable
  have hmap : Measure.map (permCorner π) volume =
      ENNReal.ofReal |(LinearMap.det (L π))⁻¹| • volume := by
    have h1 : permCorner π = (fun x => x + permCorner π 0) ∘ L π := funext (hL π)
    have h2 : Measurable (L π) := (LinearMap.continuous_of_finiteDimensional _).measurable
    rw [h1, ← Measure.map_map (measurable_add_const _) h2,
      Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet,
      Measure.map_smul _ (measurable_add_const _).aemeasurable,
      map_add_right_eq_self]
  have hpre : permCorner π ⁻¹' cornerSimplex n = cornerSimplex n := by
    ext y
    rw [Set.mem_preimage, mem_cornerSimplex_iff, mem_cornerSimplex_iff, bary_permCorner]
    exact π.forall_congr_right (q := fun i => 0 ≤ bary y i)
  have hS := (isCompact_cornerSimplex n).measurableSet
  have h0 : volume (cornerSimplex n) ≠ 0 := fun h => by
    have h1 := volume_real_cornerSimplex n
    rw [Measure.real, h, ENNReal.toReal_zero] at h1
    exact (inv_ne_zero (by positivity : (n ! : ℝ) ≠ 0)) h1.symm
  have h2 := congrArg (fun μ => μ (cornerSimplex n)) hmap
  simp only [Measure.map_apply hmeas hS, hpre, smul_apply, smul_eq_mul] at h2
  have h3 : ENNReal.ofReal |(LinearMap.det (L π))⁻¹| = 1 := by
    have h4 := (ENNReal.mul_left_inj h0 (isCompact_cornerSimplex n).measure_lt_top.ne).mp
      ((one_mul _).trans h2)
    exact h4.symm
  exact ⟨hmeas, by rw [hmap, h3, one_smul]⟩

section Average

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- The point with barycentric coordinates `bary y` in the simplex with vertices `p`. -/
def simplexPoint (p : Fin (n + 1) → X) (y : Fin n → ℝ) : X := ∑ i, bary y i • p i

/-- The average of `f` on the simplex with vertices `p`, for the uniform measure. -/
noncomputable def simplexAverage (p : Fin (n + 1) → X) (f : X → E) : E :=
  (n ! : ℝ) • ∫ y in cornerSimplex n, f (simplexPoint p y)

theorem continuous_simplexPoint (p : Fin (n + 1) → X) : Continuous (simplexPoint p) :=
  continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_bary).smul
    continuous_const

theorem simplexPoint_mem (p : Fin (n + 1) → X) {y : Fin n → ℝ} (hy : y ∈ cornerSimplex n) :
    simplexPoint p y ∈ convexHull ℝ (Set.range p) :=
  (convex_convexHull ℝ _).sum_mem (fun i _ => mem_cornerSimplex_iff.mp hy i) (sum_bary y)
    fun i _ => subset_convexHull ℝ _ (Set.mem_range_self i)

omit [NormedSpace ℝ E] in
theorem integrableOn_comp_simplexPoint {p : Fin (n + 1) → X} {f : X → E}
    (hf : ContinuousOn f (convexHull ℝ (Set.range p))) :
    IntegrableOn (fun y => f (simplexPoint p y)) (cornerSimplex n) :=
  (hf.comp (continuous_simplexPoint p).continuousOn
    fun _ hy => simplexPoint_mem p hy).integrableOn_compact (isCompact_cornerSimplex n)

theorem simplexAverage_const [CompleteSpace E] (p : Fin (n + 1) → X) (c : E) :
    simplexAverage p (fun _ => c) = c := by
  rw [simplexAverage, setIntegral_const, volume_real_cornerSimplex, smul_smul,
    mul_inv_cancel₀ (by positivity), one_smul]

theorem simplexAverage_congr {p : Fin (n + 1) → X} {f g : X → E}
    (h : ∀ x ∈ convexHull ℝ (Set.range p), f x = g x) :
    simplexAverage p f = simplexAverage p g := by
  rw [simplexAverage, simplexAverage,
    setIntegral_congr_fun (isCompact_cornerSimplex n).measurableSet
      fun y hy => h _ (simplexPoint_mem p hy)]

theorem simplexAverage_add {p : Fin (n + 1) → X} {f g : X → E}
    (hf : ContinuousOn f (convexHull ℝ (Set.range p)))
    (hg : ContinuousOn g (convexHull ℝ (Set.range p))) :
    simplexAverage p (fun x => f x + g x) = simplexAverage p f + simplexAverage p g := by
  rw [simplexAverage, integral_add (integrableOn_comp_simplexPoint hf)
    (integrableOn_comp_simplexPoint hg), smul_add]
  rfl

theorem simplexAverage_smul (p : Fin (n + 1) → X) (c : ℝ) (f : X → E) :
    simplexAverage p (fun x => c • f x) = c • simplexAverage p f := by
  rw [simplexAverage, integral_smul, smul_comm]
  rfl

theorem simplexAverage_sum {κ : Type*} (s : Finset κ) {p : Fin (n + 1) → X} {f : κ → X → E}
    (hf : ∀ k ∈ s, ContinuousOn (f k) (convexHull ℝ (Set.range p))) :
    simplexAverage p (fun x => ∑ k ∈ s, f k x) = ∑ k ∈ s, simplexAverage p (f k) := by
  rw [simplexAverage, integral_finsetSum _ fun k hk => integrableOn_comp_simplexPoint (hf k hk),
    smul_sum]
  rfl

theorem simplexAverage_sub {p : Fin (n + 1) → X} {f g : X → E}
    (hf : ContinuousOn f (convexHull ℝ (Set.range p)))
    (hg : ContinuousOn g (convexHull ℝ (Set.range p))) :
    simplexAverage p (fun x => f x - g x) = simplexAverage p f - simplexAverage p g := by
  rw [simplexAverage, integral_sub (integrableOn_comp_simplexPoint hf)
    (integrableOn_comp_simplexPoint hg), smul_sub]
  rfl

/-- The average commutes with the continuous linear maps. -/
theorem simplexAverage_clm [CompleteSpace E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (L : E →L[ℝ] F) {p : Fin (n + 1) → X} {f : X → E}
    (hf : ContinuousOn f (convexHull ℝ (Set.range p))) :
    simplexAverage p (fun x => L (f x)) = L (simplexAverage p f) := by
  rw [simplexAverage, L.integral_comp_comm (integrableOn_comp_simplexPoint hf), simplexAverage,
    map_smul]

theorem simplexAverage_mono {p : Fin (n + 1) → X} {f g : X → ℝ}
    (hf : ContinuousOn f (convexHull ℝ (Set.range p)))
    (hg : ContinuousOn g (convexHull ℝ (Set.range p)))
    (h : ∀ x ∈ convexHull ℝ (Set.range p), f x ≤ g x) :
    simplexAverage p f ≤ simplexAverage p g :=
  smul_le_smul_of_nonneg_left (setIntegral_mono_on (integrableOn_comp_simplexPoint hf)
    (integrableOn_comp_simplexPoint hg) (isCompact_cornerSimplex n).measurableSet
    fun _ hy => h _ (simplexPoint_mem p hy)) (by positivity)

/-- **A continuous function that is not negative and has average zero is zero** on the simplex. -/
theorem eq_zero_of_simplexAverage_eq_zero {p : Fin (n + 1) → X} {f : X → ℝ}
    (hf : ContinuousOn f (convexHull ℝ (Set.range p)))
    (h0 : ∀ x ∈ convexHull ℝ (Set.range p), 0 ≤ f x) (h : simplexAverage p f = 0) {x : X}
    (hx : x ∈ convexHull ℝ (Set.range p)) : f x = 0 := by
  have hconv : Convex ℝ (cornerSimplex n) := by
    intro y hy z hz s t hs ht hst
    refine ⟨fun i => add_nonneg (mul_nonneg hs (hy.1 i)) (mul_nonneg ht (hz.1 i)), ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]
    nlinarith [mul_le_mul_of_nonneg_left hy.2 hs, mul_le_mul_of_nonneg_left hz.2 ht]
  have hclosed := (isCompact_cornerSimplex n).isClosed
  have hint : (interior (cornerSimplex n)).Nonempty := by
    rw [← Set.ne_empty_iff_nonempty]
    intro he
    have h1 := hconv.addHaar_frontier volume
    rw [frontier, he, Set.sdiff_empty, hclosed.closure_eq] at h1
    have h2 := volume_real_cornerSimplex n
    rw [Measure.real, h1, ENNReal.toReal_zero] at h2
    exact (inv_pos.2 (Nat.cast_pos.2 (Nat.factorial_pos n))).ne h2
  have h1 : ∫ y in cornerSimplex n, f (simplexPoint p y) = 0 :=
    (smul_eq_zero.1 h).resolve_left (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n))
  rw [setIntegral_eq_zero_iff_of_nonneg_ae ((ae_restrict_iff' hclosed.measurableSet).2
    (ae_of_all _ fun y hy => h0 _ (simplexPoint_mem p hy)))
    (integrableOn_comp_simplexPoint hf)] at h1
  have h2 := Measure.eqOn_of_ae_eq h1 (hf.comp (continuous_simplexPoint p).continuousOn
    fun _ hy => simplexPoint_mem p hy) continuousOn_const (by
      rw [hconv.closure_interior_eq_closure_of_nonempty_interior hint]; exact subset_closure)
  -- `x` is the image of a point of the corner simplex
  obtain ⟨w, hw, hw1, rfl⟩ : ∃ w : Fin (n + 1) → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
      ∑ i, w i • p i = x := by
    refine convexHull_min (t := {x | ∃ w : Fin (n + 1) → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
      ∑ i, w i • p i = x}) ?_ ?_ hx
    · rintro _ ⟨i, rfl⟩
      exact ⟨Pi.single i 1, fun j => by rw [Pi.single_apply]; split_ifs <;> norm_num, by simp,
        by simp [Pi.single_apply]⟩
    · rintro _ ⟨w, hw, hw1, rfl⟩ _ ⟨z, hz, hz1, rfl⟩ s t hs ht hst
      refine ⟨s • w + t • z, fun i => add_nonneg (mul_nonneg hs (hw i)) (mul_nonneg ht (hz i)),
        ?_, ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, hw1, hz1,
          mul_one, hst]
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, sum_add_distrib, mul_smul,
          smul_sum]
  have h3 : bary (fun i => w i.succ) = w := by
    funext i
    refine Fin.cases ?_ (fun i => rfl) i
    rw [Fin.sum_univ_succ] at hw1
    change 1 - ∑ i, w (Fin.succ i) = w 0
    linarith
  have h4 := h2 (mem_cornerSimplex_iff.2 (h3.symm ▸ hw) : (fun i => w i.succ) ∈ cornerSimplex n)
  change f (simplexPoint p fun i => w i.succ) = 0 at h4
  rwa [simplexPoint, h3] at h4

/-- **The average is the best constant approximation**, by Pythagoras' theorem. -/
theorem simplexAverage_norm_sub_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {p : Fin (n + 1) → X} {f : X → H}
    (hf : ContinuousOn f (convexHull ℝ (Set.range p))) (c : H) :
    simplexAverage p (fun x => ‖f x - c‖ ^ 2) =
      simplexAverage p (fun x => ‖f x - simplexAverage p f‖ ^ 2) +
        ‖simplexAverage p f - c‖ ^ 2 := by
  set m := simplexAverage p f
  let L : H →L[ℝ] ℝ := (2 : ℝ) • innerSL ℝ (m - c)
  have h1 : ∀ x, ‖f x - c‖ ^ 2 = ‖f x - m‖ ^ 2 + L (f x - m) + ‖m - c‖ ^ 2 := fun x => by
    have h2 := norm_add_sq_real (f x - m) (m - c)
    rw [sub_add_sub_cancel] at h2
    rw [h2, real_inner_comm]
    rfl
  have hfm : ContinuousOn (fun x => f x - m) (convexHull ℝ (Set.range p)) :=
    hf.sub continuousOn_const
  have h3 : simplexAverage p (fun x => f x - m) = 0 := by
    rw [simplexAverage_sub hf continuousOn_const, simplexAverage_const, sub_self]
  have hsq : ContinuousOn (fun x => ‖f x - m‖ ^ 2) (convexHull ℝ (Set.range p)) :=
    hfm.norm.pow 2
  have hL : ContinuousOn (fun x => L (f x - m)) (convexHull ℝ (Set.range p)) :=
    L.continuous.comp_continuousOn hfm
  simp only [h1]
  rw [simplexAverage_add (f := fun x => ‖f x - m‖ ^ 2 + L (f x - m)) (hsq.add hL)
    continuousOn_const, simplexAverage_add hsq hL, simplexAverage_clm L hfm, h3,
    map_zero, add_zero, simplexAverage_const]

/-- The average is at most the maximum. -/
theorem norm_simplexAverage_le {p : Fin (n + 1) → X} {f : X → E} {C : ℝ}
    (h : ∀ x ∈ convexHull ℝ (Set.range p), ‖f x‖ ≤ C) : ‖simplexAverage p f‖ ≤ C := by
  have h1 := norm_setIntegral_le_of_norm_le_const (μ := volume)
    (f := fun y => f (simplexPoint p y)) (isCompact_cornerSimplex n).measure_lt_top
    fun y hy => h _ (simplexPoint_mem p hy)
  rw [volume_real_cornerSimplex] at h1
  rw [simplexAverage, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc _ ≤ (n ! : ℝ) * (C * (n ! : ℝ)⁻¹) := by gcongr
    _ = C := by field_simp

omit [NormedSpace ℝ E] in
theorem simplexAverage_norm_add_sq_le {p : Fin (n + 1) → X} {f g : X → E}
    (hf : ContinuousOn f (convexHull ℝ (Set.range p)))
    (hg : ContinuousOn g (convexHull ℝ (Set.range p))) :
    simplexAverage p (fun x => ‖f x + g x‖ ^ 2) ≤
      2 * simplexAverage p (fun x => ‖f x‖ ^ 2) + 2 * simplexAverage p fun x => ‖g x‖ ^ 2 := by
  have h1 : ∀ {f : X → E}, ContinuousOn f (convexHull ℝ (Set.range p)) →
      ContinuousOn (fun x => (2 : ℝ) • ‖f x‖ ^ 2) (convexHull ℝ (Set.range p)) := fun hf =>
    (hf.norm.fun_pow 2).fun_const_smul 2
  refine (simplexAverage_mono ((hf.fun_add hg).norm.fun_pow 2) ((h1 hf).fun_add (h1 hg))
    fun x _ => ?_).trans_eq ?_
  · have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (f x) (g x)) 2
    simp only [smul_eq_mul]
    nlinarith [sq_nonneg (‖f x‖ - ‖g x‖)]
  · rw [simplexAverage_add (h1 hf) (h1 hg), simplexAverage_smul, simplexAverage_smul]
    simp only [smul_eq_mul]

theorem norm_simplexAverage_le_average (p : Fin (n + 1) → X) (f : X → E) :
    ‖simplexAverage p f‖ ≤ simplexAverage p fun x => ‖f x‖ := by
  rw [simplexAverage, norm_smul, Real.norm_of_nonneg (by positivity), simplexAverage, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)

/-- Jensen's inequality for the square of the norm. -/
theorem norm_simplexAverage_sq_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {p : Fin (n + 1) → X} {f : X → H}
    (hf : ContinuousOn f (convexHull ℝ (Set.range p))) :
    ‖simplexAverage p f‖ ^ 2 ≤ simplexAverage p fun x => ‖f x‖ ^ 2 := by
  have h := simplexAverage_norm_sub_sq hf 0
  simp only [sub_zero] at h
  rw [h, le_add_iff_nonneg_left, ← simplexAverage_const p (0 : ℝ)]
  exact simplexAverage_mono continuousOn_const ((hf.sub continuousOn_const).norm.pow 2)
    fun x _ => by positivity

/-- **The Cauchy-Schwarz inequality** for the averages. -/
theorem simplexAverage_mul_sq_le {p : Fin (n + 1) → X} {f g : X → ℝ}
    (hf : ContinuousOn f (convexHull ℝ (Set.range p)))
    (hg : ContinuousOn g (convexHull ℝ (Set.range p))) :
    simplexAverage p (fun x => f x * g x) ^ 2 ≤
      simplexAverage p (fun x => f x ^ 2) * simplexAverage p fun x => g x ^ 2 := by
  have h1 : ∀ t : ℝ, 0 ≤ simplexAverage p (fun x => f x ^ 2) * (t * t) +
      2 * simplexAverage p (fun x => f x * g x) * t + simplexAverage p fun x => g x ^ 2 :=
    fun t => by
      have h2 : ∀ x, (t * f x + g x) ^ 2 =
          (t * t) • f x ^ 2 + (2 * t) • (f x * g x) + g x ^ 2 := fun x => by
        simp only [smul_eq_mul]; ring
      have h3 := (hf.fun_pow 2).fun_const_smul (t * t)
      have h4 := (hf.fun_mul hg).fun_const_smul (2 * t)
      have h5 : 0 ≤ simplexAverage p fun x => (t * f x + g x) ^ 2 := by
        rw [← simplexAverage_const p (0 : ℝ)]
        exact simplexAverage_mono continuousOn_const
          (((continuousOn_const.fun_mul hf).fun_add hg).fun_pow 2) fun x _ => sq_nonneg _
      simp only [h2] at h5
      rw [simplexAverage_add (h3.fun_add h4) (hg.fun_pow 2), simplexAverage_add h3 h4,
        simplexAverage_smul, simplexAverage_smul] at h5
      simp only [smul_eq_mul] at h5
      linarith
  have h6 := discrim_le_zero h1
  rw [discrim] at h6
  linarith

/-- The covariance of two functions. -/
theorem simplexAverage_sub_mul_sub {p : Fin (n + 1) → X} {f g : X → ℝ}
    (hf : ContinuousOn f (convexHull ℝ (Set.range p)))
    (hg : ContinuousOn g (convexHull ℝ (Set.range p))) :
    simplexAverage p (fun x => (f x - simplexAverage p f) * (g x - simplexAverage p g)) =
      simplexAverage p (fun x => f x * g x) - simplexAverage p f * simplexAverage p g := by
  have h1 : ∀ x, (f x - simplexAverage p f) * (g x - simplexAverage p g) =
      f x * g x - (simplexAverage p g • f x + simplexAverage p f • g x) +
        simplexAverage p f * simplexAverage p g := fun x => by
    simp only [smul_eq_mul]; ring
  have h2 := hf.fun_const_smul (simplexAverage p g)
  have h3 := hg.fun_const_smul (simplexAverage p f)
  simp only [h1]
  rw [simplexAverage_add ((hf.fun_mul hg).fun_sub (h2.fun_add h3)) continuousOn_const,
    simplexAverage_sub (hf.fun_mul hg) (h2.fun_add h3), simplexAverage_add h2 h3,
    simplexAverage_smul, simplexAverage_smul, simplexAverage_const]
  simp only [smul_eq_mul]
  ring

/-- The average on a segment. -/
theorem simplexAverage_segment [CompleteSpace E] (p : Fin 2 → X) {f : X → E}
    (hf : ContinuousOn f (convexHull ℝ (Set.range p))) :
    simplexAverage p f = ∫ t in (0 : ℝ)..1, f (p 0 + t • (p 1 - p 0)) := by
  have h1 : ∀ (t : ℝ) (y : Fin 0 → ℝ),
      simplexPoint p (Fin.cons t y) = p 0 + t • (p 1 - p 0) := fun t y => by
    have h2 : bary (Fin.cons t y : Fin 1 → ℝ) 0 = 1 - t := by simp [bary]
    have h3 : bary (Fin.cons t y : Fin 1 → ℝ) 1 = t := rfl
    change ∑ i : Fin 2, bary (Fin.cons t y : Fin 1 → ℝ) i • p i = _
    rw [Fin.sum_univ_two, h2, h3]
    module
  have h2 := integral_cornerSimplex_succ (n := 0) (g := fun y => f (simplexPoint p y))
    (hf.comp (continuous_simplexPoint p).continuousOn fun _ hy => simplexPoint_mem p hy)
  refine (congrArg (fun z => (1 ! : ℝ) • z) h2).trans ?_
  simp only [h1, univ_eq_empty, sum_empty, sub_zero]
  rw [setIntegral_const, volume_real_cornerSimplex]
  simp

/-- The average does not depend on the order of the vertices. -/
theorem simplexAverage_comp_perm (p : Fin (n + 1) → X) (π : Equiv.Perm (Fin (n + 1)))
    (f : X → E) : simplexAverage (p ∘ π) f = simplexAverage p f := by
  have h : ∀ y, simplexPoint (p ∘ π) y = simplexPoint p (permCorner π.symm y) := fun y => by
    rw [simplexPoint, simplexPoint, bary_permCorner,
      ← Equiv.sum_comp π fun i => (bary y ∘ π.symm) i • p i]
    simp
  let e : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
    { toFun := permCorner π.symm
      invFun := permCorner π
      left_inv := permCorner_symm π.symm
      right_inv := permCorner_symm π
      measurable_toFun := by exact (measurePreserving_permCorner π.symm).measurable
      measurable_invFun := by exact (measurePreserving_permCorner π).measurable }
  have hemb : MeasurableEmbedding (permCorner π.symm) := e.measurableEmbedding
  have hpre : permCorner π.symm ⁻¹' cornerSimplex n = cornerSimplex n := by
    ext y
    rw [Set.mem_preimage, mem_cornerSimplex_iff, mem_cornerSimplex_iff, bary_permCorner]
    exact π.symm.forall_congr_right (q := fun i => 0 ≤ bary y i)
  have h1 := (measurePreserving_permCorner π.symm).setIntegral_preimage_emb hemb
    (fun y => f (simplexPoint p y)) (cornerSimplex n)
  rw [hpre] at h1
  simp only [simplexAverage, h, h1]

/-- Two enumerations of the same points differ by a permutation. -/
theorem exists_perm_of_range_eq {m : ℕ} {Y : Type*} {p q : Fin m → Y} (hp : p.Injective)
    (hq : q.Injective) (h : Set.range p = Set.range q) : ∃ π : Equiv.Perm (Fin m), q ∘ π = p := by
  refine ⟨((Equiv.ofInjective p hp).trans (Equiv.subtypeEquivRight fun x => by rw [h])).trans
    (Equiv.ofInjective q hq).symm, funext fun i => ?_⟩
  simp [Equiv.apply_ofInjective_symm hq]

/-- The average depends only on the set of the vertices. -/
theorem simplexAverage_eq_of_range_eq {p q : Fin (n + 1) → X} (hp : p.Injective)
    (hq : q.Injective) (h : Set.range p = Set.range q) (f : X → E) :
    simplexAverage p f = simplexAverage q f := by
  obtain ⟨π, rfl⟩ := exists_perm_of_range_eq hp hq h
  exact simplexAverage_comp_perm q π f

/-- The uniform probability on the simplex with vertices `p`. -/
noncomputable def simplexMeasure [MeasurableSpace X] (p : Fin (n + 1) → X) : Measure X :=
  (n ! : ENNReal) • (volume.restrict (cornerSimplex n)).map (simplexPoint p)

section Measure

variable [MeasurableSpace X] [BorelSpace X]

theorem ae_mem_map_simplexPoint (p : Fin (n + 1) → X) :
    ∀ᵐ x ∂(volume.restrict (cornerSimplex n)).map (simplexPoint p),
      x ∈ convexHull ℝ (Set.range p) :=
  (ae_map_iff (p := fun x => x ∈ convexHull ℝ (Set.range p))
    (continuous_simplexPoint p).aemeasurable
    ((Set.finite_range p).isCompact_convexHull ℝ).measurableSet).mpr
    ((ae_restrict_iff' (isCompact_cornerSimplex n).measurableSet).mpr
      (Filter.Eventually.of_forall fun _ hy => simplexPoint_mem p hy))

theorem ae_mem_simplexMeasure (p : Fin (n + 1) → X) :
    ∀ᵐ x ∂simplexMeasure p, x ∈ convexHull ℝ (Set.range p) :=
  Measure.ae_smul_measure (ae_mem_map_simplexPoint p) _

theorem isProbabilityMeasure_simplexMeasure (p : Fin (n + 1) → X) :
    IsProbabilityMeasure (simplexMeasure p) := by
  constructor
  have h := volume_real_cornerSimplex n
  have hS := (isCompact_cornerSimplex n).measure_lt_top (μ := volume)
  rw [Measure.real, ← ENNReal.toReal_natCast, ← ENNReal.toReal_inv,
    ENNReal.toReal_eq_toReal_iff' hS.ne (by simp [Nat.factorial_ne_zero])] at h
  rw [simplexMeasure, smul_apply, Measure.map_apply (continuous_simplexPoint p).measurable
    MeasurableSet.univ, Set.preimage_univ, Measure.restrict_apply_univ, h, smul_eq_mul]
  exact ENNReal.mul_inv_cancel (by simp [Nat.factorial_ne_zero]) (ENNReal.natCast_ne_top _)

theorem integral_simplexMeasure {p : Fin (n + 1) → X} {f : X → E}
    (hf : ContinuousOn f (convexHull ℝ (Set.range p))) :
    ∫ x, f x ∂simplexMeasure p = simplexAverage p f := by
  have hK := (Set.finite_range p).isCompact_convexHull ℝ
  have h := hf.aestronglyMeasurable_of_isCompact
    (μ := (volume.restrict (cornerSimplex n)).map (simplexPoint p)) hK hK.measurableSet
  rw [Measure.restrict_eq_self_of_ae_mem (ae_mem_map_simplexPoint p)] at h
  rw [simplexMeasure, integral_smul_measure,
    integral_map (continuous_simplexPoint p).aemeasurable h, simplexAverage]
  simp

end Measure

/-! ### Moments -/

/-- First moments: `n ! ∫ λ i = 1 / (n + 1)`. -/
theorem integral_bary (i : Fin (n + 1)) :
    (n ! : ℝ) * ∫ y in cornerSimplex n, bary y i = 1 / (n + 1) := by
  have h1 := integral_prod_bary_pow (Pi.single i 1 : Fin (n + 1) → ℕ)
  have h2 : ∀ y : Fin n → ℝ, ∏ j, bary y j ^ (Pi.single i 1 : Fin (n + 1) → ℕ) j = bary y i :=
    fun y => by
      rw [prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
      simp
  have h3 : ∏ j, (((Pi.single i 1 : Fin (n + 1) → ℕ) j)! : ℝ) = 1 :=
    prod_eq_one fun j _ => by rcases eq_or_ne j i with rfl | hj <;> simp [*]
  simp only [h2, h3, sum_pi_single', mem_univ, ite_true, Nat.factorial_succ] at h1
  rw [h1]
  have : (n ! : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

/-- **The average of an affine function** is its value in the barycentre. -/
theorem simplexAverage_affine [CompleteSpace E] (p : Fin (n + 1) → X)
    (g : X →ᵃ[ℝ] E) : simplexAverage p g = (1 / (n + 1 : ℝ)) • ∑ i, g (p i) := by
  have h1 : ∀ y, g (simplexPoint p y) = ∑ i, bary y i • g (p i) := fun y => by
    have h2 : ∀ x, g x = g.linear x + g 0 := fun x => congrFun g.decomp x
    rw [simplexPoint, h2, map_sum]
    simp only [map_smul, h2 (p _), smul_add, sum_add_distrib, ← sum_smul, sum_bary, one_smul]
  have h2 : ∀ i, IntegrableOn (fun y : Fin n → ℝ => bary y i • g (p i)) (cornerSimplex n) :=
    fun i => (((continuous_apply i).comp continuous_bary).smul
      continuous_const).continuousOn.integrableOn_compact (isCompact_cornerSimplex n)
  rw [simplexAverage]
  simp only [h1]
  rw [integral_finsetSum _ fun i _ => h2 i]
  simp only [integral_smul_const, smul_sum, smul_smul, integral_bary]

/-- Second moments: `n ! ∫ λ i λ j = (1 + δ) / ((n + 1) (n + 2))`. -/
theorem integral_bary_mul (i j : Fin (n + 1)) :
    (n ! : ℝ) * ∫ y in cornerSimplex n, bary y i * bary y j =
      (if i = j then 2 else 1) / ((n + 1) * (n + 2)) := by
  have hs : ∀ (g : Fin (n + 1) → ℝ) (i : Fin (n + 1)),
      ∏ m, g m ^ (Pi.single i 1 : Fin (n + 1) → ℕ) m = g i := fun g i => by
    rw [prod_eq_single i (fun m _ hm => by simp [hm]) (by simp)]
    simp
  have h1 := integral_prod_bary_pow (Pi.single i 1 + Pi.single j 1 : Fin (n + 1) → ℕ)
  have h3 : ∏ m, (((Pi.single i 1 + Pi.single j 1 : Fin (n + 1) → ℕ) m)! : ℝ) =
      if i = j then 2 else 1 := by
    split_ifs with hij
    · subst hij
      rw [prod_eq_single i (fun m _ hm => by simp [hm]) (by simp)]
      simp
    · refine prod_eq_one fun m _ => ?_
      rcases eq_or_ne m i with rfl | hi
      · simp [hij]
      · rcases eq_or_ne m j with rfl | hj <;> simp [*]
  simp only [Pi.add_apply, pow_add, prod_mul_distrib, hs, sum_add_distrib, sum_pi_single',
    mem_univ, ite_true] at h1 h3
  rw [h1, h3, show n + (1 + 1) = n + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
  have : (n ! : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-! ### The fundamental theorem of calculus along an edge -/

theorem simplexPoint_cons (p : Fin (n + 2) → X) (t : ℝ) (y : Fin n → ℝ) :
    simplexPoint p (Fin.cons t y) = simplexPoint (p ∘ Fin.succAbove 1) y + t • (p 1 - p 0) := by
  have h : ∀ i : Fin n, Fin.succAbove (1 : Fin (n + 2)) i.succ = i.succ.succ := fun i => by
    rw [← Fin.succ_zero_eq_one, Fin.succ_succAbove_succ, Fin.succAbove_zero]
  simp only [simplexPoint, bary, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Function.comp_apply, h, Fin.succ_zero_eq_one, Fin.one_succAbove_zero]
  module

theorem simplexPoint_cons_one_sub (p : Fin (n + 2) → X) (y : Fin n → ℝ) :
    simplexPoint p (Fin.cons (1 - ∑ i, y i) y) = simplexPoint (p ∘ Fin.succAbove 0) y := by
  simp only [simplexPoint, bary, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Function.comp_apply, Fin.succAbove_zero, Fin.succ_zero_eq_one]
  module

private theorem simplexAverage_fderiv_sub_aux [CompleteSpace E] {p : Fin (n + 2) → X} {f : X → E}
    {f' : X → X →L[ℝ] E}
    (hf : ∀ x ∈ convexHull ℝ (Set.range p),
      HasFDerivWithinAt f (f' x) (convexHull ℝ (Set.range p)) x)
    (hf' : ContinuousOn f' (convexHull ℝ (Set.range p))) :
    simplexAverage p (fun x => f' x (p 1 - p 0)) = ((n + 1 : ℕ) : ℝ) •
      (simplexAverage (p ∘ Fin.succAbove 0) f - simplexAverage (p ∘ Fin.succAbove 1) f) := by
  set K := convexHull ℝ (Set.range p) with hK
  have hfc : ContinuousOn f K := fun x hx => (hf x hx).continuousWithinAt
  have hsub : ∀ j : Fin (n + 2), convexHull ℝ (Set.range (p ∘ j.succAbove)) ⊆ K := fun j =>
    convexHull_mono (Set.range_comp_subset_range _ _)
  have hf'c : ContinuousOn (fun x => f' x (p 1 - p 0)) K := hf'.clm_apply continuousOn_const
  have hg : ContinuousOn (fun y => f' (simplexPoint p y) (p 1 - p 0)) (cornerSimplex (n + 1)) :=
    hf'c.comp (continuous_simplexPoint p).continuousOn fun _ hy => simplexPoint_mem p hy
  have key : ∀ y ∈ cornerSimplex n, ∫ t in (0 : ℝ)..(1 - ∑ i, y i),
      f' (simplexPoint p (Fin.cons t y)) (p 1 - p 0) =
      f (simplexPoint (p ∘ Fin.succAbove 0) y) - f (simplexPoint (p ∘ Fin.succAbove 1) y) := by
    intro y hy
    have hle : 0 ≤ 1 - ∑ i, y i := sub_nonneg.mpr hy.2
    have hmem : ∀ t ∈ Set.Icc 0 (1 - ∑ i, y i), simplexPoint p (Fin.cons t y) ∈ K := fun t ht =>
      simplexPoint_mem p (cons_mem_cornerSimplex_iff.mpr ⟨hy, ht⟩)
    have hline : ∀ t : ℝ,
        HasDerivAt (fun t : ℝ => simplexPoint p (Fin.cons t y)) (p 1 - p 0) t := fun t => by
      simp only [simplexPoint_cons]
      have h := ((hasDerivAt_id t).smul_const (p 1 - p 0)).const_add
        (simplexPoint (p ∘ Fin.succAbove 1) y)
      rw [one_smul] at h
      exact h
    have hcont : Continuous fun t : ℝ => simplexPoint p (Fin.cons t y) :=
      continuous_iff_continuousAt.mpr fun t => (hline t).continuousAt
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle
      (f := fun t => f (simplexPoint p (Fin.cons t y)))
      (f' := fun t => f' (simplexPoint p (Fin.cons t y)) (p 1 - p 0))
      (hfc.comp hcont.continuousOn hmem) (fun t ht => ?_) ?_
    · rw [h1, simplexPoint_cons_one_sub, simplexPoint_cons p 0, zero_smul, add_zero]
    · have h2 := (hf _ (hmem t (Set.Ioo_subset_Icc_self ht))).comp_hasDerivWithinAt t
        (hline t).hasDerivWithinAt hmem
      exact h2.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    · refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hle]
      exact hf'c.comp hcont.continuousOn hmem
  rw [simplexAverage, integral_cornerSimplex_succ hg,
    setIntegral_congr_fun (isCompact_cornerSimplex n).measurableSet key,
    integral_sub (integrableOn_comp_simplexPoint (hfc.mono (hsub 0)))
      (integrableOn_comp_simplexPoint (hfc.mono (hsub 1))), simplexAverage, simplexAverage,
    ← smul_sub, smul_smul, Nat.factorial_succ]
  push_cast
  rfl

/-- A permutation of the vertices permutes the vertices of the faces. -/
theorem exists_perm_comp_succAbove (π : Equiv.Perm (Fin (n + 2))) (j : Fin (n + 2)) :
    ∃ ρ : Equiv.Perm (Fin (n + 1)), π ∘ j.succAbove = (π j).succAbove ∘ ρ := by
  refine ⟨(finSuccAboveEquiv j).trans ((π.subtypeEquiv fun a => by simp).trans
    (finSuccAboveEquiv (π j)).symm), ?_⟩
  ext i
  have h : ∀ z : {x // x ≠ π j}, (π j).succAbove ((finSuccAboveEquiv (π j)).symm z) = z :=
    fun z => congrArg Subtype.val ((finSuccAboveEquiv (π j)).apply_symm_apply z)
  simp only [Function.comp_apply, Equiv.trans_apply, h]
  rfl

/-- **The fundamental theorem of calculus on a simplex.** -/
theorem simplexAverage_fderiv_sub [CompleteSpace E] {p : Fin (n + 2) → X} {f : X → E}
    {f' : X → X →L[ℝ] E}
    (hf : ∀ x ∈ convexHull ℝ (Set.range p),
      HasFDerivWithinAt f (f' x) (convexHull ℝ (Set.range p)) x)
    (hf' : ContinuousOn f' (convexHull ℝ (Set.range p))) (a b : Fin (n + 2)) :
    simplexAverage p (fun x => f' x (p a - p b)) = ((n + 1 : ℕ) : ℝ) •
      (simplexAverage (p ∘ b.succAbove) f - simplexAverage (p ∘ a.succAbove) f) := by
  rcases eq_or_ne a b with rfl | hab
  · simp [simplexAverage]
  obtain ⟨π, hπ0, hπ1⟩ : ∃ π : Equiv.Perm (Fin (n + 2)), π 0 = b ∧ π 1 = a := by
    refine ⟨Equiv.swap (Equiv.swap 0 b 1) a * Equiv.swap 0 b, ?_, ?_⟩
    · have h : b ≠ Equiv.swap 0 b 1 := fun h => by
        have h1 : Equiv.swap (0 : Fin (n + 2)) b 0 = Equiv.swap 0 b 1 := by
          rw [Equiv.swap_apply_left]; exact h
        exact zero_ne_one ((Equiv.swap 0 b).injective h1)
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h hab.symm]
    · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  have hr : Set.range (p ∘ π) = Set.range p := π.surjective.range_comp p
  have hface : ∀ j, simplexAverage ((p ∘ π) ∘ j.succAbove) f =
      simplexAverage (p ∘ (π j).succAbove) f := fun j => by
    obtain ⟨ρ, hρ⟩ := exists_perm_comp_succAbove π j
    rw [Function.comp_assoc, hρ, ← Function.comp_assoc, simplexAverage_comp_perm]
  have h := simplexAverage_fderiv_sub_aux (p := p ∘ π) (f := f) (f' := f') (by rwa [hr])
    (by rwa [hr])
  rw [hface, hface, simplexAverage_comp_perm] at h
  simpa only [Function.comp_apply, hπ0, hπ1] using h

end Average

end NumericalAnalysis
