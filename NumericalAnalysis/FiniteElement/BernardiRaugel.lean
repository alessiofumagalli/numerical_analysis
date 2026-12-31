/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FiniteElement.Bubble
public import NumericalAnalysis.MeasureTheory.TraceInequality

/-!
# The Bernardi-Raugel element

On a simplex the velocity is an affine field plus, for each face, a multiple of the bubble of the
face in a direction `ν i`. The degrees of freedom are the values at the vertices and the averages on
the faces of a component `ℓ i`, with `ℓ i (ν i) = 1`. In the applications both are the normal of the
face. The pressure is constant on each simplex.

## Main results

* `simplexAverage_faceBubble`, `simplexAverage_faceBubbleDeriv_sq`: average on the face and energy
  of the bubble of a face, exact formulas.
* `existsUnique_br`: **unisolvence**; `br_trace_eq`: conformity.
* `br_divergence`: **the average of the divergence is preserved** if the fluxes are.
* `brCorrection_energy_le`, `brCorrection_energy_le'`: the energy of the correction of the fluxes.
-/

@[expose] public section

open Finset
open scoped Nat

namespace NumericalAnalysis

variable {n : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-! ### The bubble of a face -/

/-- The bubble of the face opposite to `b i`: the product of the other coordinates. -/
noncomputable def faceBubble (b : AffineBasis (Fin (n + 2)) ℝ X) (i : Fin (n + 2)) (x : X) : ℝ :=
  ∏ j, b.coord (i.succAbove j) x

variable {b : AffineBasis (Fin (n + 2)) ℝ X}

theorem faceBubble_eq_zero {i k : Fin (n + 2)} (hik : k ≠ i) {x : X} (hx : b.coord k x = 0) :
    faceBubble b i x = 0 := by
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
  exact prod_eq_zero (mem_univ j) hx

theorem contDiff_faceBubble {m : WithTop ℕ∞} (b : AffineBasis (Fin (n + 2)) ℝ X)
    (i : Fin (n + 2)) : ContDiff ℝ m (faceBubble b i) := by
  have := b.finiteDimensional
  refine contDiff_prod fun j _ => ?_
  have h : (b.coord (i.succAbove j) : X → ℝ) = fun x =>
      (b.coord (i.succAbove j)).linear.toContinuousLinearMap x + b.coord (i.succAbove j) 0 :=
    (b.coord (i.succAbove j)).decomp
  rw [h]
  exact (ContinuousLinearMap.contDiff _).add contDiff_const

/-- The average on its face, in dimension `d = n + 1`. -/
theorem simplexAverage_faceBubble (b : AffineBasis (Fin (n + 2)) ℝ X) (i : Fin (n + 2)) :
    simplexAverage (b ∘ i.succAbove) (faceBubble b i) = n ! / (2 * n + 1)! := by
  have h1 : ∀ y, faceBubble b i (simplexPoint (b ∘ i.succAbove) y) = ∏ j, bary y j ^ 1 := fun y =>
    prod_congr rfl fun j _ => by
      rw [simplexPoint, affine_sum_smul _ (sum_bary y)]
      simp [b.coord_apply]
  simp only [simplexAverage, h1]
  rw [integral_prod_bary_pow fun _ => 1]
  simp only [Nat.factorial_one, Nat.cast_one, prod_const_one, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one]
  rw [show n + (n + 1) = 2 * n + 1 by ring, mul_one_div]

/-- The derivative of the bubble of a face in the direction `w`. -/
noncomputable def faceBubbleDeriv (b : AffineBasis (Fin (n + 2)) ℝ X) (i : Fin (n + 2)) (w x : X) :
    ℝ :=
  ∑ k, (b.coord (i.succAbove k)).linear w * ∏ j ∈ univ.erase k, b.coord (i.succAbove j) x

theorem hasLineDerivAt_faceBubble (i : Fin (n + 2)) (x w : X) :
    HasLineDerivAt ℝ (faceBubble b i) (faceBubbleDeriv b i w x) x w :=
  hasLineDerivAt_prod_coord b i.succAbove x w

/-- **The energy of the bubble of a face**, in dimension `d = n + 2`: it is the same for all the
faces. -/
theorem simplexAverage_faceBubbleDeriv_sq (b : AffineBasis (Fin (n + 3)) ℝ X) (i : Fin (n + 3))
    (w : X) : simplexAverage b (fun x => faceBubbleDeriv b i w x ^ 2) =
      (n + 2)! * 2 ^ n / (3 * n + 4)! * ∑ j, (b.coord j).linear w ^ 2 := by
  have := b.finiteDimensional
  have h1 : ∀ k l : Fin (n + 2), simplexAverage b (fun x =>
      (∏ j ∈ univ.erase k, b.coord (i.succAbove j) x) *
        ∏ j ∈ univ.erase l, b.coord (i.succAbove j) x) =
      (n + 2)! * 2 ^ n / (3 * n + 4)! * (1 + if k = l then 1 else 0) := fun k l => by
    have h2 : ∀ x, ∏ j, b.coord (i.succAbove j) x ^ eraseExponent k l j =
        ∏ j, b.coord j x ^ (i.insertNth 0 (eraseExponent k l) : Fin (n + 3) → ℕ) j := fun x => by
      rw [Fin.prod_univ_succAbove _ i]
      simp
    simp only [prod_erase_mul_prod_erase fun j => b.coord (i.succAbove j) _, h2]
    rw [simplexAverage_prod_coord, Fin.prod_univ_succAbove _ i, Fin.sum_univ_succAbove _ i]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Nat.factorial_zero,
      Nat.cast_one, one_mul, zero_add]
    rw [prod_factorial_eraseExponent, sum_eraseExponent,
      show n + 2 + 2 * (n + 1) = 3 * n + 4 by ring]
    ring
  have h := simplexAverage_sum_mul_sq
    (P := fun k x => ∏ j ∈ univ.erase k, b.coord (i.succAbove j) x)
    (fun k => continuous_finsetProd _ fun j _ =>
      (b.coord (i.succAbove j)).continuous_of_finiteDimensional) h1
    fun k => (b.coord (i.succAbove k)).linear w
  refine h.trans ?_
  have h3 := sum_coord_linear b w
  rw [Fin.sum_univ_succAbove _ i, add_comm] at h3
  rw [eq_neg_of_add_eq_zero_left h3, neg_sq, Fin.sum_univ_succAbove _ i]

/-! ### The element -/

/-- An affine field `g` plus the bubbles of the faces, with coefficients `e` and directions `ν`. -/
noncomputable def brField (b : AffineBasis (Fin (n + 2)) ℝ X) (ν : Fin (n + 2) → X)
    (g : X →ᵃ[ℝ] X) (e : Fin (n + 2) → ℝ) (x : X) : X :=
  g x + ∑ i, (e i * faceBubble b i x) • ν i

variable {ν : Fin (n + 2) → X} {ℓ : Fin (n + 2) → X →L[ℝ] ℝ}

theorem contDiff_brField {m : WithTop ℕ∞} (b : AffineBasis (Fin (n + 2)) ℝ X)
    (ν : Fin (n + 2) → X) (g : X →ᵃ[ℝ] X) (e : Fin (n + 2) → ℝ) :
    ContDiff ℝ m (brField b ν g e) := by
  have := b.finiteDimensional
  have h : (g : X → X) = fun x => g.linear.toContinuousLinearMap x + g 0 := g.decomp
  unfold brField
  rw [h]
  exact ((ContinuousLinearMap.contDiff _).add contDiff_const).add (ContDiff.sum fun i _ =>
    (contDiff_const.mul (contDiff_faceBubble b i)).smul contDiff_const)

/-- On a face only its bubble is not zero. -/
theorem brField_face (g : X →ᵃ[ℝ] X) (e : Fin (n + 2) → ℝ) {k : Fin (n + 2)} {x : X}
    (hx : b.coord k x = 0) : brField b ν g e x = g x + (e k * faceBubble b k x) • ν k := by
  rw [brField, sum_eq_single k (fun i _ hi => by
    rw [faceBubble_eq_zero (Ne.symm hi) hx, mul_zero, zero_smul]) (by simp)]

/-- In dimension `d ≥ 2` the bubbles of the faces are zero at the vertices. -/
theorem brField_vertex (b : AffineBasis (Fin (n + 3)) ℝ X) (ν : Fin (n + 3) → X) (g : X →ᵃ[ℝ] X)
    (e : Fin (n + 3) → ℝ) (k : Fin (n + 3)) : brField b ν g e (b k) = g (b k) := by
  rw [brField, sum_eq_zero, add_zero]
  intro i _
  obtain ⟨j, hj⟩ : ∃ j, j ∉ ({i, k} : Finset (Fin (n + 3))) := by
    by_contra! h
    have h1 : univ.card ≤ ({i, k} : Finset (Fin (n + 3))).card := card_le_card fun j _ => h j
    have h2 := h1.trans card_le_two
    rw [card_univ, Fintype.card_fin] at h2
    lia
  rw [mem_insert, mem_singleton, not_or] at hj
  rw [faceBubble_eq_zero hj.1 (b.coord_apply_ne hj.2), mul_zero, zero_smul]

/-- The flux on a face. -/
theorem simplexAverage_brField (g : X →ᵃ[ℝ] X) (e : Fin (n + 2) → ℝ) {k : Fin (n + 2)}
    (hℓ : ℓ k (ν k) = 1) :
    simplexAverage (b ∘ k.succAbove) (fun x => ℓ k (brField b ν g e x)) =
      simplexAverage (b ∘ k.succAbove) (fun x => ℓ k (g x)) + e k * (n ! / (2 * n + 1)!) := by
  have := b.finiteDimensional
  have h1 : ∀ x ∈ convexHull ℝ (Set.range (b ∘ k.succAbove)),
      ℓ k (brField b ν g e x) = ℓ k (g x) + e k • faceBubble b k x := fun x hx => by
    rw [brField_face g e (coord_eq_zero_of_mem_face b hx), map_add, map_smul, hℓ, smul_eq_mul,
      smul_eq_mul, mul_one]
  have h2 : Continuous fun x => ℓ k (g x) :=
    (ℓ k).continuous.comp g.continuous_of_finiteDimensional
  rw [simplexAverage_congr h1, simplexAverage_add h2.continuousOn
    ((contDiff_faceBubble (m := 0) b k).continuous.fun_const_smul (e k)).continuousOn,
    simplexAverage_smul, simplexAverage_faceBubble, smul_eq_mul]

/-- **Unisolvence of the Bernardi-Raugel element**, in dimension `d = n + 2`. -/
theorem existsUnique_br (b : AffineBasis (Fin (n + 3)) ℝ X) {ν : Fin (n + 3) → X}
    {ℓ : Fin (n + 3) → X →L[ℝ] ℝ} (hℓ : ∀ i, ℓ i (ν i) = 1) (c : Fin (n + 3) → X)
    (f : Fin (n + 3) → ℝ) :
    ∃! p : (X →ᵃ[ℝ] X) × (Fin (n + 3) → ℝ), (∀ i, brField b ν p.1 p.2 (b i) = c i) ∧
      ∀ i, simplexAverage (b ∘ i.succAbove) (fun x => ℓ i (brField b ν p.1 p.2 x)) = f i := by
  have h0 : ((n + 1)! / (2 * (n + 1) + 1)! : ℝ) ≠ 0 := by positivity
  simp only [brField_vertex, simplexAverage_brField _ _ (hℓ _)]
  refine ⟨(vertexAffine b c, fun i => (f i - simplexAverage (b ∘ i.succAbove)
    (fun x => ℓ i (vertexAffine b c x))) / ((n + 1)! / (2 * (n + 1) + 1)!)),
    ⟨vertexAffine_vertex b c, fun i => by rw [div_mul_cancel₀ _ h0, add_sub_cancel]⟩, ?_⟩
  rintro ⟨g, e⟩ ⟨hg, he⟩
  have h1 : g = vertexAffine b c := affine_ext b fun i => by rw [hg, vertexAffine_vertex]
  subst h1
  refine Prod.ext rfl (funext fun i => ?_)
  rw [eq_div_iff h0, ← he i, add_sub_cancel_left]

/-- **Conformity**: on a common face, opposite to the vertex `k`, the field depends only on the
values at the vertices of the face and on the flux. -/
theorem br_trace_eq {b b' : AffineBasis (Fin (n + 3)) ℝ X} {ν ν' : Fin (n + 3) → X}
    {ℓ ℓ' : Fin (n + 3) → X →L[ℝ] ℝ} {k : Fin (n + 3)} (hb : ∀ i, i ≠ k → b' i = b i)
    (hν : ν' k = ν k) (hℓ' : ℓ' k = ℓ k) (hℓ : ℓ k (ν k) = 1) {g g' : X →ᵃ[ℝ] X}
    {e e' : Fin (n + 3) → ℝ}
    (hg : ∀ i, i ≠ k → brField b' ν' g' e' (b i) = brField b ν g e (b i))
    (hf : simplexAverage (b' ∘ k.succAbove) (fun x => ℓ' k (brField b' ν' g' e' x)) =
      simplexAverage (b ∘ k.succAbove) (fun x => ℓ k (brField b ν g e x))) {y : X}
    (hy : b.coord k y = 0) : brField b' ν' g' e' y = brField b ν g e y := by
  have h0 : ((n + 1)! / (2 * (n + 1) + 1)! : ℝ) ≠ 0 := by positivity
  have hc : ∀ {y}, b.coord k y = 0 → ∀ i, b'.coord i y = b.coord i y :=
    fun hy => coord_eq_of_common_face hb hy
  have h1 : ∀ {y}, b.coord k y = 0 → g' y = g y := fun {y} hy => by
    rw [affine_apply_eq_sum b' g', affine_apply_eq_sum b g]
    refine sum_congr rfl fun i _ => ?_
    rw [hc hy i]
    rcases eq_or_ne i k with rfl | hi
    · rw [hy, zero_smul, zero_smul]
    · have h2 := hg i hi
      rw [brField_vertex b, ← hb i hi, brField_vertex b'] at h2
      rw [h2, hb i hi]
  have h2 : b' ∘ k.succAbove = b ∘ k.succAbove := funext fun j => hb _ (Fin.succAbove_ne k j)
  rw [simplexAverage_brField g' e' (by rw [hν, hℓ', hℓ]), simplexAverage_brField g e hℓ, h2, hℓ',
    simplexAverage_congr (g := fun x => ℓ k (g x)) fun x hx => by
      rw [h1 (coord_eq_zero_of_mem_face b hx)]] at hf
  have h3 : e' k = e k := mul_right_cancel₀ h0 (add_left_cancel hf)
  have h4 : faceBubble b' k y = faceBubble b k y := prod_congr rfl fun j _ => hc hy _
  rw [brField_face g' e' (by rw [hc hy, hy]), brField_face g e hy, h1 hy, h3, h4, hν]

/-! ### The divergence -/

/-- Two fields with the same fluxes have the same average of the divergence. -/
theorem simplexAverage_trace_eq_of_flux_eq {v w : X → X} {v' w' : X → X →L[ℝ] X}
    (hv : ∀ x ∈ convexHull ℝ (Set.range b),
      HasFDerivWithinAt v (v' x) (convexHull ℝ (Set.range b)) x)
    (hv' : ContinuousOn v' (convexHull ℝ (Set.range b)))
    (hw : ∀ x ∈ convexHull ℝ (Set.range b),
      HasFDerivWithinAt w (w' x) (convexHull ℝ (Set.range b)) x)
    (hw' : ContinuousOn w' (convexHull ℝ (Set.range b)))
    (h : ∀ i, simplexAverage (b ∘ i.succAbove) (fun x => ℓ i (v x)) =
      simplexAverage (b ∘ i.succAbove) (fun x => ℓ i (w x)))
    {s : Fin (n + 2) → ℝ} (hs : ∀ i x, (b.coord i).linear x = s i * ℓ i x) :
    simplexAverage b (fun x => LinearMap.trace ℝ X (v' x)) =
      simplexAverage b (fun x => LinearMap.trace ℝ X (w' x)) := by
  rw [simplexAverage_trace_fderiv b hv hv', simplexAverage_trace_fderiv b hw hw']
  congr 1
  refine sum_congr rfl fun i _ => ?_
  have h1 : ∀ u : X → X, simplexAverage (b ∘ i.succAbove) (fun x => -(b.coord i).linear (u x)) =
      -s i * simplexAverage (b ∘ i.succAbove) (fun x => ℓ i (u x)) := fun u => by
    rw [← smul_eq_mul, ← simplexAverage_smul]
    simp only [hs, smul_eq_mul, neg_mul]
  rw [h1, h1, h i]

/-- **Commuting property**: a field of the element with the fluxes of `u` has the same average of
the divergence. The components `ℓ i` are multiples of the derivatives of the coordinates, that is
normal to the faces. -/
theorem br_divergence {u : X → X} {u' : X → X →L[ℝ] X} (hu : ∀ x ∈ convexHull ℝ (Set.range b),
      HasFDerivWithinAt u (u' x) (convexHull ℝ (Set.range b)) x)
    (hu' : ContinuousOn u' (convexHull ℝ (Set.range b))) {g : X →ᵃ[ℝ] X} {e : Fin (n + 2) → ℝ}
    (h : ∀ i, simplexAverage (b ∘ i.succAbove) (fun x => ℓ i (brField b ν g e x)) =
      simplexAverage (b ∘ i.succAbove) (fun x => ℓ i (u x)))
    {s : Fin (n + 2) → ℝ} (hs : ∀ i x, (b.coord i).linear x = s i * ℓ i x) :
    simplexAverage b (fun x => LinearMap.trace ℝ X (fderiv ℝ (brField b ν g e) x)) =
      simplexAverage b (fun x => LinearMap.trace ℝ X (u' x)) :=
  simplexAverage_trace_eq_of_flux_eq
    (fun x _ => ((contDiff_brField (m := 1) b ν g e).differentiable one_ne_zero
      x).hasFDerivAt.hasFDerivWithinAt)
    ((contDiff_brField (m := 1) b ν g e).continuous_fderiv one_ne_zero).continuousOn hu hu' h hs

/-! ### The energy of the correction -/

theorem hasLineDerivAt_brField_zero (e : Fin (n + 2) → ℝ) (x w : X) :
    HasLineDerivAt ℝ (brField b ν 0 e) (∑ i, (e i * faceBubbleDeriv b i w x) • ν i) x w := by
  have h : HasDerivAt (fun t : ℝ => ∑ i, (e i * faceBubble b i (x + t • w)) • ν i)
      (∑ i, (e i * faceBubbleDeriv b i w x) • ν i) 0 := HasDerivAt.fun_sum fun i _ =>
    (HasDerivAt.const_mul (e i) (hasLineDerivAt_faceBubble (b := b) i x w)).smul_const (ν i)
  have h1 : ∀ x, brField b ν 0 e x = ∑ i, (e i * faceBubble b i x) • ν i := fun x => by
    simp [brField]
  simpa only [HasLineDerivAt, h1] using h

variable {V κ : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fintype κ]

/-- The energy of the combinations of the bubbles of the faces. -/
theorem brField_energy_le (b : AffineBasis (Fin (n + 3)) ℝ V) (o : OrthonormalBasis κ ℝ V)
    {ν : Fin (n + 3) → V} (hν : ∀ i, ‖ν i‖ ≤ 1) (e : Fin (n + 3) → ℝ) :
    ∑ k, simplexAverage b (fun x => ‖lineDeriv ℝ (brField b ν 0 e) x (o k)‖ ^ 2) ≤
      (n + 3) * ((n + 2)! * 2 ^ n / (3 * n + 4)!) *
        (∑ k, ∑ j, (b.coord j).linear (o k) ^ 2) * ∑ i, e i ^ 2 := by
  have := b.finiteDimensional
  have hD : ∀ i w, Continuous (faceBubbleDeriv b i w) := fun i w =>
    continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_finsetProd _ fun j _ =>
      (b.coord (i.succAbove j)).continuous_of_finiteDimensional)
  rw [mul_assoc, sum_mul, mul_sum]
  refine sum_le_sum fun k _ => ?_
  have h1 : ∀ x, ‖lineDeriv ℝ (brField b ν 0 e) x (o k)‖ ^ 2 ≤
      ∑ i, ((n + 3) * e i ^ 2) • faceBubbleDeriv b i (o k) x ^ 2 := fun x => by
    rw [(hasLineDerivAt_brField_zero e x (o k)).lineDeriv]
    have h2 : ‖∑ i, (e i * faceBubbleDeriv b i (o k) x) • ν i‖ ≤
        ∑ i, |e i * faceBubbleDeriv b i (o k) x| := (norm_sum_le _ _).trans <|
      sum_le_sum fun i _ => by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) (hν i)
    refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans (sq_sum_le_card_mul_sum_sq.trans_eq ?_)
    rw [card_univ, Fintype.card_fin, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [sq_abs, smul_eq_mul]
    push_cast
    ring
  have h3 : ∀ i, Continuous fun x => ((n + 3) * e i ^ 2) • faceBubbleDeriv b i (o k) x ^ 2 :=
    fun i => ((hD i (o k)).fun_pow 2).fun_const_smul _
  have h4 : Continuous fun x => ‖lineDeriv ℝ (brField b ν 0 e) x (o k)‖ ^ 2 := by
    simp only [(hasLineDerivAt_brField_zero e _ (o k)).lineDeriv]
    exact (continuous_finsetSum _ fun i _ =>
      (continuous_const.mul (hD i (o k))).smul continuous_const).norm.pow 2
  refine (simplexAverage_mono h4.continuousOn (continuous_finsetSum _ fun i _ => h3 i).continuousOn
    fun x _ => h1 x).trans_eq ?_
  rw [simplexAverage_sum univ fun i _ => (h3 i).continuousOn]
  simp only [simplexAverage_smul, simplexAverage_faceBubbleDeriv_sq]
  simp only [smul_eq_mul]
  rw [← sum_mul, ← mul_sum]
  ring

/-- The correction of the fluxes of `u`, in dimension `d = n + 1`. -/
noncomputable def brCorrection (b : AffineBasis (Fin (n + 2)) ℝ X) (ν : Fin (n + 2) → X)
    (ℓ : Fin (n + 2) → X →L[ℝ] ℝ) (u : X → X) : X → X :=
  brField b ν 0 fun i => (2 * n + 1)! / n ! * simplexAverage (b ∘ i.succAbove) fun x => ℓ i (u x)

/-- **The correction has the fluxes of `u`.** -/
theorem simplexAverage_brCorrection (u : X → X) {i : Fin (n + 2)} (hℓ : ℓ i (ν i) = 1) :
    simplexAverage (b ∘ i.succAbove) (fun x => ℓ i (brCorrection b ν ℓ u x)) =
      simplexAverage (b ∘ i.succAbove) fun x => ℓ i (u x) := by
  have h1 : (n ! : ℝ) ≠ 0 := by positivity
  have h2 : ((2 * n + 1)! : ℝ) ≠ 0 := by positivity
  rw [brCorrection, simplexAverage_brField _ _ hℓ]
  simp only [FunLike.coe_zero, Pi.zero_apply, map_zero, simplexAverage_const, zero_add]
  field_simp

/-- The constant of the Bernardi-Raugel element in dimension `d = n + 2`:
`2 ^ (d - 2) (d + 1) d! (2 d - 1)!² / ((3 d - 2)! (d - 1)!²)`. -/
noncomputable def brConstant (n : ℕ) : ℝ :=
  (n + 3) * ((n + 2)! * 2 ^ n / (3 * n + 4)!) * ((2 * (n + 1) + 1)! / (n + 1)!) ^ 2

/-- **Energy of the correction of the fluxes.** -/
theorem brCorrection_energy_le (b : AffineBasis (Fin (n + 3)) ℝ V) (o : OrthonormalBasis κ ℝ V)
    {ν : Fin (n + 3) → V} (hν : ∀ i, ‖ν i‖ ≤ 1) {ℓ : Fin (n + 3) → V →L[ℝ] ℝ}
    (hℓ : ∀ i, ‖ℓ i‖ ≤ 1) {u : V → V} (hu : ContinuousOn u (convexHull ℝ (Set.range b))) :
    ∑ k, simplexAverage b (fun x => ‖lineDeriv ℝ (brCorrection b ν ℓ u) x (o k)‖ ^ 2) ≤
      brConstant n * (∑ k, ∑ j, (b.coord j).linear (o k) ^ 2) *
        ∑ i : Fin (n + 3), simplexAverage (b ∘ i.succAbove) fun x => ‖u x‖ ^ 2 := by
  refine (brField_energy_le b o hν _).trans ?_
  have h1 : ∀ i : Fin (n + 3), simplexAverage (b ∘ i.succAbove) (fun x => ℓ i (u x)) ^ 2 ≤
      simplexAverage (b ∘ i.succAbove) fun x => ‖u x‖ ^ 2 := fun i => by
    have h2 : ContinuousOn u (convexHull ℝ (Set.range (b ∘ i.succAbove))) :=
      hu.mono (convexHull_mono (Set.range_comp_subset_range _ _))
    have h3 : ContinuousOn (fun x => ℓ i (u x)) (convexHull ℝ (Set.range (b ∘ i.succAbove))) :=
      (ℓ i).continuous.comp_continuousOn h2
    have h4 := norm_simplexAverage_sq_le h3
    rw [Real.norm_eq_abs, sq_abs] at h4
    refine h4.trans (simplexAverage_mono (h3.norm.pow 2) (h2.norm.pow 2) fun x _ => ?_)
    exact pow_le_pow_left₀ (norm_nonneg _) (((ℓ i).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (hℓ i))) 2
  have h2 : ∑ i : Fin (n + 3), ((2 * (n + 1) + 1)! / (n + 1)! *
      simplexAverage (b ∘ i.succAbove) (fun x => ℓ i (u x)) : ℝ) ^ 2 ≤
      ((2 * (n + 1) + 1)! / (n + 1)!) ^ 2 *
        ∑ i : Fin (n + 3), simplexAverage (b ∘ i.succAbove) fun x => ‖u x‖ ^ 2 := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (h1 i) (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left h2 (mul_nonneg (by positivity)
    (sum_nonneg fun k _ => sum_nonneg fun j _ => sq_nonneg _))).trans_eq ?_
  rw [brConstant]
  ring

/-- **Energy of the correction of the fluxes**, with the norms on the simplex: `h` bounds the
lengths of the edges. -/
theorem brCorrection_energy_le' (b : AffineBasis (Fin (n + 3)) ℝ V) (o : OrthonormalBasis κ ℝ V)
    {ν : Fin (n + 3) → V} (hν : ∀ i, ‖ν i‖ ≤ 1) {ℓ : Fin (n + 3) → V →L[ℝ] ℝ}
    (hℓ : ∀ i, ‖ℓ i‖ ≤ 1) {u : V → V} {u' : V → V →L[ℝ] V}
    (hu : ∀ x ∈ convexHull ℝ (Set.range b),
      HasFDerivWithinAt u (u' x) (convexHull ℝ (Set.range b)) x)
    (hu' : ContinuousOn u' (convexHull ℝ (Set.range b))) {h : ℝ}
    (hh : ∀ i j, ‖b j - b i‖ ≤ h) :
    ∑ k, simplexAverage b (fun x => ‖lineDeriv ℝ (brCorrection b ν ℓ u) x (o k)‖ ^ 2) ≤
      brConstant n * (∑ k, ∑ j, (b.coord j).linear (o k) ^ 2) * ((n + 3) *
        ((1 + 1 / (n + 2 : ℝ)) * simplexAverage b (fun x => ‖u x‖ ^ 2) +
          h ^ 2 / (n + 2) * simplexAverage b fun x => ‖u' x‖ ^ 2)) := by
  refine (brCorrection_energy_le b o hν hℓ fun x hx => (hu x hx).continuousWithinAt).trans
    (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by unfold brConstant; positivity)
      (sum_nonneg fun k _ => sum_nonneg fun j _ => sq_nonneg _)))
  refine (sum_le_sum fun i _ => simplexAverage_face_norm_sq_le' b i hu hu' (hh i)).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

end NumericalAnalysis
