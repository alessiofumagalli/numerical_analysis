/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Approximation.Spline

/-!
# Interpolation with cubic splines

The nodes are `x 0 < x 1 < ⋯ < x n`, and the knots are the interior nodes.

## Main results

* `IsSpline.integral_sq_eq`: theorem of Holladay. Among the functions with the same values at the
  nodes the spline has the smallest `∫ (g'') ^ 2`, with the natural conditions or with given
  derivatives at the endpoints, and it is the only one (`IsSpline.eqOn_of_integral_sq_le`).
* `existsUnique_cubicSpline`: the interpolating spline exists and is unique, with the first or the
  second derivative given at each endpoint.
-/

@[expose] public section

open Finset MeasureTheory Polynomial Set

namespace NumericalAnalysis

/-- The nodes `x 1, …, x (n - 1)`. -/
noncomputable def interiorKnots (x : ℕ → ℝ) (n : ℕ) : Finset ℝ := (Finset.Ioo 0 n).image x

variable {x : ℕ → ℝ} {n : ℕ} {s : ℝ → ℝ}

theorem nodes_lt (hx : ∀ i < n, x i < x (i + 1)) {i j : ℕ} (hij : i < j) (hj : j ≤ n) :
    x i < x j := by
  induction j, hij using Nat.le_induction with
  | base => exact hx i (by omega)
  | succ j _ ih => exact (ih (by omega)).trans (hx j (by omega))

theorem nodes_le (hx : ∀ i < n, x i < x (i + 1)) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) :
    x i ≤ x j := by
  rcases hij.eq_or_lt with rfl | h
  exacts [le_rfl, (nodes_lt hx h hj).le]

theorem card_interiorKnots (hx : ∀ i < n, x i < x (i + 1)) : #(interiorKnots x n) = n - 1 := by
  rw [interiorKnots, card_image_of_injOn, Nat.card_Ioo, Nat.sub_zero]
  intro i hi j hj hij
  rcases lt_trichotomy i j with h | h | h
  · exact absurd hij (nodes_lt hx h (Finset.mem_Ioo.mp hj).2.le).ne
  · exact h
  · exact absurd hij (nodes_lt hx h (Finset.mem_Ioo.mp hi).2.le).ne'

/-- Between two nodes the spline, its derivative and its second derivative are those of a
polynomial. -/
theorem IsSpline.exists_piece (hs : IsSpline 2 (interiorKnots x n) s)
    (hx : ∀ i < n, x i < x (i + 1)) {i : ℕ} (hi : i < n) : ∃ p : ℝ[X], p.natDegree ≤ 3 ∧
      ∀ j ≤ 2, ∀ t ∈ Icc (x i) (x (i + 1)), iteratedDeriv j s t = (derivative^[j] p).eval t := by
  obtain ⟨p, hp, h⟩ := hs.exists_eval (Icc (x i) (x (i + 1))) ordConnected_Icc fun t ht hti => by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
    rw [interior_Icc] at hti
    rcases Nat.lt_or_ge i j with h | h
    · exact hti.2.not_ge (nodes_le hx h (Finset.mem_Ioo.mp hj).2.le)
    · exact hti.1.not_ge (nodes_le hx h hi.le)
  exact ⟨p, hp, fun j hj t ht => iteratedDeriv_eq_eval hs.contDiff hj (hx i hi) h ht⟩

/-- **Orthogonality**: the second derivative of a cubic spline is orthogonal to the one of every
function `e` which vanishes at the nodes, up to the terms at the endpoints. -/
theorem IsSpline.integral_mul_eq (hs : IsSpline 2 (interiorKnots x n) s)
    (hx : ∀ i < n, x i < x (i + 1)) {e e' e'' : ℝ → ℝ}
    (he : ∀ t ∈ Icc (x 0) (x n), HasDerivWithinAt e (e' t) (Icc (x 0) (x n)) t)
    (he' : ∀ t ∈ Icc (x 0) (x n), HasDerivWithinAt e' (e'' t) (Icc (x 0) (x n)) t)
    (hc : ContinuousOn e'' (Icc (x 0) (x n))) (h0 : ∀ i ≤ n, e (x i) = 0) :
    ∫ t in x 0..x n, iteratedDeriv 2 s t * e'' t =
      iteratedDeriv 2 s (x n) * e' (x n) - iteratedDeriv 2 s (x 0) * e' (x 0) := by
  have hσ : Continuous (iteratedDeriv 2 s) := hs.contDiff.continuous_iteratedDeriv 2 le_rfl
  have hsub : ∀ i < n, Icc (x i) (x (i + 1)) ⊆ Icc (x 0) (x n) := fun i hi =>
    Icc_subset_Icc (nodes_le hx (Nat.zero_le i) hi.le) (nodes_le hx hi le_rfl)
  have hpiece : ∀ i < n, ∫ t in x i..x (i + 1), iteratedDeriv 2 s t * e'' t =
      iteratedDeriv 2 s (x (i + 1)) * e' (x (i + 1)) - iteratedDeriv 2 s (x i) * e' (x i) := by
    intro i hi
    have hab := (hx i hi).le
    obtain ⟨p, hp, h⟩ := hs.exists_piece hx hi
    obtain ⟨c, hcp⟩ : ∃ c, derivative^[3] p = C c := by
      have h1 := natDegree_iterate_derivative p 3
      obtain ⟨c, hc⟩ := natDegree_eq_zero.mp (by omega : (derivative^[3] p).natDegree = 0)
      exact ⟨c, hc.symm⟩
    have hu : uIcc (x i) (x (i + 1)) = Icc (x i) (x (i + 1)) := uIcc_of_le hab
    have hint : ∀ {φ : ℝ → ℝ}, ContinuousOn φ (Icc (x 0) (x n)) →
        IntervalIntegrable φ volume (x i) (x (i + 1)) := fun hφ =>
      (hu ▸ hφ.mono (hsub i hi)).intervalIntegrable
    have h1 : ∫ t in x i..x (i + 1), iteratedDeriv 2 s t * e'' t =
        ∫ t in x i..x (i + 1), (derivative^[2] p).eval t * e'' t :=
      intervalIntegral.integral_congr fun t ht => by
        rw [hu] at ht
        rw [h 2 le_rfl t ht]
    have h2 : ∫ t in x i..x (i + 1), e' t = e (x (i + 1)) - e (x i) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
        (fun t ht => ((he t (hsub i hi ht)).continuousWithinAt).mono (hsub i hi))
        (fun t ht => ((he t (hsub i hi (Ioo_subset_Icc_self ht))).mono (hsub i hi)).hasDerivAt
          (Icc_mem_nhds ht.1 ht.2))
        (hint fun t ht => (he' t ht).continuousWithinAt)
    rw [h1, intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
      (u' := fun t => (derivative^[3] p).eval t) (v := e')
      (fun t _ => by
        rw [Function.iterate_succ_apply']
        exact (Polynomial.hasDerivAt _ t).hasDerivWithinAt)
      (fun t ht => by
        rw [hu] at ht ⊢
        exact (he' t (hsub i hi ht)).mono (hsub i hi))
      ((Polynomial.continuous _).intervalIntegrable _ _) (hint hc),
      h 2 le_rfl _ (right_mem_Icc.mpr hab), h 2 le_rfl _ (left_mem_Icc.mpr hab)]
    simp only [hcp, eval_C, intervalIntegral.integral_const_mul, h2, h0 i hi.le, h0 (i + 1) hi,
      sub_zero, mul_zero]
  rw [← intervalIntegral.sum_integral_adjacent_intervals fun i hi => ?_]
  · rw [Finset.sum_congr rfl fun i hi => hpiece i (Finset.mem_range.mp hi)]
    exact Finset.sum_range_sub (fun i => iteratedDeriv 2 s (x i) * e' (x i)) n
  · refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (hx i hi).le]
    exact hσ.continuousOn.mul (hc.mono (hsub i hi))

/-- **Theorem of Holladay**: if `g` has the values of the spline at the nodes, and if the spline
satisfies the natural condition or `g` has its derivative at each endpoint, the energy of `g` is the
one of the spline plus the one of the difference. -/
theorem IsSpline.integral_sq_eq (hs : IsSpline 2 (interiorKnots x n) s)
    (hx : ∀ i < n, x i < x (i + 1)) {g g' g'' : ℝ → ℝ}
    (hg : ∀ t ∈ Icc (x 0) (x n), HasDerivWithinAt g (g' t) (Icc (x 0) (x n)) t)
    (hg' : ∀ t ∈ Icc (x 0) (x n), HasDerivWithinAt g' (g'' t) (Icc (x 0) (x n)) t)
    (hc : ContinuousOn g'' (Icc (x 0) (x n))) (h0 : ∀ i ≤ n, g (x i) = s (x i))
    (ha : iteratedDeriv 2 s (x 0) = 0 ∨ g' (x 0) = deriv s (x 0))
    (hb : iteratedDeriv 2 s (x n) = 0 ∨ g' (x n) = deriv s (x n)) :
    ∫ t in x 0..x n, g'' t ^ 2 = (∫ t in x 0..x n, iteratedDeriv 2 s t ^ 2) +
      ∫ t in x 0..x n, (g'' t - iteratedDeriv 2 s t) ^ 2 := by
  have hσ : Continuous (iteratedDeriv 2 s) := hs.contDiff.continuous_iteratedDeriv 2 le_rfl
  have hd : ∀ t, HasDerivAt s (deriv s t) t := fun t => by
    simpa using hasDerivAt_iteratedDeriv (j := 0) hs.contDiff two_pos t
  have hd' : ∀ t, HasDerivAt (deriv s) (iteratedDeriv 2 s t) t := fun t => by
    simpa using hasDerivAt_iteratedDeriv (j := 1) hs.contDiff one_lt_two t
  have h1 := hs.integral_mul_eq hx (e := fun t => g t - s t) (e' := fun t => g' t - deriv s t)
    (e'' := fun t => g'' t - iteratedDeriv 2 s t)
    (fun t ht => (hg t ht).sub (hd t).hasDerivWithinAt)
    (fun t ht => (hg' t ht).sub (hd' t).hasDerivWithinAt) (hc.sub hσ.continuousOn)
    fun i hi => sub_eq_zero.mpr (h0 i hi)
  have h2 : ∫ t in x 0..x n, iteratedDeriv 2 s t * (g'' t - iteratedDeriv 2 s t) = 0 := by
    rw [h1]
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb]
  have hu : uIcc (x 0) (x n) = Icc (x 0) (x n) := uIcc_of_le (nodes_le hx (Nat.zero_le n) le_rfl)
  have hint : ∀ {φ : ℝ → ℝ}, ContinuousOn φ (Icc (x 0) (x n)) →
      IntervalIntegrable φ volume (x 0) (x n) := fun hφ => (hu ▸ hφ).intervalIntegrable
  have h3 : ∀ t, g'' t ^ 2 = iteratedDeriv 2 s t ^ 2 + (g'' t - iteratedDeriv 2 s t) ^ 2 +
      2 * (iteratedDeriv 2 s t * (g'' t - iteratedDeriv 2 s t)) := fun t => by ring
  have i1 := hint (φ := fun t => iteratedDeriv 2 s t ^ 2) (hσ.continuousOn.pow 2)
  have i2 := hint (φ := fun t => (g'' t - iteratedDeriv 2 s t) ^ 2)
    ((hc.sub hσ.continuousOn).pow 2)
  have i3 := hint (φ := fun t => iteratedDeriv 2 s t * (g'' t - iteratedDeriv 2 s t))
    (hσ.continuousOn.mul (hc.sub hσ.continuousOn))
  simp only [h3]
  rw [intervalIntegral.integral_add (i1.add i2) (i3.const_mul 2),
    intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul, h2, mul_zero,
    add_zero]

/-- The spline has the smallest energy. -/
theorem IsSpline.integral_sq_le (hs : IsSpline 2 (interiorKnots x n) s)
    (hx : ∀ i < n, x i < x (i + 1)) {g g' g'' : ℝ → ℝ}
    (hg : ∀ t ∈ Icc (x 0) (x n), HasDerivWithinAt g (g' t) (Icc (x 0) (x n)) t)
    (hg' : ∀ t ∈ Icc (x 0) (x n), HasDerivWithinAt g' (g'' t) (Icc (x 0) (x n)) t)
    (hc : ContinuousOn g'' (Icc (x 0) (x n))) (h0 : ∀ i ≤ n, g (x i) = s (x i))
    (ha : iteratedDeriv 2 s (x 0) = 0 ∨ g' (x 0) = deriv s (x 0))
    (hb : iteratedDeriv 2 s (x n) = 0 ∨ g' (x n) = deriv s (x n)) :
    ∫ t in x 0..x n, iteratedDeriv 2 s t ^ 2 ≤ ∫ t in x 0..x n, g'' t ^ 2 := by
  rw [hs.integral_sq_eq hx hg hg' hc h0 ha hb]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg
    (nodes_le hx (Nat.zero_le n) le_rfl) fun _ _ => sq_nonneg _)

/-- The spline is the only function with the smallest energy. -/
theorem IsSpline.eqOn_of_integral_sq_le (hs : IsSpline 2 (interiorKnots x n) s)
    (hx : ∀ i < n, x i < x (i + 1)) (hn : 0 < n) {g g' g'' : ℝ → ℝ}
    (hg : ∀ t ∈ Icc (x 0) (x n), HasDerivWithinAt g (g' t) (Icc (x 0) (x n)) t)
    (hg' : ∀ t ∈ Icc (x 0) (x n), HasDerivWithinAt g' (g'' t) (Icc (x 0) (x n)) t)
    (hc : ContinuousOn g'' (Icc (x 0) (x n))) (h0 : ∀ i ≤ n, g (x i) = s (x i))
    (ha : iteratedDeriv 2 s (x 0) = 0 ∨ g' (x 0) = deriv s (x 0))
    (hb : iteratedDeriv 2 s (x n) = 0 ∨ g' (x n) = deriv s (x n))
    (hle : ∫ t in x 0..x n, g'' t ^ 2 ≤ ∫ t in x 0..x n, iteratedDeriv 2 s t ^ 2) :
    EqOn g s (Icc (x 0) (x n)) := by
  have hab : x 0 < x n := nodes_lt hx hn le_rfl
  have hσ : Continuous (iteratedDeriv 2 s) := hs.contDiff.continuous_iteratedDeriv 2 le_rfl
  have h2 : ∀ t ∈ Icc (x 0) (x n), g'' t - iteratedDeriv 2 s t = 0 := by
    by_contra! h
    obtain ⟨t, ht, h⟩ := h
    have h1 := intervalIntegral.integral_pos hab ((hc.sub hσ.continuousOn).pow 2)
      (fun t _ => sq_nonneg _) ⟨t, ht, sq_pos_of_ne_zero h⟩
    have h3 := hs.integral_sq_eq hx hg hg' hc h0 ha hb
    simp only [Pi.pow_apply, Pi.sub_apply] at h1
    linarith
  -- the difference has a constant derivative `c`, and it vanishes at the endpoints
  let c := g' (x 0) - iteratedDeriv 1 s (x 0)
  have hl := Set.left_mem_Icc.mpr hab.le
  have hd1 : ∀ t ∈ Icc (x 0) (x n), g' t - iteratedDeriv 1 s t = c := fun t ht => by
    have h1 := (convex_Icc (x 0) (x n)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
      (f := fun t => g' t - iteratedDeriv 1 s t)
      (fun r hr => (hg' r hr).sub
        (hasDerivAt_iteratedDeriv (j := 1) hs.contDiff one_lt_two r).hasDerivWithinAt)
      (fun r hr => by rw [h2 r hr, norm_zero]) hl ht
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h1
    exact h1
  have hd0 : ∀ t ∈ Icc (x 0) (x n), g t - s t = c * (t - x 0) := fun t ht => by
    have h1 := (convex_Icc (x 0) (x n)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
      (f := fun t => g t - s t - c * (t - x 0))
      (fun r hr => ((hg r hr).sub
        (hasDerivAt_iteratedDeriv (j := 0) hs.contDiff two_pos r).hasDerivWithinAt).sub
          (((hasDerivAt_id' r).sub_const (x 0)).const_mul c).hasDerivWithinAt)
      (fun r hr => by rw [hd1 r hr, mul_one, sub_self, norm_zero]) hl ht
    rw [zero_mul, norm_le_zero_iff, h0 0 (Nat.zero_le n)] at h1
    linarith
  have h1 := hd0 _ (Set.right_mem_Icc.mpr hab.le)
  rw [h0 n le_rfl, sub_self] at h1
  have hc0 : c = 0 := (mul_eq_zero.mp h1.symm).resolve_right (sub_ne_zero.mpr hab.ne')
  exact fun t ht => sub_eq_zero.mp (by rw [hd0 t ht, hc0, zero_mul])

/-- A point between the first and the last node is between two consecutive nodes. -/
theorem exists_mem_Icc_nodes (hn : 0 < n) {t : ℝ} (ht : t ∈ Icc (x 0) (x n)) :
    ∃ i < n, t ∈ Icc (x i) (x (i + 1)) := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨0, one_pos, ht⟩
  | succ n _ ih =>
    rcases le_total t (x n) with h | h
    · obtain ⟨i, hi, h1⟩ := ih ⟨ht.1, h⟩
      exact ⟨i, by omega, h1⟩
    · exact ⟨n, by omega, h, ht.2⟩

/-- A cubic spline without second derivative between two nodes, where it vanishes, is zero on every
interval which contains them and no knots in the interior. -/
theorem IsSpline.eq_zero_of_iteratedDeriv_two (hs : IsSpline 2 (interiorKnots x n) s)
    (hx : ∀ i < n, x i < x (i + 1)) (h0 : ∀ i ≤ n, s (x i) = 0)
    (h2 : ∀ t ∈ Icc (x 0) (x n), iteratedDeriv 2 s t = 0) {i : ℕ} (hi : i < n) {I : Set ℝ}
    (hI : I.OrdConnected) (hT : ∀ t ∈ interiorKnots x n, t ∉ interior I)
    (hsub : Icc (x i) (x (i + 1)) ⊆ I) : ∀ t ∈ I, s t = 0 := by
  obtain ⟨p, -, h⟩ := hs.exists_eval I hI hT
  have hab := hx i hi
  have hp2 : derivative^[2] p = 0 := by
    refine eq_zero_of_infinite_isRoot _ ((Icc_infinite hab).mono fun t ht => ?_)
    rw [Set.mem_ofPred_eq, IsRoot, ← iteratedDeriv_eq_eval hs.contDiff le_rfl hab
      (fun t ht => h t (hsub ht)) ht]
    exact h2 t ⟨(nodes_le hx (Nat.zero_le i) hi.le).trans ht.1,
      ht.2.trans (nodes_le hx hi le_rfl)⟩
  have hdeg : p.natDegree - 1 = 0 := by simpa using hp2
  obtain ⟨c, d, hcd⟩ := exists_eq_X_add_C_of_natDegree_le_one (by omega : p.natDegree ≤ 1)
  have hp : ∀ t, p.eval t = c * t + d := fun t => by simp [hcd]
  have e0 := h _ (hsub (left_mem_Icc.mpr hab.le))
  have e1 := h _ (hsub (right_mem_Icc.mpr hab.le))
  rw [h0 i hi.le, hp] at e0
  rw [h0 (i + 1) hi, hp] at e1
  have hc0 : c = 0 := by
    have h1 : c * (x (i + 1) - x i) = 0 := by linarith
    exact (mul_eq_zero.mp h1).resolve_right (sub_ne_zero.mpr hab.ne')
  intro t ht
  rw [h t ht, hp, hc0]
  rw [hc0] at e0
  linarith

/-- **Uniqueness**: a cubic spline which vanishes at the nodes, with one derivative of order one or
two equal to zero at each endpoint, is zero. -/
theorem IsSpline.eq_zero (hs : IsSpline 2 (interiorKnots x n) s) (hx : ∀ i < n, x i < x (i + 1))
    (hn : 0 < n) (h0 : ∀ i ≤ n, s (x i) = 0)
    (ha : iteratedDeriv 1 s (x 0) = 0 ∨ iteratedDeriv 2 s (x 0) = 0)
    (hb : iteratedDeriv 1 s (x n) = 0 ∨ iteratedDeriv 2 s (x n) = 0) : s = 0 := by
  have hab : x 0 < x n := nodes_lt hx hn le_rfl
  have hσ : Continuous (iteratedDeriv 2 s) := hs.contDiff.continuous_iteratedDeriv 2 le_rfl
  have hint := hs.integral_mul_eq hx (e := s) (e' := iteratedDeriv 1 s) (e'' := iteratedDeriv 2 s)
    (fun t _ => by
      simpa using
        (hasDerivAt_iteratedDeriv (j := 0) hs.contDiff two_pos t).hasDerivWithinAt)
    (fun t _ => (hasDerivAt_iteratedDeriv (j := 1) hs.contDiff one_lt_two t).hasDerivWithinAt)
    hσ.continuousOn h0
  have hint0 : ∫ t in x 0..x n, iteratedDeriv 2 s t * iteratedDeriv 2 s t = 0 := by
    rw [hint]
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb]
  have h2 : ∀ t ∈ Icc (x 0) (x n), iteratedDeriv 2 s t = 0 := by
    by_contra! h
    obtain ⟨t, ht, h⟩ := h
    exact (intervalIntegral.integral_pos hab (hσ.mul hσ).continuousOn
      (fun t _ => mul_self_nonneg _) ⟨t, ht, mul_self_pos.mpr h⟩).ne' hint0
  have hknot : ∀ t ∈ interiorKnots x n, x 1 ≤ t ∧ t ≤ x (n - 1) := fun t ht => by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨h1, h2⟩ := Finset.mem_Ioo.mp hj
    exact ⟨nodes_le hx h1 h2.le, nodes_le hx (by omega) (by omega)⟩
  ext t
  rcases le_total t (x 1) with h | h
  · refine hs.eq_zero_of_iteratedDeriv_two hx h0 h2 hn ordConnected_Iic (fun r hr => ?_)
      Icc_subset_Iic_self t h
    rw [interior_Iic, Set.mem_Iio, not_lt]
    exact (hknot r hr).1
  rcases le_total (x (n - 1)) t with h' | h'
  · refine hs.eq_zero_of_iteratedDeriv_two hx h0 h2 (Nat.sub_lt hn one_pos) ordConnected_Ici
      (fun r hr => ?_) Icc_subset_Ici_self t h'
    rw [interior_Ici, Set.mem_Ioi, not_lt]
    exact (hknot r hr).2
  · obtain ⟨i, hi, hti⟩ := exists_mem_Icc_nodes hn (x := x) (t := t)
      ⟨(hx 0 hn).le.trans h, h'.trans (nodes_le hx (Nat.sub_le n 1) le_rfl)⟩
    refine hs.eq_zero_of_iteratedDeriv_two hx h0 h2 hi ordConnected_Icc (fun r hr hri => ?_)
      subset_rfl t hti
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr
    rw [interior_Icc] at hri
    rcases Nat.lt_or_ge i j with h3 | h3
    · exact hri.2.not_ge (nodes_le hx h3 (Finset.mem_Ioo.mp hj).2.le)
    · exact hri.1.not_ge (nodes_le hx h3 hi.le)

/-- **The interpolating cubic spline**: for given values at the nodes and a derivative of order one
or two given at each endpoint there is exactly one cubic spline. With `j₀ = j₁ = 1` it is the
clamped spline, with `j₀ = j₁ = 2` and `α = β = 0` the natural one. -/
theorem existsUnique_cubicSpline (hx : ∀ i < n, x i < x (i + 1)) (hn : 0 < n) {j₀ j₁ : ℕ}
    (h₀ : j₀ = 1 ∨ j₀ = 2) (h₁ : j₁ = 1 ∨ j₁ = 2) (y : ℕ → ℝ) (α β : ℝ) :
    ∃! s, IsSpline 2 (interiorKnots x n) s ∧ (∀ i ≤ n, s (x i) = y i) ∧
      iteratedDeriv j₀ s (x 0) = α ∧ iteratedDeriv j₁ s (x n) = β := by
  let V := splineSpace 2 (interiorKnots x n)
  have hC : ∀ {j : ℕ}, j = 1 ∨ j = 2 → ∀ (s : V) (t : ℝ), ContDiffAt ℝ j (s : ℝ → ℝ) t :=
    fun hj s t => (mem_splineSpace.mp s.property).contDiff.contDiffAt.of_le (by
      rcases hj with rfl | rfl <;> norm_num)
  let D : ∀ {j : ℕ}, j = 1 ∨ j = 2 → ℝ → V →ₗ[ℝ] ℝ := fun {j} hj t =>
    { toFun := fun s => iteratedDeriv j (s : ℝ → ℝ) t
      map_add' := fun s r => iteratedDeriv_add (hC hj s t) (hC hj r t)
      map_smul' := fun c s => iteratedDeriv_const_smul (hC hj s t) c }
  let L : V →ₗ[ℝ] (Fin (n + 1) → ℝ) × ℝ × ℝ :=
    (LinearMap.pi fun i : Fin (n + 1) => (LinearMap.proj (x i)).comp V.subtype).prod
      ((D h₀ (x 0)).prod (D h₁ (x n)))
  have hinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).mpr fun s hs => Subtype.ext ?_
    have h1 := congrArg Prod.fst hs
    have h2 := congrArg (fun z => z.2.1) hs
    have h3 := congrArg (fun z => z.2.2) hs
    refine (mem_splineSpace.mp s.property).eq_zero hx hn
      (fun i hi => congrFun h1 ⟨i, Nat.lt_succ_of_le hi⟩) ?_ ?_
    · rcases h₀ with rfl | rfl
      exacts [.inl h2, .inr h2]
    · rcases h₁ with rfl | rfl
      exacts [.inl h3, .inr h3]
  have hdim : Module.finrank ℝ V = Module.finrank ℝ ((Fin (n + 1) → ℝ) × ℝ × ℝ) := by
    rw [finrank_splineSpace, card_interiorKnots hx]
    simp
    omega
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by
    rw [finrank_splineSpace]
    omega)
  obtain ⟨s, hs⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
    (fun i => y i, α, β)
  refine ⟨s, ⟨mem_splineSpace.mp s.property, fun i hi => ?_, congrArg (fun z => z.2.1) hs,
    congrArg (fun z => z.2.2) hs⟩, fun r ⟨hr, hry, hr0, hr1⟩ => ?_⟩
  · exact congrFun (congrArg Prod.fst hs) ⟨i, Nat.lt_succ_of_le hi⟩
  · refine congrArg Subtype.val (hinj (a₁ := ⟨r, mem_splineSpace.mpr hr⟩) (a₂ := s) ?_)
    rw [hs]
    exact Prod.ext (funext fun i => hry i (Nat.lt_succ_iff.mp i.isLt)) (Prod.ext hr0 hr1)

end NumericalAnalysis
