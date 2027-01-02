/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Approximation.HermiteInterpolation
public import NumericalAnalysis.Quadrature.Gauss

/-!
# Error of the quadrature rules

A rule that is exact for the polynomials of degree less than `N` has an error of order `N`, with an
explicit constant: compare `f` with its Hermite interpolant at `N` nodes, chosen among the ones of
the rule and with any other point of the interval, also repeated.

## Main results

* `abs_integral_sub_sum_le`: the error is at most `M / N!` times the integral of the modulus of the
  product `∏ (t - y)`. The measure is any finite one on `[a, b]`, so there can be a weight.
* `abs_integral_sub_interpolatory_le`: interpolatory rules, for instance of Newton-Cotes.
* `quadExact_succ_of_symmetric`, `abs_integral_sub_symmetric_le`: with an odd number of symmetric
  nodes there is one more order.
* `abs_integral_sub_gauss_le`: Gauss rules, with the square of the nodal polynomial.
-/

@[expose] public section

open Finset MeasureTheory Polynomial

namespace NumericalAnalysis

variable {ι : Type*} {s : Finset ι} {v w : ι → ℝ} {a b M : ℝ} {f : ℝ → ℝ}

/-- **Error of a rule that is exact for the polynomials of degree less than `card z`**, where `z`
contains the nodes of the rule. `M` bounds the derivative of order `card z`. -/
theorem abs_integral_sub_sum_le {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ t ∂μ, t ∈ Set.Icc a b) {z : Multiset ℝ} (hz : ∀ y ∈ z, y ∈ Set.Icc a b)
    (hv : ∀ i ∈ s, v i ∈ z)
    (hw : ∀ p : ℝ[X], p.degree < Multiset.card z →
      ∫ t, p.eval t ∂μ = ∑ i ∈ s, w i * p.eval (v i))
    (hf : ContDiff ℝ (Multiset.card z) f)
    (hM : ∀ t ∈ Set.Icc a b, |iteratedDeriv (Multiset.card z) f t| ≤ M) :
    |∫ t, f t ∂μ - ∑ i ∈ s, w i * f (v i)| ≤
      M / (Multiset.card z).factorial * ∫ t, |(z.map fun y => t - y).prod| ∂μ := by
  set p := hermiteInterpolant z fun y j => iteratedDeriv j f y
  have hp := isHermiteInterpolant_hermiteInterpolant z fun y j => iteratedDeriv j f y
  have hint : ∀ {g : ℝ → ℝ}, Continuous g → Integrable g μ := fun {g} hg => by
    obtain ⟨k, hk⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hg.continuousOn (s := Set.Icc a b))
    exact .of_bound hg.aestronglyMeasurable k (hμ.mono fun t ht => hk t ht)
  have h1 : ∑ i ∈ s, w i * f (v i) = ∫ t, p.eval t ∂μ := by
    rw [hw p hp.degree_lt]
    exact sum_congr rfl fun i hi => by
      rw [show p.eval (v i) = f (v i) by
        simpa using hp.eval_eq (v i) 0 (Multiset.count_pos.mpr (hv i hi))]
  have hc : Continuous fun t : ℝ => (z.map fun y => t - y).prod :=
    continuous_multiset_prod z fun y _ => by fun_prop
  rw [h1, ← integral_sub (hint hf.continuous) (hint p.continuous), ← integral_const_mul,
    ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le ((hint hc.abs).const_mul _)
    (hμ.mono fun t ht => hp.abs_sub_le hf hz ht hM)

/-- **Error of an interpolatory rule**, for instance of Newton-Cotes. `M` bounds the derivative of
order `#s`. -/
theorem abs_integral_sub_interpolatory_le {s : Finset ℝ} {w : ℝ → ℝ} {f : ℝ → ℝ} {a b M : ℝ}
    (hab : a ≤ b) (hf : ContDiff ℝ #s f) (hs : ∀ y ∈ s, y ∈ Set.Icc a b)
    (hw : ∀ p : ℝ[X], p.degree < #s → ∫ t in a..b, p.eval t = ∑ y ∈ s, w y * p.eval y)
    (hM : ∀ t ∈ Set.Icc a b, |iteratedDeriv #s f t| ≤ M) :
    |(∫ t in a..b, f t) - ∑ y ∈ s, w y * f y| ≤
      M / (#s).factorial * ∫ t in a..b, ∏ y ∈ s, |t - y| := by
  simp only [intervalIntegral.integral_of_le hab, ← abs_prod] at hw ⊢
  exact abs_integral_sub_sum_le (v := id) (ae_restrict_of_forall_mem measurableSet_Ioc
    fun t ht => Set.Ioc_subset_Icc_self ht) (z := s.val) hs (fun y hy => hy) hw hf hM

/-! ### Symmetric rules -/

/-- **One more degree of exactness**: the nodes are symmetric with respect to `m`, their number is
odd and the functional does not change with the symmetry. -/
theorem quadExact_succ_of_symmetric {L : ℝ[X] →ₗ[ℝ] ℝ} (h : QuadExact L s v w #s)
    (hs : Odd #s) (hinj : Set.InjOn v s) {m : ℝ} (hv : ∀ i ∈ s, ∃ j ∈ s, v j = 2 * m - v i)
    (hL : ∀ p : ℝ[X], L (p.comp (C (2 * m) - X)) = L p) : QuadExact L s v w (#s + 1) := by
  classical
  refine (quadExact_add_iff h 1).mpr fun p hp => ?_
  obtain ⟨k, rfl⟩ := natDegree_eq_zero.mp (natDegree_eq_zero_iff_degree_le_zero.mpr
    (Nat.WithBot.lt_one_iff_le_zero.mp (by simpa using hp)))
  -- the nodal polynomial is odd
  have h1 : (Lagrange.nodal s v).comp (C (2 * m) - X) = -Lagrange.nodal s v := by
    have h2 : ∀ q : ℝ → ℝ[X], ∏ i ∈ s, q (v i) = ∏ y ∈ s.image v, q y := fun q =>
      (prod_image hinj).symm
    have h3 : ∏ y ∈ s.image v, (X - C (2 * m - y)) = ∏ y ∈ s.image v, (X - C y) :=
      prod_equiv (Equiv.subLeft (2 * m)) (fun y => by
        have h4 : ∀ x ∈ s.image v, 2 * m - x ∈ s.image v := fun x hx => by
          obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
          obtain ⟨j, hj, hji⟩ := hv i hi
          exact mem_image.mpr ⟨j, hj, hji⟩
        exact ⟨h4 y, fun hy => by simpa using h4 _ hy⟩) fun y _ => rfl
    have h4 : ∀ i ∈ s, (X - C (v i)).comp (C (2 * m) - X) = -1 * (X - C (2 * m - v i)) :=
      fun i _ => by
        simp only [sub_comp, X_comp, C_comp, C_sub]
        ring
    rw [Lagrange.nodal_eq, Polynomial.prod_comp, prod_congr rfl h4, prod_mul_distrib, prod_const,
      hs.neg_one_pow, h2 fun y => X - C (2 * m - y), h3, ← h2 fun y => X - C y, neg_one_mul]
  have h5 := hL (Lagrange.nodal s v)
  rw [h1, map_neg] at h5
  rw [mul_comm, ← smul_eq_C_mul, map_smul, show L (Lagrange.nodal s v) = 0 by linarith, smul_zero]

/-- **Error of a symmetric rule with an odd number of nodes**, for instance the midpoint rule and
Simpson's rule: one order more than for the other interpolatory rules. -/
theorem abs_integral_sub_symmetric_le {s : Finset ℝ} {w : ℝ → ℝ} (hab : a ≤ b)
    (hf : ContDiff ℝ (#s + 1 : ℕ) f) (hs : ∀ y ∈ s, y ∈ Set.Icc a b) (hodd : Odd #s)
    (hsymm : ∀ y ∈ s, a + b - y ∈ s)
    (hw : ∀ p : ℝ[X], p.degree < #s → ∫ t in a..b, p.eval t = ∑ y ∈ s, w y * p.eval y)
    (hM : ∀ t ∈ Set.Icc a b, |iteratedDeriv (#s + 1) f t| ≤ M) :
    |(∫ t in a..b, f t) - ∑ y ∈ s, w y * f y| ≤
      M / (#s + 1).factorial * ∫ t in a..b, |t - (a + b) / 2| * ∏ y ∈ s, |t - y| := by
  let L : ℝ[X] →ₗ[ℝ] ℝ :=
    { toFun := fun p => ∫ t in a..b, p.eval t
      map_add' := fun p q => by
        simp only [eval_add]
        exact intervalIntegral.integral_add (p.continuous.intervalIntegrable _ _)
          (q.continuous.intervalIntegrable _ _)
      map_smul' := fun k p => by simp }
  have hL : ∀ p : ℝ[X], L (p.comp (C (2 * ((a + b) / 2)) - X)) = L p := fun p => by
    change ∫ t in a..b, (p.comp (C (2 * ((a + b) / 2)) - X)).eval t = ∫ t in a..b, p.eval t
    simp only [eval_comp, eval_sub, eval_C, eval_X, mul_div_cancel₀ (a + b) (two_ne_zero' ℝ)]
    rw [intervalIntegral.integral_comp_sub_left fun t => p.eval t]
    simp
  have hw' : QuadExact L s id w (#s + 1) :=
    quadExact_succ_of_symmetric (fun p hp => hw p hp) hodd Function.injective_id.injOn
      (fun y hy => ⟨a + b - y, hsymm y hy, by simp only [id]; ring⟩) hL
  have hm : (a + b) / 2 ∈ Set.Icc a b := ⟨by linarith, by linarith⟩
  have h := abs_integral_sub_sum_le (μ := volume.restrict (Set.Ioc a b)) (v := id) (w := w)
    (s := s) (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => Set.Ioc_subset_Icc_self ht)
    (z := (a + b) / 2 ::ₘ s.val) (Multiset.forall_mem_cons.mpr ⟨hm, hs⟩)
    (fun y hy => Multiset.mem_cons_of_mem hy) (fun p hp => by
      rw [← intervalIntegral.integral_of_le hab]
      exact hw' p (by simpa using hp)) (by simpa using hf) (by simpa using hM)
  simp only [Multiset.card_cons, card_val, Multiset.map_cons, Multiset.prod_cons, abs_mul, id] at h
  simp only [intervalIntegral.integral_of_le hab, ← abs_prod]
  exact h

/-! ### Gauss rules -/

/-- **Error of a Gauss rule**: with `n` nodes the order is `2 n`. -/
theorem abs_integral_sub_gauss_le {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ t ∂μ, t ∈ Set.Icc a b) (hv : ∀ i ∈ s, v i ∈ Set.Icc a b)
    (hw : ∀ p : ℝ[X], p.degree < (2 * #s : ℕ) → ∫ t, p.eval t ∂μ = ∑ i ∈ s, w i * p.eval (v i))
    (hf : ContDiff ℝ (2 * #s : ℕ) f)
    (hM : ∀ t ∈ Set.Icc a b, |iteratedDeriv (2 * #s) f t| ≤ M) :
    |∫ t, f t ∂μ - ∑ i ∈ s, w i * f (v i)| ≤
      M / (2 * #s).factorial * ∫ t, ∏ i ∈ s, (t - v i) ^ 2 ∂μ := by
  have hz : Multiset.card (s.val.map v + s.val.map v) = 2 * #s := by simp [two_mul]
  have hp : ∀ t, |((s.val.map v + s.val.map v).map fun y => t - y).prod| =
      ∏ i ∈ s, (t - v i) ^ 2 := fun t => by
    rw [Multiset.map_add, Multiset.prod_add, Multiset.map_map, abs_mul_self, prod_pow, sq]
    rfl
  have h := abs_integral_sub_sum_le hμ (z := s.val.map v + s.val.map v) (v := v) (w := w) (s := s)
    (f := f) (M := M) (fun y hy => by
      obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp ((Multiset.mem_add.mp hy).elim id id)
      exact hv i hi) (fun i hi => Multiset.mem_add.mpr (.inl (Multiset.mem_map_of_mem v hi)))
  simp only [hz, hp] at h
  exact h hw hf hM

end NumericalAnalysis
