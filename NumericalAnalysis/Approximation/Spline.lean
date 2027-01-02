/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Approximation.LagrangeError

/-!
# Splines

A spline of degree `k + 1` is a function of class `C ^ k` on the real line which is a polynomial of
degree at most `k + 1` between two consecutive knots.

## Main results

* `isSpline_iff`: every spline is the sum of a polynomial and of truncated powers, one for each
  knot.
* `finrank_splineSpace`: the dimension of the space is `#T + k + 2`, where `T` is the set of knots.
-/

@[expose] public section

open Finset Polynomial Set

namespace NumericalAnalysis

/-! ### Truncated powers -/

/-- The truncated power: `(x - a) ^ k` for `a ≤ x` and zero before `a`. -/
def truncPow (k : ℕ) (a x : ℝ) : ℝ := max (x - a) 0 ^ k

theorem truncPow_of_le {k : ℕ} {a x : ℝ} (h : x ≤ a) : truncPow (k + 1) a x = 0 := by
  simp [truncPow, h]

theorem truncPow_of_ge (k : ℕ) {a x : ℝ} (h : a ≤ x) : truncPow k a x = (x - a) ^ k := by
  simp [truncPow, h]

theorem hasDerivAt_truncPow (k : ℕ) (a x : ℝ) :
    HasDerivAt (truncPow (k + 2) a) ((k + 2) * truncPow (k + 1) a x) x := by
  have hl : ∀ x ≤ a, HasDerivWithinAt (truncPow (k + 2) a) ((k + 2) * truncPow (k + 1) a x)
      (Iic a) x := fun x hx => by
    rw [truncPow_of_le hx, mul_zero]
    exact (hasDerivWithinAt_const x _ 0).congr_of_mem (fun y hy => truncPow_of_le hy) hx
  have hr : ∀ x, a ≤ x → HasDerivWithinAt (truncPow (k + 2) a) ((k + 2) * truncPow (k + 1) a x)
      (Ici a) x := fun x hx => by
    have h := (((hasDerivAt_id x).sub_const a).pow (k + 2)).hasDerivWithinAt (s := Ici a)
    refine (h.congr_of_mem (fun y hy => truncPow_of_ge _ hy) hx).congr_deriv ?_
    rw [truncPow_of_ge _ hx]
    simp
  rcases lt_trichotomy x a with h | rfl | h
  · exact (hl x h.le).hasDerivAt (Iic_mem_nhds h)
  · have h1 := (hl x le_rfl).union (hr x le_rfl)
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at h1
  · exact (hr x h.le).hasDerivAt (Ici_mem_nhds h)

/-- The truncated power of degree `k + 1` is of class `C ^ k`. -/
theorem contDiff_truncPow (k : ℕ) (a : ℝ) : ContDiff ℝ k (truncPow (k + 1) a) := by
  induction k with
  | zero =>
    refine contDiff_zero.mpr ?_
    unfold truncPow
    fun_prop
  | succ k ih =>
    have h : deriv (truncPow (k + 2) a) = fun x => (k + 2) * truncPow (k + 1) a x :=
      funext fun x => (hasDerivAt_truncPow k a x).deriv
    push_cast
    refine contDiff_succ_iff_deriv.mpr ⟨fun x => (hasDerivAt_truncPow k a x).differentiableAt,
      by simp, ?_⟩
    rw [h]
    exact contDiff_const.mul ih

/-! ### Splines -/

/-- Spline of degree `k + 1` with the knots `T`: a function of class `C ^ k` which is a polynomial
of degree at most `k + 1` on every interval without knots in the interior. -/
structure IsSpline (k : ℕ) (T : Finset ℝ) (s : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ k s
  exists_eval (I : Set ℝ) : I.OrdConnected → (∀ t ∈ T, t ∉ interior I) →
    ∃ p : ℝ[X], p.natDegree ≤ k + 1 ∧ ∀ x ∈ I, s x = p.eval x

/-- An interval without `t` in the interior is on one side of `t`. -/
theorem forall_le_or_forall_ge {I : Set ℝ} (hI : I.OrdConnected) {t : ℝ} (ht : t ∉ interior I) :
    (∀ x ∈ I, x ≤ t) ∨ ∀ x ∈ I, t ≤ x := by
  by_contra! h
  obtain ⟨⟨x, hx, hxt⟩, y, hy, hyt⟩ := h
  exact ht (mem_interior.mpr ⟨Ioo y x, fun z hz => hI.out hy hx ⟨hz.1.le, hz.2.le⟩, isOpen_Ioo,
    hyt, hxt⟩)

theorem isSpline_eval {k : ℕ} (T : Finset ℝ) {p : ℝ[X]} (hp : p.natDegree ≤ k + 1) :
    IsSpline k T fun x => p.eval x :=
  ⟨by simpa using Polynomial.contDiff_aeval (𝕜 := ℝ) p k, fun _ _ _ => ⟨p, hp, fun _ _ => rfl⟩⟩

theorem isSpline_truncPow (k : ℕ) {T : Finset ℝ} {t : ℝ} (ht : t ∈ T) :
    IsSpline k T (truncPow (k + 1) t) := by
  refine ⟨contDiff_truncPow k t, fun I hI hT => ?_⟩
  rcases forall_le_or_forall_ge hI (hT t ht) with h | h
  · exact ⟨0, by simp, fun x hx => by simp [truncPow_of_le (h x hx)]⟩
  · exact ⟨(X - C t) ^ (k + 1), by compute_degree, fun x hx => by
      simp [truncPow_of_ge _ (h x hx)]⟩

theorem IsSpline.add {k : ℕ} {T : Finset ℝ} {s r : ℝ → ℝ} (hs : IsSpline k T s)
    (hr : IsSpline k T r) : IsSpline k T (s + r) := by
  refine ⟨hs.contDiff.add hr.contDiff, fun I hI hT => ?_⟩
  obtain ⟨p, hp, h1⟩ := hs.exists_eval I hI hT
  obtain ⟨q, hq, h2⟩ := hr.exists_eval I hI hT
  exact ⟨p + q, natDegree_add_le_of_degree_le hp hq, fun x hx => by simp [h1 x hx, h2 x hx]⟩

theorem IsSpline.const_smul {k : ℕ} {T : Finset ℝ} {s : ℝ → ℝ} (c : ℝ) (hs : IsSpline k T s) :
    IsSpline k T (c • s) := by
  refine ⟨contDiff_const.smul hs.contDiff, fun I hI hT => ?_⟩
  obtain ⟨p, hp, h1⟩ := hs.exists_eval I hI hT
  exact ⟨C c * p, (natDegree_C_mul_le c p).trans hp, fun x hx => by simp [h1 x hx]⟩

/-- The splines of degree `k + 1` with the knots `T`, as a linear space. -/
def splineSpace (k : ℕ) (T : Finset ℝ) : Submodule ℝ (ℝ → ℝ) where
  carrier := {s | IsSpline k T s}
  add_mem' := IsSpline.add
  zero_mem' := ⟨contDiff_const, fun _ _ _ => ⟨0, by simp, fun _ _ => by simp⟩⟩
  smul_mem' c _ h := h.const_smul c

theorem mem_splineSpace {k : ℕ} {T : Finset ℝ} {s : ℝ → ℝ} :
    s ∈ splineSpace k T ↔ IsSpline k T s := Iff.rfl

theorem hasDerivAt_iteratedDeriv {k j : ℕ} {s : ℝ → ℝ} (hs : ContDiff ℝ k s) (hj : j < k) (t : ℝ) :
    HasDerivAt (iteratedDeriv j s) (iteratedDeriv (j + 1) s t) t := by
  rw [iteratedDeriv_succ]
  exact (hs.differentiable_iteratedDeriv j (by exact_mod_cast hj) t).hasDerivAt

/-- A function of class `C ^ k` which is a polynomial on an interval has the derivatives of the
polynomial, also at the endpoints. -/
theorem iteratedDeriv_eq_eval {k j : ℕ} {s : ℝ → ℝ} (hs : ContDiff ℝ k s) (hj : j ≤ k) {u v a : ℝ}
    {r : ℝ[X]} (huv : u < v) (h : ∀ x ∈ Icc u v, s x = r.eval x) (ha : a ∈ Icc u v) :
    iteratedDeriv j s a = (derivative^[j] r).eval a := by
  have h1 := iteratedDerivWithin_congr (n := j) (fun x hx => h x hx) ha
  have hj' : ((j : ℕ) : WithTop ℕ∞) ≤ k := by exact_mod_cast hj
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc huv) (hs.contDiffAt.of_le hj') ha,
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc huv)
      (by simpa using Polynomial.contDiff_aeval (𝕜 := ℝ) r j :
        ContDiff ℝ j fun x => r.eval x).contDiffAt ha, iteratedDeriv_eval] at h1
  exact h1

/-- The polynomials on the two sides of a knot differ by a multiple of `(X - a) ^ (k + 1)`. -/
theorem exists_sub_eq_smul_pow {k : ℕ} {s : ℝ → ℝ} (hs : ContDiff ℝ k s) {a b c : ℝ} (hba : b < a)
    (hac : a < c) {p q : ℝ[X]} (hp : p.natDegree ≤ k + 1) (hq : q.natDegree ≤ k + 1)
    (h1 : ∀ x ∈ Icc b a, s x = q.eval x) (h2 : ∀ x ∈ Icc a c, s x = p.eval x) :
    ∃ d : ℝ, p - q = C d * (X - C a) ^ (k + 1) := by
  have hD : ∀ j ≤ k, (derivative^[j] (p - q)).IsRoot a := fun j hj => by
    rw [IsRoot, iterate_derivative_sub, eval_sub,
      ← iteratedDeriv_eq_eval hs hj hac h2 (left_mem_Icc.mpr hac.le),
      ← iteratedDeriv_eq_eval hs hj hba h1 (right_mem_Icc.mpr hba.le), sub_self]
  rcases eq_or_ne (p - q) 0 with h0 | h0
  · exact ⟨0, by simpa using h0⟩
  have h3 : (X - C a) ^ (k + 1) ∣ p - q :=
    (le_rootMultiplicity_iff h0).mp (lt_rootMultiplicity_of_isRoot_iterate_derivative h0 hD)
  obtain ⟨r, hr⟩ := h3
  have hr0 : r ≠ 0 := fun h => h0 (by rw [hr, h, mul_zero])
  have hdeg := congrArg natDegree hr
  rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero a)) hr0, natDegree_pow, natDegree_X_sub_C,
    mul_one] at hdeg
  have h4 : (p - q).natDegree ≤ k + 1 := natDegree_sub_le_of_le hp hq |>.trans (by simp)
  obtain ⟨d, hd⟩ := natDegree_eq_zero.mp (by omega : r.natDegree = 0)
  exact ⟨d, by rw [hr, ← hd, mul_comm]⟩

/-- **Representation of a spline**: a polynomial and one truncated power for each knot. -/
theorem isSpline_iff {k : ℕ} {T : Finset ℝ} {s : ℝ → ℝ} : IsSpline k T s ↔
    ∃ p : ℝ[X], p.natDegree ≤ k + 1 ∧
      ∃ c : ℝ → ℝ, ∀ x, s x = p.eval x + ∑ t ∈ T, c t * truncPow (k + 1) t x := by
  constructor
  · intro hs
    induction T using Finset.induction_on_max generalizing s with
    | empty =>
      obtain ⟨p, hp, h⟩ := hs.exists_eval univ ordConnected_univ (by simp)
      exact ⟨p, hp, 0, fun x => by simpa using h x (mem_univ x)⟩
    | insert a T ha ih =>
      have haT : a ∉ T := fun h => (ha a h).false
      -- the polynomial `q` before the last knot, on the set `J`, and `p` after it
      let J : Set ℝ := {x | x ≤ a ∧ ∀ t ∈ T, t ≤ x}
      have hJ : J.OrdConnected := ⟨fun x hx y hy z hz =>
        ⟨hz.2.trans hy.1, fun t ht => (hx.2 t ht).trans hz.1⟩⟩
      have hJT : ∀ t ∈ insert a T, t ∉ interior J := fun t ht hi => by
        rcases Finset.mem_insert.mp ht with rfl | ht'
        · have h1 := interior_mono (fun x (hx : x ∈ J) => Set.mem_Iic.mpr hx.1) hi
          rw [interior_Iic] at h1
          exact lt_irrefl _ h1
        · have h1 := interior_mono (fun x (hx : x ∈ J) => Set.mem_Ici.mpr (hx.2 t ht')) hi
          rw [interior_Ici] at h1
          exact lt_irrefl _ h1
      obtain ⟨q, hq, hqs⟩ := hs.exists_eval J hJ hJT
      obtain ⟨p, hp, hps⟩ := hs.exists_eval (Ici a) ordConnected_Ici fun t ht => by
        rw [interior_Ici, Set.mem_Ioi, not_lt]
        rcases Finset.mem_insert.mp ht with rfl | ht'
        exacts [le_rfl, (ha t ht').le]
      obtain ⟨b, hba, hb⟩ : ∃ b < a, ∀ t ∈ T, t ≤ b := by
        rcases T.eq_empty_or_nonempty with rfl | hT
        · exact ⟨a - 1, by linarith, by simp⟩
        · exact ⟨T.max' hT, ha _ (T.max'_mem hT), fun t ht => T.le_max' t ht⟩
      obtain ⟨d, hd⟩ := exists_sub_eq_smul_pow hs.contDiff hba (lt_add_one a) hp hq
        (fun x hx => hqs x ⟨hx.2, fun t ht => (hb t ht).trans hx.1⟩) fun x hx => hps x hx.1
      -- without the truncated power the knot `a` disappears
      have hr : IsSpline k (insert a T) (s + (-d) • truncPow (k + 1) a) :=
        hs.add ((isSpline_truncPow k (Finset.mem_insert_self a T)).const_smul (-d))
      have hrq : ∀ x, (∀ t ∈ T, t ≤ x) → (s + (-d) • truncPow (k + 1) a) x = q.eval x :=
        fun x hx => by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rcases le_total x a with h | h
          · rw [truncPow_of_le h, hqs x ⟨h, hx⟩, mul_zero, add_zero]
          · have h1 := congrArg (eval x) hd
            simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X] at h1
            rw [truncPow_of_ge _ h, hps x h]
            linarith
      obtain ⟨p', hp', c, hc⟩ := ih ⟨hr.contDiff, fun I hI hT => by
        by_cases haI : a ∈ interior I
        · refine ⟨q, hq, fun x hx => hrq x fun t ht => ?_⟩
          rcases forall_le_or_forall_ge hI (hT t ht) with h | h
          · exact absurd (h a (interior_subset haI)) (not_le.mpr (ha t ht))
          · exact h x hx
        · refine hr.exists_eval I hI fun t ht => ?_
          rcases Finset.mem_insert.mp ht with rfl | ht'
          exacts [haI, hT t ht']⟩
      refine ⟨p', hp', fun t => if t = a then d else c t, fun x => ?_⟩
      have h1 := hc x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
      have h2 : ∑ t ∈ T, (if t = a then d else c t) * truncPow (k + 1) t x =
          ∑ t ∈ T, c t * truncPow (k + 1) t x :=
        sum_congr rfl fun t ht => by rw [ite_eq_right (ha t ht).ne]
      rw [sum_insert haT]
      beta_reduce
      rw [h2, ite_eq_left rfl]
      linarith
  · rintro ⟨p, hp, c, h⟩
    have h1 : s = (fun x => p.eval x) + ∑ t ∈ T, c t • truncPow (k + 1) t := by
      ext x
      simp [h x]
    rw [h1]
    refine mem_splineSpace.mp ((splineSpace k T).add_mem (mem_splineSpace.mpr (isSpline_eval T hp))
      (Submodule.sum_mem _ fun t ht => mem_splineSpace.mpr ?_))
    exact (isSpline_truncPow k ht).const_smul _

/-- The monomials and the truncated powers. -/
noncomputable def splineBasis (k : ℕ) (T : Finset ℝ) : Fin (k + 2) ⊕ T → ℝ → ℝ :=
  Sum.elim (fun i x => x ^ (i : ℕ)) fun t => truncPow (k + 1) t

/-- A combination of truncated powers and of a polynomial vanishes on an interval that contains the
knots only if all its terms do. -/
theorem eq_zero_of_add_sum_truncPow {k : ℕ} {T : Finset ℝ} {p : ℝ[X]} {c : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hT : ∀ t ∈ T, t ∈ Set.Ioo a b)
    (h : ∀ x ∈ Set.Ico a b, p.eval x + ∑ t ∈ T, c t * truncPow (k + 1) t x = 0) :
    p = 0 ∧ ∀ t ∈ T, c t = 0 := by
  -- after each point, before `b`, there is an interval without knots
  have hnext : ∀ y ∈ Set.Ico a b, ∃ z ∈ Set.Ioo y b, ∀ t ∈ T, y < t → z ≤ t := fun y hy => by
    rcases (T.filter fun t => y < t).eq_empty_or_nonempty with h2 | h2
    · obtain ⟨z, hz⟩ := exists_between hy.2
      exact ⟨z, hz, fun t ht hyt =>
        absurd (Finset.mem_filter.mpr ⟨ht, hyt⟩) (h2 ▸ Finset.notMem_empty t)⟩
    · obtain ⟨z, hz, hz'⟩ := Finset.exists_min_image _ id h2
      obtain ⟨hzT, hyz⟩ := Finset.mem_filter.mp hz
      exact ⟨z, ⟨hyz, (hT z hzT).2⟩, fun t ht hyt => hz' t (Finset.mem_filter.mpr ⟨ht, hyt⟩)⟩
  have hp : p = 0 := by
    obtain ⟨z, hz, hz'⟩ := hnext a ⟨le_rfl, hab⟩
    refine eq_zero_of_infinite_isRoot p ((Set.Icc_infinite hz.1).mono fun x hx => ?_)
    have h1 := h x ⟨hx.1, hx.2.trans_lt hz.2⟩
    rwa [sum_eq_zero fun t ht => by
      rw [truncPow_of_le (hx.2.trans (hz' t ht (hT t ht).1)), mul_zero], add_zero] at h1
  refine ⟨hp, ?_⟩
  subst hp
  simp only [eval_zero, zero_add] at h
  by_contra! h1
  -- the first knot with a coefficient different from zero
  have hne : (T.filter fun t => c t ≠ 0).Nonempty := by
    obtain ⟨t, ht, hct⟩ := h1
    exact ⟨t, by simp [ht, hct]⟩
  obtain ⟨y, hy, hmin⟩ := Finset.exists_min_image _ id hne
  obtain ⟨hyT, hcy⟩ := Finset.mem_filter.mp hy
  obtain ⟨z, hz, hz'⟩ := hnext y ⟨(hT y hyT).1.le, (hT y hyT).2⟩
  have h2 := h z ⟨(hT y hyT).1.le.trans hz.1.le, hz.2⟩
  rw [sum_eq_single y (fun t ht hty => ?_) (fun h => absurd hyT h), truncPow_of_ge _ hz.1.le] at h2
  · exact (mul_ne_zero hcy (pow_ne_zero _ (sub_ne_zero.mpr hz.1.ne'))) h2
  · rcases lt_or_gt_of_ne hty with h3 | h3
    · have h4 : c t = 0 := by
        by_contra h5
        exact h3.not_ge (hmin t (Finset.mem_filter.mpr ⟨ht, h5⟩))
      rw [h4, zero_mul]
    · rw [truncPow_of_le (hz' t ht h3), mul_zero]

theorem linearIndependent_splineBasis (k : ℕ) (T : Finset ℝ) :
    LinearIndependent ℝ (splineBasis k T) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let p : ℝ[X] := ∑ i : Fin (k + 2), C (g (.inl i)) * X ^ (i : ℕ)
  let c : ℝ → ℝ := fun t => if h : t ∈ T then g (.inr ⟨t, h⟩) else 0
  obtain ⟨l, hl⟩ := T.bddBelow
  obtain ⟨u, hu⟩ := T.bddAbove
  have hlu : min l u ≤ max l u := min_le_max
  have hT : ∀ t ∈ T, t ∈ Ioo (min l u - 1) (max l u + 1) := fun t ht =>
    ⟨by linarith [min_le_left l u, hl ht], by linarith [le_max_right l u, hu ht]⟩
  obtain ⟨hp, hc⟩ := eq_zero_of_add_sum_truncPow (k := k) (T := T) (p := p) (c := c)
      (by linarith) hT fun x _ => by
    have h1 := congrFun hg x
    rw [Fintype.sum_sum_type] at h1
    rw [← Finset.sum_coe_sort T]
    simpa [p, c, splineBasis, eval_finsetSum] using h1
  rintro (i | ⟨t, ht⟩)
  · have h1 := congrArg (fun p => p.coeff i) hp
    simpa [p, finsetSum_coeff, coeff_X_pow, Fin.val_inj] using h1
  · simpa [c, ht] using hc t ht

theorem span_splineBasis (k : ℕ) (T : Finset ℝ) :
    Submodule.span ℝ (Set.range (splineBasis k T)) = splineSpace k T := by
  refine le_antisymm (Submodule.span_le.mpr ?_) fun s hs => ?_
  · rintro _ ⟨i | t, rfl⟩
    · have h := isSpline_eval (k := k) T (p := X ^ (i : ℕ)) (by
        rw [natDegree_X_pow]
        omega)
      exact mem_splineSpace.mpr (by simpa [splineBasis] using h)
    · exact mem_splineSpace.mpr (isSpline_truncPow k t.property)
  · obtain ⟨p, hp, c, h⟩ := isSpline_iff.mp hs
    have h1 : s = ∑ i : Fin (k + 2), p.coeff i • splineBasis k T (.inl i) +
        ∑ t : T, c t • splineBasis k T (.inr t) := by
      ext x
      have h2 : p.eval x = ∑ i ∈ Finset.range (k + 2), p.coeff i * x ^ i := by
        conv_lhs => rw [p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp)]
        simp [eval_finsetSum]
      rw [h x, h2, ← Finset.sum_coe_sort T,
        ← Fin.sum_univ_eq_sum_range (fun i => p.coeff i * x ^ i)]
      simp [splineBasis]
    rw [h1]
    exact Submodule.add_mem _
      (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
      (Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))

/-- **Dimension of the space of splines**: number of knots plus the dimension of the polynomials of
degree at most `k + 1`. -/
theorem finrank_splineSpace (k : ℕ) (T : Finset ℝ) :
    Module.finrank ℝ (splineSpace k T) = #T + k + 2 := by
  rw [← span_splineBasis, finrank_span_eq_card (linearIndependent_splineBasis k T)]
  simp
  omega

end NumericalAnalysis
