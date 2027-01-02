/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Analysis.InnerProductSpace.ConjugateGradient

/-!
# Gaussian quadrature

A quadrature rule for a linear functional `L` on real polynomials, for instance the integral against
a weight. Everything depends on `L` only through its values on polynomials.

## Main results

* `quadExact_card_iff`: a rule with `n` nodes is exact for degree `< n` if and only if its weights
  are the values of `L` on the Lagrange basis.
* `quadExact_add_iff`: it is exact for degree `< n + k` if and only if the nodal polynomial is
  orthogonal to the polynomials of degree `< k`.
* `not_quadExact_of_pos`: for a positive functional the degree `2 n` cannot be reached.
* `QuadExact.weight_pos`: positive weights.
* `exists_gauss_quadrature`: for a positive functional there is a rule with `n` nodes exact for
  degree `< 2 n`; the nodes are eigenvalues of a symmetric operator (Golub and Welsch).
* `abs_integral_sub_quadrature_le`: error from the distance to polynomials.
-/

@[expose] public section

open Polynomial Finset Lagrange
open scoped InnerProductSpace

namespace NumericalAnalysis

variable {ι : Type*} [DecidableEq ι]

/-- The rule with nodes `v` and weights `w` agrees with `L` on polynomials of degree less than
`N`. -/
def QuadExact (L : ℝ[X] →ₗ[ℝ] ℝ) (s : Finset ι) (v w : ι → ℝ) (N : ℕ) : Prop :=
  ∀ p : ℝ[X], p.degree < N → L p = ∑ i ∈ s, w i * p.eval (v i)

variable {L : ℝ[X] →ₗ[ℝ] ℝ} {s : Finset ι} {v w : ι → ℝ}

omit [DecidableEq ι] in
theorem QuadExact.mono {N k : ℕ} (h : QuadExact L s v w N) (hk : k ≤ N) : QuadExact L s v w k :=
  fun p hp => h p (hp.trans_le (by exact_mod_cast hk))

/-- Interpolatory rules: the weights are the values of `L` on the Lagrange basis. -/
theorem quadExact_card_iff (hv : Set.InjOn v s) :
    QuadExact L s v w #s ↔ ∀ i ∈ s, w i = L (Lagrange.basis s v i) := by
  constructor
  · intro h i hi
    rw [h _ (by
        rw [degree_basis hv hi]
        exact_mod_cast Nat.sub_lt (card_pos.mpr ⟨i, hi⟩) one_pos),
      sum_eq_single_of_mem i hi fun j hj hji => by
        rw [eval_basis_of_ne hji.symm hj, mul_zero], eval_basis_self hv hi, mul_one]
  · intro h p hp
    conv_lhs => rw [eq_interpolate hv hp, interpolate_apply, map_sum]
    exact sum_congr rfl fun i hi => by
      rw [← smul_eq_C_mul, map_smul, h i hi, smul_eq_mul, mul_comm]

omit [DecidableEq ι] in
/-- **Degree of exactness**: an interpolatory rule with `n` nodes gains `k` degrees if and only if
the nodal polynomial is orthogonal to the polynomials of degree less than `k`. -/
theorem quadExact_add_iff (h : QuadExact L s v w #s) (k : ℕ) :
    QuadExact L s v w (#s + k) ↔ ∀ p : ℝ[X], p.degree < k → L (nodal s v * p) = 0 := by
  constructor
  · intro hk p hp
    rw [hk _ (by
      rw [degree_mul, degree_nodal, Nat.cast_add]
      exact WithBot.add_lt_add_left (WithBot.natCast_ne_bot _) hp)]
    exact sum_eq_zero fun i hi => by rw [eval_mul, eval_nodal_at_node hi, zero_mul, mul_zero]
  · intro hk p hp
    have hm : (nodal s v).Monic := nodal_monic
    -- division by the nodal polynomial
    have hr : (p %ₘ nodal s v).degree < #s := by
      have := degree_modByMonic_lt p hm
      rwa [degree_nodal] at this
    have hq : (p /ₘ nodal s v).degree < k := by
      by_contra! hge
      rcases eq_or_ne (p /ₘ nodal s v) 0 with h0 | h0
      · rw [h0, degree_zero] at hge
        exact absurd hge (by simp)
      have h1 : (nodal s v * (p /ₘ nodal s v)).degree ≤ p.degree := by
        rcases le_or_gt (nodal s v).degree p.degree with h2 | h2
        · rw [degree_mul, degree_add_divByMonic hm h2]
        · exact absurd ((divByMonic_eq_zero_iff hm).mpr h2) h0
      rw [degree_mul, degree_nodal] at h1
      have h2 : ((#s + k : ℕ) : WithBot ℕ) ≤ #s + (p /ₘ nodal s v).degree := by
        rw [Nat.cast_add]; gcongr
      exact (h2.trans h1).not_gt hp
    conv_lhs => rw [← modByMonic_add_div p (nodal s v)]
    rw [map_add, hk _ hq, add_zero, h _ hr]
    refine sum_congr rfl fun i hi => ?_
    conv_rhs => rw [← modByMonic_add_div p (nodal s v)]
    rw [eval_add, eval_mul, eval_nodal_at_node hi, zero_mul, add_zero]

omit [DecidableEq ι] in
/-- For a positive functional no rule with `n` nodes is exact in degree `2 n`. -/
theorem not_quadExact_of_pos (hL : ∀ p : ℝ[X], p ≠ 0 → 0 < L (p * p)) :
    ¬ QuadExact L s v w (2 * #s + 1) := by
  intro h
  have h1 := hL (nodal s v) nodal_ne_zero
  rw [h _ (by rw [degree_mul, degree_nodal]; norm_cast; omega), sum_eq_zero fun i hi => by
    rw [eval_mul, eval_nodal_at_node hi, zero_mul, mul_zero]] at h1
  exact h1.false

omit [DecidableEq ι] in
/-- For a positive functional, exactness in degree `2 n - 2` gives positive weights. -/
theorem QuadExact.weight_pos (hL : ∀ p : ℝ[X], p ≠ 0 → 0 < L (p * p)) (hv : Set.InjOn v s)
    (h : QuadExact L s v w (2 * #s - 1)) {i : ι} (hi : i ∈ s) : 0 < w i := by
  classical
  have hs := card_pos.mpr ⟨i, hi⟩
  have h1 := hL _ (basis_ne_zero hv hi)
  rw [h _ (by rw [degree_mul, degree_basis hv hi]; norm_cast; omega),
    sum_eq_single_of_mem i hi fun j hj hji => by
      rw [eval_mul, eval_basis_of_ne hji.symm hj, zero_mul, mul_zero],
    eval_mul, eval_basis_self hv hi, mul_one, mul_one] at h1
  exact h1

/-- **Gaussian quadrature**: a positive functional has a rule with `n` distinct nodes and positive
weights, exact for degree less than `2 n`. -/
theorem exists_gauss_quadrature (hL : ∀ p : ℝ[X], p ≠ 0 → 0 < L (p * p)) (n : ℕ) :
    ∃ x w : Fin n → ℝ, Function.Injective x ∧ (∀ i, 0 < w i) ∧
      QuadExact L univ x w (2 * n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun p hp => ?_⟩
    have : p = 0 := by
      rw [← degree_eq_bot]
      exact Nat.WithBot.lt_zero_iff.mp (by simpa using hp)
    simp [this]
  -- `L (p q)` is an inner product on polynomials
  let core : InnerProductSpace.Core ℝ ℝ[X] :=
    { inner := fun p q => L (p * q)
      conj_inner_symm := fun p q => by simp [mul_comm]
      re_inner_nonneg := fun p => by
        rcases eq_or_ne p 0 with rfl | hp
        · simp
        · simpa using (hL p hp).le
      add_left := fun p q r => by rw [add_mul, map_add]
      smul_left := fun p q r => by simp
      definite := fun p hp => by
        by_contra h0
        exact (hL p h0).ne' hp }
  let _ : NormedAddCommGroup ℝ[X] := core.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ ℝ[X] := InnerProductSpace.ofCore core.toCore
  have hinner : ∀ p q : ℝ[X], ⟪p, q⟫_ℝ = L (p * q) := fun _ _ => rfl
  -- multiplication by `X`, compressed to the polynomials of degree less than `n`
  let V := degreeLT ℝ n
  have : FiniteDimensional ℝ V := Module.Finite.equiv (degreeLTEquiv ℝ n).symm
  let T : V →ₗ[ℝ] V := V.orthogonalProjectionOnto.toLinearMap ∘ₗ LinearMap.mulLeft ℝ X ∘ₗ V.subtype
  have hTin : ∀ p q : V, ⟪T p, q⟫_ℝ = L (X * (p : ℝ[X]) * (q : ℝ[X])) := fun p q =>
    V.inner_orthogonalProjectionOnto_eq_of_mem_right q (X * (p : ℝ[X]))
  have hT : T.IsSymmetric := fun p q => by
    rw [hTin, real_inner_comm, hTin]; congr 1; ring
  have hXV : ∀ i < n, (X ^ i : ℝ[X]) ∈ V := fun i hi =>
    mem_degreeLT.mpr ((degree_X_pow_le i).trans_lt (by exact_mod_cast hi))
  let e : V := ⟨1, by simpa using hXV 0 hn⟩
  have hpow : ∀ i < n, (((T ^ i) e : V) : ℝ[X]) = X ^ i := fun i => by
    induction i with
    | zero => exact fun _ => by simp [e]
    | succ i ih =>
      intro hi
      rw [pow_succ', mul_apply_eq_comp]
      change ((V.orthogonalProjectionOnto (X * (((T ^ i) e : V) : ℝ[X])) : V) : ℝ[X]) = _
      rw [ih (by omega), ← pow_succ']
      exact congrArg Subtype.val (V.orthogonalProjectionOnto_mem_subspace_eq_self ⟨_, hXV _ hi⟩)
  -- moments of `L` up to degree `2 n - 1`
  have hmom : ∀ i < 2 * n, L (X ^ i) = ⟪(T ^ i) e, e⟫_ℝ := fun i hi => by
    have hsymm : ∀ j k, ⟪(T ^ (j + k)) e, e⟫_ℝ = ⟪(T ^ j) e, (T ^ k) e⟫_ℝ := fun j k => by
      rw [add_comm, pow_add, mul_apply_eq_comp, (hT.pow k)]
    rcases lt_or_ge i n with h | h
    · change _ = L ((((T ^ i) e : V) : ℝ[X]) * 1)
      rw [hpow i h, mul_one]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      rw [hsymm, pow_succ', mul_apply_eq_comp, hTin, hpow m (by omega), hpow j (by omega)]
      congr 1
      rw [Nat.succ_eq_add_one]
      ring
  let b := hT.eigenvectorBasis (n := n) ((degreeLTEquiv ℝ n).finrank_eq.trans (by simp))
  let x := hT.eigenvalues (n := n) ((degreeLTEquiv ℝ n).finrank_eq.trans (by simp))
  have hb : ∀ i, T (b i) = x i • b i := hT.apply_eigenvectorBasis _
  have hexact : QuadExact L univ x (fun i => ⟪b i, e⟫_ℝ ^ 2) (2 * n) := by
    have hX : ∀ i < 2 * n, L (X ^ i) = ∑ j, ⟪b j, e⟫_ℝ ^ 2 * x j ^ i := fun i hi => by
      rw [hmom i hi, ← b.sum_inner_mul_inner]
      refine sum_congr rfl fun j _ => ?_
      have h1 := inner_aeval_eq hT (hb j) (X ^ i) e
      simp only [map_pow, aeval_X, eval_pow, eval_X] at h1
      rw [real_inner_comm, h1]
      ring
    intro p hp
    have hdeg : ∀ i ∈ p.support, i < 2 * n := fun i hi => by
      have := (le_degree_of_mem_supp i hi).trans_lt hp
      exact_mod_cast this
    conv_lhs => rw [p.as_sum_support_C_mul_X_pow, map_sum]
    have h2 : ∀ y, p.eval y = ∑ i ∈ p.support, p.coeff i * y ^ i := fun y => by
      conv_lhs => rw [p.as_sum_support_C_mul_X_pow]
      simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    simp only [h2, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    rw [← smul_eq_C_mul, map_smul, hX i (hdeg i hi), smul_eq_mul, mul_sum]
    exact sum_congr rfl fun j _ => by ring
  -- repeated nodes would leave a nonzero polynomial of degree less than `n` with zero norm
  have hinj : Function.Injective x := by
    by_contra hni
    let N := univ.image x
    have hN : #N < n := by
      have h1 : #N ≤ n := card_image_le.trans (by simp)
      refine lt_of_le_of_ne h1 fun h2 => hni ?_
      exact fun i j hij =>
        card_image_iff.mp (h2.trans (by simp)) (mem_coe.mpr (mem_univ i))
          (mem_coe.mpr (mem_univ j)) hij
    have h1 := hL (nodal N id) nodal_ne_zero
    have hnode : ∀ i, eval (x i) (nodal N id) = 0 := fun i =>
      eval_nodal_at_node (v := id) (mem_image_of_mem x (mem_univ i))
    rw [hexact _ (by rw [degree_mul, degree_nodal]; norm_cast; omega), sum_eq_zero fun i _ => by
      rw [eval_mul, hnode, zero_mul, mul_zero]] at h1
    exact h1.false
  exact ⟨x, _, hinj, fun i => (hexact.mono (by simp)).weight_pos hL hinj.injOn (mem_univ i),
    hexact⟩

omit [DecidableEq ι] in
/-- Error of a rule with nonnegative weights on `[a, b]`, exact on the polynomial `p`: twice the
length of the interval times the distance of `f` from `p`. -/
theorem abs_integral_sub_quadrature_le {f : ℝ → ℝ} {a b E : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f MeasureTheory.volume a b) (hv : ∀ i ∈ s, v i ∈ Set.Icc a b)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = b - a) {p : ℝ[X]}
    (hp : ∫ t in a..b, p.eval t = ∑ i ∈ s, w i * p.eval (v i))
    (hE : ∀ t ∈ Set.Icc a b, |f t - p.eval t| ≤ E) :
    |(∫ t in a..b, f t) - ∑ i ∈ s, w i * f (v i)| ≤ 2 * (b - a) * E := by
  have h1 : (∫ t in a..b, f t) - ∑ i ∈ s, w i * f (v i) =
      (∫ t in a..b, (f t - p.eval t)) - ∑ i ∈ s, w i * (f (v i) - p.eval (v i)) := by
    rw [intervalIntegral.integral_sub hf (p.continuous.intervalIntegrable _ _), hp]
    simp only [mul_sub, sum_sub_distrib]
    ring
  have h2 : |∫ t in a..b, (f t - p.eval t)| ≤ E * (b - a) := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := E)
      (f := fun t => f t - p.eval t) fun t ht => by
        rw [Set.uIoc_of_le hab] at ht
        exact hE t (Set.Ioc_subset_Icc_self ht)
    rwa [abs_of_nonneg (sub_nonneg.mpr hab)] at this
  have h3 : |∑ i ∈ s, w i * (f (v i) - p.eval (v i))| ≤ (b - a) * E := by
    rw [← hsum, sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
    rw [abs_mul, abs_of_nonneg (hw i hi)]
    exact mul_le_mul_of_nonneg_left (hE _ (hv i hi)) (hw i hi)
  rw [h1]
  exact (abs_sub _ _).trans (by linarith)

/-- The integral on `[a, b]`, `a < b`, is a positive functional: the theorems above apply to it. -/
theorem integral_mul_self_pos {a b : ℝ} (hab : a < b) {p : ℝ[X]} (hp : p ≠ 0) :
    0 < ∫ t in a..b, (p * p).eval t := by
  refine intervalIntegral.integral_pos hab (p * p).continuous.continuousOn
    (fun t _ => by rw [eval_mul]; exact mul_self_nonneg _) ?_
  by_contra! h
  -- otherwise `p` has infinitely many roots
  refine hp (eq_zero_of_infinite_isRoot p ((Set.Icc_infinite hab).mono fun t ht => ?_))
  have := h t ht
  rw [eval_mul] at this
  exact mul_self_eq_zero.mp (le_antisymm this (mul_self_nonneg _))

end NumericalAnalysis
