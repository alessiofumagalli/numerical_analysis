/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import Mathlib

/-!
# Hermite interpolation

The nodes are a multiset `z`: at a node repeated `m` times the values of the derivatives of order
less than `m` are given. Lagrange interpolation has distinct nodes, Taylor's polynomial has one node
repeated.

## Main results

* `exists_isHermiteInterpolant`, `IsHermiteInterpolant.unique`: there is exactly one interpolating
  polynomial of degree less than the number of nodes.
* `hermiteInterpolant_cons`, `sub_mul_divDiff_cons_cons`: Newton's form and the recursion of the
  divided differences, also with repeated nodes.
* `exists_iteratedDeriv_eq_zero`: Rolle's theorem with multiplicities.
* `exists_divDiff_eq`: a divided difference with `n + 1` nodes is `f⁽ⁿ⁾(ξ) / n!`.
* `IsHermiteInterpolant.exists_sub_eq`: error `f⁽ᴺ⁾(ξ) / N! ∏ (x - y)`, where `N` is the number of
  nodes.
-/

@[expose] public section

open Finset Polynomial

namespace NumericalAnalysis

section Algebra

variable {K : Type*} [Field K] [DecidableEq K]

/-- `p` has the derivatives `c y j` at the nodes `y`, for `j` less than the multiplicity of `y`, and
its degree is less than the number of nodes. -/
structure IsHermiteInterpolant (z : Multiset K) (c : K → ℕ → K) (p : K[X]) : Prop where
  degree_lt : p.degree < Multiset.card z
  eval_eq (y : K) (j : ℕ) (hj : j < z.count y) : (derivative^[j] p).eval y = c y j

variable {z : Multiset K} {c : K → ℕ → K} {p q : K[X]}

/-- The derivatives of order less than the multiplicity of the nodes are zero for the multiples of
the nodal polynomial. -/
theorem eval_iterate_derivative_eq_zero_of_dvd (h : (z.map fun a => X - C a).prod ∣ p) {y : K}
    {j : ℕ} (hj : j < z.count y) : (derivative^[j] p).eval y = 0 := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  refine isRoot_iterate_derivative_of_lt_rootMultiplicity (hj.trans_le ?_)
  have h1 := Multiset.count_le_of_le y (roots.le_of_dvd hp h)
  rwa [roots_multiset_prod_X_sub_C, count_roots] at h1

variable [CharZero K]

/-- With zero data the interpolant is zero. -/
theorem IsHermiteInterpolant.eq_zero (h : IsHermiteInterpolant z 0 p) : p = 0 := by
  by_contra hp
  have h1 : z ≤ p.roots := Multiset.le_iff_count.mpr fun y => by
    rw [count_roots]
    rcases Nat.eq_zero_or_pos (z.count y) with h0 | h0
    · omega
    · have h2 := lt_rootMultiplicity_of_isRoot_iterate_derivative (n := z.count y - 1) hp
        fun j hj => h.eval_eq y j (by omega)
      omega
  have h2 := (Multiset.card_le_card h1).trans (card_roots' p)
  exact h2.not_gt ((natDegree_lt_iff_degree_lt hp).mpr h.degree_lt)

/-- **Uniqueness of the interpolant**. -/
theorem IsHermiteInterpolant.unique (hp : IsHermiteInterpolant z c p)
    (hq : IsHermiteInterpolant z c q) : p = q :=
  sub_eq_zero.mp (IsHermiteInterpolant.eq_zero (z := z)
    ⟨(degree_sub_le _ _).trans_lt (max_lt hp.degree_lt hq.degree_lt), fun y j hj => by
      rw [iterate_derivative_sub, eval_sub, hp.eval_eq y j hj, hq.eval_eq y j hj, sub_self]
      rfl⟩)

/-- **Existence of the interpolant**. -/
theorem exists_isHermiteInterpolant (z : Multiset K) (c : K → ℕ → K) :
    ∃ p, IsHermiteInterpolant z c p := by
  let N := Multiset.card z
  let ι := Σ y : z.toFinset, Fin (z.count (y : K))
  let L : degreeLT K N →ₗ[K] ι → K := LinearMap.pi fun i =>
    (leval (i.1 : K)).comp ((derivative ^ (i.2 : ℕ)).comp (degreeLT K N).subtype)
  have hL : ∀ (p : degreeLT K N) (i : ι), L p i = (derivative^[i.2] (p : K[X])).eval (i.1 : K) :=
    fun p i => by simp [L, pow_apply_eq_iterate]
  have hmem : ∀ {y : K} {j : ℕ}, j < z.count y → y ∈ z.toFinset := fun hj =>
    Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (Nat.zero_lt_of_lt hj))
  have hinj : Function.Injective L := (injective_iff_map_eq_zero L).mpr fun p hp =>
    Subtype.ext (IsHermiteInterpolant.eq_zero (z := z)
      ⟨mem_degreeLT.mp p.property, fun y j hj => by
        have h1 := congrFun hp ⟨⟨y, hmem hj⟩, ⟨j, hj⟩⟩
        rwa [hL] at h1⟩)
  have : FiniteDimensional K (degreeLT K N) := (degreeLTEquiv K N).symm.finiteDimensional
  have hdim : Module.finrank K (degreeLT K N) = Module.finrank K (ι → K) := by
    rw [(degreeLTEquiv K N).finrank_eq, Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card,
      Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [sum_coe_sort z.toFinset fun y => z.count y]
    exact (Multiset.toFinset_sum_count_eq z).symm
  obtain ⟨p, hp⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
    fun i => c i.1 i.2
  refine ⟨p, mem_degreeLT.mp p.property, fun y j hj => ?_⟩
  have h1 := congrFun hp ⟨⟨y, hmem hj⟩, ⟨j, hj⟩⟩
  rwa [hL] at h1

/-- The polynomial that interpolates the data `c` at the nodes `z`. -/
noncomputable def hermiteInterpolant (z : Multiset K) (c : K → ℕ → K) : K[X] :=
  (exists_isHermiteInterpolant z c).choose

theorem isHermiteInterpolant_hermiteInterpolant (z : Multiset K) (c : K → ℕ → K) :
    IsHermiteInterpolant z c (hermiteInterpolant z c) :=
  (exists_isHermiteInterpolant z c).choose_spec

/-- The interpolant depends only on the data at the nodes. -/
theorem hermiteInterpolant_congr {d : K → ℕ → K} (h : ∀ y, ∀ j < z.count y, c y j = d y j) :
    hermiteInterpolant z c = hermiteInterpolant z d :=
  have h1 := isHermiteInterpolant_hermiteInterpolant z c
  IsHermiteInterpolant.unique ⟨h1.degree_lt, fun y j hj => (h1.eval_eq y j hj).trans (h y j hj)⟩
    (isHermiteInterpolant_hermiteInterpolant z d)

/-- A polynomial of degree less than the number of the nodes is its own interpolant. -/
theorem hermiteInterpolant_eval (h : p.degree < Multiset.card z) :
    hermiteInterpolant z (fun y j => (derivative^[j] p).eval y) = p :=
  (isHermiteInterpolant_hermiteInterpolant z _).unique ⟨h, fun _ _ _ => rfl⟩

/-! ### Divided differences -/

/-- **Divided difference**: the last coefficient of the interpolant. -/
noncomputable def divDiff (z : Multiset K) (c : K → ℕ → K) : K :=
  (hermiteInterpolant z c).coeff (Multiset.card z - 1)

/-- **Newton's form of the interpolant**: one more node adds a multiple of the product of the other
ones. -/
theorem hermiteInterpolant_cons (y : K) (z : Multiset K) (c : K → ℕ → K) :
    hermiteInterpolant (y ::ₘ z) c =
      hermiteInterpolant z c + C (divDiff (y ::ₘ z) c) * (z.map fun a => X - C a).prod := by
  set p := hermiteInterpolant (y ::ₘ z) c
  set ω := (z.map fun a => X - C a).prod
  have hp := isHermiteInterpolant_hermiteInterpolant (y ::ₘ z) c
  have hω : ω.natDegree = Multiset.card z := natDegree_multiset_prod_X_sub_C_eq_card z
  have hωm : ω.coeff (Multiset.card z) = 1 := by
    rw [← hω]
    exact (monic_multisetProd_X_sub_C z).coeff_natDegree
  have hcoeff : divDiff (y ::ₘ z) c = p.coeff (Multiset.card z) := by
    rw [divDiff, Multiset.card_cons, Nat.add_sub_cancel]
  refine eq_add_of_sub_eq (IsHermiteInterpolant.unique (z := z) (c := c) ⟨?_, fun a j hj => ?_⟩
    (isHermiteInterpolant_hermiteInterpolant z c))
  · rw [degree_lt_iff_coeff_zero]
    intro m hm
    rw [coeff_sub, coeff_C_mul, hcoeff]
    rcases hm.eq_or_lt with rfl | hm
    · rw [hωm, mul_one, sub_self]
    · have h1 : p.coeff m = 0 := coeff_eq_zero_of_degree_lt (hp.degree_lt.trans_le (by
        rw [Multiset.card_cons]
        exact_mod_cast hm))
      rw [h1, coeff_eq_zero_of_natDegree_lt (hω.trans_lt hm), mul_zero, sub_zero]
  · rw [iterate_derivative_sub, iterate_derivative_C_mul, eval_sub, eval_mul, eval_C,
      eval_iterate_derivative_eq_zero_of_dvd dvd_rfl hj, mul_zero, sub_zero]
    exact hp.eval_eq a j (hj.trans_le (Multiset.count_le_count_cons a y z))

theorem hermiteInterpolant_zero (c : K → ℕ → K) : hermiteInterpolant 0 c = 0 :=
  (isHermiteInterpolant_hermiteInterpolant 0 c).unique ⟨by simp [bot_lt_iff_ne_bot], by simp⟩

/-- Newton's form with the nodes `x 0, …, x (n - 1)`, also repeated. -/
theorem hermiteInterpolant_range (x : ℕ → K) (c : K → ℕ → K) (n : ℕ) :
    hermiteInterpolant ((Multiset.range n).map x) c = ∑ i ∈ range n,
      C (divDiff ((Multiset.range (i + 1)).map x) c) * ∏ j ∈ range i, (X - C (x j)) := by
  induction n with
  | zero => simp [hermiteInterpolant_zero]
  | succ n ih =>
    rw [sum_range_succ, ← ih, Multiset.range_succ, Multiset.map_cons, hermiteInterpolant_cons,
      Multiset.map_map]
    rfl

/-- **Recursion of the divided differences**. -/
theorem sub_mul_divDiff_cons_cons (a b : K) (z : Multiset K) (c : K → ℕ → K) :
    (a - b) * divDiff (a ::ₘ b ::ₘ z) c = divDiff (a ::ₘ z) c - divDiff (b ::ₘ z) c := by
  set ω := (z.map fun a => X - C a).prod
  have h1 := hermiteInterpolant_cons a (b ::ₘ z) c
  have h2 := hermiteInterpolant_cons b (a ::ₘ z) c
  rw [show b ::ₘ a ::ₘ z = a ::ₘ b ::ₘ z from Multiset.cons_swap b a z, h1, hermiteInterpolant_cons,
    hermiteInterpolant_cons] at h2
  simp only [Multiset.map_cons, Multiset.prod_cons] at h2
  have h3 : C ((a - b) * divDiff (a ::ₘ b ::ₘ z) c - (divDiff (a ::ₘ z) c - divDiff (b ::ₘ z) c)) *
      ω = 0 := by
    simp only [C_sub, C_mul]
    linear_combination h2
  rcases mul_eq_zero.mp h3 with h4 | h4
  · exact sub_eq_zero.mp (C_eq_zero.mp h4)
  · exact absurd h4 (monic_multisetProd_X_sub_C z).ne_zero

theorem divDiff_singleton (a : K) (c : K → ℕ → K) : divDiff {a} c = c a 0 := by
  have h := isHermiteInterpolant_hermiteInterpolant {a} c
  have h1 := h.eval_eq a 0 (by simp)
  obtain ⟨k, hk⟩ := natDegree_eq_zero.mp (natDegree_eq_zero_iff_degree_le_zero.mpr
    (Nat.WithBot.lt_one_iff_le_zero.mp (by simpa using h.degree_lt)))
  rw [divDiff, ← h1, ← hk]
  simp

/-- With distinct nodes the divided difference is a combination of the values. -/
theorem divDiff_finset (s : Finset K) (c : K → ℕ → K) :
    divDiff s.val c = ∑ y ∈ s, c y 0 / ∏ a ∈ s.erase y, (y - a) := by
  have h := isHermiteInterpolant_hermiteInterpolant s.val c
  rw [divDiff, card_val, Lagrange.coeff_eq_sum (v := id) Function.injective_id.injOn h.degree_lt]
  exact sum_congr rfl fun y hy => by
    rw [← h.eval_eq y 0 (Multiset.count_pos.mpr hy)]
    rfl

/-- **The error is a divided difference** with the point as one more node. -/
theorem sub_eval_hermiteInterpolant (z : Multiset K) (c : K → ℕ → K) (x : K) :
    c x 0 - (hermiteInterpolant z c).eval x =
      divDiff (x ::ₘ z) c * (z.map fun y => x - y).prod := by
  have h := (isHermiteInterpolant_hermiteInterpolant (x ::ₘ z) c).eval_eq x 0 (by simp)
  rw [Function.iterate_zero, id, hermiteInterpolant_cons, eval_add, eval_mul, eval_C,
    eval_multiset_prod, Multiset.map_map] at h
  simp only [Function.comp_def, eval_sub, eval_X, eval_C] at h
  rw [← h, add_sub_cancel_left]

end Algebra

/-! ### Rolle's theorem -/

/-- Between the zeros of `g` there are zeros of `g'`, one less than the zeros of `g`. -/
theorem exists_deriv_zeros {g : ℝ → ℝ} (hg : Continuous g) {s : Finset ℝ} (hs : s.Nonempty)
    (h0 : ∀ y ∈ s, g y = 0) : ∃ t : Finset ℝ, #t + 1 = #s ∧ Disjoint s t ∧
      ∀ c ∈ t, deriv g c = 0 ∧ ∃ y ∈ s, ∃ z ∈ s, y < c ∧ c < z := by
  induction s using Finset.induction_on_max with
  | empty => exact absurd hs not_nonempty_empty
  | insert a s ha ih =>
    have has : a ∉ s := fun h => (ha a h).false
    rcases s.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, by simp, disjoint_empty_right _, by simp⟩
    obtain ⟨t, ht, hst, h1⟩ := ih hne fun y hy => h0 y (mem_insert_of_mem hy)
    let b := s.max' hne
    have hb : b ∈ s := s.max'_mem hne
    obtain ⟨c, hc, hc0⟩ := exists_deriv_eq_zero (ha b hb) hg.continuousOn
      ((h0 b (mem_insert_of_mem hb)).trans (h0 a (mem_insert_self a s)).symm)
    have htb : ∀ d ∈ t, d < b := fun d hd => by
      obtain ⟨-, -, -, z, hz, -, hdz⟩ := h1 d hd
      exact hdz.trans_le (s.le_max' z hz)
    have hct : c ∉ t := fun h => (htb c h).not_gt hc.1
    have hcs : c ∉ s := fun h => (s.le_max' c h).not_gt hc.1
    refine ⟨insert c t, by rw [card_insert_of_notMem hct, card_insert_of_notMem has, ht], ?_,
      fun d hd => ?_⟩
    · rw [disjoint_insert_left, disjoint_insert_right]
      refine ⟨fun h => ?_, hcs, hst⟩
      rcases mem_insert.mp h with h | h
      · exact hc.2.ne h.symm
      · exact (htb a h).not_gt (ha b hb)
    · rcases mem_insert.mp hd with rfl | hd
      · exact ⟨hc0, b, mem_insert_of_mem hb, a, mem_insert_self a s, hc.1, hc.2⟩
      · obtain ⟨h2, y, hy, z, hz, h3⟩ := h1 d hd
        exact ⟨h2, y, mem_insert_of_mem hy, z, mem_insert_of_mem hz, h3⟩

/-- **Rolle's theorem with multiplicities**: if `g` has more than `n` zeros, counted with their
multiplicities, its derivative of order `n` has a zero. -/
theorem exists_iteratedDeriv_eq_zero {n : ℕ} {g : ℝ → ℝ} (hg : ContDiff ℝ n g) {a b : ℝ}
    {z : Multiset ℝ} (hz : ∀ y ∈ z, y ∈ Set.Icc a b) (hn : n < Multiset.card z)
    (h0 : ∀ y, ∀ j < z.count y, j ≤ n → iteratedDeriv j g y = 0) :
    ∃ ξ ∈ Set.Icc a b, iteratedDeriv n g ξ = 0 := by
  induction n generalizing g z with
  | zero =>
    obtain ⟨y, hy⟩ := Multiset.card_pos_iff_exists_mem.mp hn
    exact ⟨y, hz y hy, h0 y 0 (Multiset.count_pos.mpr hy) le_rfl⟩
  | succ n ih =>
    let s := z.toFinset
    have hs : ∀ {y}, y ∈ s ↔ y ∈ z := Multiset.mem_toFinset
    obtain ⟨y₀, hy₀⟩ := Multiset.card_pos_iff_exists_mem.mp (Nat.zero_lt_of_lt hn)
    obtain ⟨t, ht, hst, h1⟩ := exists_deriv_zeros hg.continuous ⟨y₀, hs.mpr hy₀⟩ fun y hy => by
      simpa using h0 y 0 (Multiset.count_pos.mpr (hs.mp hy)) (Nat.zero_le _)
    have hsz : s.val ≤ z := Multiset.dedup_le z
    have hg' : ContDiff ℝ n (deriv g) := (contDiff_succ_iff_deriv.mp (by exact_mod_cast hg)).2.2
    have hcount : ∀ y, (z - s.val + t.val).count y = z.count y - s.val.count y + t.val.count y :=
      fun y => by rw [Multiset.count_add, Multiset.count_sub]
    obtain ⟨ξ, hξ, h2⟩ := ih hg' (z := z - s.val + t.val) (fun y hy => by
        rcases Multiset.mem_add.mp hy with hy | hy
        · exact hz y (Multiset.mem_of_le (Multiset.sub_le_self _ _) hy)
        · obtain ⟨-, u, hu, v, hv, h3, h4⟩ := h1 y hy
          exact ⟨(hz u (hs.mp hu)).1.trans h3.le, h4.le.trans (hz v (hs.mp hv)).2⟩)
      (by
        have h3 := Multiset.card_le_card hsz
        rw [Multiset.card_add, Multiset.card_sub hsz]
        simp only [card_val] at h3 ⊢
        omega)
      fun y j hj hjn => by
        rw [← iteratedDeriv_succ']
        rw [hcount] at hj
        by_cases hy : y ∈ s
        · rw [Multiset.count_eq_one_of_mem s.nodup hy,
            Multiset.count_eq_zero_of_notMem (disjoint_left.mp hst hy)] at hj
          exact h0 y (j + 1) (by omega) (by omega)
        · rw [Multiset.count_eq_zero_of_notMem fun h => hy (hs.mpr h)] at hj
          have h3 := Multiset.nodup_iff_count_le_one.mp t.nodup y
          obtain rfl : j = 0 := by omega
          simpa using (h1 y (Multiset.count_pos.mp (by omega))).1
    exact ⟨ξ, hξ, by rwa [iteratedDeriv_succ']⟩

/-! ### Error -/

/-- The iterated derivative of a polynomial function is the one of the polynomial. -/
theorem iteratedDeriv_eval (n : ℕ) (q : ℝ[X]) :
    iteratedDeriv n (fun t => q.eval t) = fun t => (derivative^[n] q).eval t := by
  induction n generalizing q with
  | zero => simp
  | succ n ih =>
    have h : deriv (fun t => q.eval t) = fun t => (derivative q).eval t := by
      ext t
      exact Polynomial.deriv q
    rw [iteratedDeriv_succ', h, ih, Function.iterate_succ_apply]

/-- **Mean value theorem for the divided differences**. -/
theorem exists_divDiff_eq {n : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ n f) {a b : ℝ} {z : Multiset ℝ}
    (hz : ∀ y ∈ z, y ∈ Set.Icc a b) (hn : Multiset.card z = n + 1) :
    ∃ ξ ∈ Set.Icc a b,
      divDiff z (fun y j => iteratedDeriv j f y) = iteratedDeriv n f ξ / n.factorial := by
  set p := hermiteInterpolant z fun y j => iteratedDeriv j f y
  have hp := isHermiteInterpolant_hermiteInterpolant z fun y j => iteratedDeriv j f y
  have hpc : ∀ j : ℕ, ContDiff ℝ j fun t => p.eval t := fun j => by
    simpa using Polynomial.contDiff_aeval (𝕜 := ℝ) p j
  have hg : ∀ j ≤ n, ∀ t, iteratedDeriv j (fun t => f t - p.eval t) t =
      iteratedDeriv j f t - (derivative^[j] p).eval t := fun j hj t => by
    rw [iteratedDeriv_fun_sub (hf.contDiffAt.of_le (by exact_mod_cast hj)) (hpc j).contDiffAt,
      iteratedDeriv_eval]
  obtain ⟨ξ, hξ, h⟩ := exists_iteratedDeriv_eq_zero (hf.sub (hpc n)) hz (by omega)
    fun y j hj hjn => (hg j hjn y).trans (sub_eq_zero.mpr (hp.eval_eq y j hj).symm)
  refine ⟨ξ, hξ, ?_⟩
  -- the derivative of order `n` of `p` is constant
  have h1 : derivative^[n] p = C (n.factorial * p.coeff n) := by
    ext k
    rw [coeff_iterate_derivative]
    rcases eq_or_ne k 0 with rfl | hk
    · rw [coeff_C_zero, zero_add, Nat.descFactorial_self, nsmul_eq_mul]
    · rw [coeff_C_of_ne_zero hk, coeff_eq_zero_of_degree_lt
        (hp.degree_lt.trans_le (by rw [hn]; norm_cast; omega)), smul_zero]
  rw [hg n le_rfl, h1, eval_C, sub_eq_zero] at h
  have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
  rw [h, mul_div_cancel_left₀ _ hfac, divDiff, hn, Nat.add_sub_cancel]

/-- **Error of the Hermite interpolation**, in the form of Lagrange. -/
theorem IsHermiteInterpolant.exists_sub_eq {z : Multiset ℝ} {f : ℝ → ℝ} {p : ℝ[X]}
    (h : IsHermiteInterpolant z (fun y j => iteratedDeriv j f y) p)
    (hf : ContDiff ℝ (Multiset.card z) f) {a b x : ℝ} (hz : ∀ y ∈ z, y ∈ Set.Icc a b)
    (hx : x ∈ Set.Icc a b) : ∃ ξ ∈ Set.Icc a b, f x - p.eval x =
      iteratedDeriv (Multiset.card z) f ξ / (Multiset.card z).factorial *
        (z.map fun y => x - y).prod := by
  obtain ⟨ξ, hξ, h1⟩ := exists_divDiff_eq hf (z := x ::ₘ z)
    (Multiset.forall_mem_cons.mpr ⟨hx, hz⟩) (Multiset.card_cons x z)
  refine ⟨ξ, hξ, ?_⟩
  rw [← h1, ← sub_eval_hermiteInterpolant, h.unique (isHermiteInterpolant_hermiteInterpolant z _),
    iteratedDeriv_zero]

/-- Error bound with the constant `M / N!`. -/
theorem IsHermiteInterpolant.abs_sub_le {z : Multiset ℝ} {f : ℝ → ℝ} {p : ℝ[X]}
    (h : IsHermiteInterpolant z (fun y j => iteratedDeriv j f y) p)
    (hf : ContDiff ℝ (Multiset.card z) f) {a b x M : ℝ} (hz : ∀ y ∈ z, y ∈ Set.Icc a b)
    (hx : x ∈ Set.Icc a b) (hM : ∀ t ∈ Set.Icc a b, |iteratedDeriv (Multiset.card z) f t| ≤ M) :
    |f x - p.eval x| ≤ M / (Multiset.card z).factorial * |(z.map fun y => x - y).prod| := by
  obtain ⟨ξ, hξ, h1⟩ := h.exists_sub_eq hf hz hx
  rw [h1, abs_mul, abs_div, Nat.abs_cast]
  gcongr
  exact hM ξ hξ

end NumericalAnalysis
