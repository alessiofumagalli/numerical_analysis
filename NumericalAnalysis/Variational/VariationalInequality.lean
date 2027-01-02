/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Analysis.Inequalities
public import NumericalAnalysis.Variational.Energy
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Elliptic variational inequalities

Find `u ∈ K` with `f (v - u) + j u ≤ A u (v - u) + j v` for every `v ∈ K`. The operator `A` is
strongly monotone and Lipschitz, also nonlinear; `K` and `j` are convex, and the epigraph of `j` on
`K` is closed. With `j = 0` this is an inequality of the first kind (obstacle problem), with
`K = univ` one of the second kind (friction, Bingham fluids), with both an equation.

## Main results

* `existsUnique_isVISolution`: existence and uniqueness; `lions_stampacchia`,
  `existsUnique_strongMonotone` are the cases of a bilinear form on a convex set and of an equation.
* `IsVISolution.norm_sub_le`: continuous dependence on `f`, with constant `1 / α`.
* `isVISolution_iff_isMinOn`: for a symmetric form, the inequality is a problem of minimum.
* `IsVISolution.iterate_error`: geometric convergence of the gradient method with projection.
* `IsVISolution.falk`: error of an approximation with another set `Kh`, not contained in `K`.
* `existsUnique_penalty`, `penalty_error`: the penalized problem, with an error `√(ε / (4 α)) ‖λ‖`.
-/

@[expose] public section

namespace NumericalAnalysis

open Filter Topology
open scoped InnerProductSpace NNReal

section Normed

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {A : V → V →L[ℝ] ℝ} {f g : V →L[ℝ] ℝ} {K Kh : Set V} {j jh : V → ℝ} {α L : ℝ} {u w uh : V}

/-- The solutions of a variational inequality with operator `A`, datum `f`, on the set `K` and with
the term `j`. -/
structure IsVISolution (A : V → V →L[ℝ] ℝ) (f : V →L[ℝ] ℝ) (K : Set V) (j : V → ℝ) (u : V) :
    Prop where
  mem : u ∈ K
  le : ∀ v ∈ K, f (v - u) + j u ≤ A u (v - u) + j v

/-- The solution depends on the datum with constant `1 / α`. -/
theorem IsVISolution.norm_sub_le (hu : IsVISolution A f K j u) (hw : IsVISolution A g K j w)
    (hα : 0 < α) (hmono : ∀ v w, α * ‖v - w‖ ^ 2 ≤ (A v - A w) (v - w)) :
    ‖u - w‖ ≤ ‖f - g‖ / α := by
  rw [le_div_iff₀ hα, mul_comm]
  refine mul_le_of_mul_sq_le (norm_nonneg _) (norm_nonneg _) ((hmono u w).trans ?_)
  have h1 := hu.le w hw.mem
  have h2 := hw.le u hu.mem
  have h3 := (Real.le_norm_self _).trans ((f - g).le_opNorm (u - w))
  rw [← neg_sub u w, map_neg, map_neg] at h1
  simp only [sub_apply] at h3 ⊢
  linarith

/-- Without constraints and without `j`, the inequality is an equation. -/
theorem isVISolution_univ_iff : IsVISolution A f Set.univ 0 u ↔ ∀ v, A u v = f v := by
  refine ⟨fun h v => le_antisymm ?_ ?_, fun h => ⟨trivial, fun v _ => by simp [h]⟩⟩
  · simpa using h.le (u - v) trivial
  · simpa using h.le (u + v) trivial

/-- A solution is a fixed point of every iteration with an operator `P` in place of `A` and a
corrected datum, as the gradient method with `P v = c (v, ·)`. -/
theorem isVISolution_step_iff {P : V → V →L[ℝ] ℝ} :
    IsVISolution P (P u - A u + f) K j u ↔ IsVISolution A f K j u := by
  refine ⟨fun h => ⟨h.mem, fun v hv => ?_⟩, fun h => ⟨h.mem, fun v hv => ?_⟩⟩
  · have := h.le v hv
    simp only [add_apply, sub_apply] at this
    linarith
  · have := h.le v hv
    simp only [add_apply, sub_apply]
    linarith

/-- For a symmetric and nonnegative form the solutions are the minima of the energy on `K`. -/
theorem isVISolution_iff_isMinOn (a : V →L[ℝ] V →L[ℝ] ℝ) (hsymm : ∀ v w, a v w = a w v)
    (hpos : ∀ v, 0 ≤ a v v) (hj : ConvexOn ℝ K j) (hu : u ∈ K) :
    IsVISolution (fun v => a v) f K j u ↔ IsMinOn (fun v => energy a f v + j v) K u := by
  have key : ∀ v, a v v = a u u + 2 * a u (v - u) + a (v - u) (v - u) := fun v => by
    simp only [map_sub, sub_apply, hsymm v u]; ring
  refine ⟨fun h v hv => ?_, fun h => ⟨hu, fun v hv => ?_⟩⟩
  · have h1 := h.le v hv
    have h2 := key v
    have h3 := hpos (v - u)
    rw [map_sub f] at h1
    change a u u / 2 - f u + j u ≤ a v v / 2 - f v + j v
    linarith
  · by_contra! hneg
    set X := a u (v - u) + j v - f (v - u) - j u with hX
    have hX0 : X < 0 := by rw [hX]; linarith
    set Y := a (v - u) (v - u) with hY
    have hY0 : 0 ≤ Y := hpos _
    -- a step `t` so short that the quadratic term does not count
    set t := -X / (-X + Y) with ht
    have hd : 0 < -X + Y := by linarith
    have ht0 : 0 < t := div_pos (by linarith) hd
    have ht1 : t ≤ 1 := (div_le_one hd).2 (by linarith)
    have htY : t * Y < -X := by
      rw [ht, div_mul_eq_mul_div, div_lt_iff₀ hd]; nlinarith
    have hmem : (1 - t) • u + t • v ∈ K := hj.1 hu hv (by linarith) ht0.le (by ring)
    have h1 : a u u / 2 - f u + j u ≤ _ := h hmem
    have h2 := hj.2 hu hv (by linarith : 0 ≤ 1 - t) ht0.le (by ring)
    have h3 : (1 - t) • u + t • v - u = t • (v - u) := by module
    have h4 := key ((1 - t) • u + t • v)
    rw [h3] at h4
    simp only [energy, map_add, map_sub, map_smul, smul_apply, smul_eq_mul] at h1 h2 h4 hX hY
    have h5 : 0 ≤ t * X + t * (t * Y) / 2 := by rw [hX, hY]; linarith
    nlinarith

/-- **Falk's estimate**: the error of a solution `uh` on another set `Kh`, with another term `jh`.
The last two terms measure how far `vh` is from the best choice for the exact problem, and how much
`uh` violates the constraint; the second one vanishes if `Kh ⊆ K` and `jh = j`, with `v = uh`. -/
theorem IsVISolution.falk (hu : IsVISolution A f K j u) (huh : IsVISolution A f Kh jh uh)
    (hmono : ∀ v w, α * ‖v - w‖ ^ 2 ≤ (A v - A w) (v - w))
    (hlip : ∀ v w, ‖A v - A w‖ ≤ L * ‖v - w‖) {v vh : V} (hv : v ∈ K) (hvh : vh ∈ Kh) :
    α * ‖u - uh‖ ^ 2 ≤ L * ‖u - uh‖ * ‖u - vh‖ + ((A u - f) (vh - u) + jh vh - j u) +
      ((A u - f) (v - uh) + j v - jh uh) := by
  have h1 := huh.le vh hvh
  have h2 := hu.le v hv
  have h3 := (Real.le_norm_self _).trans ((A u - A uh).le_of_opNorm_le (hlip u uh) (u - vh))
  have h4 := hmono u uh
  simp only [sub_apply, map_sub] at *
  linarith

/-- Falk's estimate, with the error only on the left. -/
theorem IsVISolution.falk_sq (hu : IsVISolution A f K j u) (huh : IsVISolution A f Kh jh uh)
    (hα : 0 < α) (hmono : ∀ v w, α * ‖v - w‖ ^ 2 ≤ (A v - A w) (v - w))
    (hlip : ∀ v w, ‖A v - A w‖ ≤ L * ‖v - w‖) {v vh : V} (hv : v ∈ K) (hvh : vh ∈ Kh) :
    ‖u - uh‖ ^ 2 ≤ (L / α) ^ 2 * ‖u - vh‖ ^ 2 + 2 / α * ((A u - f) (vh - u) + jh vh - j u +
      ((A u - f) (v - uh) + j v - jh uh)) := by
  have h1 := hu.falk huh hmono hlip hv hvh
  have h2 := young_eps ‖u - uh‖ (L * ‖u - vh‖) hα
  set R := (A u - f) (vh - u) + jh vh - j u + ((A u - f) (v - uh) + j v - jh uh)
  have h3 : α / 2 * ‖u - uh‖ ^ 2 ≤ (L * ‖u - vh‖) ^ 2 / (2 * α) + R := by linarith
  calc ‖u - uh‖ ^ 2 = 2 / α * (α / 2 * ‖u - uh‖ ^ 2) := by field_simp
    _ ≤ 2 / α * ((L * ‖u - vh‖) ^ 2 / (2 * α) + R) := by gcongr
    _ = _ := by field_simp

/-- A convex function with closed epigraph decreases at most linearly. -/
theorem exists_sub_mul_norm_le (hj : ConvexOn ℝ K j)
    (hepi : IsClosed {p : V × ℝ | p.1 ∈ K ∧ j p.1 ≤ p.2}) (hu : u ∈ K) :
    ∃ C, ∀ v ∈ K, j u - 1 - C * ‖v - u‖ ≤ j v := by
  have hout : (u, j u - 1) ∈ {p : V × ℝ | p.1 ∈ K ∧ j p.1 ≤ p.2}ᶜ := fun h => by
    have := h.2; simp only at this; linarith
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hepi.isOpen_compl _ hout
  have hnear : ∀ v ∈ K, ‖v - u‖ < ε → j u - 1 < j v := fun v hv h => by
    by_contra! hle
    refine hball (?_ : (v, j u - 1) ∈ _) ⟨hv, hle⟩
    simpa [Metric.mem_ball, Prod.dist_eq, dist_eq_norm, hε] using h
  refine ⟨2 / ε, fun v hv => ?_⟩
  rcases lt_or_ge ‖v - u‖ ε with h | h
  · have := hnear v hv h
    have : 0 ≤ 2 / ε * ‖v - u‖ := by positivity
    linarith
  · have h0 : 0 < ‖v - u‖ := hε.trans_le h
    set t := ε / 2 / ‖v - u‖ with ht
    have ht0 : 0 < t := by positivity
    have ht1 : t ≤ 1 := (div_le_one h0).2 (by linarith)
    have hx : (1 - t) • u + t • v - u = t • (v - u) := by module
    have h1 := hnear _ (hj.1 hu hv (by linarith : 0 ≤ 1 - t) ht0.le (by ring)) (by
      rw [hx, norm_smul, Real.norm_of_nonneg ht0.le, ht, div_mul_cancel₀ _ h0.ne']; linarith)
    have h2 := hj.2 hu hv (by linarith : 0 ≤ 1 - t) ht0.le (by ring)
    simp only [smul_eq_mul] at h2
    have h3 : 2 / ε * ‖v - u‖ = 1 / t := by rw [ht]; field_simp
    have h4 : -1 ≤ t * (j v - j u) := by linarith
    have h5 : -(1 / t) ≤ j v - j u := by
      rw [← neg_div, div_le_iff₀ ht0]; linarith
    rw [h3]; linarith

end Normed

section Hilbert

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {A : V → V →L[ℝ] ℝ} {f : V →L[ℝ] ℝ} {K : Set V} {j : V → ℝ} {α L c : ℝ} {u : V}

/-- The proximal point: the inequality with the inner product times `c > 0`. -/
theorem exists_isVISolution_inner [CompleteSpace V] (hc : 0 < c) (w : V) (hK : K.Nonempty)
    (hj : ConvexOn ℝ K j) (hepi : IsClosed {p : V × ℝ | p.1 ∈ K ∧ j p.1 ≤ p.2}) :
    ∃ z, IsVISolution (fun v => c • innerSL ℝ v) (c • innerSL ℝ w) K j z := by
  let J : V → ℝ := fun v => c / 2 * ‖v - w‖ ^ 2 + j v
  obtain ⟨u₀, hu₀⟩ := hK
  -- the functional is bounded from below
  obtain ⟨C, hC⟩ := exists_sub_mul_norm_le hj hepi hu₀
  have hbdd : BddBelow (J '' K) := by
    refine ⟨j u₀ - 1 - |C| * ‖w - u₀‖ - C ^ 2 / (2 * c), ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    have h1 := hC v hv
    have h2 : C * ‖v - u₀‖ ≤ |C| * (‖v - w‖ + ‖w - u₀‖) := by
      refine (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)).trans ?_
      gcongr
      exact norm_sub_le_norm_sub_add_norm_sub v w u₀
    have h3 := young_eps ‖v - w‖ |C| hc
    rw [sq_abs] at h3
    change _ ≤ c / 2 * ‖v - w‖ ^ 2 + j v
    linarith
  have hne : (J '' K).Nonempty := ⟨_, u₀, hu₀, rfl⟩
  set m := sInf (J '' K) with hm
  have hmle : ∀ v ∈ K, m ≤ J v := fun v hv => csInf_le hbdd ⟨v, hv, rfl⟩
  have hex : ∀ n : ℕ, ∃ v ∈ K, J v < m + 1 / (n + 1) := fun n => by
    obtain ⟨_, ⟨v, hv, rfl⟩, h⟩ := exists_lt_of_csInf_lt hne
      (lt_add_of_pos_right m (Nat.one_div_pos_of_nat (α := ℝ) (n := n)))
    exact ⟨v, hv, h⟩
  choose x hxK hxJ using hex
  have hpar : ∀ v ∈ K, ∀ z ∈ K, c / 4 * ‖v - z‖ ^ 2 ≤ J v + J z - 2 * m := fun v hv z hz => by
    have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
    have h1 := hmle _ (hj.1 hv hz hhalf hhalf (add_halves 1))
    have h2 := hj.2 hv hz hhalf hhalf (add_halves 1)
    have h3 := parallelogram_law_with_norm ℝ (v - w) (z - w)
    have h4 : v - w + (z - w) = (2 : ℝ) • ((1 / 2 : ℝ) • v + (1 / 2 : ℝ) • z - w) := by module
    rw [h4, norm_smul, sub_sub_sub_cancel_right] at h3
    simp only [smul_eq_mul, J] at h1 h2 ⊢
    norm_num at h3
    nlinarith
  have hlim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hcauchy : CauchySeq x := by
    refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := ((hlim.eventually (gt_mem_nhds (by positivity : 0 < c * ε ^ 2 / 8))).and
      (eventually_ge_atTop 0)).exists
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hpar _ (hxK n) _ (hxK N)
    have h2 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := Nat.one_div_le_one_div hn
    have h3 := hxJ n
    have h4 := hxJ N
    have h5 : ‖x n - x N‖ ^ 2 < ε ^ 2 := by
      have : c / 4 * ‖x n - x N‖ ^ 2 < c / 4 * ε ^ 2 := by linarith [hN.1]
      exact lt_of_mul_lt_mul_left this (by positivity)
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le h5
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcauchy
  -- the limit is in the epigraph
  have hmem : (z, m + 0 - c / 2 * ‖z - w‖ ^ 2) ∈ {p : V × ℝ | p.1 ∈ K ∧ j p.1 ≤ p.2} := by
    refine hepi.mem_of_tendsto (hz.prodMk_nhds ((hlim.const_add m).sub
      (((hz.sub_const w).norm.pow 2).const_mul (c / 2)))) (Eventually.of_forall fun n => ?_)
    refine ⟨hxK n, ?_⟩
    have := hxJ n
    simp only [J] at this
    change j (x n) ≤ m + 1 / ((n : ℝ) + 1) - c / 2 * ‖x n - w‖ ^ 2
    linarith
  refine ⟨z, (isVISolution_iff_isMinOn (c • innerSL ℝ) (fun v w => ?_) (fun v => ?_) hj
    hmem.1).2 fun v hv => ?_⟩
  · change c * ⟪v, w⟫_ℝ = c * ⟪w, v⟫_ℝ
    rw [real_inner_comm]
  · exact mul_nonneg hc.le real_inner_self_nonneg
  · have h1 := hmle v hv
    have h2 : j z ≤ m + 0 - c / 2 * ‖z - w‖ ^ 2 := hmem.2
    have h3 : ∀ y : V, ‖y - w‖ ^ 2 = ‖y‖ ^ 2 - 2 * ⟪w, y⟫_ℝ + ‖w‖ ^ 2 := fun y => by
      rw [norm_sub_sq_real, real_inner_comm]
    simp only [J, h3] at h1 h2
    change c * ⟪z, z⟫_ℝ / 2 - c * ⟪w, z⟫_ℝ + j z ≤ c * ⟪v, v⟫_ℝ / 2 - c * ⟪w, v⟫_ℝ + j v
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    linarith

/-- Two steps of the gradient method, of length `1 / c`, from different points. -/
theorem IsVISolution.step_sub_le [CompleteSpace V] (hc : 0 < c)
    (hmono : ∀ v w, α * ‖v - w‖ ^ 2 ≤ (A v - A w) (v - w))
    (hlip : ∀ v w, ‖A v - A w‖ ≤ L * ‖v - w‖) {x y z w : V}
    (hz : IsVISolution (fun v => c • innerSL ℝ v) (c • innerSL ℝ x - A x + f) K j z)
    (hw : IsVISolution (fun v => c • innerSL ℝ v) (c • innerSL ℝ y - A y + f) K j w) :
    ‖z - w‖ ≤ √(1 - 2 * α / c + (L / c) ^ 2) * ‖x - y‖ := by
  refine (hz.norm_sub_le hw hc fun v w => ?_).trans ?_
  · rw [← smul_sub, ← map_sub, smul_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq,
      smul_eq_mul]
  have h0 : (c • innerSL ℝ x - A x + f) - (c • innerSL ℝ y - A y + f)
      = innerSL ℝ (c • (x - y) - (InnerProductSpace.toDual ℝ V).symm (A x - A y)) := by
    ext v
    simp
    ring
  rw [h0, innerSL_apply_norm, div_le_iff₀ hc]
  set d := x - y
  set r := (InnerProductSpace.toDual ℝ V).symm (A x - A y) with hr
  have h1 : α * ‖d‖ ^ 2 ≤ ⟪d, r⟫_ℝ := by
    rw [real_inner_comm, hr, InnerProductSpace.toDual_symm_apply]; exact hmono x y
  have h2 : ‖r‖ ≤ L * ‖d‖ := by rw [hr, LinearIsometryEquiv.norm_map]; exact hlip x y
  have h3 : ‖c • d - r‖ ^ 2 ≤ (c * ‖d‖) ^ 2 * (1 - 2 * α / c + (L / c) ^ 2) := by
    have h4 : ‖r‖ ^ 2 ≤ (L * ‖d‖) ^ 2 := by gcongr
    have h5 : (c * ‖d‖) ^ 2 * (1 - 2 * α / c + (L / c) ^ 2)
        = c ^ 2 * ‖d‖ ^ 2 - 2 * c * (α * ‖d‖ ^ 2) + (L * ‖d‖) ^ 2 := by field_simp
    have h6 := mul_le_mul_of_nonneg_left h1 hc.le
    rw [norm_sub_sq_real, norm_smul, real_inner_smul_left, h5, Real.norm_of_nonneg hc.le, mul_pow]
    linarith
  calc ‖c • d - r‖ = √(‖c • d - r‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ √((c * ‖d‖) ^ 2 * (1 - 2 * α / c + (L / c) ^ 2)) := Real.sqrt_le_sqrt h3
    _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]; ring

/-- **Gradient method with projection**: the error decreases at every step by the factor
`√(1 - 2 α / c + (L / c)²)`, smaller than one if `c > L² / (2 α)` and least for `c = L² / α`. -/
theorem IsVISolution.iterate_error [CompleteSpace V] (hu : IsVISolution A f K j u) (hc : 0 < c)
    (hmono : ∀ v w, α * ‖v - w‖ ^ 2 ≤ (A v - A w) (v - w))
    (hlip : ∀ v w, ‖A v - A w‖ ≤ L * ‖v - w‖) {x : ℕ → V}
    (hx : ∀ n, IsVISolution (fun v => c • innerSL ℝ v) (c • innerSL ℝ (x n) - A (x n) + f) K j
      (x (n + 1))) (n : ℕ) :
    ‖x n - u‖ ≤ √(1 - 2 * α / c + (L / c) ^ 2) ^ n * ‖x 0 - u‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine ((hx n).step_sub_le hc hmono hlip (isVISolution_step_iff.2 hu)).trans ?_
    rw [pow_succ' (√_), mul_assoc]
    gcongr

/-- Existence and uniqueness. -/
theorem existsUnique_isVISolution [CompleteSpace V] (hα : 0 < α)
    (hmono : ∀ v w, α * ‖v - w‖ ^ 2 ≤ (A v - A w) (v - w))
    (hlip : ∀ v w, ‖A v - A w‖ ≤ L * ‖v - w‖) (f : V →L[ℝ] ℝ) (hK : K.Nonempty)
    (hj : ConvexOn ℝ K j) (hepi : IsClosed {p : V × ℝ | p.1 ∈ K ∧ j p.1 ≤ p.2}) :
    ∃! u, IsVISolution A f K j u := by
  set c := (L ^ 2 + α ^ 2) / α with hc
  have hc0 : 0 < c := by positivity
  choose T hT using fun x : V =>
    exists_isVISolution_inner hc0 ((InnerProductSpace.toDual ℝ V).symm (innerSL ℝ x -
      c⁻¹ • (A x - f))) hK hj hepi
  have hT' : ∀ x, IsVISolution (fun v => c • innerSL ℝ v) (c • innerSL ℝ x - A x + f) K j (T x) :=
    fun x => by
      convert hT x using 1
      ext v
      simp [InnerProductSpace.toDual_symm_apply]
      field_simp
      ring
  have hq : √(1 - 2 * α / c + (L / c) ^ 2) < 1 := by
    rw [Real.sqrt_lt' one_pos, hc]
    have h1 : 0 < L ^ 2 + α ^ 2 := by positivity
    have : 1 - 2 * α / ((L ^ 2 + α ^ 2) / α) + (L / ((L ^ 2 + α ^ 2) / α)) ^ 2
        = 1 - (α ^ 2 * (L ^ 2 + 2 * α ^ 2)) / (L ^ 2 + α ^ 2) ^ 2 := by field_simp; ring
    rw [this]
    have : 0 < (α ^ 2 * (L ^ 2 + 2 * α ^ 2)) / (L ^ 2 + α ^ 2) ^ 2 := by positivity
    linarith
  have hcon : ContractingWith ⟨_, Real.sqrt_nonneg (1 - 2 * α / c + (L / c) ^ 2)⟩ T :=
    ⟨hq, LipschitzWith.of_dist_le_mul fun x y => by
      rw [dist_eq_norm, dist_eq_norm]; exact (hT' x).step_sub_le hc0 hmono hlip (hT' y)⟩
  have hfix : IsVISolution A f K j hcon.fixedPoint := by
    have := hT' hcon.fixedPoint
    rw [hcon.fixedPoint_isFixedPt] at this
    exact isVISolution_step_iff.1 this
  refine ⟨_, hfix, fun w hw => ?_⟩
  have := hw.norm_sub_le hfix hα hmono
  rw [sub_self, norm_zero, zero_div] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

/-- **Theorem of Lions and Stampacchia**: a bilinear form, also not symmetric, on a closed convex
set. -/
theorem lions_stampacchia [CompleteSpace V] (a : V →L[ℝ] V →L[ℝ] ℝ) (f : V →L[ℝ] ℝ) (hα : 0 < α)
    (hcoer : ∀ v, α * ‖v‖ ^ 2 ≤ a v v) (hK : K.Nonempty) (hconv : Convex ℝ K)
    (hclosed : IsClosed K) : ∃! u, u ∈ K ∧ ∀ v ∈ K, f (v - u) ≤ a u (v - u) := by
  have h := existsUnique_isVISolution (A := fun v => a v) (j := 0) hα
    (fun v w => by rw [← map_sub]; exact hcoer _) (L := ‖a‖)
    (fun v w => by rw [← map_sub]; exact a.le_opNorm _) f hK (convexOn_const 0 hconv)
    ((hclosed.preimage continuous_fst).inter (isClosed_le continuous_const continuous_snd))
  refine (existsUnique_congr fun u => ?_).1 h
  exact ⟨fun h => ⟨h.mem, by simpa using h.le⟩, fun h => ⟨h.1, by simpa using h.2⟩⟩

/-- An equation with a strongly monotone and Lipschitz operator (Zarantonello). -/
theorem existsUnique_strongMonotone [CompleteSpace V] (hα : 0 < α)
    (hmono : ∀ v w, α * ‖v - w‖ ^ 2 ≤ (A v - A w) (v - w))
    (hlip : ∀ v w, ‖A v - A w‖ ≤ L * ‖v - w‖) (f : V →L[ℝ] ℝ) : ∃! u, ∀ v, A u v = f v := by
  have h := existsUnique_isVISolution hα hmono hlip f Set.univ_nonempty
    (convexOn_const 0 convex_univ) (by
      simpa using isClosed_le (continuous_const (y := (0 : ℝ))) (continuous_snd (X := V)))
  exact (existsUnique_congr fun u => isVISolution_univ_iff).1 h

/-! ### Penalty -/

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {C : Set H} {P : H → H}
  {T : V →L[ℝ] H} {ε : ℝ}

/-- The part outside a convex set is monotone and Lipschitz with constant one. -/
theorem sq_norm_sub_proj_le (hP : ∀ x, P x ∈ C ∧ ∀ c ∈ C, ⟪x - P x, c - P x⟫_ℝ ≤ 0) (x y : H) :
    ‖(x - P x) - (y - P y)‖ ^ 2 ≤ ⟪(x - P x) - (y - P y), x - y⟫_ℝ := by
  have h1 := (hP x).2 _ (hP y).1
  have h2 := (hP y).2 _ (hP x).1
  have h3 : x - y = ((x - P x) - (y - P y)) + (P x - P y) := by abel
  have h4 : ⟪(x - P x) - (y - P y), P x - P y⟫_ℝ
      = -⟪x - P x, P y - P x⟫_ℝ - ⟪y - P y, P x - P y⟫_ℝ := by
    rw [inner_sub_left, ← inner_neg_right, neg_sub]
  conv_rhs => rw [h3]
  rw [inner_add_right, real_inner_self_eq_norm_sq, h4]
  linarith

/-- The penalized problem has exactly one solution for every `ε > 0`. -/
theorem existsUnique_penalty [CompleteSpace V] (hα : 0 < α)
    (hmono : ∀ v w, α * ‖v - w‖ ^ 2 ≤ (A v - A w) (v - w))
    (hlip : ∀ v w, ‖A v - A w‖ ≤ L * ‖v - w‖) (f : V →L[ℝ] ℝ) (T : V →L[ℝ] H)
    (hP : ∀ x, P x ∈ C ∧ ∀ c ∈ C, ⟪x - P x, c - P x⟫_ℝ ≤ 0) (hε : 0 < ε) :
    ∃! u, ∀ v, A u v + ε⁻¹ * ⟪T u - P (T u), T v⟫_ℝ = f v := by
  let B : V → V →L[ℝ] ℝ := fun u => A u + ε⁻¹ • (innerSL ℝ (T u - P (T u))).comp T
  have hB : ∀ v w, B v - B w = (A v - A w) +
      ε⁻¹ • (innerSL ℝ ((T v - P (T v)) - (T w - P (T w)))).comp T := fun v w => by
    ext z; simp [B]; ring
  have h := existsUnique_strongMonotone (A := B) (L := L + ε⁻¹ * (‖T‖ * ‖T‖)) hα (fun v w => ?_)
    (fun v w => ?_) f
  · exact h
  · have h1 := (sq_nonneg _).trans (sq_norm_sub_proj_le hP (T v) (T w))
    rw [hB, add_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, map_sub T,
      smul_eq_mul]
    have := hmono v w
    have : 0 ≤ ε⁻¹ * ⟪(T v - P (T v)) - (T w - P (T w)), T v - T w⟫_ℝ := by positivity
    linarith
  · have h1 : ‖(T v - P (T v)) - (T w - P (T w))‖ ≤ ‖T‖ * ‖v - w‖ := by
      refine le_trans ?_ (map_sub T v w ▸ T.le_opNorm (v - w))
      have h2 := (sq_norm_sub_proj_le hP (T v) (T w)).trans (real_inner_le_norm _ _)
      rw [← one_mul (_ ^ 2), mul_comm ‖(T v - P (T v)) - _‖] at h2
      simpa using mul_le_of_mul_sq_le (norm_nonneg _) (norm_nonneg _) h2
    rw [hB]
    refine (norm_add_le _ _).trans ?_
    rw [add_mul, norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc]
    gcongr
    · exact hlip v w
    · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      rw [innerSL_apply_norm]
      calc _ ≤ ‖T‖ * ‖v - w‖ * ‖T‖ := by gcongr
        _ = _ := by ring

/-- **Error of the penalty method**: of order `√ε`, and the constraint is violated by `ε ‖λ‖` at
most. Here `λ` represents the residual of the exact solution, in the space `H` where the constraint
is penalized: `H = V` for any closed convex set, `H = L²` for a regular solution of the obstacle
problem. -/
theorem penalty_error {u uε : V} {l : H} (hα : 0 < α) (hε : 0 < ε)
    (hmono : ∀ v w, α * ‖v - w‖ ^ 2 ≤ (A v - A w) (v - w))
    (hP : ∀ x, P x ∈ C ∧ ∀ c ∈ C, ⟪x - P x, c - P x⟫_ℝ ≤ 0) (hu : T u ∈ C)
    (hl : ∀ v, A u v - f v = ⟪l, T v⟫_ℝ) (hvi : ∀ c ∈ C, 0 ≤ ⟪l, c - T u⟫_ℝ)
    (huε : ∀ v, A uε v + ε⁻¹ * ⟪T uε - P (T uε), T v⟫_ℝ = f v) :
    ‖u - uε‖ ≤ √(ε / (4 * α)) * ‖l‖ ∧ ‖T uε - P (T uε)‖ ≤ ε * ‖l‖ := by
  set b := T uε - P (T uε) with hb
  have h1 : (A u - A uε) (u - uε) = ⟪l, T u - T uε⟫_ℝ + ε⁻¹ * ⟪b, T u - T uε⟫_ℝ := by
    rw [← map_sub T, ← hl, sub_apply, ← huε (u - uε)]; ring
  have h2 : T u - T uε = (T u - P (T uε)) - b := by rw [hb]; abel
  have h3 := (hP (T uε)).2 _ hu
  have h4 := hvi _ (hP (T uε)).1
  rw [← neg_sub, inner_neg_right] at h4
  have h5 := abs_le.1 (abs_real_inner_le_norm l b)
  have h6 : α * ‖u - uε‖ ^ 2 ≤ ‖l‖ * ‖b‖ - ε⁻¹ * ‖b‖ ^ 2 := by
    refine (hmono u uε).trans ?_
    rw [h1, h2, inner_sub_right l _ b, inner_sub_right b _ b, real_inner_self_eq_norm_sq]
    have : ε⁻¹ * ⟪b, T u - P (T uε)⟫_ℝ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h3
    linarith
  constructor
  · have h7 : ‖u - uε‖ ^ 2 ≤ ε / (4 * α) * ‖l‖ ^ 2 := by
      have h8 : ‖l‖ * ‖b‖ - ε⁻¹ * ‖b‖ ^ 2 = ε * ‖l‖ ^ 2 / 4 - ε⁻¹ * (‖b‖ - ε * ‖l‖ / 2) ^ 2 := by
        field_simp; ring
      have h9 : 0 ≤ ε⁻¹ * (‖b‖ - ε * ‖l‖ / 2) ^ 2 := by positivity
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
    calc ‖u - uε‖ = √(‖u - uε‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ √(ε / (4 * α) * ‖l‖ ^ 2) := Real.sqrt_le_sqrt h7
      _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]
  · have h7 : ε⁻¹ * ‖b‖ ^ 2 ≤ ‖l‖ * ‖b‖ := by
      have : 0 ≤ α * ‖u - uε‖ ^ 2 := by positivity
      linarith
    have h8 := mul_le_of_mul_sq_le (norm_nonneg _) (norm_nonneg _) h7
    rwa [inv_mul_le_iff₀ hε] at h8

end Hilbert

end NumericalAnalysis
