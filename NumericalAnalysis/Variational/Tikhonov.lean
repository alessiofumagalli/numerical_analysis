/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Variational.VariationalInequality

/-!
# Regularized least squares with constraints

Minimize `‖T v - d‖² / 2 + β / 2 ‖v - u₀‖²` on a convex set `K`. This is Tikhonov's regularization
of the inverse problem `T u = d`, with `u₀` an a priori guess, and the reduced form of a linear
quadratic problem of optimal control, where `T` maps the control to the observation.

## Main results

* `isTikhonov_iff`: the minima are the solutions of a variational inequality.
* `existsUnique_tikhonov`: existence and uniqueness for `β > 0`.
* `IsTikhonov.sub_le`: the solution depends on the data with the constant `1 / (2 √β)`.
* `IsTikhonov.error_le`, `IsTikhonov.error_optimal`: the error with noise `δ` on the data, with a
  source condition; the rate is `√δ` for the best `β`.
* `IsTikhonov.tendsto`: for `β → 0` the solutions converge to the least squares solution nearest to
  `u₀`; `exists_isTikhonov_zero`: it exists on a bounded set, with no condition on `T`.
-/

@[expose] public section

namespace NumericalAnalysis

open Filter Topology
open scoped InnerProductSpace

variable {U Z : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [NormedAddCommGroup Z]
  [InnerProductSpace ℝ Z] {T : U →L[ℝ] Z} {d e : Z} {β γ δ : ℝ} {K : Set U} {u₀ u w : U}

/-- The minima on `K` of the residual with the term of regularization. -/
structure IsTikhonov (T : U →L[ℝ] Z) (d : Z) (β : ℝ) (K : Set U) (u₀ u : U) : Prop where
  mem : u ∈ K
  isMinOn : IsMinOn (fun v => ‖T v - d‖ ^ 2 / 2 + β / 2 * ‖v - u₀‖ ^ 2) K u

/-- The bilinear form of the problem. -/
noncomputable def tikhonovForm (T : U →L[ℝ] Z) (β : ℝ) : U →L[ℝ] U →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp T T + β • innerSL ℝ

theorem tikhonovForm_apply (v w : U) : tikhonovForm T β v w = ⟪T v, T w⟫_ℝ + β * ⟪v, w⟫_ℝ := rfl

/-- The minima are the solutions of a variational inequality. -/
theorem isTikhonov_iff (hβ : 0 ≤ β) (hK : Convex ℝ K) : IsTikhonov T d β K u₀ u ↔
    u ∈ K ∧ ∀ v ∈ K, 0 ≤ ⟪T u - d, T (v - u)⟫_ℝ + β * ⟪u - u₀, v - u⟫_ℝ := by
  let f : U →L[ℝ] ℝ := (innerSL ℝ d).comp T + β • innerSL ℝ u₀
  have hf : ∀ v, f v = ⟪d, T v⟫_ℝ + β * ⟪u₀, v⟫_ℝ := fun v => rfl
  have hE : ∀ v, ‖T v - d‖ ^ 2 / 2 + β / 2 * ‖v - u₀‖ ^ 2 =
      energy (tikhonovForm T β) f v + 0 + (‖d‖ ^ 2 / 2 + β / 2 * ‖u₀‖ ^ 2) := by
    intro v
    rw [energy, norm_sub_sq_real, norm_sub_sq_real, tikhonovForm_apply, hf,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm d, real_inner_comm u₀]
    ring
  have key : ∀ hu : u ∈ K, (∀ v ∈ K, 0 ≤ ⟪T u - d, T (v - u)⟫_ℝ + β * ⟪u - u₀, v - u⟫_ℝ) ↔
      IsMinOn (fun v => ‖T v - d‖ ^ 2 / 2 + β / 2 * ‖v - u₀‖ ^ 2) K u := fun hu => by
    have h := isVISolution_iff_isMinOn (f := f) (j := fun _ => 0) (tikhonovForm T β)
      (fun v w => by
        rw [tikhonovForm_apply, tikhonovForm_apply, real_inner_comm, real_inner_comm v])
      (fun v => by
        rw [tikhonovForm_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]; positivity)
      (convexOn_const 0 hK) hu
    have h1 : IsVISolution (fun v => tikhonovForm T β v) f K (fun _ => 0) u ↔
        ∀ v ∈ K, 0 ≤ ⟪T u - d, T (v - u)⟫_ℝ + β * ⟪u - u₀, v - u⟫_ℝ := by
      refine ⟨fun h v hv => ?_, fun h => ⟨hu, fun v hv => ?_⟩⟩
      · have := h.le v hv
        rw [hf, tikhonovForm_apply] at this
        rw [inner_sub_left, inner_sub_left]
        linarith
      · have := h v hv
        rw [inner_sub_left, inner_sub_left] at this
        rw [hf, tikhonovForm_apply]
        linarith
    rw [← h1, h]
    simp only [IsMinOn, IsMinFilter, hE, add_le_add_iff_right]
  exact ⟨fun h => ⟨h.mem, (key h.mem).2 h.isMinOn⟩, fun h => ⟨h.1, (key h.1).1 h.2⟩⟩

/-- Existence and uniqueness with `β > 0`. -/
theorem existsUnique_tikhonov [CompleteSpace U] (T : U →L[ℝ] Z) (d : Z) (u₀ : U) (hβ : 0 < β)
    (hne : K.Nonempty) (hK : Convex ℝ K) (hc : IsClosed K) : ∃! u, IsTikhonov T d β K u₀ u := by
  refine (existsUnique_congr fun u => ?_).1 (lions_stampacchia (tikhonovForm T β)
    ((innerSL ℝ d).comp T + β • innerSL ℝ u₀) hβ (fun v => ?_) hne hK hc)
  · rw [isTikhonov_iff hβ.le hK]
    refine and_congr_right fun _ => forall₂_congr fun v _ => ?_
    change ⟪d, T (v - u)⟫_ℝ + β * ⟪u₀, v - u⟫_ℝ ≤ ⟪T u, T (v - u)⟫_ℝ + β * ⟪u, v - u⟫_ℝ ↔ _
    rw [inner_sub_left, inner_sub_left]
    constructor <;> intro h <;> linarith
  · rw [tikhonovForm_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    linarith [sq_nonneg ‖T v‖]

/-- The energy of the difference of two solutions with different data. -/
theorem IsTikhonov.energy_sub_le (hu : IsTikhonov T d β K u₀ u) (hw : IsTikhonov T e β K u₀ w)
    (hβ : 0 ≤ β) (hK : Convex ℝ K) :
    ‖T (u - w)‖ ^ 2 + β * ‖u - w‖ ^ 2 ≤ ⟪d - e, T (u - w)⟫_ℝ := by
  have h1 := ((isTikhonov_iff hβ hK).1 hu).2 w hw.mem
  have h2 := ((isTikhonov_iff hβ hK).1 hw).2 u hu.mem
  rw [← neg_sub u w, map_neg, inner_neg_right, inner_neg_right] at h1
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  have h3 : ⟪T u - d, T (u - w)⟫_ℝ - ⟪T w - e, T (u - w)⟫_ℝ
      = ⟪T (u - w), T (u - w)⟫_ℝ - ⟪d - e, T (u - w)⟫_ℝ := by
    rw [← inner_sub_left, ← inner_sub_left, map_sub]; congr 1; abel
  have h4 : ⟪u - u₀, u - w⟫_ℝ - ⟪w - u₀, u - w⟫_ℝ = ⟪u - w, u - w⟫_ℝ := by
    rw [← inner_sub_left, sub_sub_sub_cancel_right]
  have h5 := congrArg (β * ·) h4
  simp only [mul_sub] at h5
  linarith

/-- **Stability with respect to the data**. The first bound holds also for `β = 0`. -/
theorem IsTikhonov.sub_le (hu : IsTikhonov T d β K u₀ u) (hw : IsTikhonov T e β K u₀ w)
    (hβ : 0 ≤ β) (hK : Convex ℝ K) :
    ‖T (u - w)‖ ≤ ‖d - e‖ ∧ (0 < β → ‖u - w‖ ≤ ‖d - e‖ / (2 * √β)) := by
  have h := (hu.energy_sub_le hw hβ hK).trans (real_inner_le_norm _ _)
  have h0 : 0 ≤ β * ‖u - w‖ ^ 2 := by positivity
  refine ⟨?_, fun hβ => ?_⟩
  · have := mul_le_of_mul_sq_le (norm_nonneg (T (u - w))) (norm_nonneg (d - e)) (α := 1)
      (by linarith)
    linarith
  · have hs := Real.sq_sqrt hβ.le
    have hs0 : 0 < √β := Real.sqrt_pos.2 hβ
    rw [le_div_iff₀ (by positivity)]
    refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).1 ?_
    rw [mul_pow, mul_pow, hs]
    nlinarith [sq_nonneg (‖d - e‖ - 2 * ‖T (u - w)‖)]

/-- **Error with noise on the data**. The exact solution `u` satisfies a source condition with the
element `s`: for `K = univ` this is `u - u₀ = T† s`. -/
theorem IsTikhonov.error_le {s : Z} (hw : IsTikhonov T d β K u₀ w) (hβ : 0 < β) (hK : Convex ℝ K)
    (hu : u ∈ K) (hs : ∀ v ∈ K, ⟪s, T (v - u)⟫_ℝ ≤ ⟪u - u₀, v - u⟫_ℝ) (hδ : ‖d - T u‖ ≤ δ) :
    ‖w - u‖ ≤ δ / (2 * √β) + √β / 2 * ‖s‖ ∧ ‖T (w - u)‖ ≤ δ + β * ‖s‖ := by
  have h1 : IsTikhonov T (T u + β • s) β K u₀ u := (isTikhonov_iff hβ.le hK).2 ⟨hu, fun v hv => by
    have := mul_le_mul_of_nonneg_left (hs v hv) hβ.le
    rw [sub_add_cancel_left, inner_neg_left, real_inner_smul_left]
    linarith⟩
  have h2 := hw.sub_le h1 hβ.le hK
  have h3 : ‖d - (T u + β • s)‖ ≤ δ + β * ‖s‖ := by
    rw [← sub_sub]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hβ.le]
    gcongr
  refine ⟨(h2.2 hβ).trans ?_, h2.1.trans h3⟩
  have hs0 : 0 < √β := Real.sqrt_pos.2 hβ
  calc ‖d - (T u + β • s)‖ / (2 * √β) ≤ (δ + β * ‖s‖) / (2 * √β) := by gcongr
    _ = δ / (2 * √β) + (β / √β) / 2 * ‖s‖ := by field_simp
    _ = _ := by rw [Real.div_sqrt]

/-- The best parameter is `β = δ / ‖s‖`, and the error is `√(δ ‖s‖)`. -/
theorem IsTikhonov.error_optimal {s : Z} (hδ0 : 0 < δ) (hs0 : s ≠ 0)
    (hw : IsTikhonov T d (δ / ‖s‖) K u₀ w) (hK : Convex ℝ K) (hu : u ∈ K)
    (hs : ∀ v ∈ K, ⟪s, T (v - u)⟫_ℝ ≤ ⟪u - u₀, v - u⟫_ℝ) (hδ : ‖d - T u‖ ≤ δ) :
    ‖w - u‖ ≤ √(δ * ‖s‖) := by
  have hn : 0 < ‖s‖ := norm_pos_iff.2 hs0
  refine (hw.error_le (by positivity) hK hu hs hδ).1.trans (le_of_eq ?_)
  have key : ∀ p q : ℝ, 0 < p → 0 < q → p ^ 2 / (2 * (p / q)) + p / q / 2 * q ^ 2 = p * q :=
    fun p q _ _ => by field_simp; norm_num
  have h := key (√δ) (√‖s‖) (Real.sqrt_pos.2 hδ0) (Real.sqrt_pos.2 hn)
  rw [Real.sq_sqrt hδ0.le, Real.sq_sqrt hn.le] at h
  rwa [Real.sqrt_div' _ hn.le, Real.sqrt_mul' _ hn.le]

/-- With less regularization the solution is farther from `u₀`, and this controls the distance of
the two solutions. -/
theorem IsTikhonov.sq_sub_le (hu : IsTikhonov T d β K u₀ u) (hw : IsTikhonov T d γ K u₀ w)
    (hγ : 0 ≤ γ) (hγβ : γ < β) (hK : Convex ℝ K) :
    ‖w - u‖ ^ 2 ≤ ‖w - u₀‖ ^ 2 - ‖u - u₀‖ ^ 2 := by
  have h1 := ((isTikhonov_iff (hγ.trans hγβ.le) hK).1 hu).2 w hw.mem
  have h2 := ((isTikhonov_iff hγ hK).1 hw).2 u hu.mem
  rw [← neg_sub w u, map_neg, inner_neg_right, inner_neg_right] at h2
  have h3 : ⟪T w - d, T (w - u)⟫_ℝ - ⟪T u - d, T (w - u)⟫_ℝ = ‖T (w - u)‖ ^ 2 := by
    rw [← inner_sub_left, sub_sub_sub_cancel_right, ← map_sub, real_inner_self_eq_norm_sq]
  have h4 : ⟪w - u₀, w - u⟫_ℝ = ⟪u - u₀, w - u⟫_ℝ + ‖w - u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← inner_add_left]; congr 1; abel
  have h5 : 0 ≤ (β - γ) * ⟪u - u₀, w - u⟫_ℝ := by
    rw [h4] at h2
    have := mul_nonneg hγ (sq_nonneg ‖w - u‖)
    nlinarith [sq_nonneg ‖T (w - u)‖]
  have h6 := nonneg_of_mul_nonneg_right h5 (sub_pos.2 hγβ)
  have h7 : w - u₀ = (u - u₀) + (w - u) := by abel
  rw [h7, norm_add_sq_real]
  linarith

/-- **Vanishing regularization**: if the solutions are bounded for `β → 0`, they converge to the
least squares solution on `K` nearest to `u₀`. -/
theorem IsTikhonov.tendsto [CompleteSpace U] {x : ℝ → U} {R : ℝ}
    (hx : ∀ β > 0, IsTikhonov T d β K u₀ (x β)) (hR : ∀ β > 0, ‖x β - u₀‖ ≤ R) (hK : Convex ℝ K)
    (hc : IsClosed K) : ∃ u, Tendsto x (𝓝[>] 0) (𝓝 u) ∧ IsTikhonov T d 0 K u₀ u ∧
      ∀ w, IsTikhonov T d 0 K u₀ w → ‖u - u₀‖ ≤ ‖w - u₀‖ := by
  -- the distance from `u₀` is monotone and bounded
  let N : ℝ → ℝ := fun β => ‖x β - u₀‖ ^ 2
  have hbdd : BddAbove (N '' Set.Ioi 0) := ⟨R ^ 2, by
    rintro _ ⟨β, hβ, rfl⟩
    exact pow_le_pow_left₀ (norm_nonneg _) (hR β hβ) 2⟩
  have hne : (N '' Set.Ioi 0).Nonempty := ⟨_, 1, one_pos, rfl⟩
  have hcauchy : Cauchy (map x (𝓝[>] 0)) := by
    refine Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩
    obtain ⟨_, ⟨b, hb, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hne
      (sub_lt_self (sSup (N '' Set.Ioi 0)) (by positivity : 0 < (ε / 2) ^ 2))
    have hnear : ∀ γ ∈ Set.Ioo 0 b, dist (x γ) (x b) < ε / 2 := fun γ hγ => by
      have h1 := (hx b hb).sq_sub_le (hx γ hγ.1) hγ.1.le hγ.2 hK
      have h2 : N γ ≤ _ := le_csSup hbdd ⟨γ, hγ.1, rfl⟩
      rw [dist_eq_norm]
      refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
      simp only [N] at h2 hlt
      linarith
    refine ⟨x '' Set.Ioo 0 b, image_mem_map (Ioo_mem_nhdsGT hb), ?_⟩
    rintro _ ⟨γ, hγ, rfl⟩ _ ⟨μ, hμ, rfl⟩
    have := dist_triangle_right (x γ) (x μ) (x b)
    linarith [hnear γ hγ, hnear μ hμ]
  obtain ⟨u, hu⟩ := CompleteSpace.complete hcauchy
  have hu : Tendsto x (𝓝[>] 0) (𝓝 u) := hu
  have hmem : u ∈ K := hc.mem_of_tendsto hu
    (eventually_nhdsWithin_of_forall fun β hβ => (hx β hβ).mem)
  refine ⟨u, hu, ⟨hmem, fun v hv => ?_⟩, fun w hw => ?_⟩
  · have h1 : Tendsto (fun β : ℝ => β) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have h2 := (((T.continuous.tendsto u).comp hu).sub_const d).norm.pow 2
    have h3 := le_of_tendsto_of_tendsto (h2.div_const 2)
      ((h1.div_const 2).mul_const (‖v - u₀‖ ^ 2) |>.const_add (‖T v - d‖ ^ 2 / 2))
      (eventually_nhdsWithin_of_forall fun β hβ => ?_)
    · simpa using h3
    · have h4 : ‖T (x β) - d‖ ^ 2 / 2 + β / 2 * ‖x β - u₀‖ ^ 2 ≤ _ := (hx β hβ).isMinOn hv
      have hβ : 0 < β := hβ
      have : 0 ≤ β / 2 * ‖x β - u₀‖ ^ 2 := by positivity
      change ‖T (x β) - d‖ ^ 2 / 2 ≤ ‖T v - d‖ ^ 2 / 2 + β / 2 * ‖v - u₀‖ ^ 2
      linarith
  · refine le_of_tendsto (hu.sub_const u₀).norm (eventually_nhdsWithin_of_forall fun β hβ => ?_)
    have := (hx β hβ).sq_sub_le hw le_rfl hβ hK
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith [sq_nonneg ‖w - x β‖])

/-- On a bounded set a least squares solution exists also without regularization. -/
theorem exists_isTikhonov_zero [CompleteSpace U] (T : U →L[ℝ] Z) (d : Z) (u₀ : U)
    (hne : K.Nonempty) (hK : Convex ℝ K) (hc : IsClosed K) (hb : Bornology.IsBounded K) :
    ∃ u, IsTikhonov T d 0 K u₀ u ∧ ∀ w, IsTikhonov T d 0 K u₀ w → ‖u - u₀‖ ≤ ‖w - u₀‖ := by
  have hex : ∀ β : ℝ, ∃ u, 0 < β → IsTikhonov T d β K u₀ u := fun β => by
    by_cases hβ : 0 < β
    · obtain ⟨u, hu, -⟩ := existsUnique_tikhonov T d u₀ hβ hne hK hc
      exact ⟨u, fun _ => hu⟩
    · exact ⟨0, fun h => absurd h hβ⟩
  choose x hx using hex
  obtain ⟨R, hR⟩ := hb.subset_closedBall u₀
  obtain ⟨u, -, h⟩ := IsTikhonov.tendsto hx
    (fun β hβ => by simpa [dist_eq_norm] using hR (hx β hβ).mem) hK hc
  exact ⟨u, h⟩

end NumericalAnalysis
