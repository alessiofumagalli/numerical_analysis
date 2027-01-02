/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Variational.VariationalInequality

/-!
# Augmented Lagrangian and alternating directions

The problem is to find `u ∈ K` with `B u ∈ M` such that, for all `v ∈ K` with `B v ∈ M`,
`f (v - u) + j u + i (B u) ≤ A u (v - u) + C (B u) (B v - B u) + j v + i (B v)`. The unknown
`p = B u` is separated from `u`, with a multiplier `l` and the penalty `r`. One step solves an
inequality for `u` and one for `p`, then `l` is updated with the parameter `ρ`.

## Main results

* `IsSplitSolution.primal`: the separated problem gives the solution of the original one.
* `exists_admmStep`: the step exists.
* `IsADMMStep.energy_le`: the inequality for one step, from which all the others follow.
* `IsADMMStep.multipliers_le`: if `u` and `p` are found together the distance of the multiplier
  decreases for `0 < ρ ≤ 2 r` (Uzawa's method for the augmented Lagrangian).
* `IsADMMStep.golden_le`: alternating directions, with a decrease for `ρ ^ 2 ≤ r ρ + r ^ 2`, that is
  `ρ ≤ (1 + √5) / 2 r`.
* `admm_sum_le`, `admm_tendsto`: convergence, with the sum of the errors bounded by the data of the
  first step.
* `IsADMMStep.linear_le`: geometric convergence if `C` is strongly monotone and Lipschitz.
-/

@[expose] public section

namespace NumericalAnalysis

open Filter Topology Finset
open scoped InnerProductSpace

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H]

/-- The separated problem: `l` is the multiplier of the constraint `B u = p`. -/
structure IsSplitSolution (A : V → V →L[ℝ] ℝ) (C : H → H →L[ℝ] ℝ) (B : V →L[ℝ] H)
    (f : V →L[ℝ] ℝ) (K : Set V) (M : Set H) (j : V → ℝ) (i : H → ℝ) (u : V) (l : H) : Prop where
  fst : IsVISolution A (f - (innerSL ℝ l).comp B) K j u
  snd : IsVISolution C (innerSL ℝ l) M i (B u)

/-- One step from `p₀` and `l₀`: first `u`, then `p`, then the multiplier `l`. With `p₀ = p` the
first two inequalities are coupled, and the step is the one of Uzawa's method. -/
structure IsADMMStep (A : V → V →L[ℝ] ℝ) (C : H → H →L[ℝ] ℝ) (B : V →L[ℝ] H)
    (f : V →L[ℝ] ℝ) (K : Set V) (M : Set H) (j : V → ℝ) (i : H → ℝ) (r ρ : ℝ) (p₀ l₀ : H)
    (u : V) (p l : H) : Prop where
  fst : IsVISolution (fun v => A v + r • (innerSL ℝ (B v)).comp B)
    (f - (innerSL ℝ l₀).comp B + r • (innerSL ℝ p₀).comp B) K j u
  snd : IsVISolution (fun q => C q + r • innerSL ℝ q) (innerSL ℝ l₀ + r • innerSL ℝ (B u)) M i p
  multiplier : l = l₀ + ρ • (B u - p)

variable {A : V → V →L[ℝ] ℝ} {C : H → H →L[ℝ] ℝ} {B : V →L[ℝ] H} {f : V →L[ℝ] ℝ} {K : Set V}
  {M : Set H} {j : V → ℝ} {i : H → ℝ} {r ρ α γ L : ℝ} {u u₀ u₁ : V} {l l₀ l₁ p₀ p₁ p' l' : H}

/-- The separated problem gives the solution of the original one. -/
theorem IsSplitSolution.primal (h : IsSplitSolution A C B f K M j i u l) {v : V} (hv : v ∈ K)
    (hBv : B v ∈ M) :
    f (v - u) + j u + i (B u) ≤ A u (v - u) + C (B u) (B v - B u) + j v + i (B v) := by
  have h1 := h.fst.le v hv
  have h2 := h.snd.le _ hBv
  simp only [sub_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, map_sub] at h1 h2 ⊢
  linarith

/-- The step exists, if `A` is strongly monotone, `C` monotone and both are Lipschitz. -/
theorem exists_admmStep {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] [CompleteSpace H] {A : V → V →L[ℝ] ℝ} {B : V →L[ℝ] H} {K : Set V}
    {j : V → ℝ} {L' : ℝ} (hα : 0 < α) (hγ : 0 ≤ γ) (hr : 0 < r)
    (hA : ∀ v w, α * ‖v - w‖ ^ 2 ≤ (A v - A w) (v - w)) (hLA : ∀ v w, ‖A v - A w‖ ≤ L * ‖v - w‖)
    (hC : ∀ p q, γ * ‖p - q‖ ^ 2 ≤ (C p - C q) (p - q))
    (hLC : ∀ p q, ‖C p - C q‖ ≤ L' * ‖p - q‖) (hK : K.Nonempty) (hj : ConvexOn ℝ K j)
    (hjc : IsClosed {p : V × ℝ | p.1 ∈ K ∧ j p.1 ≤ p.2}) (hM : M.Nonempty) (hi : ConvexOn ℝ M i)
    (hic : IsClosed {p : H × ℝ | p.1 ∈ M ∧ i p.1 ≤ p.2}) (f : V →L[ℝ] ℝ) (ρ : ℝ) (p₀ l₀ : H) :
    ∃ u p l, IsADMMStep A C B f K M j i r ρ p₀ l₀ u p l := by
  obtain ⟨u, hu, -⟩ := existsUnique_isVISolution (A := fun v => A v + r • (innerSL ℝ (B v)).comp B)
    (L := L + r * (‖B‖ * ‖B‖)) hα
    (fun v w => by
      have h1 : 0 ≤ r * ‖B (v - w)‖ ^ 2 := by positivity
      have h2 := hA v w
      simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
        innerSL_apply_apply] at h2 ⊢
      rw [← real_inner_self_eq_norm_sq, map_sub, inner_sub_left] at h1
      rw [map_sub B]
      linarith)
    (fun v w => by
      have h1 : A v + r • (innerSL ℝ (B v)).comp B - (A w + r • (innerSL ℝ (B w)).comp B) =
          A v - A w + r • (innerSL ℝ (B (v - w))).comp B := by
        ext x
        simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
          innerSL_apply_apply, map_sub]
        ring
      rw [h1, add_mul]
      refine (norm_add_le _ _).trans (add_le_add (hLA v w) ?_)
      rw [norm_smul, Real.norm_of_nonneg hr.le, mul_assoc, mul_assoc]
      gcongr
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      rw [innerSL_apply_norm]
      calc _ ≤ ‖B‖ * ‖v - w‖ * ‖B‖ := by gcongr; exact B.le_opNorm _
        _ = _ := by ring)
    (f - (innerSL ℝ l₀).comp B + r • (innerSL ℝ p₀).comp B) hK hj hjc
  obtain ⟨p, hp, -⟩ := existsUnique_isVISolution (A := fun q => C q + r • innerSL ℝ q)
    (α := γ + r) (L := L' + r) (by positivity)
    (fun p q => by
      have h2 := hC p q
      simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, innerSL_apply_apply] at h2 ⊢
      have h3 := real_inner_self_eq_norm_sq (p - q)
      rw [inner_sub_left] at h3
      rw [← h3] at h2 ⊢
      linarith)
    (fun p q => by
      have h1 : C p + r • innerSL ℝ p - (C q + r • innerSL ℝ q) =
          C p - C q + r • innerSL ℝ (p - q) := by rw [map_sub, smul_sub]; abel
      rw [h1, add_mul]
      refine (norm_add_le _ _).trans (add_le_add (hLC p q) (le_of_eq ?_))
      rw [norm_smul, Real.norm_of_nonneg hr.le, innerSL_apply_norm])
    (innerSL ℝ l₀ + r • innerSL ℝ (B u)) hM hi hic
  exact ⟨u, p, _, hu, hp, rfl⟩

namespace IsADMMStep

/-- **The inequality for one step.** The errors are measured with the constants of monotonicity of
the two operators, and there is no condition on `r` and `ρ`. -/
theorem energy_le (h : IsADMMStep A C B f K M j i r ρ p₀ l₀ u₁ p₁ l₁)
    (hs : IsSplitSolution A C B f K M j i u l) (hρ : ρ ≠ 0)
    (hA : ∀ v w, α * ‖v - w‖ ^ 2 ≤ (A v - A w) (v - w))
    (hC : ∀ p q, γ * ‖p - q‖ ^ 2 ≤ (C p - C q) (p - q)) :
    2 * α * ‖u₁ - u‖ ^ 2 + 2 * γ * ‖p₁ - B u‖ ^ 2 +
        (‖l₁ - l‖ ^ 2 / ρ + r * ‖p₁ - B u‖ ^ 2) + (2 * r - ρ) * ‖B u₁ - p₁‖ ^ 2 +
        2 * r * ⟪p₁ - p₀, B u₁ - p₁⟫_ℝ + r * ‖p₁ - p₀‖ ^ 2 ≤
      ‖l₀ - l‖ ^ 2 / ρ + r * ‖p₀ - B u‖ ^ 2 := by
  have h1 := h.fst.le u hs.fst.mem
  have h2 := h.snd.le _ hs.snd.mem
  have h3 := hs.fst.le u₁ h.fst.mem
  have h4 := hs.snd.le p₁ h.snd.mem
  have h5 := hA u₁ u
  have h6 := hC p₁ (B u)
  have h7 : ‖l₁ - l‖ ^ 2 / ρ =
      ‖l₀ - l‖ ^ 2 / ρ + 2 * ⟪l₀ - l, B u₁ - p₁⟫_ℝ + ρ * ‖B u₁ - p₁‖ ^ 2 := by
    rw [h.multiplier, show l₀ + ρ • (B u₁ - p₁) - l = l₀ - l + ρ • (B u₁ - p₁) by abel,
      norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    field_simp
  rw [h7]
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, map_sub] at h1 h2 h3 h4 h5 h6
  generalize B u₁ = x at *
  generalize B u = y at *
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, real_inner_comm y x,
    real_inner_comm p₁ x, real_inner_comm p₁ y, real_inner_comm p₀ y, real_inner_comm p₀ p₁]
    at h1 h2 h3 h4 h5 h6 ⊢
  linarith

/-- **Uzawa's method for the augmented Lagrangian**: if `u` and `p` solve together the problem with
the multiplier `l₀`, the distance of the multiplier decreases for `0 < ρ ≤ 2 r`. -/
theorem multipliers_le (h : IsADMMStep A C B f K M j i r ρ p₁ l₀ u₁ p₁ l₁)
    (hs : IsSplitSolution A C B f K M j i u l) (hρ : ρ ≠ 0)
    (hA : ∀ v w, α * ‖v - w‖ ^ 2 ≤ (A v - A w) (v - w))
    (hC : ∀ p q, γ * ‖p - q‖ ^ 2 ≤ (C p - C q) (p - q)) :
    2 * α * ‖u₁ - u‖ ^ 2 + 2 * γ * ‖p₁ - B u‖ ^ 2 + (2 * r - ρ) * ‖B u₁ - p₁‖ ^ 2 +
      ‖l₁ - l‖ ^ 2 / ρ ≤ ‖l₀ - l‖ ^ 2 / ρ := by
  have h1 := h.energy_le hs hρ hA hC
  simp only [sub_self, inner_zero_left, norm_zero] at h1
  linarith

/-- **Alternating directions**, two steps in a row: the decrease of the energy has a factor which is
positive for `ρ < (1 + √5) / 2 r`. -/
theorem golden_le (h₀ : IsADMMStep A C B f K M j i r ρ p' l' u₀ p₀ l₀)
    (h₁ : IsADMMStep A C B f K M j i r ρ p₀ l₀ u₁ p₁ l₁)
    (hs : IsSplitSolution A C B f K M j i u l) (hr : 0 < r) (hρ : ρ ≠ 0) (hγ : 0 ≤ γ)
    (hA : ∀ v w, α * ‖v - w‖ ^ 2 ≤ (A v - A w) (v - w))
    (hC : ∀ p q, γ * ‖p - q‖ ^ 2 ≤ (C p - C q) (p - q)) :
    2 * α * ‖u₁ - u‖ ^ 2 + 2 * γ * ‖p₁ - B u‖ ^ 2 + (r + ρ - ρ ^ 2 / r) * ‖B u₁ - p₁‖ ^ 2 +
        (‖l₁ - l‖ ^ 2 / ρ + r * ‖p₁ - B u‖ ^ 2 + (ρ - r) ^ 2 / r * ‖B u₁ - p₁‖ ^ 2) ≤
      ‖l₀ - l‖ ^ 2 / ρ + r * ‖p₀ - B u‖ ^ 2 + (ρ - r) ^ 2 / r * ‖B u₀ - p₀‖ ^ 2 := by
  have h1 := h₁.energy_le hs hρ hA hC
  have h2 := h₁.snd.le p₀ h₀.snd.mem
  have h3 := h₀.snd.le p₁ h₁.snd.mem
  have h4 := (by positivity : 0 ≤ γ * ‖p₁ - p₀‖ ^ 2).trans (hC p₁ p₀)
  have h5 : 0 ≤ r * ⟪p₁ - p₀, B u₁ - p₁⟫_ℝ + (ρ - r) * ⟪p₁ - p₀, B u₀ - p₀⟫_ℝ := by
    rw [h₀.multiplier] at h2
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, innerSL_apply_apply, map_sub,
      map_add, map_smul] at h2 h3 h4
    generalize B u₁ = x at *
    generalize B u₀ = y at *
    simp only [inner_sub_left, inner_sub_right, real_inner_comm p₁ x, real_inner_comm p₀ x,
      real_inner_comm p₁ y, real_inner_comm p₀ y, real_inner_comm p₀ p₁] at h2 h3 h4 ⊢
    linarith
  have h6 : 0 ≤ ‖r • (p₁ - p₀) - (ρ - r) • (B u₀ - p₀)‖ ^ 2 / r := by positivity
  have h7 : ‖r • (p₁ - p₀) - (ρ - r) • (B u₀ - p₀)‖ ^ 2 / r = r * ‖p₁ - p₀‖ ^ 2 -
      2 * (ρ - r) * ⟪p₁ - p₀, B u₀ - p₀⟫_ℝ + (ρ - r) ^ 2 / r * ‖B u₀ - p₀‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_left, inner_smul_right, norm_smul, norm_smul, mul_pow,
      mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, conj_trivial]
    field_simp
  have h8 : (r + ρ - ρ ^ 2 / r) * ‖B u₁ - p₁‖ ^ 2 + (ρ - r) ^ 2 / r * ‖B u₁ - p₁‖ ^ 2 =
      (2 * r - ρ) * ‖B u₁ - p₁‖ ^ 2 := by field_simp; ring
  linarith

/-- **Geometric convergence** for `ρ = r` if `C` is strongly monotone and Lipschitz, without other
constraints on `p`. The best penalty is `r = L`, with the factor `L / (L + γ)`. -/
theorem linear_le (h : IsADMMStep A C B f K Set.univ j 0 r r p₀ l₀ u₁ p₁ l₁)
    (hs : IsSplitSolution A C B f K Set.univ j 0 u l) (hr : 0 < r) (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (hA : ∀ v w, α * ‖v - w‖ ^ 2 ≤ (A v - A w) (v - w))
    (hC : ∀ p q, γ * ‖p - q‖ ^ 2 ≤ (C p - C q) (p - q))
    (hL : ∀ p q, ‖C p - C q‖ ≤ L * ‖p - q‖) :
    ‖l₁ - l‖ ^ 2 / r + r * ‖p₁ - B u‖ ^ 2 ≤ (L ^ 2 / r + r) / (L ^ 2 / r + r + 2 * γ) *
      (‖l₀ - l‖ ^ 2 / r + r * ‖p₀ - B u‖ ^ 2) := by
  have h1 := h.energy_le hs hr.ne' hA hC
  have h2 : 0 ≤ r * ‖p₁ - p₀ + (B u₁ - p₁)‖ ^ 2 := by positivity
  rw [norm_add_sq_real] at h2
  have h3 : 0 ≤ 2 * α * ‖u₁ - u‖ ^ 2 := by positivity
  -- the multipliers are the values of `C`
  have h4 : ‖l₁ - l‖ ≤ L * ‖p₁ - B u‖ := by
    have h5 : C p₁ = innerSL ℝ l₁ := by
      ext q
      have h6 := isVISolution_univ_iff.mp h.snd q
      simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply] at h6
      rw [h.multiplier, innerSL_apply_apply, inner_add_left, inner_smul_left, inner_sub_left,
        conj_trivial]
      linarith
    have h6 : C (B u) = innerSL ℝ l := by
      ext q
      exact isVISolution_univ_iff.mp hs.snd q
    have h7 := hL p₁ (B u)
    rwa [h5, h6, ← map_sub, innerSL_apply_norm] at h7
  have h5 : ‖l₁ - l‖ ^ 2 / r + r * ‖p₁ - B u‖ ^ 2 ≤ (L ^ 2 / r + r) * ‖p₁ - B u‖ ^ 2 := by
    have h6 := pow_le_pow_left₀ (norm_nonneg _) h4 2
    rw [mul_pow] at h6
    have h7 := div_le_div_of_nonneg_right h6 hr.le
    calc _ ≤ L ^ 2 * ‖p₁ - B u‖ ^ 2 / r + r * ‖p₁ - B u‖ ^ 2 := by linarith
      _ = _ := by ring
  have hS : 0 < L ^ 2 / r + r := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have h6 : (L ^ 2 / r + r) * (2 * γ * ‖p₁ - B u‖ ^ 2 +
      (‖l₁ - l‖ ^ 2 / r + r * ‖p₁ - B u‖ ^ 2)) ≤
      (L ^ 2 / r + r) * (‖l₀ - l‖ ^ 2 / r + r * ‖p₀ - B u‖ ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hS.le
  have h7 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ 2 * γ)
  linarith

end IsADMMStep

section Sequence

variable {U : ℕ → V} {P Λ : ℕ → H}

/-- **The sum of all the errors** of the method of alternating directions is bounded by the data of
the first step, for `0 < ρ ≤ (1 + √5) / 2 r`. -/
theorem admm_sum_le (h : ∀ n, IsADMMStep A C B f K M j i r ρ (P n) (Λ n) (U n) (P (n + 1))
      (Λ (n + 1))) (hs : IsSplitSolution A C B f K M j i u l) (hr : 0 < r) (hρ : 0 < ρ)
    (hγ : 0 ≤ γ) (hA : ∀ v w, α * ‖v - w‖ ^ 2 ≤ (A v - A w) (v - w))
    (hC : ∀ p q, γ * ‖p - q‖ ^ 2 ≤ (C p - C q) (p - q)) (n : ℕ) :
    ∑ k ∈ range n, (2 * α * ‖U (k + 1) - u‖ ^ 2 + 2 * γ * ‖P (k + 2) - B u‖ ^ 2 +
        (r + ρ - ρ ^ 2 / r) * ‖B (U (k + 1)) - P (k + 2)‖ ^ 2) ≤
      ‖Λ 1 - l‖ ^ 2 / ρ + r * ‖P 1 - B u‖ ^ 2 + (ρ - r) ^ 2 / r * ‖B (U 0) - P 1‖ ^ 2 := by
  let E : ℕ → ℝ := fun n => ‖Λ (n + 1) - l‖ ^ 2 / ρ + r * ‖P (n + 1) - B u‖ ^ 2 +
    (ρ - r) ^ 2 / r * ‖B (U n) - P (n + 1)‖ ^ 2
  have h1 : ∀ n, 0 ≤ E n := fun n => by positivity
  have h2 : ∑ k ∈ range n, (2 * α * ‖U (k + 1) - u‖ ^ 2 + 2 * γ * ‖P (k + 2) - B u‖ ^ 2 +
      (r + ρ - ρ ^ 2 / r) * ‖B (U (k + 1)) - P (k + 2)‖ ^ 2) ≤ E 0 - E n := by
    rw [← sum_range_sub' E n]
    refine sum_le_sum fun k _ => ?_
    have h3 := (h k).golden_le (h (k + 1)) hs hr hρ.ne' hγ hA hC
    simp only [E]
    linarith
  exact h2.trans (sub_le_self _ (h1 n))

/-- **Convergence of the method of alternating directions** if `A` is strongly monotone, for
`0 < ρ ≤ (1 + √5) / 2 r`. -/
theorem admm_tendsto (h : ∀ n, IsADMMStep A C B f K M j i r ρ (P n) (Λ n) (U n) (P (n + 1))
      (Λ (n + 1))) (hs : IsSplitSolution A C B f K M j i u l) (hr : 0 < r) (hρ : 0 < ρ)
    (hρ' : ρ ^ 2 ≤ r * ρ + r ^ 2) (hα : 0 < α) (hγ : 0 ≤ γ)
    (hA : ∀ v w, α * ‖v - w‖ ^ 2 ≤ (A v - A w) (v - w))
    (hC : ∀ p q, γ * ‖p - q‖ ^ 2 ≤ (C p - C q) (p - q)) : Tendsto U atTop (𝓝 u) := by
  have hg : 0 ≤ r + ρ - ρ ^ 2 / r := by
    rw [sub_nonneg, div_le_iff₀ hr]
    linarith
  have h1 := summable_of_sum_range_le (f := fun k => 2 * α * ‖U (k + 1) - u‖ ^ 2)
    (fun k => by positivity) fun n => (sum_le_sum fun k _ => by
      have h2 : 0 ≤ 2 * γ * ‖P (k + 2) - B u‖ ^ 2 := by positivity
      have h3 := mul_nonneg hg (sq_nonneg ‖B (U (k + 1)) - P (k + 2)‖)
      linarith).trans (admm_sum_le h hs hr hρ hγ hA hC n)
  have h2 := (h1.tendsto_atTop_zero.const_mul (2 * α)⁻¹).sqrt
  simp only [inv_mul_cancel_left₀ (by positivity : 2 * α ≠ 0), mul_zero, Real.sqrt_zero,
    Real.sqrt_sq (norm_nonneg _)] at h2
  exact (tendsto_add_atTop_iff_nat 1).mp (tendsto_iff_norm_sub_tendsto_zero.mpr h2)

end Sequence

end NumericalAnalysis
