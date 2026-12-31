/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import Mathlib

/-!
# Monotone finite volume schemes on general meshes

Scalar conservation laws `∂ₜu + div F(x, u) = 0` in any dimension, on an unstructured mesh with a
finite set `V` of cells and no flux through the boundary. `g K L a b` is the numerical flux from
the cell `K` to the cell `L`, integrated on the common face, when the values in the two cells are
`a` and `b`; it is zero if the cells are not neighbours.

## Main results

* `sum_mul_fvStep`: conservation of mass.
* `IsMonotoneFlux.fvStep_mono`, `fvStep_mem_Icc`: monotonicity and maximum principle under the CFL
  condition.
* `IsMonotoneFlux.sum_mul_abs_fvStep_sub_le`: contraction in `L¹`.
* `IsMonotoneFlux.abs_fvStep_sub_le`: discrete entropy inequalities of Kruzhkov.
* `sum_abs_shift_sub_le`: on Cartesian grids of any dimension the total variation does not increase.
* `harten`: Harten's criterion for the total variation in one dimension.
-/

@[expose] public section

open Finset

namespace NumericalAnalysis

variable {V : Type*} [Fintype V]

/-- A monotone numerical flux: conservative, nondecreasing in the value of the first cell and
nonincreasing in the other, without creation of mass for constant states (the discrete form of
`div F(·, s) = 0`). `Λ K L` is a Lipschitz constant in the value of the first cell. -/
structure IsMonotoneFlux (g : V → V → ℝ → ℝ → ℝ) (Λ : V → V → ℝ) : Prop where
  conservative (K L : V) (a b : ℝ) : g K L a b = -g L K b a
  mono (K L : V) (b : ℝ) : Monotone fun a => g K L a b
  anti (K L : V) (a : ℝ) : Antitone fun b => g K L a b
  divergence_free (K : V) (s : ℝ) : ∑ L, g K L s s = 0
  lipschitz (K L : V) (a a' b : ℝ) (h : a ≤ a') : g K L a' b - g K L a b ≤ Λ K L * (a' - a)

/-- One explicit step: `m K` is the volume of the cell `K` and `k` the time step. -/
noncomputable def fvStep (m : V → ℝ) (k : ℝ) (g : V → V → ℝ → ℝ → ℝ) (u : V → ℝ) (K : V) : ℝ :=
  u K - k / m K * ∑ L, g K L (u K) (u L)

/-- **Conservation of mass.** -/
theorem sum_mul_fvStep {m : V → ℝ} (hm : ∀ K, 0 < m K) (k : ℝ) {g : V → V → ℝ → ℝ → ℝ}
    (hg : ∀ K L a b, g K L a b = -g L K b a) (u : V → ℝ) :
    ∑ K, m K * fvStep m k g u K = ∑ K, m K * u K := by
  have h1 : ∑ K, ∑ L, g K L (u K) (u L) = 0 := by
    have h2 : ∑ K, ∑ L, g K L (u K) (u L) = -∑ K, ∑ L, g K L (u K) (u L) := by
      conv_lhs => rw [sum_comm]
      simp only [← sum_neg_distrib]
      exact sum_congr rfl fun K _ => sum_congr rfl fun L _ => hg L K _ _
    linarith
  have h3 : ∀ K, m K * fvStep m k g u K = m K * u K - k * ∑ L, g K L (u K) (u L) := fun K => by
    have := (hm K).ne'
    rw [fvStep]
    field_simp
  simp only [h3, sum_sub_distrib, ← mul_sum, h1, mul_zero, sub_zero]

namespace IsMonotoneFlux

variable {g : V → V → ℝ → ℝ → ℝ} {Λ : V → V → ℝ} {m : V → ℝ} {k : ℝ}

/-- Constant states are preserved. -/
theorem fvStep_const (hg : IsMonotoneFlux g Λ) (m : V → ℝ) (k s : ℝ) (K : V) :
    fvStep m k g (fun _ => s) K = s := by
  rw [fvStep, hg.divergence_free, mul_zero, sub_zero]

/-- **The scheme is monotone** under the CFL condition `k ∑ L, Λ K L ≤ m K`. -/
theorem fvStep_mono (hg : IsMonotoneFlux g Λ) (hm : ∀ K, 0 < m K) (hk : 0 ≤ k)
    (hcfl : ∀ K, k * ∑ L, Λ K L ≤ m K) {u v : V → ℝ} (huv : ∀ K, u K ≤ v K) (K : V) :
    fvStep m k g u K ≤ fvStep m k g v K := by
  have h1 : ∑ L, g K L (v K) (v L) - ∑ L, g K L (u K) (u L) ≤ (∑ L, Λ K L) * (v K - u K) := by
    rw [← sum_sub_distrib, sum_mul]
    refine sum_le_sum fun L _ => ?_
    have h2 : g K L (v K) (v L) ≤ g K L (v K) (u L) := hg.anti K L _ (huv L)
    linarith [hg.lipschitz K L _ _ (u L) (huv K)]
  have h3 : k / m K * ∑ L, Λ K L ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one (hm K)]
    exact hcfl K
  have h4 := mul_le_mul_of_nonneg_left h1 (div_nonneg hk (hm K).le)
  have h5 := mul_le_mul_of_nonneg_right h3 (sub_nonneg.mpr (huv K))
  simp only [fvStep]
  linarith

/-- **Maximum principle.** -/
theorem fvStep_mem_Icc (hg : IsMonotoneFlux g Λ) (hm : ∀ K, 0 < m K) (hk : 0 ≤ k)
    (hcfl : ∀ K, k * ∑ L, Λ K L ≤ m K) {u : V → ℝ} {a b : ℝ} (hu : ∀ K, u K ∈ Set.Icc a b)
    (K : V) : fvStep m k g u K ∈ Set.Icc a b := by
  constructor
  · rw [← hg.fvStep_const m k a K]
    exact hg.fvStep_mono hm hk hcfl (fun K => (hu K).1) K
  · rw [← hg.fvStep_const m k b K]
    exact hg.fvStep_mono hm hk hcfl (fun K => (hu K).2) K

/-- **Contraction in `L¹`** (Crandall-Tartar): two numerical solutions do not move apart. -/
theorem sum_mul_abs_fvStep_sub_le (hg : IsMonotoneFlux g Λ) (hm : ∀ K, 0 < m K) (hk : 0 ≤ k)
    (hcfl : ∀ K, k * ∑ L, Λ K L ≤ m K) (u v : V → ℝ) :
    ∑ K, m K * |fvStep m k g u K - fvStep m k g v K| ≤ ∑ K, m K * |u K - v K| := by
  have habs : ∀ a b c : ℝ, a ≤ c → b ≤ c → |a - b| ≤ 2 * c - a - b := fun a b c h1 h2 =>
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hmax : ∀ a b : ℝ, 2 * max a b - a - b = |a - b| := fun a b => by
    linarith [max_sub_min_eq_abs' a b, max_add_min a b]
  have hc := sum_mul_fvStep hm k hg.conservative
  calc _ ≤ ∑ K, m K * (2 * fvStep m k g (fun K => max (u K) (v K)) K -
        fvStep m k g u K - fvStep m k g v K) := sum_le_sum fun K _ =>
        mul_le_mul_of_nonneg_left (habs _ _ _
          (hg.fvStep_mono hm hk hcfl (fun _ => le_max_left _ _) K)
          (hg.fvStep_mono hm hk hcfl (fun _ => le_max_right _ _) K)) (hm K).le
    _ = 2 * ∑ K, m K * fvStep m k g (fun K => max (u K) (v K)) K -
        ∑ K, m K * fvStep m k g u K - ∑ K, m K * fvStep m k g v K := by
        rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
        exact sum_congr rfl fun K _ => by ring
    _ = ∑ K, m K * |u K - v K| := by
        rw [hc, hc, hc, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
        exact sum_congr rfl fun K _ => by rw [← hmax]; ring

/-- **Discrete entropy inequalities** for the entropies `|u - s|` of Kruzhkov. The entropy flux is
`g (u ⊔ s) - g (u ⊓ s)`. -/
theorem abs_fvStep_sub_le (hg : IsMonotoneFlux g Λ) (hm : ∀ K, 0 < m K) (hk : 0 ≤ k)
    (hcfl : ∀ K, k * ∑ L, Λ K L ≤ m K) (u : V → ℝ) (s : ℝ) (K : V) :
    |fvStep m k g u K - s| ≤ |u K - s| - k / m K * ∑ L,
      (g K L (max (u K) s) (max (u L) s) - g K L (min (u K) s) (min (u L) s)) := by
  have h1 : |u K - s| - k / m K * ∑ L,
      (g K L (max (u K) s) (max (u L) s) - g K L (min (u K) s) (min (u L) s)) =
      fvStep m k g (fun K => max (u K) s) K - fvStep m k g (fun K => min (u K) s) K := by
    rw [fvStep, fvStep, sum_sub_distrib, ← max_sub_min_eq_abs']
    ring
  have hconst := hg.fvStep_const m k s K
  have h2 := hg.fvStep_mono hm hk hcfl (u := u) (fun K => le_max_left (u K) s) K
  have h3 := hg.fvStep_mono hm hk hcfl (u := fun _ => s) (fun K => le_max_right (u K) s) K
  have h4 := hg.fvStep_mono hm hk hcfl (v := u) (fun K => min_le_left (u K) s) K
  have h5 := hg.fvStep_mono hm hk hcfl (v := fun _ => s) (fun K => min_le_right (u K) s) K
  rw [hconst] at h3 h5
  rw [h1, abs_le]
  constructor <;> linarith

end IsMonotoneFlux

/-- The fluxes `v K L f(a, b) - v L K f(b, a)` for a flow with rates `v K L ≥ 0` from `K` to `L`
without sources, with `f` nondecreasing in the first variable with constant `L₁` and nonincreasing
in the second with constant `L₂`. For `f a b = a` this is the upwind scheme. -/
theorem isMonotoneFlux_of_flow {v : V → V → ℝ} (hv : ∀ K L, 0 ≤ v K L)
    (hdiv : ∀ K, ∑ L, (v K L - v L K) = 0) {f : ℝ → ℝ → ℝ} {L₁ L₂ : ℝ}
    (h₁ : ∀ b, Monotone fun a => f a b) (h₂ : ∀ a, Antitone fun b => f a b)
    (hL₁ : ∀ a a' b, a ≤ a' → f a' b - f a b ≤ L₁ * (a' - a))
    (hL₂ : ∀ a b b', b ≤ b' → f a b - f a b' ≤ L₂ * (b' - b)) :
    IsMonotoneFlux (fun K L a b => v K L * f a b - v L K * f b a)
      (fun K L => v K L * L₁ + v L K * L₂) where
  conservative K L a b := by ring
  mono K L b a a' h := sub_le_sub (mul_le_mul_of_nonneg_left (h₁ b h) (hv K L))
    (mul_le_mul_of_nonneg_left (h₂ b h) (hv L K))
  anti K L a b b' h := sub_le_sub (mul_le_mul_of_nonneg_left (h₂ a h) (hv K L))
    (mul_le_mul_of_nonneg_left (h₁ a h) (hv L K))
  divergence_free K s := by
    simp only [← sub_mul, ← sum_mul, hdiv, zero_mul]
  lipschitz K L a a' b h := by
    have h3 := mul_le_mul_of_nonneg_left (hL₁ a a' b h) (hv K L)
    have h4 := mul_le_mul_of_nonneg_left (hL₂ b a a' h) (hv L K)
    linarith

/-- **Total variation on Cartesian grids of any dimension**: an `L¹` contraction `S` that commutes
with the translation by `s` does not increase the variation in the direction `s`. -/
theorem sum_abs_shift_sub_le [AddCommGroup V] {S : (V → ℝ) → V → ℝ} {s : V}
    (hS : ∀ u v, ∑ j, |S u j - S v j| ≤ ∑ j, |u j - v j|)
    (hs : ∀ u j, S u (j + s) = S (fun i => u (i + s)) j) (u : V → ℝ) :
    ∑ j, |S u (j + s) - S u j| ≤ ∑ j, |u (j + s) - u j| := by
  simp only [hs u]
  exact hS _ _

/-- **Harten's criterion** on a periodic grid: `C` and `D` may depend on the solution. -/
theorem harten [AddCommGroup V] {s : V} {u C D : V → ℝ} (hC : ∀ j, 0 ≤ C j) (hD : ∀ j, 0 ≤ D j)
    (hCD : ∀ j, C (j + s) + D j ≤ 1) :
    let v : V → ℝ := fun j => u j - C j * (u j - u (j - s)) + D j * (u (j + s) - u j)
    ∑ j, |v (j + s) - v j| ≤ ∑ j, |u (j + s) - u j| := by
  intro v
  let d : V → ℝ := fun j => |u (j + s) - u j|
  have h1 : ∀ j, |v (j + s) - v j| ≤
      (1 - C (j + s) - D j) * d j + D (j + s) * d (j + s) + C j * d (j - s) := fun j => by
    have h2 : v (j + s) - v j = (1 - C (j + s) - D j) * (u (j + s) - u j) +
        D (j + s) * (u (j + s + s) - u (j + s)) + C j * (u (j - s + s) - u (j - s)) := by
      simp only [v, add_sub_cancel_right, sub_add_cancel]; ring
    rw [h2]
    refine (abs_add_three _ _ _).trans (le_of_eq ?_)
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by linarith [hCD j] : 0 ≤ 1 - C (j + s) - D j),
      abs_of_nonneg (hD _), abs_of_nonneg (hC _)]
  refine (sum_le_sum fun j _ => h1 j).trans (le_of_eq ?_)
  have h3 : ∑ j, D (j + s) * d (j + s) = ∑ j, D j * d j :=
    Equiv.sum_comp (Equiv.addRight s) fun j => D j * d j
  have h4 : ∑ j, C j * d (j - s) = ∑ j, C (j + s) * d j := by
    rw [← Equiv.sum_comp (Equiv.addRight s)]
    simp
  rw [sum_add_distrib, sum_add_distrib, h3, h4, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by ring

end NumericalAnalysis
