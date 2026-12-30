/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import Mathlib

/-!
# Consistency, stability, convergence

At level `n` the discrete problem is `F n u = 0` with `F n : X n → Y n`. The spaces may change
with `n`; `x n : X n` represents the exact solution at level `n` (restriction, interpolant,
projection). The error against the exact solution then only adds the representation error.
-/

@[expose] public section

open Filter Topology

namespace NumericalAnalysis

section Nonlinear

variable {X Y : ℕ → Type*} [∀ n, NormedAddCommGroup (X n)] [∀ n, NormedAddCommGroup (Y n)]

/-- The consistency error `F n (x n)` vanishes in the limit. -/
def IsConsistent (F : ∀ n, X n → Y n) (x : ∀ n, X n) : Prop :=
  Tendsto (fun n => ‖F n (x n)‖) atTop (𝓝 0)

/-- The consistency error is zero at every level. -/
def IsStronglyConsistent (F : ∀ n, X n → Y n) (x : ∀ n, X n) : Prop :=
  ∀ n, F n (x n) = 0

/-- Stability with a constant `C` independent of the level. -/
def IsStable (F : ∀ n, X n → Y n) (C : ℝ) : Prop :=
  ∀ n u v, ‖u - v‖ ≤ C * ‖F n u - F n v‖

/-- Convergence under vanishing residuals `F n (xₕ n)`, such as perturbed data or an inexact
solver. Exact discrete solutions are the case of zero residual. -/
def IsConvergent (F : ∀ n, X n → Y n) (x : ∀ n, X n) : Prop :=
  ∀ xₕ : ∀ n, X n, Tendsto (fun n => ‖F n (xₕ n)‖) atTop (𝓝 0) →
    Tendsto (fun n => ‖x n - xₕ n‖) atTop (𝓝 0)

/-- Error at level `n`: stability constant times consistency error plus residual. -/
theorem IsStable.norm_sub_le {F : ∀ n, X n → Y n} {C : ℝ} (hF : IsStable F C) (hC : 0 ≤ C)
    (n : ℕ) (x xₕ : X n) : ‖x - xₕ‖ ≤ C * (‖F n x‖ + ‖F n xₕ‖) := by
  exact (hF n x xₕ).trans (mul_le_mul_of_nonneg_left (_root_.norm_sub_le _ _) hC)

/-- Consistency and stability imply convergence. -/
theorem IsStable.isConvergent {F : ∀ n, X n → Y n} {C : ℝ} {x : ∀ n, X n} (hF : IsStable F C)
    (hx : IsConsistent F x) : IsConvergent F x := by
  intro xₕ hres
  -- the stability constant may be replaced by a nonnegative one
  have hF' : IsStable F |C| := fun n u v =>
    (hF n u v).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _))
  refine squeeze_zero (fun _ => norm_nonneg _)
    (fun n => hF'.norm_sub_le (abs_nonneg C) n (x n) (xₕ n)) ?_
  simpa using (Tendsto.add hx hres).const_mul |C|

omit [∀ n, NormedAddCommGroup (X n)] in
theorem IsStronglyConsistent.isConsistent {F : ∀ n, X n → Y n} {x : ∀ n, X n}
    (h : IsStronglyConsistent F x) : IsConsistent F x := by
  unfold IsConsistent
  simp [show ∀ n, F n (x n) = 0 from h]

end Nonlinear

section Linear

variable {𝕜 V W : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]

/-- Error for the datum `b` through a nearby datum `d`: `C` is the stability constant of the
discrete solution operator `T`, `S` is the exact one. -/
theorem norm_discrete_sub_exact_le (T S : W →L[𝕜] V) {C : ℝ} (hT : ‖T‖ ≤ C) (b d : W) :
    ‖T b - S b‖ ≤ (C + ‖S‖) * ‖b - d‖ + ‖T d - S d‖ := by
  have h : T b - S b = T (b - d) - S (b - d) + (T d - S d) := by
    simp only [map_sub]
    abel
  rw [h, add_mul]
  refine (norm_add_le _ _).trans (add_le_add_left ((norm_sub_le _ _).trans ?_) _)
  exact add_le_add (T.le_of_opNorm_le hT _) (S.le_opNorm _)

/-- Lax equivalence. The discrete solution operators `T n` are consistent with `S` on a dense set
of data; then they converge for every datum iff they are uniformly bounded. -/
theorem lax_equivalence [CompleteSpace W] (T : ℕ → W →L[𝕜] V) (S : W →L[𝕜] V) {D : Set W}
    (hD : Dense D) (hcons : ∀ d ∈ D, Tendsto (fun n => T n d) atTop (𝓝 (S d))) :
    (∀ b, Tendsto (fun n => T n b) atTop (𝓝 (S b))) ↔ ∃ C, ∀ n, ‖T n‖ ≤ C := by
  constructor
  · intro h
    refine banach_steinhaus fun b => ?_
    obtain ⟨C, hC⟩ := (h b).norm.bddAbove_range
    exact ⟨C, fun n => hC ⟨n, rfl⟩⟩
  · rintro ⟨C, hC⟩ b
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hK : 0 < C + ‖S‖ + 1 := by positivity
    obtain ⟨d, hdD, hd⟩ := hD.exists_dist_lt b (show 0 < ε / 2 / (C + ‖S‖ + 1) by positivity)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hcons d hdD) (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hN n hn
    rw [dist_eq_norm] at h1 hd ⊢
    rw [lt_div_iff₀ hK] at hd
    have h2 := norm_discrete_sub_exact_le (T n) S (hC n) b d
    nlinarith [norm_nonneg (b - d)]

end Linear

end NumericalAnalysis
