/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import Mathlib
public import NumericalAnalysis.LinearAlgebra.NeumannSeries

/-!
# Stationary iterative methods

The iteration is `x ↦ B x + f` with `B` the iteration operator; `x` is a solution when it is a
fixed point.
-/

@[expose] public section

open Filter Topology

namespace NumericalAnalysis

section Normed

variable {𝕜 V : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- `k`-th iterate of `x ↦ B x + f` from `x₀`. -/
def affineIter (B : V →L[𝕜] V) (f x₀ : V) (k : ℕ) : V := (fun x => B x + f)^[k] x₀

theorem affineIter_succ (B : V →L[𝕜] V) (f x₀ : V) (k : ℕ) :
    affineIter B f x₀ (k + 1) = B (affineIter B f x₀ k) + f :=
  Function.iterate_succ_apply' _ _ _

/-- The error after `k` steps is `B ^ k` applied to the initial error. -/
theorem affineIter_sub (B : V →L[𝕜] V) {f x : V} (hx : x = B x + f) (x₀ : V) (k : ℕ) :
    affineIter B f x₀ k - x = (B ^ k) (x₀ - x) := by
  induction k with
  | zero => simp [affineIter]
  | succ k ih =>
    rw [pow_succ']
    change _ = B ((B ^ k) (x₀ - x))
    rw [← ih, affineIter_succ, map_sub]
    nth_rw 1 [hx]
    abel

/-- A priori bound, factor `‖B‖ ^ k`. -/
theorem norm_affineIter_sub_le (B : V →L[𝕜] V) {f x : V} (hx : x = B x + f) (x₀ : V) (k : ℕ) :
    ‖affineIter B f x₀ k - x‖ ≤ ‖B‖ ^ k * ‖x₀ - x‖ := by
  induction k with
  | zero => simp [affineIter]
  | succ k ih =>
    have h : affineIter B f x₀ (k + 1) - x = B (affineIter B f x₀ k - x) := by
      rw [affineIter_succ, map_sub]
      nth_rw 1 [hx]
      abel
    calc ‖affineIter B f x₀ (k + 1) - x‖ ≤ ‖B‖ * ‖affineIter B f x₀ k - x‖ := h ▸ B.le_opNorm _
      _ ≤ ‖B‖ * (‖B‖ ^ k * ‖x₀ - x‖) := by gcongr
      _ = ‖B‖ ^ (k + 1) * ‖x₀ - x‖ := by ring

/-- Stopping test on the increment, constant `‖B‖ / (1 - ‖B‖)`. -/
theorem norm_affineIter_succ_sub_le (B : V →L[𝕜] V) (hB : ‖B‖ < 1) {f x : V} (hx : x = B x + f)
    (x₀ : V) (k : ℕ) :
    ‖affineIter B f x₀ (k + 1) - x‖ ≤
      ‖B‖ / (1 - ‖B‖) * ‖affineIter B f x₀ (k + 1) - affineIter B f x₀ k‖ := by
  set y := affineIter B f x₀ k
  set z := affineIter B f x₀ (k + 1)
  have h : z - x = B (z - x) - B (z - y) := by
    have hz : z = B y + f := affineIter_succ B f x₀ k
    rw [← map_sub, sub_sub_sub_cancel_left, map_sub]
    nth_rw 1 [hz, hx]
    abel
  have h1 : ‖z - x‖ ≤ ‖B‖ * ‖z - x‖ + ‖B‖ * ‖z - y‖ := calc
    ‖z - x‖ = ‖B (z - x) - B (z - y)‖ := congrArg _ h
    _ ≤ _ := (norm_sub_le _ _).trans (add_le_add (B.le_opNorm _) (B.le_opNorm _))
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  linarith

end Normed

/-- In finite dimension the iteration converges from every initial guess iff the spectral radius of
the iteration operator is below one. -/
theorem forall_tendsto_affineIter_iff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] (B : V →L[ℂ] V) {f x : V} (hx : x = B x + f) :
    (∀ x₀, Tendsto (affineIter B f x₀) atTop (𝓝 x)) ↔ spectralRadius ℂ B < 1 := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  rw [← tendsto_pow_zero_iff_spectralRadius_lt_one]
  constructor
  · intro h
    -- pointwise convergence on a basis gives convergence in norm
    have hpt : ∀ e, Tendsto (fun k => (B ^ k) e) atTop (𝓝 0) := by
      intro e
      have h1 := (h (x + e)).sub_const x
      simpa [affineIter_sub B hx] using h1
    let v := Module.finBasis ℂ V
    obtain ⟨C, -, hC⟩ := v.exists_opNorm_le (F := V)
    refine squeeze_zero_norm (a := fun k => C * ∑ i, ‖(B ^ k) (v i)‖) (fun k => ?_) ?_
    · exact hC (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun i =>
        Finset.single_le_sum (f := fun i => ‖(B ^ k) (v i)‖) (fun _ _ => norm_nonneg _)
          (Finset.mem_univ i)
    · simpa using (tendsto_finsetSum Finset.univ fun i _ => (hpt (v i)).norm).const_mul C
  · intro h x₀
    rw [← tendsto_sub_nhds_zero_iff]
    simp only [affineIter_sub B hx]
    have h1 := ((ContinuousLinearMap.apply ℂ V (x₀ - x)).continuous.tendsto 0).comp h
    rw [map_zero] at h1
    exact h1

end NumericalAnalysis
