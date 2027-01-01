/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Analysis.ConvexCombination

/-!
# Positive schemes for the transport equation in any dimension

`∂ₜu + a · ∇u = 0` in a normed space `X`. One step replaces `u x` with `∑ i, w i • u (x + p i)`,
with weights `w i ≥ 0` of sum one: the points `p i` are the offsets of the stencil, and the scheme
is consistent if their barycentre `z` is minus the displacement in a time step.

## Main results

* `norm_positiveStep_iterate_le`: stability in the maximum norm.
* `norm_positiveStep_iterate_sub_le`: after `n` steps the error is at most `n M / 2` times the
  variance of the stencil.
* `norm_upwind_iterate_sub_le`: the upwind scheme in any number of directions, under the condition
  `∑ ν i ≤ 1` on the Courant numbers.
-/

@[expose] public section

open Finset

namespace NumericalAnalysis

variable {X E ι κ : Type*} [Fintype ι] [Fintype κ] [NormedAddCommGroup E] [NormedSpace ℝ E]

section Stability

variable [AddCommGroup X]

/-- One step with weights `w` and offsets `p`. -/
def positiveStep (w : ι → ℝ) (p : ι → X) (u : X → E) (x : X) : E := ∑ i, w i • u (x + p i)

/-- One step does not increase the maximum norm. -/
theorem norm_positiveStep_le {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (p : ι → X)
    {u : X → E} {C : ℝ} (hu : ∀ x, ‖u x‖ ≤ C) (x : X) : ‖positiveStep w p u x‖ ≤ C := by
  calc _ ≤ ∑ i, w i * C := (norm_sum_le _ _).trans (sum_le_sum fun i _ => by
        rw [norm_smul, Real.norm_of_nonneg (hw i)]
        exact mul_le_mul_of_nonneg_left (hu _) (hw i))
    _ = C := by rw [← sum_mul, hw1, one_mul]

/-- **Stability in the maximum norm.** -/
theorem norm_positiveStep_iterate_le {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (p : ι → X) {u : X → E} {C : ℝ} (hu : ∀ x, ‖u x‖ ≤ C) (n : ℕ) (x : X) :
    ‖(positiveStep w p)^[n] u x‖ ≤ C := by
  induction n generalizing x with
  | zero => exact hu x
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact norm_positiveStep_le hw hw1 p ih x

end Stability

variable [NormedAddCommGroup X]

/-- **Error of a positive scheme** in any dimension: `z` is the barycentre of the stencil and `M` a
Lipschitz constant of the derivative of the initial datum. -/
theorem norm_positiveStep_iterate_sub_le [NormedSpace ℝ X] {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) {p : ι → X} {z : X} (hz : ∑ i, w i • p i = z) {g : X → E}
    {g' : X → X →L[ℝ] E} {M : ℝ} (hg : ∀ x, HasFDerivAt g (g' x) x)
    (hM : ∀ x y, ‖g' y - g' x‖ ≤ M * ‖y - x‖) (n : ℕ) (x : X) :
    ‖(positiveStep w p)^[n] g x - g (x + n • z)‖ ≤
      n * (M / 2 * ∑ i, w i * ‖p i - z‖ ^ 2) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have h1 := norm_positiveStep_le hw hw1 p
      (u := fun x => (positiveStep w p)^[n] g x - g (x + n • z)) ih x
    have h2 := norm_sum_smul_sub_le (s := Set.univ) (g := g) (w := w)
      (p := fun i => x + n • z + p i) (z := x + n • z + z) convex_univ
      (fun x _ => (hg x).hasFDerivWithinAt)
      (fun x _ y _ => hM x y) hw hw1
      (by simp only [smul_add _ (x + n • z), sum_add_distrib, ← sum_smul, hw1, one_smul, hz])
      fun i => Set.mem_univ _
    simp only [add_sub_add_left_eq_sub] at h2
    have h3 : positiveStep w p ((positiveStep w p)^[n] g) x - g (x + (n + 1) • z) =
        positiveStep w p (fun x => (positiveStep w p)^[n] g x - g (x + n • z)) x +
          (∑ i, w i • g (x + n • z + p i) - g (x + n • z + z)) := by
      have h4 : ∀ i, x + p i + n • z = x + n • z + p i := fun i => by abel
      have h5 : x + (n + 1) • z = x + n • z + z := by rw [succ_nsmul]; abel
      simp only [positiveStep, smul_sub, sum_sub_distrib, h4, h5]
      abel
    rw [h3]
    refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
    push_cast
    ring

/-- Weights of the upwind scheme with Courant numbers `ν`. -/
def upwindWeight (ν : κ → ℝ) : Option κ → ℝ := fun o => o.elim (1 - ∑ i, ν i) ν

/-- Offsets of the upwind scheme with steps `h`: the point itself and the upstream neighbours. -/
def upwindOffset (h : κ → X) : Option κ → X := fun o => o.elim 0 fun i => -h i

/-- **The upwind scheme in any number of directions.** `h i` is the vector between neighbours in the
direction `i`, and `∑ ν i • h i` is the displacement in a time step. -/
theorem norm_upwind_iterate_sub_le [InnerProductSpace ℝ X] {ν : κ → ℝ} (hν : ∀ i, 0 ≤ ν i)
    (hν1 : ∑ i, ν i ≤ 1) (h : κ → X) {g : X → E} {g' : X → X →L[ℝ] E} {M : ℝ}
    (hg : ∀ x, HasFDerivAt g (g' x) x) (hM : ∀ x y, ‖g' y - g' x‖ ≤ M * ‖y - x‖) (n : ℕ) (x : X) :
    ‖(positiveStep (upwindWeight ν) (upwindOffset h))^[n] g x - g (x - n • ∑ i, ν i • h i)‖ ≤
      n * (M / 2 * (∑ i, ν i * ‖h i‖ ^ 2 - ‖∑ i, ν i • h i‖ ^ 2)) := by
  have hw : ∀ o, 0 ≤ upwindWeight ν o := fun o => by
    cases o with
    | none => exact sub_nonneg.mpr hν1
    | some i => exact hν i
  have hw1 : ∑ o, upwindWeight ν o = 1 := by simp [Fintype.sum_option, upwindWeight]
  have hz : ∑ o, upwindWeight ν o • upwindOffset h o = -∑ i, ν i • h i := by
    simp [Fintype.sum_option, upwindWeight, upwindOffset]
  have h1 := norm_positiveStep_iterate_sub_le hw hw1 hz hg hM n x
  rw [sum_mul_norm_sub_sq hw1 hz, norm_neg, smul_neg, ← sub_eq_add_neg] at h1
  simpa [Fintype.sum_option, upwindWeight, upwindOffset] using h1

end NumericalAnalysis
