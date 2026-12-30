/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Approximation.LinearInterpolation

/-!
# Upwind scheme for the transport equation

`∂ₜu + c ∂ₓu = 0` with `c > 0` on the whole line, grid spacing `h`, time step `k`, and Courant
number `ν = c k / h`. One step replaces `u j` with `(1 - ν) u j + ν u (j - 1)`.

## Main results

* `norm_upwind_le`: for `0 ≤ ν ≤ 1` the scheme is stable in the maximum norm.
* `norm_upwind_sub_le`: error `n ν (1 - ν) M h² / 2` after `n` steps, that is
  `M / 2 * c T (1 - ν) h` at time `T = n k`.
-/

@[expose] public section

open Set

namespace NumericalAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- One step of the upwind scheme with Courant number `ν`. -/
def upwindStep (ν : ℝ) (u : ℤ → E) : ℤ → E := fun j => (1 - ν) • u j + ν • u (j - 1)

/-- Under the CFL condition one step does not increase the maximum norm. -/
theorem norm_upwindStep_le {ν C : ℝ} (hν : ν ∈ Icc 0 1) {u : ℤ → E} (hu : ∀ j, ‖u j‖ ≤ C) (j : ℤ) :
    ‖upwindStep ν u j‖ ≤ C := by
  obtain ⟨h0, h1⟩ := hν
  calc _ ≤ (1 - ν) * ‖u j‖ + ν * ‖u (j - 1)‖ := by
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        rw [norm_smul, norm_smul, Real.norm_of_nonneg h0, Real.norm_of_nonneg (sub_nonneg.mpr h1)]
    _ ≤ (1 - ν) * C + ν * C := by
        exact add_le_add (mul_le_mul_of_nonneg_left (hu j) (by linarith))
          (mul_le_mul_of_nonneg_left (hu (j - 1)) h0)
    _ = C := by ring

/-- **Stability in the maximum norm** under the CFL condition `0 ≤ ν ≤ 1`. -/
theorem norm_upwind_le {ν C : ℝ} (hν : ν ∈ Icc 0 1) {u : ℤ → E} (hu : ∀ j, ‖u j‖ ≤ C) (n : ℕ)
    (j : ℤ) : ‖(upwindStep ν)^[n] u j‖ ≤ C := by
  induction n generalizing j with
  | zero => exact hu j
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact norm_upwindStep_le hν ih j

/-- **Error of the upwind scheme** for the exact solution `g (x - c t)`, with `g'` Lipschitz of
constant `M` and `ν h = c k`. One step is a linear interpolation at the foot of the characteristic,
hence the factor `ν (1 - ν)`: the scheme is exact for `ν = 1`. -/
theorem norm_upwind_sub_le {g g' : ℝ → E} {M h ν : ℝ} (hh : 0 ≤ h) (hν : ν ∈ Icc 0 1)
    (hg : ∀ s, HasDerivAt g (g' s) s) (hM : ∀ s r, ‖g' r - g' s‖ ≤ M * |r - s|) (n : ℕ) (j : ℤ) :
    ‖(upwindStep ν)^[n] (fun j => g (j * h)) j - g (j * h - n * (ν * h))‖ ≤
      n * (M / 2 * (ν * (1 - ν)) * h ^ 2) := by
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    let e : ℤ → E := fun j =>
      (upwindStep ν)^[n] (fun j => g (j * h)) j - g (j * h - n * (ν * h))
    let y := (j : ℝ) * h - n * (ν * h)
    -- local error: linear interpolation on `[y - h, y]`
    have h1 := norm_sub_lineInterp_le (g := g) (ν := 1 - ν) (by linarith : y - h ≤ y)
      (fun s _ => hg s) (fun s _ r _ => hM s r) ⟨by linarith [hν.2], by linarith [hν.1]⟩
    have h2 := norm_upwindStep_le hν (u := e) ih j
    have h3 : upwindStep ν ((upwindStep ν)^[n] fun j => g (j * h)) j
        - g (j * h - (n + 1 : ℕ) * (ν * h)) = upwindStep ν e j
        - (g ((1 - (1 - ν)) * (y - h) + (1 - ν) * y) -
          ((1 - (1 - ν)) • g (y - h) + (1 - ν) • g y)) := by
      have h4 : (1 - (1 - ν)) * (y - h) + (1 - ν) * y = j * h - (n + 1 : ℕ) * (ν * h) := by
        simp only [y]; push_cast; ring
      have h5 : ((j - 1 : ℤ) : ℝ) * h - n * (ν * h) = y - h := by
        simp only [y]; push_cast; ring
      rw [h4]
      simp only [upwindStep, e, h5]
      change _ = (1 - ν) • (_ - g y) + ν • (_ - g (y - h)) - _
      module
    rw [h3]
    refine (norm_sub_le _ _).trans ((add_le_add h2 h1).trans (le_of_eq ?_))
    push_cast
    ring

end NumericalAnalysis
