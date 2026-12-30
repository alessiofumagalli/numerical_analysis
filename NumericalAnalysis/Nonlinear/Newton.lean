/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import Mathlib
public import NumericalAnalysis.Analysis.Taylor
public import NumericalAnalysis.LinearAlgebra.Conditioning

/-!
# Newton's method in Banach spaces

`x` is a root of `F` with invertible derivative, `C = ‖F'(x)⁻¹‖`, and `F'` is Lipschitz with
constant `L` around `x`.
-/

@[expose] public section

open Set Metric

namespace NumericalAnalysis

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- One Newton step from `y`: with `e = ‖y - x‖` and `C L e < 1` the new error is at most
`C L / (2 (1 - C L e)) * e ^ 2`. For `e ≤ 1 / (2 C L)` the constant is at most `C L`. -/
theorem newton_step [CompleteSpace V] {F : V → W} {F' : V → V →L[ℝ] W} {x y : V} {R L : ℝ}
    (A : V ≃L[ℝ] W) (hA : (A : V →L[ℝ] W) = F' x) (hx : F x = 0)
    (hF : ∀ z ∈ ball x R, HasFDerivAt F (F' z) z)
    (hLip : ∀ z ∈ ball x R, ∀ w ∈ ball x R, ‖F' z - F' w‖ ≤ L * ‖z - w‖) (hy : y ∈ ball x R)
    (hsmall : ‖(A.symm : W →L[ℝ] V)‖ * L * ‖y - x‖ < 1) :
    ∃ B : V ≃L[ℝ] W, (B : V →L[ℝ] W) = F' y ∧
      ‖y - B.symm (F y) - x‖ ≤ ‖(A.symm : W →L[ℝ] V)‖ * L /
        (2 * (1 - ‖(A.symm : W →L[ℝ] V)‖ * L * ‖y - x‖)) * ‖y - x‖ ^ 2 := by
  set C := ‖(A.symm : W →L[ℝ] V)‖
  set e := ‖y - x‖
  have hC : 0 ≤ C := norm_nonneg _
  have hxR : x ∈ ball x R := mem_ball_self (dist_nonneg.trans_lt (mem_ball.mp hy))
  have hE : ‖F' y - F' x‖ ≤ L * e := hLip y hy x hxR
  have hCE : C * ‖F' y - F' x‖ ≤ C * L * e := by
    rw [mul_assoc]
    gcongr
  -- the derivative at `y` is invertible
  obtain ⟨B, hB, hBn⟩ := exists_equiv_add_norm_symm_le A (F' y - F' x) (hCE.trans_lt hsmall)
  rw [hA, add_sub_cancel] at hB
  refine ⟨B, hB, ?_⟩
  have hBy : ∀ v, B v = F' y v := fun v => congrArg (fun T : V →L[ℝ] W => T v) hB
  -- Taylor along the segment from `y` to `x`
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, y + t • (x - y) ∈ ball x R := fun t ht =>
    (convex_ball x R).add_smul_sub_mem hy hxR ht
  have htay : ‖F x - F y - F' y (x - y)‖ ≤ L / 2 * e ^ 2 := by
    have h := norm_sub_sub_smul_deriv_le (g := fun t : ℝ => F (y + t • (x - y)))
      (g' := fun t => F' (y + t • (x - y)) (x - y)) (L := L * e ^ 2) zero_le_one
      (fun t ht => by
        have h1 : HasDerivAt (fun t : ℝ => y + t • (x - y)) (x - y) t := by
          simpa using ((hasDerivAt_id t).smul_const (x - y)).const_add y
        exact (hF _ (hseg t ht)).comp_hasDerivAt t h1)
      (fun t ht => by
        have h1 := hLip _ (hseg t ht) _ (hseg 0 (by simp))
        rw [← sub_apply]
        refine ((F' (y + t • (x - y)) - F' (y + (0 : ℝ) • (x - y))).le_opNorm _).trans ?_
        have h2 : ‖y + t • (x - y) - (y + (0 : ℝ) • (x - y))‖ = t * e := by
          rw [zero_smul, add_zero, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1,
            norm_sub_rev]
        rw [h2] at h1
        rw [norm_sub_rev x y]
        calc _ ≤ L * (t * e) * e := by gcongr
          _ = L * e ^ 2 * (t - 0) := by ring)
    simp only [zero_smul, add_zero, one_smul, add_sub_cancel, sub_zero, one_pow, mul_one] at h
    linarith
  -- the new error is `F'(y)⁻¹` applied to the Taylor remainder
  have herr : y - B.symm (F y) - x = B.symm (F x - F y - F' y (x - y)) := by
    rw [hx, ← hBy, map_sub, map_sub, B.symm_apply_apply, map_zero]
    abel
  have hden : 0 < 1 - C * L * e := by linarith
  have hBn' : ‖(B.symm : W →L[ℝ] V)‖ ≤ C / (1 - C * L * e) :=
    hBn.trans (by gcongr)
  rw [herr]
  calc ‖B.symm (F x - F y - F' y (x - y))‖
      ≤ ‖(B.symm : W →L[ℝ] V)‖ * ‖F x - F y - F' y (x - y)‖ :=
        (B.symm : W →L[ℝ] V).le_opNorm _
    _ ≤ C / (1 - C * L * e) * (L / 2 * e ^ 2) := by gcongr
    _ = C * L / (2 * (1 - C * L * e)) * e ^ 2 := by field_simp

/-- If errors satisfy `eₖ₊₁ ≤ K eₖ²`, then `K eₖ ≤ (K e₀) ^ (2 ^ k)`. -/
theorem quadratic_decay {e : ℕ → ℝ} {K : ℝ} (hK : 0 ≤ K) (he : ∀ k, 0 ≤ e k)
    (h : ∀ k, e (k + 1) ≤ K * e k ^ 2) (k : ℕ) : K * e k ≤ (K * e 0) ^ 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc K * e (k + 1) ≤ K * (K * e k ^ 2) := by gcongr; exact h k
      _ = (K * e k) ^ 2 := by ring
      _ ≤ ((K * e 0) ^ 2 ^ k) ^ 2 := by gcongr; exact mul_nonneg hK (he k)
      _ = (K * e 0) ^ 2 ^ (k + 1) := by rw [← pow_mul, pow_succ]

end NumericalAnalysis
