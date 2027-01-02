/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Analysis.Inequalities
public import NumericalAnalysis.Nonlinear.Newton

/-!
# Newton's method with errors

`x` is a root of `F` with invertible derivative `A = F'(x)`, `C = ‖A⁻¹‖`, and `F'` is Lipschitz with
constant `L` around `x`. The residual, the derivative, the solution of the linear equation and the
sum have errors: for instance rounding errors in different precisions, or a linear solver stopped
after a few iterations.

## Main results

* `newton_errors_step`, `newton_errors_norm_sub_le`: theorem of Tisseur. The limiting accuracy
  depends on the errors of the residual and of the sum, and not on the ones of the derivative and of
  the linear solver, which change only the speed.
* `inexact_newton_step`, `inexact_newton_norm_le`: inexact Newton methods, where the linear equation
  is solved with a relative residual `η`.
* `norm_newton_residual_le`: the new residual.
-/

@[expose] public section

open Set Metric

namespace NumericalAnalysis

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {F : V → W} {F' : V → V →L[ℝ] W} {x y d : V} {R L : ℝ}

/-- **One step of Newton's method with errors** (Tisseur). The residual `f` has the relative error
`μ` and the absolute error `ψ`; the errors in the derivative and in the solution of the linear
system are in the operator `E`; the sum has the relative error `u`. -/
theorem newton_errors_step {y' : V} {f : W} {E : V →L[ℝ] W} {θ μ ψ u : ℝ} (A : V ≃L[ℝ] W)
    (hA : (A : V →L[ℝ] W) = F' x) (hx : F x = 0) (hF : ∀ z ∈ ball x R, HasFDerivAt F (F' z) z)
    (hLip : ∀ z ∈ ball x R, ∀ w ∈ ball x R, ‖F' z - F' w‖ ≤ L * ‖z - w‖) (hy : y ∈ ball x R)
    (hE : ‖(A.symm : W →L[ℝ] V)‖ * ‖E‖ ≤ θ) (hμ : 0 ≤ μ) (hu : 0 ≤ u)
    (hf : ‖f - F y‖ ≤ μ * ‖F y‖ + ψ) (hd : F' y d + E d = -f)
    (hy' : ‖y' - (y + d)‖ ≤ u * ‖y + d‖)
    (hsmall : ‖(A.symm : W →L[ℝ] V)‖ * L * ‖y - x‖ + θ < 1) :
    ‖y' - x‖ ≤ (1 + u) * ((((1 + μ) * (‖(A.symm : W →L[ℝ] V)‖ * L * ‖y - x‖ / 2) + θ +
      μ * cond A) * ‖y - x‖ + ‖(A.symm : W →L[ℝ] V)‖ * ψ) /
        (1 - (‖(A.symm : W →L[ℝ] V)‖ * L * ‖y - x‖ + θ))) + u * ‖x‖ := by
  have h1 := norm_fderiv_add_sub_le (d := d) hx hF hLip hy
  have h2 := norm_le_norm_fderiv_add hx hF hLip hy
  have h3 := norm_le_mul_norm_fderiv A hA (y + d - x)
  have h4 : ‖F' x (y - x)‖ ≤ ‖(A : V →L[ℝ] W)‖ * ‖y - x‖ := by rw [hA]; exact (F' x).le_opNorm _
  rw [cond]
  have hC := norm_nonneg (A.symm : W →L[ℝ] V)
  -- the residual of the linear equation
  have h5 : ‖F y + F' y d‖ ≤ ‖f - F y‖ + ‖E‖ * (‖y + d - x‖ + ‖y - x‖) := by
    have h6 : ‖d‖ ≤ ‖y + d - x‖ + ‖y - x‖ := by
      simpa using norm_sub_le (y + d - x) (y - x)
    rw [show F y + F' y d = -(f - F y) - E d by rw [eq_sub_of_add_eq hd]; abel]
    refine (norm_sub_le _ _).trans (add_le_add (norm_neg _).le ((E.le_opNorm d).trans ?_))
    gcongr
  have h7 : ‖y' - x‖ ≤ (1 + u) * ‖y + d - x‖ + u * ‖x‖ := by
    have h8 := norm_add_le (y' - (y + d)) (y + d - x)
    have h9 := norm_add_le (y + d - x) x
    rw [sub_add_sub_cancel] at h8
    rw [sub_add_cancel] at h9
    nlinarith
  refine h7.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (by linarith)) le_rfl)
  rw [le_div_iff₀ (by linarith)]
  generalize ‖(A.symm : W →L[ℝ] V)‖ = C at *
  generalize ‖(A : V →L[ℝ] W)‖ = N at *
  have hw := norm_nonneg (y + d - x)
  generalize ‖y + d - x‖ = w at *
  generalize ‖F' x (y + d - x)‖ = a at *
  have he := norm_nonneg (y - x)
  generalize ‖y - x‖ = e at *
  have h8 : a ≤ μ * (N * e + L / 2 * e ^ 2) + ψ + ‖E‖ * (w + e) + L / 2 * e ^ 2 + L * e * w := by
    have := mul_le_mul_of_nonneg_left (h2.trans (add_le_add h4 le_rfl)) hμ
    linarith
  have h9 := h3.trans (mul_le_mul_of_nonneg_left h8 hC)
  have h10 := mul_le_mul_of_nonneg_right hE (add_nonneg hw he)
  linarith

/-- **Newton's method with errors**: linear convergence to a neighbourhood of the root, as large as
the errors of the residual and of the last sum. The errors of the derivative and of the linear
solver change only the speed. The errors are bounded only for iterates in the ball of radius `r`. -/
theorem newton_errors_norm_sub_le {z : V} {y d : ℕ → V} {f : ℕ → W} {E : ℕ → V →L[ℝ] W}
    {r θ μ ψ u ρ β : ℝ} (A : V ≃L[ℝ] W) (hA : (A : V →L[ℝ] W) = F' z) (hz : F z = 0)
    (hF : ∀ v ∈ ball z R, HasFDerivAt F (F' v) v)
    (hLip : ∀ v ∈ ball z R, ∀ w ∈ ball z R, ‖F' v - F' w‖ ≤ L * ‖v - w‖) (hL : 0 ≤ L)
    (hE : ∀ k, ‖y k - z‖ ≤ r → ‖(A.symm : W →L[ℝ] V)‖ * ‖E k‖ ≤ θ) (hμ : 0 ≤ μ) (hψ : 0 ≤ ψ)
    (hu : 0 ≤ u) (hf : ∀ k, ‖y k - z‖ ≤ r → ‖f k - F (y k)‖ ≤ μ * ‖F (y k)‖ + ψ)
    (hd : ∀ k, F' (y k) (d k) + E k (d k) = -f k)
    (hy : ∀ k, ‖y k - z‖ ≤ r → ‖y (k + 1) - (y k + d k)‖ ≤ u * ‖y k + d k‖)
    (h0 : ‖y 0 - z‖ ≤ r) (hr : r < R)
    (hsmall : ‖(A.symm : W →L[ℝ] V)‖ * L * r + θ < 1)
    (hρ : ρ = (1 + u) * (((1 + μ) * (‖(A.symm : W →L[ℝ] V)‖ * L * r / 2) + θ + μ * cond A) /
      (1 - (‖(A.symm : W →L[ℝ] V)‖ * L * r + θ))))
    (hβ : β = (1 + u) * (‖(A.symm : W →L[ℝ] V)‖ * ψ /
      (1 - (‖(A.symm : W →L[ℝ] V)‖ * L * r + θ))) + u * ‖z‖)
    (hρ1 : ρ < 1) (hρr : ρ * r + β ≤ r) (k : ℕ) :
    ‖y k - z‖ ≤ r ∧ ‖y k - z‖ ≤ ρ ^ k * ‖y 0 - z‖ + β / (1 - ρ) := by
  have hC := norm_nonneg (A.symm : W →L[ℝ] V)
  have hθ : 0 ≤ θ := (mul_nonneg hC (norm_nonneg (E 0))).trans (hE 0 h0)
  have hcond : 0 ≤ cond A := mul_nonneg (norm_nonneg _) hC
  have hr0 : 0 ≤ r := (norm_nonneg _).trans h0
  have hden : 0 < 1 - (‖(A.symm : W →L[ℝ] V)‖ * L * r + θ) := by linarith
  have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  have hβ0 : 0 ≤ β := by rw [hβ]; positivity
  have hstep : ∀ k, ‖y k - z‖ ≤ r → ‖y (k + 1) - z‖ ≤ ρ * ‖y k - z‖ + β := fun k hk => by
    have h1 : ‖(A.symm : W →L[ℝ] V)‖ * L * ‖y k - z‖ ≤ ‖(A.symm : W →L[ℝ] V)‖ * L * r := by gcongr
    have h2 := newton_errors_step A hA hz hF hLip (by rw [mem_ball, dist_eq_norm]; linarith)
      (hE k hk) hμ hu (hf k hk) (hd k) (hy k hk) (by linarith)
    calc _ ≤ (1 + u) * ((((1 + μ) * (‖(A.symm : W →L[ℝ] V)‖ * L * r / 2) + θ + μ * cond A) *
          ‖y k - z‖ + ‖(A.symm : W →L[ℝ] V)‖ * ψ) / (1 - (‖(A.symm : W →L[ℝ] V)‖ * L * r + θ))) +
          u * ‖z‖ := h2.trans (by gcongr)
      _ = _ := by rw [hρ, hβ]; ring
  have hle : ∀ k, ‖y k - z‖ ≤ r := fun k => by
    induction k with
    | zero => exact h0
    | succ k ih => exact (hstep k ih).trans ((add_le_add (by gcongr) le_rfl).trans hρr)
  exact ⟨hle k, le_pow_mul_add_div (a := fun k => ‖y k - z‖) hρ0 hρ1 hβ0
    (fun k => hstep k (hle k)) k⟩

/-- **Inexact Newton methods** (Dembo, Eisenstat, Steihaug): the linear equation is solved with the
relative residual `η`. In the norm `‖F' x v‖` the error is reduced by nearly `η` near the root, and
the condition number of the derivative does not appear. -/
theorem inexact_newton_step {η ε : ℝ} (A : V ≃L[ℝ] W) (hA : (A : V →L[ℝ] W) = F' x)
    (hx : F x = 0) (hF : ∀ z ∈ ball x R, HasFDerivAt F (F' z) z)
    (hLip : ∀ z ∈ ball x R, ∀ w ∈ ball x R, ‖F' z - F' w‖ ≤ L * ‖z - w‖) (hy : y ∈ ball x R)
    (hη : 0 ≤ η) (hd : ‖F y + F' y d‖ ≤ η * ‖F y‖)
    (hε : ‖(A.symm : W →L[ℝ] V)‖ * L * ‖y - x‖ ≤ ε) (hε1 : ε < 1) :
    ‖F' x (y + d - x)‖ ≤ (η + (1 + η) * (ε / 2)) / (1 - ε) * ‖F' x (y - x)‖ := by
  have hxR : x ∈ ball x R := mem_ball_self (dist_nonneg.trans_lt (mem_ball.mp hy))
  have h1 := norm_fderiv_add_sub_le (d := d) hx hF hLip hy
  have h2 := norm_le_norm_fderiv_add hx hF hLip hy
  have h3 := norm_le_mul_norm_fderiv A hA (y + d - x)
  have h4 := norm_le_mul_norm_fderiv A hA (y - x)
  have h5 : 0 ≤ L * ‖y - x‖ := (norm_nonneg _).trans (hLip y hy x hxR)
  have h6 := norm_nonneg (F' x (y - x))
  have h7 := norm_nonneg (F' x (y + d - x))
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  generalize ‖(A.symm : W →L[ℝ] V)‖ = C at *
  generalize ‖F' x (y + d - x)‖ = a' at *
  generalize ‖F' x (y - x)‖ = a at *
  generalize ‖y + d - x‖ = w at *
  generalize ‖y - x‖ = e at *
  have h8 : L / 2 * e ^ 2 ≤ ε / 2 * a := by
    nlinarith [mul_le_mul_of_nonneg_left h4 h5, mul_le_mul_of_nonneg_right hε h6]
  have h9 : L * e * w ≤ ε * a' := by
    nlinarith [mul_le_mul_of_nonneg_left h3 h5, mul_le_mul_of_nonneg_right hε h7]
  have h10 := mul_le_mul_of_nonneg_left h2 hη
  have h11 := mul_le_mul_of_nonneg_left h8 hη
  linarith

/-- **Convergence of the inexact Newton methods**, in the norm `‖F' z v‖`, with the rate `t` which
is near to `η` if the initial error is small. -/
theorem inexact_newton_norm_le {z : V} {y d : ℕ → V} {η ε t : ℝ} (A : V ≃L[ℝ] W)
    (hA : (A : V →L[ℝ] W) = F' z) (hz : F z = 0) (hF : ∀ v ∈ ball z R, HasFDerivAt F (F' v) v)
    (hLip : ∀ v ∈ ball z R, ∀ w ∈ ball z R, ‖F' v - F' w‖ ≤ L * ‖v - w‖) (hL : 0 ≤ L) (hη : 0 ≤ η)
    (hd : ∀ k, ‖F (y k) + F' (y k) (d k)‖ ≤ η * ‖F (y k)‖) (hy : ∀ k, y (k + 1) = y k + d k)
    (hR : ‖(A.symm : W →L[ℝ] V)‖ * ‖F' z (y 0 - z)‖ < R)
    (hε : ‖(A.symm : W →L[ℝ] V)‖ * L * (‖(A.symm : W →L[ℝ] V)‖ * ‖F' z (y 0 - z)‖) ≤ ε)
    (hε1 : ε < 1) (ht : t = (η + (1 + η) * (ε / 2)) / (1 - ε)) (ht1 : t ≤ 1) (k : ℕ) :
    ‖F' z (y k - z)‖ ≤ t ^ k * ‖F' z (y 0 - z)‖ := by
  have hC := norm_nonneg (A.symm : W →L[ℝ] V)
  have hε0 : 0 ≤ ε := le_trans (by positivity) hε
  have ht0 : 0 ≤ t := by
    rw [ht]
    exact div_nonneg (by positivity) (by linarith)
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : ‖y k - z‖ ≤ ‖(A.symm : W →L[ℝ] V)‖ * ‖F' z (y 0 - z)‖ :=
      (norm_le_mul_norm_fderiv A hA _).trans (mul_le_mul_of_nonneg_left
        (ih.trans (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ht0 ht1))) hC)
    have h2 := inexact_newton_step A hA hz hF hLip (y := y k)
      (by rw [mem_ball, dist_eq_norm]; exact h1.trans_lt hR) hη (hd k)
      ((mul_le_mul_of_nonneg_left h1 (mul_nonneg hC hL)).trans hε) hε1
    rw [hy, pow_succ', mul_assoc, ht]
    rw [ht] at ih
    exact h2.trans (mul_le_mul_of_nonneg_left ih (ht ▸ ht0))

/-- **The new residual after a step with errors**: error of the residual, residual of the linear
equation, error of the sum, remainder of Taylor's formula. -/
theorem norm_newton_residual_le {s : Set V} {y' : V} {f : W} (hs : Convex ℝ s)
    (hF : ∀ z ∈ s, HasFDerivWithinAt F (F' z) s z)
    (hLip : ∀ z ∈ s, ∀ w ∈ s, ‖F' w - F' z‖ ≤ L * ‖w - z‖) (hy : y ∈ s) (hy' : y' ∈ s) :
    ‖F y'‖ ≤ ‖f - F y‖ + ‖f + F' y d‖ + ‖F' y‖ * ‖y' - (y + d)‖ + L / 2 * ‖y' - y‖ ^ 2 := by
  have h1 := norm_sub_sub_fderiv_le hs hF hLip hy hy'
  have h2 : F y' = -(f - F y) + (f + F' y d) + F' y (y' - (y + d)) +
      (F y' - F y - F' y (y' - y)) := by
    simp only [map_sub, map_add]
    abel
  rw [h2]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (norm_neg _).le le_rfl)) ((F' y).le_opNorm _))) h1)

end NumericalAnalysis
