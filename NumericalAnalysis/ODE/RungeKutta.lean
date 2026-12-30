/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import Mathlib

/-!
# Explicit Runge-Kutta methods

The coefficients are `a i j` (used for `j < i` only), the weights `b i` and the nodes `c i`.

## Main results

* `norm_rkIncrement_sub_le`: explicit Lipschitz constant of the increment.
* `rkIncrement_linear`: on `y' = μ y` one step is the multiplication by `rkPoly a b s` at `h μ`.
* `exists_one_le_norm_rkPoly`: no explicit Runge-Kutta method is A-stable.
-/

@[expose] public section

open Finset Polynomial Filter

namespace NumericalAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The stages of an explicit Runge-Kutta method. -/
def rkStage (a : ℕ → ℕ → ℝ) (c : ℕ → ℝ) (f : ℝ → E → E) (h t : ℝ) (v : E) (i : ℕ) : E :=
  f (t + c i * h) (v + h • ∑ j : Fin i, a i j • rkStage a c f h t v j)
termination_by i
decreasing_by exact j.isLt

/-- The increment of an explicit Runge-Kutta method with `s` stages. -/
def rkIncrement (a : ℕ → ℕ → ℝ) (b c : ℕ → ℝ) (s : ℕ) (f : ℝ → E → E) (h t : ℝ) (v : E) : E :=
  ∑ i ∈ range s, b i • rkStage a c f h t v i

/-- Lipschitz constants of the stages. -/
def rkLip (a : ℕ → ℕ → ℝ) (h Λ : ℝ) (i : ℕ) : ℝ :=
  Λ * (1 + h * ∑ j : Fin i, |a i j| * rkLip a h Λ j)
termination_by i
decreasing_by exact j.isLt

/-- Each stage is Lipschitz with constant `rkLip a h Λ i`. -/
theorem norm_rkStage_sub_le (a : ℕ → ℕ → ℝ) (c : ℕ → ℝ) {f : ℝ → E → E} {h Λ : ℝ} (hh : 0 ≤ h)
    (hΛ : 0 ≤ Λ) (hf : ∀ t v w, ‖f t v - f t w‖ ≤ Λ * ‖v - w‖) (t : ℝ) (v w : E) (i : ℕ) :
    ‖rkStage a c f h t v i - rkStage a c f h t w i‖ ≤ rkLip a h Λ i * ‖v - w‖ := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rw [rkStage, rkStage, rkLip, mul_assoc]
    refine (hf _ _ _).trans (mul_le_mul_of_nonneg_left ?_ hΛ)
    rw [add_sub_add_comm, ← smul_sub, ← sum_sub_distrib, add_mul, one_mul, mul_assoc, sum_mul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hh]
    gcongr
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (ih j j.isLt) (abs_nonneg _)

/-- The increment is Lipschitz with constant `∑ |b i| * rkLip a h Λ i`. -/
theorem norm_rkIncrement_sub_le (a : ℕ → ℕ → ℝ) (b c : ℕ → ℝ) (s : ℕ) {f : ℝ → E → E} {h Λ : ℝ}
    (hh : 0 ≤ h) (hΛ : 0 ≤ Λ) (hf : ∀ t v w, ‖f t v - f t w‖ ≤ Λ * ‖v - w‖) (t : ℝ) (v w : E) :
    ‖rkIncrement a b c s f h t v - rkIncrement a b c s f h t w‖ ≤
      (∑ i ∈ range s, |b i| * rkLip a h Λ i) * ‖v - w‖ := by
  rw [rkIncrement, rkIncrement, ← sum_sub_distrib, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_rkStage_sub_le a c hh hΛ hf t v w i) (abs_nonneg _)

/-- The polynomial of the `i`-th stage on the linear test problem. -/
noncomputable def rkStagePoly (a : ℕ → ℕ → ℝ) (i : ℕ) : ℂ[X] :=
  1 + X * ∑ j : Fin i, C (a i j : ℂ) * rkStagePoly a j
termination_by i
decreasing_by exact j.isLt

/-- The stability polynomial `1 + z ∑ b i pᵢ(z)`. -/
noncomputable def rkPoly (a : ℕ → ℕ → ℝ) (b : ℕ → ℝ) (s : ℕ) : ℂ[X] :=
  1 + X * ∑ i ∈ range s, C (b i : ℂ) * rkStagePoly a i

/-- The stages on the test problem `y' = μ y`. -/
theorem rkStage_linear (a : ℕ → ℕ → ℝ) (c : ℕ → ℝ) (μ : ℂ) (h t : ℝ) (v : ℂ) (i : ℕ) :
    rkStage a c (fun _ y => μ * y) h t v i = μ * ((rkStagePoly a i).eval (h * μ) * v) := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rw [rkStage, rkStagePoly]
    simp only [eval_add, eval_one, eval_mul, eval_X, eval_finsetSum, eval_C, Complex.real_smul]
    rw [sum_congr rfl fun (j : Fin i) _ => by rw [ih j j.isLt], add_mul, one_mul, mul_sum, mul_sum,
      sum_mul]
    congr 2
    exact sum_congr rfl fun j _ => by ring

/-- One step on the test problem `y' = μ y` is the multiplication by the stability polynomial. -/
theorem rkIncrement_linear (a : ℕ → ℕ → ℝ) (b c : ℕ → ℝ) (s : ℕ) (μ : ℂ) (h t : ℝ) (v : ℂ) :
    v + h • rkIncrement a b c s (fun _ y => μ * y) h t v =
      (rkPoly a b s).eval (h * μ) * v := by
  simp only [rkIncrement, rkPoly, rkStage_linear, eval_add, eval_one, eval_mul, eval_X,
    eval_finsetSum, eval_C, Complex.real_smul, add_mul, one_mul, mul_sum, sum_mul]
  congr 1
  exact sum_congr rfl fun j _ => by ring

/-- The polynomial of the stage `i` has degree at most `i`. -/
theorem natDegree_rkStagePoly_le (a : ℕ → ℕ → ℝ) (i : ℕ) : (rkStagePoly a i).natDegree ≤ i := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rw [rkStagePoly]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp
    refine natDegree_add_le_of_degree_le (by simp) (natDegree_mul_le.trans ?_)
    have h1 : (∑ j : Fin i, C (a i j : ℂ) * rkStagePoly a j).natDegree ≤ i - 1 :=
      natDegree_sum_le_of_forall_le _ _ fun j _ =>
        (natDegree_C_mul_le _ _).trans ((ih j j.isLt).trans (by omega))
    rw [natDegree_X]
    omega

/-- The stability polynomial of a method with `s` stages has degree at most `s`. -/
theorem natDegree_rkPoly_le (a : ℕ → ℕ → ℝ) (b : ℕ → ℝ) (s : ℕ) :
    (rkPoly a b s).natDegree ≤ s := by
  rw [rkPoly]
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  refine natDegree_add_le_of_degree_le (by simp) (natDegree_mul_le.trans ?_)
  have h1 : (∑ i ∈ range s, C (b i : ℂ) * rkStagePoly a i).natDegree ≤ s - 1 :=
    natDegree_sum_le_of_forall_le _ _ fun i hi =>
      (natDegree_C_mul_le _ _).trans ((natDegree_rkStagePoly_le a i).trans
        (by have := mem_range.mp hi; omega))
  rw [natDegree_X]
  omega

/-- A polynomial equal to one at the origin has modulus at least one somewhere on the negative real
axis. -/
theorem exists_one_le_norm_eval_neg {p : ℂ[X]} (hp : p.eval 0 = 1) :
    ∃ x : ℝ, 0 < x ∧ 1 ≤ ‖p.eval (-x : ℂ)‖ := by
  rcases Nat.eq_zero_or_pos p.natDegree with h0 | h0
  · refine ⟨1, one_pos, ?_⟩
    rw [eq_C_of_natDegree_eq_zero h0, eval_C] at hp ⊢
    simp [hp]
  · have h1 : Tendsto (fun x : ℝ => ‖(-x : ℂ)‖) atTop atTop := by
      simpa using tendsto_abs_atTop_atTop
    have h2 := p.tendsto_norm_atTop (natDegree_pos_iff_degree_pos.mp h0) h1
    obtain ⟨x, hx, hx0⟩ := ((h2.eventually_ge_atTop 1).and (eventually_gt_atTop 0)).exists
    exact ⟨x, hx0, hx⟩

/-- **No explicit Runge-Kutta method is A-stable**: for some `μ < 0` and `h = 1` the numerical
solution of `y' = μ y` does not decay. -/
theorem exists_one_le_norm_rkPoly (a : ℕ → ℕ → ℝ) (b : ℕ → ℝ) (s : ℕ) :
    ∃ x : ℝ, 0 < x ∧ 1 ≤ ‖(rkPoly a b s).eval (-x : ℂ)‖ :=
  exists_one_le_norm_eval_neg (by simp [rkPoly])

end NumericalAnalysis
