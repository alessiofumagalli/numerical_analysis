/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Analysis.Inequalities
public import NumericalAnalysis.FloatingPoint.LinearSystem
public import NumericalAnalysis.FloatingPoint.Summation
public import NumericalAnalysis.LinearAlgebra.Matrix.ComponentwiseConditioning

/-!
# Iterative refinement

An approximation `x` of the solution of `A z = b` is improved in three operations, each with its own
precision: the residual `r` of `x`, a correction `d` with `A d = r`, the update `x + d`.

## Main results

* `refinement_step_le`: one step, for any seminorm of the residual. The choices `‖B r‖`, with `B` a
  left inverse of `A`, and `‖r‖` give the error and the residual.
* `perturbed_solve_le`: a solver which is exact for a perturbed operator.
* `refinement_norm_sub_le`: the error decreases by a factor which depends on the solver, until a
  level which depends on the precisions of the residual and of the update.
* `refinement_residual_le`: the residual becomes small even if the solver is not stable.
* `refinement_lu_norm_sub_le`: systems with the factorization `L U` computed in low precision, with
  all the constants.
-/

@[expose] public section

open Matrix Finset
open scoped Matrix.Norms.Operator

namespace NumericalAnalysis

section Abstract

variable {𝕜 V W : Type*} [NormedField 𝕜]

/-- **One step of iterative refinement.** `r` is the computed residual of `x`, `d` the computed
correction, `x'` the new approximation. -/
theorem refinement_step_le [AddCommGroup V] [Module 𝕜 V] [AddCommGroup W] [Module 𝕜 W]
    (q : Seminorm 𝕜 W) (A : V →ₗ[𝕜] W) {b r : W} {x d x' : V} {φ : ℝ} (hφ : 0 ≤ φ)
    (hd : q (r - A d) ≤ φ * q r) :
    q (b - A x') ≤ φ * q (b - A x) + (1 + φ) * q (r - (b - A x)) + q (A (x' - (x + d))) := by
  have h1 : b - A x' = (r - A d) - (r - (b - A x)) - A (x' - (x + d)) := by
    rw [map_sub, map_add]; abel
  have h2 : q r ≤ q (r - (b - A x)) + q (b - A x) := by
    simpa using map_add_le_add q (r - (b - A x)) (b - A x)
  calc q (b - A x') ≤ q (r - A d) + q (r - (b - A x)) + q (A (x' - (x + d))) := by
        rw [h1]
        exact (map_sub_le_add q _ _).trans (by gcongr; exact map_sub_le_add q _ _)
    _ ≤ φ * (q (r - (b - A x)) + q (b - A x)) + q (r - (b - A x)) + q (A (x' - (x + d))) := by
        gcongr; exact hd.trans (by gcongr)
    _ = _ := by ring

/-- **A solver which is exact for a perturbed operator** `A + E`, with `E` small with respect to
`A`. -/
theorem perturbed_solve_le [AddCommGroup V] [Module 𝕜 V] [AddCommGroup W] [Module 𝕜 W]
    (q : Seminorm 𝕜 W) {A E : V →ₗ[𝕜] W} {r : W} {d : V} {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ < 1)
    (hE : q (E d) ≤ θ * q (A d)) (h : (A + E) d = r) :
    q (r - A d) ≤ θ / (1 - θ) * q r := by
  have h1 : r - A d = E d := by rw [← h, LinearMap.add_apply, add_sub_cancel_left]
  have h2 : q (A d) ≤ q r + q (E d) := by
    rw [← h1]; simpa using map_sub_le_add q r (r - A d)
  rw [h1, div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hθ1)]
  nlinarith

variable [NormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- **Error of iterative refinement.** `B` is a left inverse of `A` and `z = B b`. The solver has
relative error `φ`, the residual gives the error `α ‖x - z‖ + β`, the update the relative error
`u`. -/
theorem refinement_norm_sub_le [AddCommGroup W] [Module 𝕜 W] {A : V →ₗ[𝕜] W} {B : W →ₗ[𝕜] V}
    (hB : ∀ v, B (A v) = v) {b : W} {z : V} (hz : B b = z) {x d : ℕ → V} {r : ℕ → W}
    {α β φ u ρ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hφ : 0 ≤ φ) (hu : 0 ≤ u)
    (hr : ∀ i, ‖B (r i - (b - A (x i)))‖ ≤ α * ‖x i - z‖ + β)
    (hd : ∀ i, ‖d i - B (r i)‖ ≤ φ * ‖B (r i)‖)
    (hx : ∀ i, ‖x (i + 1) - (x i + d i)‖ ≤ u * ‖x i + d i‖)
    (hρ : ρ = (1 + u) * (φ + (1 + φ) * α)) (hρ1 : ρ < 1) (i : ℕ) :
    ‖x i - z‖ ≤ ρ ^ i * ‖x 0 - z‖ + (u * ‖z‖ + (1 + u) * (1 + φ) * β) / (1 - ρ) := by
  refine le_pow_mul_add_div (a := fun i => ‖x i - z‖) (by rw [hρ]; positivity) hρ1 (by positivity)
    (fun i => ?_) i
  let q : Seminorm 𝕜 W := (normSeminorm 𝕜 V).comp B
  have hq : ∀ v, q (b - A v) = ‖v - z‖ := fun v => by
    change ‖B (b - A v)‖ = _
    rw [map_sub, hB, hz, norm_sub_rev]
  have h1 := refinement_step_le q A (b := b) (x := x i) (x' := x i + d i) hφ
    (show q (r i - A (d i)) ≤ φ * q (r i) by
      change ‖B (r i - A (d i))‖ ≤ φ * ‖B (r i)‖
      rw [map_sub, hB, norm_sub_rev]
      exact hd i)
  rw [hq, hq, sub_self, map_zero, map_zero, add_zero] at h1
  have h2 : ‖x i + d i - z‖ ≤ (φ + (1 + φ) * α) * ‖x i - z‖ + (1 + φ) * β :=
    h1.trans ((add_le_add_right (mul_le_mul_of_nonneg_left (hr i) (by positivity)) _).trans_eq
      (by ring))
  have h3 : ‖x i + d i‖ ≤ ‖x i + d i - z‖ + ‖z‖ := by
    simpa using norm_add_le (x i + d i - z) z
  calc ‖x (i + 1) - z‖ ≤ ‖x (i + 1) - (x i + d i)‖ + ‖x i + d i - z‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ u * (‖x i + d i - z‖ + ‖z‖) + ‖x i + d i - z‖ := by
        gcongr; exact (hx i).trans (by gcongr)
    _ = (1 + u) * ‖x i + d i - z‖ + u * ‖z‖ := by ring
    _ ≤ (1 + u) * ((φ + (1 + φ) * α) * ‖x i - z‖ + (1 + φ) * β) + u * ‖z‖ := by gcongr
    _ = _ := by rw [hρ]; ring

/-- **Iterative refinement gives a small residual**: the solver has only to reduce the residual by
a factor `φ`, and the condition number of `A` does not appear. -/
theorem refinement_residual_le {𝕜 V W : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup V]
    [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W] (A : V →L[𝕜] W) {b : W}
    {x d : ℕ → V} {r : ℕ → W} {α β φ u ρ X : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hφ : 0 ≤ φ)
    (hu : 0 ≤ u) (hu1 : u < 1)
    (hr : ∀ i, ‖r i - (b - A (x i))‖ ≤ α * ‖b - A (x i)‖ + β * (‖A‖ * ‖x i‖ + ‖b‖))
    (hd : ∀ i, ‖r i - A (d i)‖ ≤ φ * ‖r i‖)
    (hx : ∀ i, ‖x (i + 1) - (x i + d i)‖ ≤ u * ‖x i + d i‖) (hX : ∀ i, ‖x i‖ ≤ X)
    (hρ : ρ = φ + (1 + φ) * α) (hρ1 : ρ < 1) (i : ℕ) :
    ‖b - A (x i)‖ ≤ ρ ^ i * ‖b - A (x 0)‖ +
      ((1 + φ) * β * (‖A‖ * X + ‖b‖) + u / (1 - u) * (‖A‖ * X)) / (1 - ρ) := by
  have hX0 : 0 ≤ X := (norm_nonneg _).trans (hX 0)
  have hu' : 0 < 1 - u := sub_pos.mpr hu1
  refine le_pow_mul_add_div (a := fun i => ‖b - A (x i)‖) (by rw [hρ]; positivity) hρ1
    (by positivity) (fun i => ?_) i
  have h1 := refinement_step_le (normSeminorm 𝕜 W) (A : V →ₗ[𝕜] W) (b := b) (x := x i)
    (x' := x (i + 1)) hφ (hd i)
  simp only [coe_normSeminorm, ContinuousLinearMap.coe_coe] at h1
  have h2 : ‖x i + d i‖ ≤ X / (1 - u) := by
    rw [le_div_iff₀ hu']
    have h3 : ‖x i + d i‖ ≤ ‖x (i + 1)‖ + ‖x (i + 1) - (x i + d i)‖ := by
      simpa using norm_sub_le (x (i + 1)) (x (i + 1) - (x i + d i))
    linarith [hx i, hX (i + 1)]
  have h4 : ‖A (x (i + 1) - (x i + d i))‖ ≤ u / (1 - u) * (‖A‖ * X) :=
    calc _ ≤ ‖A‖ * (u * (X / (1 - u))) :=
          (A.le_opNorm _).trans (by gcongr; exact (hx i).trans (by gcongr))
      _ = _ := by ring
  calc ‖b - A (x (i + 1))‖ ≤ φ * ‖b - A (x i)‖ +
        (1 + φ) * (α * ‖b - A (x i)‖ + β * (‖A‖ * X + ‖b‖)) + u / (1 - u) * (‖A‖ * X) := by
        refine h1.trans (add_le_add (add_le_add_right ?_ _) h4)
        gcongr
        exact (hr i).trans (by gcongr; exact hX i)
    _ = _ := by rw [hρ]; ring

end Abstract

section Matrix

variable {m n : ℕ} {u : ℝ}

/-- `r` is the residual `b - A x` computed with relative errors at most `ur` in each operation, and
then rounded with a relative error at most `us`. -/
def IsFloatResidual (ur us : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (x : Fin n → ℝ)
    (r : Fin m → ℝ) : Prop :=
  ∀ i, ∃ (ε δ : ℕ → ℝ) (η : ℝ), (∀ k, |ε k| ≤ ur) ∧ (∀ k, |δ k| ≤ ur) ∧ |η| ≤ us ∧
    r i = floatDot (b i) (Function.extend Fin.val (-A i) 0) (Function.extend Fin.val x 0) ε δ n *
      (1 + η)

/-- **Rounding error of the residual**, by components. -/
theorem IsFloatResidual.abs_sub_le {ur us : ℝ} {A : Matrix (Fin m) (Fin n) ℝ} {b r : Fin m → ℝ}
    {x : Fin n → ℝ} (h : IsFloatResidual ur us A b x r) (hur : 0 ≤ ur)
    (hn : (n + 1) * ur < 1) (i : Fin m) :
    |r i - (b - A *ᵥ x) i| ≤ us * |(b - A *ᵥ x) i| +
      (1 + us) * ((n + 1) * ur / (1 - (n + 1) * ur)) * (|b i| + ∑ j, |A i j| * |x j|) := by
  obtain ⟨ε, δ, η, hε, hδ, hη, h1⟩ := h i
  have h2 := abs_floatDot_sub_le (b i) (Function.extend Fin.val (-A i) 0)
    (Function.extend Fin.val x 0) hur hn hε hδ
  rw [← Fin.sum_univ_eq_sum_range fun k : ℕ => Function.extend Fin.val (-A i) 0 k *
      Function.extend Fin.val x 0 k,
    ← Fin.sum_univ_eq_sum_range fun k : ℕ => |Function.extend Fin.val (-A i) 0 k *
      Function.extend Fin.val x 0 k|] at h2
  simp only [Fin.val_injective.extend_apply, Pi.neg_apply, neg_mul, sum_neg_distrib, abs_neg,
    abs_mul] at h2
  rw [← sub_eq_add_neg] at h2
  change |_ - (b - A *ᵥ x) i| ≤ _ at h2
  set f := floatDot (b i) (Function.extend Fin.val (-A i) 0) (Function.extend Fin.val x 0) ε δ n
  set t := (b - A *ᵥ x) i
  have h3 : r i - t = η * t + (1 + η) * (f - t) := by rw [h1]; ring
  have h4 : |1 + η| ≤ 1 + us := (abs_add_le _ _).trans (by rw [abs_one]; gcongr)
  calc |r i - t| ≤ |η| * |t| + |1 + η| * |f - t| := by
        rw [h3, ← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ us * |t| + (1 + us) * ((n + 1) * ur / (1 - (n + 1) * ur) *
        (|b i| + ∑ j, |A i j| * |x j|)) := by gcongr; exact (abs_nonneg _).trans h4
    _ = _ := by ring

/-- **Systems with a factorization in low precision.** The factors and the triangular systems of
each correction (roundoff `uf`), the residual (computed with `ur`, rounded with `us`) and the
update (`u`) have independent precisions. The factor `ρ` depends mainly on `uf` and `us`, the final
level on `u` and `ur`. -/
theorem refinement_lu_norm_sub_le {A L U : Matrix (Fin n) (Fin n) ℝ} {uf ur us : ℝ}
    (hA : IsUnit A.det) (hLU : IsFloatLU uf A L U) (hU : ∀ i, U i i ≠ 0) {b z : Fin n → ℝ}
    (hz : A *ᵥ z = b) {x d r y : ℕ → Fin n → ℝ}
    (hr : ∀ i, IsFloatResidual ur us A b (x i) (r i))
    (hy : ∀ i, IsForwardSubstitution uf L (r i) (y i))
    (hd : ∀ i, IsBackwardSubstitution uf U (y i) (d i))
    (hx : ∀ i j, |x (i + 1) j - (x i j + d i j)| ≤ u * |x i j + d i j|)
    (huf : 0 ≤ uf) (hur : 0 ≤ ur) (hus : 0 ≤ us) (hu : 0 ≤ u) (hnf : 3 * (n * uf) < 1)
    (hnr : (n + 1) * ur < 1) {θ φ γ ρ : ℝ}
    (hθ : θ = 3 * (n * uf) / (1 - 3 * (n * uf)) * ‖A⁻¹.map abs * (L.map abs * U.map abs)‖)
    (hθ1 : θ < 1) (hφ : φ = θ / (1 - θ))
    (hγ : γ = (1 + us) * ((n + 1) * ur / (1 - (n + 1) * ur)))
    (hρ : ρ = (1 + u) * (φ + (1 + φ) * ((us + γ) * skeelCond A))) (hρ1 : ρ < 1) (i : ℕ) :
    ‖x i - z‖ ≤ ρ ^ i * ‖x 0 - z‖ + (u * ‖z‖ +
      (1 + u) * (1 + φ) * (2 * γ * ‖(A⁻¹.map abs * A.map abs) *ᵥ |z|‖)) / (1 - ρ) := by
  have hθ0 : 0 ≤ θ := by
    rw [hθ]; exact mul_nonneg (div_nonneg (by positivity) (by linarith)) (norm_nonneg _)
  have hφ0 : 0 ≤ φ := by rw [hφ]; exact div_nonneg hθ0 (by linarith)
  have hγ0 : 0 ≤ γ := by
    rw [hγ]; exact mul_nonneg (by linarith) (div_nonneg (by positivity) (by linarith))
  have hB : ∀ v : Fin n → ℝ, A⁻¹.mulVecLin (A.mulVecLin v) = v := fun v => by
    simp [mulVec_mulVec, nonsing_inv_mul A hA]
  have hc : 0 ≤ skeelCond A := norm_nonneg _
  refine refinement_norm_sub_le (A := A.mulVecLin) (B := A⁻¹.mulVecLin) (b := b) (d := d) (r := r)
    (α := (us + γ) * skeelCond A) hB (by rw [← hz]; exact hB z) (by positivity) (by positivity)
    hφ0 hu (fun i => ?_) (fun i => ?_) (fun i => ?_) hρ hρ1 i
  · -- the residual
    have h1 : |r i - (b - A *ᵥ x i)| ≤
        A.map abs *ᵥ ((us + γ) • |x i - z| + (2 * γ) • |z|) := fun j => by
      have h2 := (hr i).abs_sub_le hur hnr j
      rw [← hγ] at h2
      have h3 : |(b - A *ᵥ x i) j| ≤ ∑ k, |A j k| * |x i k - z k| := by
        have h4 := abs_mulVec_le A (x i - z) j
        rw [mulVec_sub, hz, ← abs_neg, neg_sub] at h4
        exact h4
      have h5 : |b j| ≤ ∑ k, |A j k| * |z k| := by rw [← hz]; exact abs_mulVec_le A z j
      have h6 : ∑ k, |A j k| * |x i k| ≤
          ∑ k, |A j k| * |x i k - z k| + ∑ k, |A j k| * |z k| := by
        rw [← sum_add_distrib]
        refine sum_le_sum fun k _ => ?_
        rw [← mul_add]
        gcongr
        simpa using abs_add_le (x i k - z k) (z k)
      calc _ ≤ us * ∑ k, |A j k| * |x i k - z k| + γ * (∑ k, |A j k| * |z k| +
            (∑ k, |A j k| * |x i k - z k| + ∑ k, |A j k| * |z k|)) :=
            h2.trans (by gcongr)
        _ = ∑ k, |A j k| * ((us + γ) * |x i k - z k| + 2 * γ * |z k|) := by
            simp only [mul_add, sum_add_distrib, mul_left_comm _ (us + γ), mul_left_comm _ (2 * γ),
              ← mul_sum]
            ring
    have h7 := norm_mulVec_le_of_abs_le (B := A⁻¹) h1
    rw [mulVec_mulVec, mulVec_add, mulVec_smul, mulVec_smul] at h7
    refine h7.trans ((norm_add_le _ _).trans (add_le_add ?_ ?_))
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_assoc]
      gcongr
      exact (linfty_opNorm_mulVec _ _).trans_eq (by rw [norm_abs_eq_norm, skeelCond])
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  · -- the correction
    obtain ⟨E, hE, h1⟩ := hLU.exists_solve hU (hy i) (hd i) huf hnf
    have h2 := perturbed_solve_le ((normSeminorm ℝ (Fin n → ℝ)).comp A⁻¹.mulVecLin)
      (A := A.mulVecLin) (E := E.mulVecLin) (d := d i) (r := r i) hθ0 hθ1 (by
        change ‖A⁻¹ *ᵥ (E *ᵥ d i)‖ ≤ θ * ‖A⁻¹.mulVecLin (A.mulVecLin (d i))‖
        rw [hB, hθ]
        have h3 : |E *ᵥ d i| ≤ (3 * (n * uf) / (1 - 3 * (n * uf))) •
            ((L.map abs * U.map abs) *ᵥ |d i|) := fun j => by
          refine (abs_mulVec_le E (d i) j).trans ?_
          rw [Pi.smul_apply, smul_eq_mul]
          change ∑ k, |E j k| * |d i k| ≤ _ * ∑ k, (L.map abs * U.map abs) j k * |d i k|
          rw [mul_sum]
          refine sum_le_sum fun k _ => ?_
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hE j k) (abs_nonneg _)
        refine (norm_mulVec_le_of_abs_le h3).trans ?_
        rw [mulVec_smul, mulVec_mulVec, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg (by positivity) (by linarith)), mul_assoc]
        gcongr
        exact (linfty_opNorm_mulVec _ _).trans_eq (by rw [norm_abs_eq_norm])) (by
        rw [← mulVecLin_add]; exact h1)
    change ‖A⁻¹.mulVecLin (r i - A.mulVecLin (d i))‖ ≤ _ * ‖A⁻¹.mulVecLin (r i)‖ at h2
    rwa [map_sub, hB, norm_sub_rev, ← hφ] at h2
  · -- the update
    rw [← abs_of_nonneg hu, ← Real.norm_eq_abs, ← norm_smul]
    refine norm_le_norm_of_abs_le_abs fun j => ?_
    change |x (i + 1) j - (x i j + d i j)| ≤ |u * (x i j + d i j)|
    rw [abs_mul, abs_of_nonneg hu]
    exact hx i j

end Matrix

end NumericalAnalysis
