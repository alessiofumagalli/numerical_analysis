/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Analysis.Inequalities
public import NumericalAnalysis.LinearAlgebra.FormNorm

/-!
# Galerkin orthogonality and Céa's lemma
-/

@[expose] public section

namespace NumericalAnalysis

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Galerkin orthogonality: a(u - uh, v) = 0 for all v in Vh. -/
theorem galerkin_orthogonality (a : V →L[ℝ] V →L[ℝ] ℝ) (f : V →L[ℝ] ℝ)
    (Vh : Submodule ℝ V) {u uh : V}
    (hu : ∀ v, a u v = f v) (huh : ∀ v ∈ Vh, a uh v = f v) :
    ∀ v ∈ Vh, a (u - uh) v = 0 := by
  intro v hv
  simp [map_sub, hu v, huh v hv]

/-- Céa's lemma: the Galerkin solution is quasi-optimal in Vh. -/
theorem cea (a : V →L[ℝ] V →L[ℝ] ℝ) (f : V →L[ℝ] ℝ)
    (Vh : Submodule ℝ V) {u uh : V} {α : ℝ} (hα : 0 < α)
    (hcoer : ∀ v, α * ‖v‖ ^ 2 ≤ a v v)
    (hu : ∀ v, a u v = f v)
    (huh_mem : uh ∈ Vh) (huh : ∀ v ∈ Vh, a uh v = f v) :
    ∀ vh ∈ Vh, ‖u - uh‖ ≤ ‖a‖ / α * ‖u - vh‖ := by
  intro vh hvh
  have horth : a (u - uh) (uh - vh) = 0 :=
    galerkin_orthogonality a f Vh hu huh _ (Vh.sub_mem huh_mem hvh)
  -- a(e, u - vh) = a(e, e), with e = u - uh
  have hsplit : a (u - uh) (u - vh) = a (u - uh) (u - uh) := by
    rw [← sub_add_sub_cancel u uh vh, map_add, horth, add_zero]
  -- continuity
  have hbound : a (u - uh) (u - vh) ≤ ‖a‖ * ‖u - uh‖ * ‖u - vh‖ :=
    (Real.le_norm_self _).trans (a.le_opNorm₂ _ _)
  have hc := hcoer (u - uh)
  rw [div_mul_eq_mul_div, le_div_iff₀ hα]
  rw [mul_comm]
  exact mul_le_of_mul_sq_le (norm_nonneg _) (by positivity) (by linarith)

/-- Céa's lemma for a symmetric form: the Galerkin solution is the best approximation in energy, and
the constant improves to `√(‖a‖ / α)`. -/
theorem cea_symmetric (a : V →L[ℝ] V →L[ℝ] ℝ) (f : V →L[ℝ] ℝ)
    (Vh : Submodule ℝ V) {u uh : V} {α : ℝ} (hα : 0 < α) (hsymm : ∀ v w, a v w = a w v)
    (hcoer : ∀ v, α * ‖v‖ ^ 2 ≤ a v v)
    (hu : ∀ v, a u v = f v)
    (huh_mem : uh ∈ Vh) (huh : ∀ v ∈ Vh, a uh v = f v) :
    ∀ vh ∈ Vh, a (u - uh) (u - uh) ≤ a (u - vh) (u - vh) ∧
      ‖u - uh‖ ≤ √(‖a‖ / α) * ‖u - vh‖ := by
  intro vh hvh
  have horth : a (u - uh) (uh - vh) = 0 :=
    galerkin_orthogonality a f Vh hu huh _ (Vh.sub_mem huh_mem hvh)
  have hbest : a (u - uh) (u - uh) ≤ a (u - vh) (u - vh) := by
    let B : LinearMap.BilinForm ℝ V := (ContinuousLinearMap.coeLM ℝ) ∘ₗ (a : V →ₗ[ℝ] V →L[ℝ] ℝ)
    have h1 := (galerkin_energy_le (B := B) (u := u) (w := vh) (uh := uh) ⟨hsymm⟩
      (fun v => (by positivity : 0 ≤ α * ‖v‖ ^ 2).trans (hcoer v)) le_rfl
      (by rw [zero_mul]; exact (abs_eq_zero.2 horth).le)).1
    rwa [zero_pow two_ne_zero, add_zero] at h1
  refine ⟨hbest, ?_⟩
  have hbound : a (u - vh) (u - vh) ≤ ‖a‖ * ‖u - vh‖ * ‖u - vh‖ :=
    (Real.le_norm_self _).trans (a.le_opNorm₂ _ _)
  rw [← Real.sqrt_sq (norm_nonneg (u - vh)), ← Real.sqrt_mul (by positivity)]
  refine Real.le_sqrt_of_sq_le ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hα]
  linarith [hcoer (u - uh)]

end NumericalAnalysis
