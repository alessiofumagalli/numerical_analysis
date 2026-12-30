module

public import Mathlib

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
  -- divide by ‖e‖, treating e = 0 separately
  rcases (norm_nonneg (u - uh)).eq_or_lt with h | h
  · rw [← h, zero_mul]
    positivity
  · refine le_of_mul_le_mul_right ?_ h
    nlinarith [hc, hbound, hsplit]

end NumericalAnalysis
