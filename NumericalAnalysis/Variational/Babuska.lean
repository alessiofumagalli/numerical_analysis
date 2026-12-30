/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Variational.Brezzi

/-!
# Babuška's theorem and the Xu-Zikatanov estimate

`a` is a bounded bilinear form on `V × W`, Hilbert spaces.

## Main results

* `babuska`: an inf-sup condition with constant `β` and nondegeneracy in the second variable give
  existence, uniqueness and the bound `‖u‖ ≤ ‖f‖ / β`.
* `babuska_iff`: the two conditions are also necessary.
* `quasi_optimal_of_inner`: in a Hilbert space the quasi-optimality constant of a Petrov-Galerkin
  method is `‖a‖ / β`, without the additional `1` of the general case.
-/

@[expose] public section

open scoped InnerProductSpace

namespace NumericalAnalysis

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W]

/-- **Babuška's theorem**, sufficiency. -/
theorem babuska [CompleteSpace V] [CompleteSpace W] (a : V →L[ℝ] W →L[ℝ] ℝ) {β : ℝ} (hβ : 0 < β)
    (ha : ∀ v, β * ‖v‖ ≤ ‖a v‖) (ha' : ∀ w, (∀ v, a v w = 0) → w = 0) (f : W →L[ℝ] ℝ) :
    ∃ u, (∀ w, a u w = f w) ∧ ‖u‖ ≤ ‖f‖ / β ∧ ∀ v, (∀ w, a v w = f w) → v = u := by
  obtain ⟨u, hu, hn⟩ := (inf_sup_solve a.flip hβ ha).2 f fun w hw => by rw [ha' w hw, map_zero]
  refine ⟨u, hu, hn, fun v hv => ?_⟩
  have h0 : a (v - u) = 0 := by
    ext w
    rw [map_sub, sub_apply, hv, ← hu w]
    exact sub_self _
  have h1 := ha (v - u)
  rw [h0, norm_zero] at h1
  have h2 : ‖v - u‖ ≤ 0 := nonpos_of_mul_nonpos_right h1 hβ
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h2)

/-- **Babuška's theorem**: well-posedness with constant `1 / β` is equivalent to the inf-sup
condition with constant `β` together with nondegeneracy in the second variable. -/
theorem babuska_iff [CompleteSpace V] [CompleteSpace W] (a : V →L[ℝ] W →L[ℝ] ℝ) {β : ℝ}
    (hβ : 0 < β) :
    (∀ f : W →L[ℝ] ℝ, ∃ u, (∀ w, a u w = f w) ∧ ‖u‖ ≤ ‖f‖ / β ∧
      ∀ v, (∀ w, a v w = f w) → v = u) ↔
    (∀ v, β * ‖v‖ ≤ ‖a v‖) ∧ ∀ w, (∀ v, a v w = 0) → w = 0 := by
  refine ⟨fun h => ⟨fun v => ?_, fun w hw => ?_⟩, fun h f => babuska a hβ h.1 h.2 f⟩
  · obtain ⟨u, -, hn, huniq⟩ := h (a v)
    rw [← huniq v fun _ => rfl, le_div_iff₀ hβ, mul_comm] at hn
    exact hn
  · obtain ⟨u, hu, -⟩ := h (innerSL ℝ w)
    have h1 := hu w
    rw [hw, innerSL_apply_apply] at h1
    exact inner_self_eq_zero.mp h1.symm

/-- **Xu-Zikatanov**: in an inner product space the Petrov-Galerkin solution is quasi-optimal with
constant `‖a‖ / β`. -/
theorem quasi_optimal_of_inner (a : V →L[ℝ] W →L[ℝ] ℝ) (Vh : Submodule ℝ V) (Wh : Submodule ℝ W)
    (hVh : Vh ≠ ⊥) {u uh : V} {β : ℝ} (hβ : 0 < β)
    (hinfsup : ∀ v ∈ Vh, β * ‖v‖ ≤ ‖(a v).comp Wh.subtypeL‖) (huh : uh ∈ Vh)
    (horth : ∀ w ∈ Wh, a (u - uh) w = 0) {vh : V} (hvh : vh ∈ Vh) :
    ‖u - uh‖ ≤ ‖a‖ / β * ‖u - vh‖ := by
  -- the bound of the Galerkin projection
  have hproj : ∀ x, ∀ xh ∈ Vh, (∀ w ∈ Wh, a (x - xh) w = 0) → β * ‖xh‖ ≤ ‖a‖ * ‖x‖ := by
    intro x xh hxh h
    have h1 : (a xh).comp Wh.subtypeL = (a x).comp Wh.subtypeL := by
      ext w
      have := h w w.property
      rw [map_sub, sub_apply, sub_eq_zero] at this
      exact this.symm
    refine (hinfsup xh hxh).trans (h1 ▸ (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_)
    exact (mul_le_of_le_one_right (norm_nonneg _) (Submodule.norm_subtypeL_le Wh)).trans
      (a.le_opNorm x)
  have hone : 1 ≤ ‖a‖ / β := by
    obtain ⟨v, hv, hv0⟩ := Vh.ne_bot_iff.mp hVh
    rw [le_div_iff₀ hβ, one_mul]
    exact le_of_mul_le_mul_right (hproj v v hv fun w _ => by simp) (norm_pos_iff.mpr hv0)
  set p := uh - vh
  set q := u - uh
  have he : u - vh = p + q := by simp only [p, q]; abel
  rcases eq_or_ne p 0 with hp | hp
  · rw [he, hp, zero_add]
    exact le_mul_of_one_le_left (norm_nonneg _) hone
  rcases eq_or_ne q 0 with hq | hq
  · rw [hq, norm_zero]
    positivity
  have hp' : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr hp
  have hq' : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
  -- exchange the lengths of `p` and `q`: the norm of the sum does not change
  let xh := (‖q‖ / ‖p‖) • p
  let x := xh + (‖p‖ / ‖q‖) • q
  have hxh : ‖xh‖ = ‖q‖ := by
    simp only [xh]
    rw [norm_smul, norm_div, norm_norm, norm_norm, div_mul_cancel₀ _ hp']
  have hx : ‖x‖ = ‖p + q‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp only [x]
    rw [norm_add_sq_real, norm_add_sq_real, hxh, norm_smul, norm_div, norm_norm, norm_norm,
      div_mul_cancel₀ _ hq']
    simp only [xh]
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    field_simp
    ring
  have h := hproj x xh (Vh.smul_mem _ (Vh.sub_mem huh hvh)) fun w hw => by
    simp only [x]
    rw [add_sub_cancel_left, map_smul, smul_apply, horth w hw, smul_zero]
  rw [hxh, hx, ← he] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ hβ, mul_comm]
  exact h

end NumericalAnalysis
