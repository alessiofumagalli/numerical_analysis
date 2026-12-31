/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Variational.Brezzi
public import NumericalAnalysis.Variational.Fortin

/-!
# Approximation of saddle point problems: sharper estimates

`(u, p)` is the exact solution and `(uh, ph)` the one of a conforming Galerkin method; only the
orthogonality of the error is used. `K_h` is the kernel of the discrete constraint.

## Main results

* `norm_sub_le_of_mem_affine_kernel`: error of `uh` with a function `zh` that has the same discrete
  constraint as `u`, for instance its image by a Fortin operator.
* `norm_sub_le_of_kernel_le`: if `K_h ⊆ K` the error of `uh` does not depend on `p`.
* `norm_multiplier_sub_projection_le`: superconvergence of `ph` to the projection of `p`.
* `abs_dual_error_le`: duality estimate for a functional of the error.
* `exists_isFortin`: the converse of Fortin's criterion.
-/

@[expose] public section

open scoped InnerProductSpace

namespace NumericalAnalysis

section Normed

variable {V Q : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Q]
  [NormedSpace ℝ Q] {a : V →L[ℝ] V →L[ℝ] ℝ} {b : V →L[ℝ] Q →L[ℝ] ℝ} {Vh : Submodule ℝ V}
  {Qh : Submodule ℝ Q} {α β : ℝ} {u uh : V} {p ph : Q}

/-- The error of `uh` when `zh` has the same discrete constraint as `u`. -/
theorem norm_sub_le_of_mem_affine_kernel (hα : 0 < α)
    (ha : ∀ v ∈ Vh, (∀ q ∈ Qh, b v q = 0) → α * ‖v‖ ^ 2 ≤ a v v) (huh : uh ∈ Vh) (hph : ph ∈ Qh)
    (h1 : ∀ v ∈ Vh, a (u - uh) v + b v (p - ph) = 0) (h2 : ∀ q ∈ Qh, b (u - uh) q = 0) {zh : V}
    (hzh : zh ∈ Vh) (hz : ∀ q ∈ Qh, b (u - zh) q = 0) {qh : Q} (hqh : qh ∈ Qh) :
    ‖u - uh‖ ≤ (1 + ‖a‖ / α) * ‖u - zh‖ + ‖b‖ / α * ‖p - qh‖ := by
  have hw : ∀ q ∈ Qh, b (uh - zh) q = 0 := fun q hq => by
    have h3 := h2 q hq
    have h4 := hz q hq
    simp only [map_sub, sub_apply] at h3 h4 ⊢
    linarith
  have hmem : uh - zh ∈ Vh := Vh.sub_mem huh hzh
  have hkey : ‖uh - zh‖ ≤ (‖a‖ * ‖u - zh‖ + ‖b‖ * ‖p - qh‖) / α := by
    rw [le_div_iff₀ hα, mul_comm]
    refine mul_le_of_mul_sq_le (norm_nonneg _) (by positivity) ?_
    have h3 := h1 _ hmem
    have h4 := hw _ (Qh.sub_mem hph hqh)
    have h5 : a (uh - zh) (uh - zh) = a (u - zh) (uh - zh) + b (uh - zh) (p - qh) := by
      have h6 : a (uh - zh) (uh - zh) = a (u - zh) (uh - zh) - a (u - uh) (uh - zh) := by
        rw [← sub_apply, ← map_sub, sub_sub_sub_cancel_left]
      have h7 : b (uh - zh) (p - qh) = b (uh - zh) (p - ph) + b (uh - zh) (ph - qh) := by
        rw [← map_add, sub_add_sub_cancel]
      linarith
    calc α * ‖uh - zh‖ ^ 2 ≤ a (uh - zh) (uh - zh) := ha _ hmem hw
      _ = a (u - zh) (uh - zh) + b (uh - zh) (p - qh) := h5
      _ ≤ ‖a‖ * ‖u - zh‖ * ‖uh - zh‖ + ‖b‖ * ‖uh - zh‖ * ‖p - qh‖ :=
          add_le_add ((Real.le_norm_self _).trans (a.le_opNorm₂ _ _))
            ((Real.le_norm_self _).trans (b.le_opNorm₂ _ _))
      _ = _ := by ring
  calc ‖u - uh‖ ≤ ‖u - zh‖ + ‖uh - zh‖ := by
        rw [norm_sub_rev uh zh]; exact norm_sub_le_norm_sub_add_norm_sub u zh uh
    _ ≤ ‖u - zh‖ + (‖a‖ * ‖u - zh‖ + ‖b‖ * ‖p - qh‖) / α := by gcongr
    _ = _ := by ring

/-- If the discrete kernel is contained in the kernel, the term with `p` is absent. -/
theorem norm_sub_le_of_mem_affine_kernel' (hα : 0 < α)
    (ha : ∀ v ∈ Vh, (∀ q ∈ Qh, b v q = 0) → α * ‖v‖ ^ 2 ≤ a v v)
    (hK : ∀ v ∈ Vh, (∀ q ∈ Qh, b v q = 0) → ∀ q, b v q = 0) (huh : uh ∈ Vh)
    (h1 : ∀ v ∈ Vh, a (u - uh) v + b v (p - ph) = 0) (h2 : ∀ q ∈ Qh, b (u - uh) q = 0) {zh : V}
    (hzh : zh ∈ Vh) (hz : ∀ q ∈ Qh, b (u - zh) q = 0) :
    ‖u - uh‖ ≤ (1 + ‖a‖ / α) * ‖u - zh‖ := by
  have hw : ∀ q ∈ Qh, b (uh - zh) q = 0 := fun q hq => by
    have h3 := h2 q hq
    have h4 := hz q hq
    simp only [map_sub, sub_apply] at h3 h4 ⊢
    linarith
  have hmem : uh - zh ∈ Vh := Vh.sub_mem huh hzh
  have h3 := h1 _ hmem
  rw [hK _ hmem hw, add_zero] at h3
  have hkey : ‖uh - zh‖ ≤ ‖a‖ * ‖u - zh‖ / α := by
    rw [le_div_iff₀ hα, mul_comm]
    refine mul_le_of_mul_sq_le (norm_nonneg _) (by positivity) ?_
    calc α * ‖uh - zh‖ ^ 2 ≤ a (uh - zh) (uh - zh) := ha _ hmem hw
      _ = a (u - zh) (uh - zh) - a (u - uh) (uh - zh) := by
          rw [← sub_apply, ← map_sub, sub_sub_sub_cancel_left]
      _ ≤ ‖a‖ * ‖u - zh‖ * ‖uh - zh‖ := by
          rw [h3, sub_zero]; exact (Real.le_norm_self _).trans (a.le_opNorm₂ _ _)
  calc ‖u - uh‖ ≤ ‖u - zh‖ + ‖uh - zh‖ := by
        rw [norm_sub_rev uh zh]; exact norm_sub_le_norm_sub_add_norm_sub u zh uh
    _ ≤ ‖u - zh‖ + ‖a‖ * ‖u - zh‖ / α := by gcongr
    _ = _ := by ring

/-- With a Fortin operator `Π` and `K_h ⊆ K`, `uh` is as close to `u` as `Π u`. -/
theorem IsFortin.norm_sub_le {Pi : V →L[ℝ] V} {C : ℝ} (h : IsFortin b Vh Qh Pi C) (hα : 0 < α)
    (ha : ∀ v ∈ Vh, (∀ q ∈ Qh, b v q = 0) → α * ‖v‖ ^ 2 ≤ a v v)
    (hK : ∀ v ∈ Vh, (∀ q ∈ Qh, b v q = 0) → ∀ q, b v q = 0) (huh : uh ∈ Vh)
    (h1 : ∀ v ∈ Vh, a (u - uh) v + b v (p - ph) = 0) (h2 : ∀ q ∈ Qh, b (u - uh) q = 0) :
    ‖u - uh‖ ≤ (1 + ‖a‖ / α) * ‖u - Pi u‖ :=
  norm_sub_le_of_mem_affine_kernel' hα ha hK huh h1 h2 (h.mem u) fun q hq => by
    rw [map_sub, sub_apply, h.commute u q hq, sub_self]

/-- **Superconvergence of the multiplier**: if `rh` is a projection of `p`, in the sense that
`b (v, p - rh) = 0` on `Vh`, the distance of `ph` from `rh` depends only on the error of `uh`. -/
theorem norm_multiplier_sub_projection_le (hβ : 0 < β)
    (hb : ∀ q ∈ Qh, β * ‖q‖ ≤ ‖(b.flip q).comp Vh.subtypeL‖) (hph : ph ∈ Qh)
    (h1 : ∀ v ∈ Vh, a (u - uh) v + b v (p - ph) = 0) {rh : Q} (hrh : rh ∈ Qh)
    (hr : ∀ v ∈ Vh, b v (p - rh) = 0) : ‖ph - rh‖ ≤ ‖a‖ / β * ‖u - uh‖ := by
  have h3 : ‖(b.flip (ph - rh)).comp Vh.subtypeL‖ ≤ ‖a‖ * ‖u - uh‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have h4 : (b.flip (ph - rh)).comp Vh.subtypeL v = a (u - uh) v := by
      have h5 := h1 v v.property
      have h6 := hr v v.property
      change b v (ph - rh) = a (u - uh) v
      rw [map_sub (b v)] at h5 h6 ⊢
      linarith
    rw [h4]
    exact a.le_opNorm₂ _ _
  rw [div_mul_eq_mul_div, le_div_iff₀ hβ, mul_comm]
  exact (hb _ (Qh.sub_mem hph hrh)).trans h3

/-- **Duality**: `(w, r)` solves the adjoint problem with datum `l`, and `(wh, rh)` is any discrete
pair. -/
theorem abs_dual_error_le (h1 : ∀ v ∈ Vh, a (u - uh) v + b v (p - ph) = 0)
    (h2 : ∀ q ∈ Qh, b (u - uh) q = 0) {l : V × Q → ℝ} {w wh : V} {r rh : Q}
    (hdual : ∀ v q, a v w + b v r + b w q = l (v, q)) (hwh : wh ∈ Vh) (hrh : rh ∈ Qh) :
    |l (u - uh, p - ph)| ≤ ‖a‖ * ‖u - uh‖ * ‖w - wh‖ + ‖b‖ * ‖u - uh‖ * ‖r - rh‖ +
      ‖b‖ * ‖w - wh‖ * ‖p - ph‖ := by
  have h3 : l (u - uh, p - ph) = a (u - uh) (w - wh) + b (u - uh) (r - rh) +
      b (w - wh) (p - ph) := by
    have h4 := h1 wh hwh
    have h5 := h2 rh hrh
    rw [← hdual, map_sub (a (u - uh)), map_sub (b (u - uh)), map_sub b w wh, sub_apply]
    linarith
  rw [h3]
  exact (abs_add_three _ _ _).trans (add_le_add (add_le_add (a.le_opNorm₂ _ _) (b.le_opNorm₂ _ _))
    (b.le_opNorm₂ _ _))

end Normed

section Hilbert

variable {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup Q]
  [InnerProductSpace ℝ Q] {b : V →L[ℝ] Q →L[ℝ] ℝ} {Vh : Submodule ℝ V} {Qh : Submodule ℝ Q} {β : ℝ}

/-- **A linear lifting of the constraint** with norm at most `1 / β`. -/
theorem exists_continuousLinearMap_lift [CompleteSpace V] [CompleteSpace Q]
    (b : V →L[ℝ] Q →L[ℝ] ℝ) (hβ : 0 < β) (hb : ∀ q, β * ‖q‖ ≤ ‖b.flip q‖) :
    ∃ L : (Q →L[ℝ] ℝ) →L[ℝ] V, (∀ g q, b (L g) q = g q) ∧ ∀ g, ‖L g‖ ≤ ‖g‖ / β := by
  -- the lifting is the first component of the solution for `a = (·, ·)` and `f = 0`
  have hsol : ∀ g, ∃ x : V × Q, IsSaddlePoint (innerSL ℝ) b 0 g x.1 x.2 := fun g => by
    obtain ⟨u, p, h, -⟩ := brezzi (innerSL ℝ) b 0 g one_pos hβ
      (fun v _ => by rw [one_mul, innerSL_apply_apply, real_inner_self_eq_norm_sq]) hb
    exact ⟨(u, p), h⟩
  choose S hS using hsol
  have huniq : ∀ g u p, IsSaddlePoint (innerSL ℝ) b 0 g u p → u = (S g).1 := fun g u p h => by
    obtain ⟨u', p', -, -, -, h'⟩ := brezzi (innerSL ℝ) b 0 g one_pos hβ
      (fun v _ => by rw [one_mul, innerSL_apply_apply, real_inner_self_eq_norm_sq]) hb
    rw [(h' _ _ h).1, (h' _ _ (hS g)).1]
  have hn : ∀ g, ‖(S g).1‖ ≤ ‖g‖ / β := fun g => by
    -- the lifting is orthogonal to the kernel, so it has the smallest norm
    obtain ⟨w, hw, hwn⟩ := (inf_sup_solve b hβ hb).1 g
    refine le_trans ?_ hwn
    have h1 : ⟪(S g).1, w - (S g).1⟫_ℝ = 0 := by
      have h2 := (hS g).momentum (w - (S g).1)
      rwa [map_sub b, sub_apply, hw, (hS g).constraint, sub_self, add_zero, zero_apply,
        innerSL_apply_apply] at h2
    rw [← one_mul ‖(S g).1‖]
    refine mul_le_of_mul_sq_le (norm_nonneg _) (norm_nonneg w) ?_
    rw [inner_sub_right, sub_eq_zero, real_inner_self_eq_norm_sq] at h1
    rw [one_mul, ← h1, mul_comm]
    exact real_inner_le_norm _ _
  refine ⟨LinearMap.mkContinuous
    { toFun := fun g => (S g).1
      map_add' := fun g g' => (huniq _ _ ((S g).2 + (S g').2) ⟨fun v => ?_, fun q => ?_⟩).symm
      map_smul' := fun c g => (huniq _ _ (c • (S g).2) ⟨fun v => ?_, fun q => ?_⟩).symm } β⁻¹
    fun g => (hn g).trans_eq (by rw [div_eq_inv_mul]), fun g => (hS g).constraint, hn⟩
  · have h1 := (hS g).momentum v
    have h2 := (hS g').momentum v
    simp only [map_add, add_apply, zero_apply] at h1 h2 ⊢
    linarith
  · simp only [map_add, add_apply, (hS g).constraint, (hS g').constraint]
  · have h1 := (hS g).momentum v
    simp only [map_smul, smul_apply, zero_apply, RingHom.id_apply] at h1 ⊢
    rw [← smul_add, h1, smul_zero]
  · simp only [map_smul, smul_apply, (hS g).constraint, RingHom.id_apply]

/-- **The converse of Fortin's criterion**: the discrete inf-sup condition with constant `β` gives a
Fortin operator with constant `‖b‖ / β`. -/
theorem exists_isFortin (b : V →L[ℝ] Q →L[ℝ] ℝ) (Vh : Submodule ℝ V) (Qh : Submodule ℝ Q)
    [CompleteSpace Vh] [CompleteSpace Qh] (hβ : 0 < β)
    (hb : ∀ q ∈ Qh, β * ‖q‖ ≤ ‖(b.flip q).comp Vh.subtypeL‖) :
    ∃ Pi, IsFortin b Vh Qh Pi (‖b‖ / β) := by
  obtain ⟨L, hL, hLn⟩ := exists_continuousLinearMap_lift
    (b.bilinearComp Vh.subtypeL Qh.subtypeL) hβ fun q => hb q q.property
  let R : V →L[ℝ] Qh →L[ℝ] ℝ := b.bilinearComp (ContinuousLinearMap.id ℝ V) Qh.subtypeL
  refine ⟨Vh.subtypeL.comp (L.comp R), fun v => (L (R v)).property,
    fun v q hq => hL (R v) ⟨q, hq⟩, fun v => (hLn (R v)).trans ?_⟩
  rw [div_mul_eq_mul_div]
  gcongr
  exact (norm_comp_subtypeL_le Qh (b v)).trans (b.le_opNorm v)

/-- **The error of `uh` does not depend on `p`** if the discrete kernel is contained in the
kernel. -/
theorem norm_sub_le_of_kernel_le {a : V →L[ℝ] V →L[ℝ] ℝ} [CompleteSpace Vh] [CompleteSpace Qh]
    {α : ℝ} {u uh : V} {p ph : Q} (hα : 0 < α) (hβ : 0 < β)
    (ha : ∀ v ∈ Vh, (∀ q ∈ Qh, b v q = 0) → α * ‖v‖ ^ 2 ≤ a v v)
    (hb : ∀ q ∈ Qh, β * ‖q‖ ≤ ‖(b.flip q).comp Vh.subtypeL‖)
    (hK : ∀ v ∈ Vh, (∀ q ∈ Qh, b v q = 0) → ∀ q, b v q = 0) (huh : uh ∈ Vh)
    (h1 : ∀ v ∈ Vh, a (u - uh) v + b v (p - ph) = 0) (h2 : ∀ q ∈ Qh, b (u - uh) q = 0) {vh : V}
    (hvh : vh ∈ Vh) : ‖u - uh‖ ≤ (1 + ‖a‖ / α) * (1 + ‖b‖ / β) * ‖u - vh‖ := by
  obtain ⟨Pi, hPi⟩ := exists_isFortin b Vh Qh hβ hb
  -- correct `vh` so that it has the constraint of `u`
  have h3 := norm_sub_le_of_mem_affine_kernel' hα ha hK huh h1 h2
    (Vh.add_mem hvh (hPi.mem (u - vh))) fun q hq => by
      rw [← sub_sub, map_sub, sub_apply, hPi.commute _ q hq, sub_self]
  refine h3.trans ?_
  rw [mul_assoc]
  gcongr
  calc ‖u - (vh + Pi (u - vh))‖ = ‖(u - vh) - Pi (u - vh)‖ := by rw [sub_sub]
    _ ≤ ‖u - vh‖ + ‖b‖ / β * ‖u - vh‖ := (norm_sub_le _ _).trans (by gcongr; exact hPi.bound _)
    _ = _ := by ring

end Hilbert

end NumericalAnalysis
