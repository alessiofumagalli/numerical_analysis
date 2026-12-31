/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import Mathlib
public import NumericalAnalysis.Variational.LaxMilgram

/-!
# Brezzi's theorem and the error of mixed Galerkin methods

`α` is the coercivity constant of `a` on the kernel of `b`, `β` the inf-sup constant.
-/

@[expose] public section

open scoped InnerProductSpace

namespace NumericalAnalysis

/-- `(u, p)` solves `a u v + b v p = f v` for all `v` and `b u q = g q` for all `q`. -/
structure IsSaddlePoint {V Q : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] (a : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] Q →L[ℝ] ℝ)
    (f : V →L[ℝ] ℝ) (g : Q →L[ℝ] ℝ) (u : V) (p : Q) : Prop where
  momentum : ∀ v, a u v + b v p = f v
  constraint : ∀ q, b u q = g q

theorem mem_ker_iff_forall {V Q : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] {b : V →L[ℝ] Q →L[ℝ] ℝ} {v : V} :
    v ∈ b.ker ↔ ∀ q, b v q = 0 := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.ext_iff]
  rfl

variable {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]

/-- Under the inf-sup condition the constraint has a solution with norm at most `‖g‖ / β`, and
every functional that vanishes on the kernel of `b` is `b (·, p)`, with `‖p‖ ≤ ‖l‖ / β`. -/
theorem inf_sup_solve (b : V →L[ℝ] Q →L[ℝ] ℝ) {β : ℝ} (hβ : 0 < β)
    (hb : ∀ q, β * ‖q‖ ≤ ‖b.flip q‖) :
    (∀ g : Q →L[ℝ] ℝ, ∃ w, (∀ q, b w q = g q) ∧ ‖w‖ ≤ ‖g‖ / β) ∧
    ∀ l : V →L[ℝ] ℝ, (∀ v, (∀ q, b v q = 0) → l v = 0) →
      ∃ p, (∀ v, b v p = l v) ∧ ‖p‖ ≤ ‖l‖ / β := by
  -- `T q` represents `b (·, q)`; the form `⟪T p, T q⟫` is coercive with constant `β ^ 2`
  let T : Q →L[ℝ] V :=
    LinearMap.mkContinuous
      { toFun := fun q => (InnerProductSpace.toDual ℝ V).symm (b.flip q)
        map_add' := by simp
        map_smul' := by simp } ‖b.flip‖ fun q => by simpa using b.flip.le_opNorm q
  have hT : ∀ q v, ⟪T q, v⟫_ℝ = b v q := fun q v =>
    InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := v) (y := b.flip q)
  have hTn : ∀ q, β * ‖q‖ ≤ ‖T q‖ := fun q =>
    (hb q).trans_eq ((InnerProductSpace.toDual ℝ V).symm.norm_map (b.flip q)).symm
  let c : Q →L[ℝ] Q →L[ℝ] ℝ := (innerSL ℝ).bilinearComp T T
  have hc : ∀ p q, c p q = ⟪T p, T q⟫_ℝ := fun _ _ => rfl
  have hcoer : ∀ q, β ^ 2 * ‖q‖ ^ 2 ≤ c q q := fun q => by
    rw [hc, real_inner_self_eq_norm_sq, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (hTn q) 2
  constructor
  · intro g
    obtain ⟨p, hp, -, -⟩ := lax_milgram c g (by positivity) hcoer
    refine ⟨T p, fun q => by rw [← hT, real_inner_comm, ← hc, hp], ?_⟩
    rw [le_div_iff₀ hβ, mul_comm]
    refine mul_le_of_mul_sq_le (norm_nonneg _) (norm_nonneg g) ?_
    calc β * ‖T p‖ ^ 2 = β * g p := by rw [← real_inner_self_eq_norm_sq, ← hc, hp]
      _ ≤ β * (‖g‖ * ‖p‖) := by
          gcongr
          exact (Real.le_norm_self _).trans (g.le_opNorm p)
      _ = ‖g‖ * (β * ‖p‖) := by ring
      _ ≤ ‖g‖ * ‖T p‖ := by gcongr; exact hTn p
  · intro l hl
    obtain ⟨p, hp, -, -⟩ := lax_milgram c (l ∘L T) (by positivity) hcoer
    let z := (InnerProductSpace.toDual ℝ V).symm l
    have hz : ∀ v, ⟪z, v⟫_ℝ = l v := fun v => InnerProductSpace.toDual_symm_apply
    -- the residual `z - T p` lies in the kernel of `b`, hence vanishes
    have hker : ∀ q, b (z - T p) q = 0 := fun q => by
      have h1 : ⟪T p, T q⟫_ℝ = l (T q) := hp q
      rw [← hT, inner_sub_right, real_inner_comm z, hz, real_inner_comm (T p), h1, sub_self]
    have hr : z - T p = 0 := by
      rw [← inner_self_eq_zero (𝕜 := ℝ)]
      nth_rw 1 [inner_sub_left]
      rw [hz, hT, hl _ hker, hker, sub_zero]
    have hb' : ∀ v, b v p = l v := fun v => by rw [← hT, ← hz, sub_eq_zero.mp hr]
    refine ⟨p, hb', ?_⟩
    rw [le_div_iff₀ hβ, mul_comm]
    refine (hb p).trans_eq (congrArg norm ?_)
    ext v
    exact hb' v

/-- Brezzi's theorem: existence, uniqueness and stability with explicit constants. -/
theorem brezzi (a : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] Q →L[ℝ] ℝ) (f : V →L[ℝ] ℝ) (g : Q →L[ℝ] ℝ)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (ha : ∀ v, (∀ q, b v q = 0) → α * ‖v‖ ^ 2 ≤ a v v)
    (hb : ∀ q, β * ‖q‖ ≤ ‖b.flip q‖) :
    ∃ u p, IsSaddlePoint a b f g u p ∧
      ‖u‖ ≤ 1 / α * ‖f‖ + (1 + ‖a‖ / α) / β * ‖g‖ ∧
      ‖p‖ ≤ (1 + ‖a‖ / α) / β * ‖f‖ + ‖a‖ * (1 + ‖a‖ / α) / β ^ 2 * ‖g‖ ∧
      ∀ u' p', IsSaddlePoint a b f g u' p' → u' = u ∧ p' = p := by
  obtain ⟨hlift, hdual⟩ := inf_sup_solve b hβ hb
  obtain ⟨w, hw, hwn⟩ := hlift g
  -- the component in the kernel
  have hK : ∀ v, v ∈ b.ker ↔ ∀ q, b v q = 0 := fun _ => mem_ker_iff_forall
  have : CompleteSpace b.ker := b.isClosed_ker.completeSpace_coe
  obtain ⟨u₀, hu₀, hu₀a, hu₀n, -⟩ := galerkin_exists_unique a (f - a w) b.ker hα
    (fun v hv => ha v ((hK v).mp hv))
  have hu₀n' : ‖u₀‖ ≤ (‖f‖ + ‖a‖ * ‖w‖) / α :=
    hu₀n.trans (by gcongr; exact (norm_sub_le _ _).trans (by gcongr; exact a.le_opNorm w))
  have hu : ‖u₀ + w‖ ≤ 1 / α * ‖f‖ + (1 + ‖a‖ / α) / β * ‖g‖ := calc
    ‖u₀ + w‖ ≤ (‖f‖ + ‖a‖ * ‖w‖) / α + ‖w‖ := (norm_add_le _ _).trans (by gcongr)
    _ = 1 / α * ‖f‖ + (1 + ‖a‖ / α) * ‖w‖ := by ring
    _ ≤ 1 / α * ‖f‖ + (1 + ‖a‖ / α) * (‖g‖ / β) := by gcongr
    _ = _ := by ring
  -- the multiplier
  obtain ⟨p, hp, hpn⟩ := hdual (f - a (u₀ + w)) fun v hv => by
    have h := hu₀a v ((hK v).mpr hv)
    simp only [sub_apply] at h
    simp only [sub_apply, map_add, add_apply, h]
    ring
  have hsol : IsSaddlePoint a b f g (u₀ + w) p :=
    ⟨fun v => by rw [hp, sub_apply]; ring, fun q => by
      rw [map_add, add_apply, (hK u₀).mp hu₀ q, hw, zero_add]⟩
  refine ⟨u₀ + w, p, hsol, hu, ?_, fun u' p' h' => ?_⟩
  · calc ‖p‖ ≤ (‖f‖ + ‖a‖ * ‖u₀ + w‖) / β :=
          hpn.trans (by gcongr; exact (norm_sub_le _ _).trans (by gcongr; exact a.le_opNorm _))
      _ ≤ (‖f‖ + ‖a‖ * (1 / α * ‖f‖ + (1 + ‖a‖ / α) / β * ‖g‖)) / β := by gcongr
      _ = _ := by field_simp; ring
  · have hd : ∀ q, b (u' - (u₀ + w)) q = 0 := fun q => by
      rw [map_sub, sub_apply, h'.constraint, hsol.constraint, sub_self]
    have hm : ∀ v, a (u' - (u₀ + w)) v + b v (p' - p) = 0 := fun v => by
      rw [map_sub a, sub_apply, map_sub (b v)]
      linarith [h'.momentum v, hsol.momentum v]
    have h1 := ha _ hd
    have h2 := hm (u' - (u₀ + w))
    rw [hd, add_zero] at h2
    rw [h2] at h1
    have h3 : ‖u' - (u₀ + w)‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖u' - (u₀ + w)‖]
    have hu0 : u' - (u₀ + w) = 0 := norm_eq_zero.mp
      ((pow_eq_zero_iff two_ne_zero).mp (le_antisymm h3 (sq_nonneg _)))
    refine ⟨sub_eq_zero.mp hu0, sub_eq_zero.mp (norm_eq_zero.mp ?_)⟩
    have h4 : b.flip (p' - p) = 0 := by
      ext v
      have h5 := hm v
      rw [hu0, map_zero, zero_apply, zero_add] at h5
      exact h5
    have h6 := hb (p' - p)
    rw [h4, norm_zero] at h6
    nlinarith [norm_nonneg (p' - p)]

/-- Restricting a bilinear form along a map of norm at most one does not increase its norm. -/
theorem norm_bilinearComp_le {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (a : V →L[ℝ] V →L[ℝ] ℝ) (i : U →L[ℝ] V)
    (hi : ‖i‖ ≤ 1) : ‖a.bilinearComp i i‖ ≤ ‖a‖ := by
  have hi' : ∀ u, ‖i u‖ ≤ ‖u‖ := fun u => by simpa using i.le_of_opNorm_le hi u
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun u v => ?_
  calc ‖a (i u) (i v)‖ ≤ ‖a‖ * ‖i u‖ * ‖i v‖ := a.le_opNorm₂ _ _
    _ ≤ ‖a‖ * ‖u‖ * ‖v‖ := by gcongr <;> exact hi' _

theorem norm_comp_subtypeL_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (S : Submodule ℝ V) (l : V →L[ℝ] ℝ) : ‖l.comp S.subtypeL‖ ≤ ‖l‖ :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (Submodule.norm_subtypeL_le S))

/-- Error of a conforming mixed Galerkin method. `α` and `β` are the constants of the discrete
pair: coercivity on the discrete kernel, which need not lie in the continuous one, and discrete
inf-sup. The continuous problem is only assumed to have the solution `(u, p)`. -/
theorem mixed_galerkin_error {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] (a : V →L[ℝ] V →L[ℝ] ℝ)
    (b : V →L[ℝ] Q →L[ℝ] ℝ) (Vh : Submodule ℝ V) (Qh : Submodule ℝ Q) [CompleteSpace Vh]
    [CompleteSpace Qh] {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (ha : ∀ v ∈ Vh, (∀ q ∈ Qh, b v q = 0) → α * ‖v‖ ^ 2 ≤ a v v)
    (hb : ∀ q ∈ Qh, β * ‖q‖ ≤ ‖(b.flip q).comp Vh.subtypeL‖) {u uh : V} {p ph : Q}
    (huh : uh ∈ Vh) (hph : ph ∈ Qh) (h1 : ∀ v ∈ Vh, a (u - uh) v + b v (p - ph) = 0)
    (h2 : ∀ q ∈ Qh, b (u - uh) q = 0) {vh : V} (hvh : vh ∈ Vh) {qh : Q} (hqh : qh ∈ Qh) :
    ‖u - uh‖ ≤ (1 + ‖a‖ / α) * (1 + ‖b‖ / β) * ‖u - vh‖ + ‖b‖ / α * ‖p - qh‖ ∧
    ‖p - ph‖ ≤ (1 + ‖b‖ / β) * ‖p - qh‖ + ‖a‖ / β * ‖u - uh‖ := by
  constructor
  · -- `(uh - vh, ph - qh)` solves a discrete saddle point problem with small data
    let a' := a.bilinearComp Vh.subtypeL Vh.subtypeL
    let b' := b.bilinearComp Vh.subtypeL Qh.subtypeL
    let f' : Vh →L[ℝ] ℝ := (a (u - vh) + b.flip (p - qh)).comp Vh.subtypeL
    let g' : Qh →L[ℝ] ℝ := (b (u - vh)).comp Qh.subtypeL
    have ha'n := norm_bilinearComp_le a Vh.subtypeL (Submodule.norm_subtypeL_le Vh)
    have hf' : ‖f'‖ ≤ ‖a‖ * ‖u - vh‖ + ‖b‖ * ‖p - qh‖ := by
      refine (norm_comp_subtypeL_le Vh _).trans
        ((norm_add_le _ _).trans (add_le_add (a.le_opNorm _) ?_))
      rw [← b.opNorm_flip]
      exact b.flip.le_opNorm _
    have hg' : ‖g'‖ ≤ ‖b‖ * ‖u - vh‖ := (norm_comp_subtypeL_le Qh _).trans (b.le_opNorm _)
    obtain ⟨w, r, hwr, hw, -, huniq⟩ := brezzi a' b' f' g' hα hβ
      (fun v hv => ha v v.property fun q hq => hv ⟨q, hq⟩) (fun q => hb q q.property)
    have hsol : IsSaddlePoint a' b' f' g' ⟨uh - vh, Vh.sub_mem huh hvh⟩
        ⟨ph - qh, Qh.sub_mem hph hqh⟩ := by
      constructor
      · intro v
        have h := h1 v v.property
        change a (uh - vh) v + b v (ph - qh) = a (u - vh) v + b v (p - qh)
        simp only [map_sub, sub_apply] at h ⊢
        linarith
      · intro q
        have h := h2 q q.property
        change b (uh - vh) q = b (u - vh) q
        simp only [map_sub, sub_apply] at h ⊢
        linarith
    have hw' : ‖uh - vh‖ ≤ 1 / α * ‖f'‖ + (1 + ‖a‖ / α) / β * ‖g'‖ := by
      rw [← (huniq _ _ hsol).1] at hw
      refine le_trans hw ?_
      gcongr
    calc ‖u - uh‖ ≤ ‖u - vh‖ + ‖uh - vh‖ := by
          rw [norm_sub_rev uh vh]
          exact norm_sub_le_norm_sub_add_norm_sub u vh uh
      _ ≤ ‖u - vh‖ + (1 / α * (‖a‖ * ‖u - vh‖ + ‖b‖ * ‖p - qh‖)
            + (1 + ‖a‖ / α) / β * (‖b‖ * ‖u - vh‖)) := by
          gcongr
          exact hw'.trans (by gcongr)
      _ = _ := by ring
  · have h3 : β * ‖ph - qh‖ ≤ ‖a‖ * ‖u - uh‖ + ‖b‖ * ‖p - qh‖ := by
      refine (hb _ (Qh.sub_mem hph hqh)).trans ?_
      have h4 : (b.flip (ph - qh)).comp Vh.subtypeL
          = (a (u - uh) + b.flip (p - qh)).comp Vh.subtypeL := by
        ext v
        have h := h1 v v.property
        change b v (ph - qh) = a (u - uh) v + b v (p - qh)
        simp only [map_sub] at h ⊢
        linarith
      rw [h4]
      refine (norm_comp_subtypeL_le Vh _).trans
        ((norm_add_le _ _).trans (add_le_add (a.le_opNorm _) ?_))
      rw [← b.opNorm_flip]
      exact b.flip.le_opNorm _
    have h5 : ‖ph - qh‖ ≤ (‖a‖ * ‖u - uh‖ + ‖b‖ * ‖p - qh‖) / β := by
      rw [le_div_iff₀ hβ]
      linarith
    calc ‖p - ph‖ ≤ ‖p - qh‖ + ‖ph - qh‖ := by
          rw [norm_sub_rev ph qh]
          exact norm_sub_le_norm_sub_add_norm_sub p qh ph
      _ ≤ ‖p - qh‖ + (‖a‖ * ‖u - uh‖ + ‖b‖ * ‖p - qh‖) / β := by gcongr
      _ = _ := by ring

end NumericalAnalysis
