/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Variational.Tikhonov
public import NumericalAnalysis.Variational.Cea
public import NumericalAnalysis.Variational.MixedApproximation

/-!
# Linear quadratic optimal control

The control `u`, in a convex set `K`, gives the state `y` through `a y v = f v + B u v`, and has to
minimize `‖C y - z‖² / 2 + β / 2 ‖u - u₀‖²`. The state and the adjoint state are in a subspace `Vh`:
with `Vh = ⊤` this is the exact problem, with a space of finite elements the discrete one.

## Main results

* `controlOptimal_iff`: a control is optimal if and only if there is an adjoint state `p` with
  `0 ≤ β ⟪u - u₀, w - u⟫ + B (w - u) p` for every admissible `w`.
* `existsUnique_optimalControl`: existence and uniqueness, with a bounded convex set or not.
* `IsOptimalitySystem.error_le`, `IsOptimalitySystem.error_sq_le`: error with other controls.
* `IsOptimalitySystem.error_variational`: error with the same controls; `control_galerkin_error`:
  the constants for a Galerkin method.
-/

@[expose] public section

namespace NumericalAnalysis

open scoped InnerProductSpace

variable {V U Z : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup U]
  [InnerProductSpace ℝ U] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  {a : V →L[ℝ] V →L[ℝ] ℝ} {B : U →L[ℝ] V →L[ℝ] ℝ} {C : V →L[ℝ] Z} {f : V →L[ℝ] ℝ} {z : Z}
  {α β δ : ℝ} {K Kh : Set U} {u₀ u uh : U} {Vh : Submodule ℝ V} {y p yh ph ys ps : V}

/-- The optimality system: state, adjoint state, and variational inequality for the control. -/
structure IsOptimalitySystem (a : V →L[ℝ] V →L[ℝ] ℝ) (B : U →L[ℝ] V →L[ℝ] ℝ) (C : V →L[ℝ] Z)
    (f : V →L[ℝ] ℝ) (z : Z) (β : ℝ) (K : Set U) (u₀ : U) (Vh : Submodule ℝ V) (u : U) (y p : V) :
    Prop where
  mem : u ∈ K
  state_mem : y ∈ Vh
  adjoint_mem : p ∈ Vh
  state : ∀ v ∈ Vh, a y v = f v + B u v
  adjoint : ∀ v ∈ Vh, a v p = ⟪C y - z, C v⟫_ℝ
  le : ∀ w ∈ K, 0 ≤ β * ⟪u - u₀, w - u⟫_ℝ + B (w - u) p

/-- The linear operator that solves a coercive problem on a complete subspace. -/
theorem exists_solutionOperator (a : V →L[ℝ] V →L[ℝ] ℝ) (Vh : Submodule ℝ V) [CompleteSpace Vh]
    (hα : 0 < α) (hcoer : ∀ v ∈ Vh, α * ‖v‖ ^ 2 ≤ a v v) :
    ∃ S : (V →L[ℝ] ℝ) →L[ℝ] V, (∀ g, S g ∈ Vh) ∧ (∀ g, ∀ v ∈ Vh, a (S g) v = g v) ∧
      (∀ g, ∀ x ∈ Vh, (∀ v ∈ Vh, a x v = g v) → x = S g) ∧ ∀ g, ‖S g‖ ≤ ‖g‖ / α := by
  let ah := a.bilinearComp Vh.subtypeL Vh.subtypeL
  obtain ⟨L, hL, hn⟩ := exists_continuousLinearMap_lift ah hα fun q => by
    refine mul_le_of_mul_sq_le (norm_nonneg q) (norm_nonneg _) ((hcoer q q.property).trans ?_)
    exact (Real.le_norm_self _).trans ((ah.flip q).le_opNorm q)
  let r : (V →L[ℝ] ℝ) →L[ℝ] Vh →L[ℝ] ℝ := ContinuousLinearMap.precomp ℝ Vh.subtypeL
  have hS : ∀ g, ∀ v ∈ Vh, a (L (r g)) v = g v := fun g v hv => hL (r g) ⟨v, hv⟩
  refine ⟨Vh.subtypeL.comp (L.comp r), fun g => (L (r g)).property, hS, fun g x hx h => ?_,
    fun g => (hn (r g)).trans ?_⟩
  · have hmem := Vh.sub_mem hx (L (r g)).property
    have h1 := hcoer _ hmem
    rw [map_sub a, sub_apply, h _ hmem, hS _ _ hmem, sub_self] at h1
    have h2 : ‖x - L (r g)‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖x - L (r g)‖]
    exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
      (le_antisymm h2 (sq_nonneg _))))
  · gcongr
    exact norm_comp_subtypeL_le Vh g

/-- The reduced problem, in the control only: the state is replaced with the solution `S (f + B w)`
of its equation. -/
theorem isTikhonov_iff_cost {S : (V →L[ℝ] ℝ) →L[ℝ] V} (hS : ∀ g, S g ∈ Vh)
    (hSa : ∀ g, ∀ v ∈ Vh, a (S g) v = g v)
    (huniq : ∀ g, ∀ x ∈ Vh, (∀ v ∈ Vh, a x v = g v) → x = S g) (hu : u ∈ K) (hy : y ∈ Vh)
    (hs : ∀ v ∈ Vh, a y v = f v + B u v) :
    IsTikhonov (C.comp (S.comp B)) (z - C (S f)) β K u₀ u ↔
    ∀ w ∈ K, ∀ x ∈ Vh, (∀ v ∈ Vh, a x v = f v + B w v) →
      ‖C y - z‖ ^ 2 / 2 + β / 2 * ‖u - u₀‖ ^ 2 ≤ ‖C x - z‖ ^ 2 / 2 + β / 2 * ‖w - u₀‖ ^ 2 := by
  have hT : ∀ w, C (S (f + B w)) - z = C.comp (S.comp B) w - (z - C (S f)) := fun w => by
    change _ = C (S (B w)) - _
    rw [map_add, map_add]; abel
  refine ⟨fun h w hw x hx hxs => ?_, fun h => ⟨hu, fun w hw => ?_⟩⟩
  · rw [huniq (f + B w) x hx hxs, huniq (f + B u) y hy hs, hT, hT]
    exact h.isMinOn hw
  · have := h w hw _ (hS (f + B w)) fun v hv => by rw [hSa _ _ hv, add_apply]
    rw [huniq (f + B u) y hy hs, hT, hT] at this
    exact this

/-- **Optimality conditions**. The control `u`, with state `y`, has the least cost if and only if
there is an adjoint state that completes the optimality system. -/
theorem controlOptimal_iff [CompleteSpace Vh] (hα : 0 < α) (hcoer : ∀ v ∈ Vh, α * ‖v‖ ^ 2 ≤ a v v)
    (hβ : 0 ≤ β) (hK : Convex ℝ K) (hu : u ∈ K) (hy : y ∈ Vh)
    (hs : ∀ v ∈ Vh, a y v = f v + B u v) :
    (∀ w ∈ K, ∀ x ∈ Vh, (∀ v ∈ Vh, a x v = f v + B w v) →
      ‖C y - z‖ ^ 2 / 2 + β / 2 * ‖u - u₀‖ ^ 2 ≤ ‖C x - z‖ ^ 2 / 2 + β / 2 * ‖w - u₀‖ ^ 2) ↔
    ∃ p, IsOptimalitySystem a B C f z β K u₀ Vh u y p := by
  obtain ⟨S, hS, hSa, huniq, -⟩ := exists_solutionOperator a Vh hα hcoer
  obtain ⟨S', hS', hSa', -⟩ := exists_solutionOperator a.flip Vh hα hcoer
  have hp : ∀ q ∈ Vh, (∀ v ∈ Vh, a v q = ⟪C y - z, C v⟫_ℝ) → ∀ w,
      ⟪C.comp (S.comp B) u - (z - C (S f)), C.comp (S.comp B) (w - u)⟫_ℝ = B (w - u) q :=
    fun q hq h w => by
      have h1 : C.comp (S.comp B) u - (z - C (S f)) = C y - z := by
        rw [huniq (f + B u) y hy hs]
        change C (S (B u)) - _ = _
        rw [map_add, map_add]; abel
      rw [h1, ← hSa _ q hq, h _ (hS _)]; rfl
  rw [← isTikhonov_iff_cost hS hSa huniq hu hy hs, isTikhonov_iff hβ hK]
  constructor
  · refine fun h => ⟨S' ((innerSL ℝ (C y - z)).comp C), hu, hy, hS' _, hs, fun v hv => hSa' _ v hv,
      fun w hw => ?_⟩
    rw [← hp _ (hS' _) (fun v hv => hSa' _ v hv), add_comm]
    exact h.2 w hw
  · rintro ⟨q, h⟩
    refine ⟨hu, fun w hw => ?_⟩
    rw [hp q h.adjoint_mem h.adjoint, add_comm]
    exact h.le w hw

/-- **Existence and uniqueness** of the optimal control, with its state and adjoint state. -/
theorem existsUnique_optimalControl [CompleteSpace U] [CompleteSpace Vh]
    (a : V →L[ℝ] V →L[ℝ] ℝ) (B : U →L[ℝ] V →L[ℝ] ℝ) (C : V →L[ℝ] Z) (f : V →L[ℝ] ℝ) (z : Z)
    (u₀ : U) (hα : 0 < α) (hcoer : ∀ v ∈ Vh, α * ‖v‖ ^ 2 ≤ a v v) (hβ : 0 < β) (hne : K.Nonempty)
    (hK : Convex ℝ K) (hc : IsClosed K) :
    ∃! x : U × V × V, IsOptimalitySystem a B C f z β K u₀ Vh x.1 x.2.1 x.2.2 := by
  obtain ⟨S, hS, hSa, huniq, -⟩ := exists_solutionOperator a Vh hα hcoer
  obtain ⟨S', -, -, huniq', -⟩ := exists_solutionOperator a.flip Vh hα hcoer
  obtain ⟨u, hu, hu'⟩ := existsUnique_tikhonov (C.comp (S.comp B)) (z - C (S f)) u₀ hβ hne hK hc
  have hs : ∀ v ∈ Vh, a (S (f + B u)) v = f v + B u v := fun v hv => by rw [hSa _ v hv, add_apply]
  obtain ⟨p, hp⟩ := (controlOptimal_iff hα hcoer hβ.le hK hu.mem (hS _) hs).1
    ((isTikhonov_iff_cost hS hSa huniq hu.mem (hS _) hs).1 hu)
  refine ⟨(u, S (f + B u), p), hp, fun ⟨v, y, q⟩ h => ?_⟩
  have h1 : v = u := hu' v ((isTikhonov_iff_cost hS hSa huniq h.mem h.state_mem h.state).2
    ((controlOptimal_iff hα hcoer hβ.le hK h.mem h.state_mem h.state).2 ⟨q, h⟩))
  subst h1
  have h2 : y = S (f + B v) := huniq _ y h.state_mem h.state
  subst h2
  have h3 := huniq' ((innerSL ℝ (C (S (f + B v)) - z)).comp C)
  rw [h3 q h.adjoint_mem h.adjoint, h3 p hp.adjoint_mem hp.adjoint]

/-- **Error with another set of controls** `Kh`. Here `ys` and `ps` are the discrete state and the
discrete adjoint state for the exact control, and `δ` measures `p - ps`. -/
theorem IsOptimalitySystem.error_le (h : IsOptimalitySystem a B C f z β K u₀ ⊤ u y p)
    (hh : IsOptimalitySystem a B C f z β Kh u₀ Vh uh yh ph) (hα : 0 < α)
    (hcoer : ∀ v ∈ Vh, α * ‖v‖ ^ 2 ≤ a v v) (hys : ys ∈ Vh) (hps : ps ∈ Vh)
    (hs : ∀ v ∈ Vh, a ys v = f v + B u v) (ha : ∀ v ∈ Vh, a v ps = ⟪C ys - z, C v⟫_ℝ)
    (hδ : ∀ w, |B w (p - ps)| ≤ δ * ‖w‖) {v wh : U} (hv : v ∈ K) (hwh : wh ∈ Kh) :
    β * ‖u - uh‖ ^ 2 + ‖C (ys - yh)‖ ^ 2 ≤ (β * ⟪u - u₀, wh - u⟫_ℝ + B (wh - u) p) +
      (β * ⟪u - u₀, v - uh⟫_ℝ + B (v - uh) p) + δ * ‖uh - wh‖ +
      |β| * ‖u - uh‖ * ‖u - wh‖ + ‖B‖ * ‖C‖ / α * ‖C (ys - yh)‖ * ‖u - wh‖ := by
  have hη := Vh.sub_mem hys hh.state_mem
  have hθ := Vh.sub_mem hps hh.adjoint_mem
  -- the equations of the differences
  have h1 : a (ys - yh) (ps - ph) = B (u - uh) (ps - ph) := by
    rw [map_sub a, sub_apply, hs _ hθ, hh.state _ hθ, map_sub B, sub_apply]; ring
  have h2 : ∀ x ∈ Vh, a x (ps - ph) = ⟪C (ys - yh), C x⟫_ℝ := fun x hx => by
    rw [map_sub, ha x hx, hh.adjoint x hx, ← inner_sub_left, map_sub]; congr 1; abel
  have h3 : B (u - uh) (ps - ph) = ‖C (ys - yh)‖ ^ 2 := by
    rw [← h1, h2 _ hη, real_inner_self_eq_norm_sq]
  have h4 : ‖ps - ph‖ ≤ ‖C‖ * ‖C (ys - yh)‖ / α := by
    rw [le_div_iff₀ hα, mul_comm]
    refine mul_le_of_mul_sq_le (norm_nonneg _) (by positivity) ((hcoer _ hθ).trans ?_)
    rw [h2 _ hθ]
    refine (real_inner_le_norm _ _).trans ?_
    calc _ ≤ ‖C (ys - yh)‖ * (‖C‖ * ‖ps - ph‖) := by gcongr; exact C.le_opNorm _
      _ = _ := by ring
  have h5 : B (u - wh) (ps - ph) ≤ ‖B‖ * ‖C‖ / α * ‖C (ys - yh)‖ * ‖u - wh‖ := by
    refine (Real.le_norm_self _).trans ((B.le_opNorm₂ _ _).trans ?_)
    calc _ ≤ ‖B‖ * ‖u - wh‖ * (‖C‖ * ‖C (ys - yh)‖ / α) := by gcongr
      _ = _ := by ring
  have h6 := (abs_le.1 (hδ (uh - wh))).2
  have h8 : β * ⟪u - uh, u - wh⟫_ℝ ≤ |β| * ‖u - uh‖ * ‖u - wh‖ := by
    rw [mul_assoc]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    gcongr
    exact abs_real_inner_le_norm _ _
  -- the two inequalities
  have h9 := h.le v hv
  have h10 := hh.le wh hwh
  have h11 := congrArg (β * ·) (real_inner_comm u uh)
  have h12 := congrArg (β * ·) (real_inner_self_eq_norm_sq (u - uh))
  generalize ‖C (ys - yh)‖ = N at *
  simp only [map_sub, sub_apply, inner_sub_left, inner_sub_right] at *
  linarith

/-- The same estimate with the errors only on the left. -/
theorem IsOptimalitySystem.error_sq_le (h : IsOptimalitySystem a B C f z β K u₀ ⊤ u y p)
    (hh : IsOptimalitySystem a B C f z β Kh u₀ Vh uh yh ph) (hα : 0 < α) (hβ : 0 < β)
    (hcoer : ∀ v ∈ Vh, α * ‖v‖ ^ 2 ≤ a v v) (hys : ys ∈ Vh) (hps : ps ∈ Vh)
    (hs : ∀ v ∈ Vh, a ys v = f v + B u v) (ha : ∀ v ∈ Vh, a v ps = ⟪C ys - z, C v⟫_ℝ)
    (hδ0 : 0 ≤ δ) (hδ : ∀ w, |B w (p - ps)| ≤ δ * ‖w‖) {v wh : U} (hv : v ∈ K) (hwh : wh ∈ Kh) :
    β * ‖u - uh‖ ^ 2 + ‖C (ys - yh)‖ ^ 2 ≤ 2 * ((β * ⟪u - u₀, wh - u⟫_ℝ + B (wh - u) p) +
      (β * ⟪u - u₀, v - uh⟫_ℝ + B (v - uh) p)) + 3 * δ ^ 2 / β +
      (3 * β + (‖B‖ * ‖C‖ / α) ^ 2) * ‖u - wh‖ ^ 2 := by
  have h1 := h.error_le hh hα hcoer hys hps hs ha hδ hv hwh
  have h2 : ‖uh - wh‖ ≤ ‖u - uh‖ + ‖u - wh‖ := by
    rw [norm_sub_rev u uh]; exact norm_sub_le_norm_sub_add_norm_sub uh u wh
  rw [abs_of_pos hβ] at h1
  set R := (β * ⟪u - u₀, wh - u⟫_ℝ + B (wh - u) p) + (β * ⟪u - u₀, v - uh⟫_ℝ + B (v - uh) p)
  set x := ‖u - uh‖
  set s := ‖u - wh‖
  set N := ‖C (ys - yh)‖
  set t := ‖B‖ * ‖C‖ / α
  have h3 := mul_le_mul_of_nonneg_left h2 hδ0
  have h4 := young_eps x δ (half_pos hβ)
  have h5 := young_eps s δ hβ
  have h6 := mul_nonneg hβ.le (sq_nonneg (x / 2 - s))
  have h7 := sq_nonneg (N - t * s)
  have h8 : δ ^ 2 / (2 * (β / 2)) = δ ^ 2 / β := by field_simp
  have h9 : δ ^ 2 / (2 * β) = δ ^ 2 / β / 2 := by field_simp
  have h10 : 3 * δ ^ 2 / β = 3 * (δ ^ 2 / β) := by ring
  rw [h8] at h4
  rw [h9] at h5
  rw [h10]
  nlinarith

/-- **Error with the same set of controls**, where only the state and the adjoint state are
discrete. The control and the observed state converge as fast as the adjoint state. -/
theorem IsOptimalitySystem.error_variational (h : IsOptimalitySystem a B C f z β K u₀ ⊤ u y p)
    (hh : IsOptimalitySystem a B C f z β K u₀ Vh uh yh ph) (hα : 0 < α) (hβ : 0 < β)
    (hcoer : ∀ v ∈ Vh, α * ‖v‖ ^ 2 ≤ a v v) (hys : ys ∈ Vh) (hps : ps ∈ Vh)
    (hs : ∀ v ∈ Vh, a ys v = f v + B u v) (ha : ∀ v ∈ Vh, a v ps = ⟪C ys - z, C v⟫_ℝ)
    (hδ0 : 0 ≤ δ) (hδ : ∀ w, |B w (p - ps)| ≤ δ * ‖w‖) :
    ‖u - uh‖ ≤ δ / β ∧ ‖C (ys - yh)‖ ≤ δ / (2 * √β) := by
  have h1 := h.error_le hh hα hcoer hys hps hs ha hδ hh.mem h.mem
  simp only [sub_self, map_zero, inner_zero_right, mul_zero, zero_apply, add_zero, zero_add,
    norm_zero, norm_sub_rev uh u] at h1
  constructor
  · rw [le_div_iff₀ hβ, mul_comm]
    exact mul_le_of_mul_sq_le (norm_nonneg _) hδ0 (by linarith [sq_nonneg ‖C (ys - yh)‖])
  · rw [le_div_iff₀ (by positivity)]
    refine (sq_le_sq₀ (by positivity) hδ0).1 ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt hβ.le]
    nlinarith [sq_nonneg (δ - 2 * β * ‖u - uh‖)]

/-- **Galerkin method for the optimal control**, with the errors of best approximation of the state
and of the adjoint state. -/
theorem control_galerkin_error [CompleteSpace Vh] (h : IsOptimalitySystem a B C f z β K u₀ ⊤ u y p)
    (hh : IsOptimalitySystem a B C f z β K u₀ Vh uh yh ph) (hα : 0 < α) (hβ : 0 < β)
    (hcoer : ∀ v, α * ‖v‖ ^ 2 ≤ a v v) {x q : V} (hx : x ∈ Vh) (hq : q ∈ Vh) :
    ‖u - uh‖ ≤ ‖B‖ * ‖a‖ / (α * β) * (‖p - q‖ + ‖C‖ ^ 2 / α * ‖y - x‖) ∧
      ‖y - yh‖ ≤ ‖a‖ / α * ‖y - x‖ + ‖B‖ / α * ‖u - uh‖ := by
  obtain ⟨S, hS, hSa, -⟩ := exists_solutionOperator a Vh hα fun v _ => hcoer v
  obtain ⟨S', hS', hSa', -⟩ := exists_solutionOperator a.flip Vh hα fun v _ => hcoer v
  set ys := S (f + B u) with hys
  set ps := S' ((innerSL ℝ (C ys - z)).comp C) with hps
  set pg := S' ((innerSL ℝ (C y - z)).comp C) with hpg
  have hs : ∀ v ∈ Vh, a ys v = f v + B u v := fun v hv => by rw [hys, hSa _ v hv, add_apply]
  -- the error of the state, and the two parts of the error of the adjoint state
  have h1 : ‖y - ys‖ ≤ ‖a‖ / α * ‖y - x‖ := cea a (f + B u) Vh hα hcoer
    (fun v => h.state v trivial) (hS _) (fun v hv => hSa _ v hv) x hx
  have h2 : ‖p - pg‖ ≤ ‖a‖ / α * ‖p - q‖ := by
    have := cea a.flip ((innerSL ℝ (C y - z)).comp C) Vh hα hcoer
      (fun v => h.adjoint v trivial) (hS' _) (fun v hv => hSa' _ v hv) q hq
    rwa [ContinuousLinearMap.opNorm_flip] at this
  have h3 : ‖pg - ps‖ ≤ ‖C‖ ^ 2 / α * ‖y - ys‖ := by
    have hmem := Vh.sub_mem (hS' ((innerSL ℝ (C y - z)).comp C))
      (hS' ((innerSL ℝ (C ys - z)).comp C))
    have h4 : a (pg - ps) (pg - ps) = ⟪C (y - ys), C (pg - ps)⟫_ℝ := by
      have h5 : a (pg - ps) pg = ⟪C y - z, C (pg - ps)⟫_ℝ := hSa' _ _ hmem
      have h6 : a (pg - ps) ps = ⟪C ys - z, C (pg - ps)⟫_ℝ := hSa' _ _ hmem
      rw [map_sub (a (pg - ps)), h5, h6, ← inner_sub_left, map_sub C y]; congr 1; abel
    rw [div_mul_eq_mul_div, le_div_iff₀ hα, mul_comm]
    refine mul_le_of_mul_sq_le (norm_nonneg _) (by positivity) ((hcoer _).trans ?_)
    rw [h4]
    refine (real_inner_le_norm _ _).trans ?_
    calc _ ≤ (‖C‖ * ‖y - ys‖) * (‖C‖ * ‖pg - ps‖) := by gcongr <;> exact C.le_opNorm _
      _ = _ := by ring
  have h4 : ‖p - ps‖ ≤ ‖a‖ / α * (‖p - q‖ + ‖C‖ ^ 2 / α * ‖y - x‖) :=
    calc ‖p - ps‖ ≤ ‖p - pg‖ + ‖pg - ps‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ‖a‖ / α * ‖p - q‖ + ‖C‖ ^ 2 / α * (‖a‖ / α * ‖y - x‖) := by
        gcongr; exact h3.trans (by gcongr)
      _ = _ := by ring
  have h5 := (h.error_variational hh hα hβ (fun v _ => hcoer v) (hS _) (hS' _) hs
    (fun v hv => hSa' _ v hv) (δ := ‖B‖ * ‖p - ps‖) (by positivity) fun w => by
      rw [mul_right_comm]; exact B.le_opNorm₂ w _).1
  refine ⟨h5.trans ?_, ?_⟩
  · calc ‖B‖ * ‖p - ps‖ / β
        ≤ ‖B‖ * (‖a‖ / α * (‖p - q‖ + ‖C‖ ^ 2 / α * ‖y - x‖)) / β := by gcongr
      _ = _ := by field_simp
  · refine (norm_sub_le_norm_sub_add_norm_sub y ys yh).trans (add_le_add h1 ?_)
    have hmem := Vh.sub_mem (hS (f + B u)) hh.state_mem
    rw [div_mul_eq_mul_div, le_div_iff₀ hα, mul_comm]
    refine mul_le_of_mul_sq_le (norm_nonneg _) (by positivity) ((hcoer _).trans ?_)
    rw [map_sub a, sub_apply, hs _ hmem, hh.state _ hmem, add_sub_add_left_eq_sub, ← sub_apply,
      ← map_sub]
    exact (Real.le_norm_self _).trans (B.le_opNorm₂ _ _)

end NumericalAnalysis
