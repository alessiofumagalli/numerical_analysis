/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Variational.PerturbedSaddlePoint

/-!
# Stabilized saddle point problems

The discrete pair does not satisfy the inf-sup condition, but only the weak one
`β ‖q‖ ≤ ‖b (·, q)‖ + δ c (q, q) ^ (1 / 2)`, where `c` is the stabilization. `a` is coercive on the
whole space with constant `α`; neither `a` nor `c` has to be symmetric.

## Main results

* `weak_inf_sup`: the weak condition from the exact one and an interpolation operator.
* `stabilized_norm_le`: stability.
* `existsUnique_stabilized`: existence and uniqueness in finite dimension.
* `stabilized_galerkin_error`: error estimate.
-/

@[expose] public section

namespace NumericalAnalysis

variable {V Q : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Q]
  [NormedSpace ℝ Q]

/-- **The weak inf-sup condition** on `Vh` and `Qh`, from the inf-sup condition with constant `β` on
the whole space and an operator `Pi` with values in `Vh`, bounded by `C`, whose error is controlled
by a function `s` of the multiplier. -/
theorem weak_inf_sup {b : V →L[ℝ] Q →L[ℝ] ℝ} {Vh : Submodule ℝ V} {Qh : Submodule ℝ Q} {Pi : V → V}
    {β C : ℝ} {s : Q → ℝ} (hC : 0 ≤ C) (hs : ∀ q ∈ Qh, 0 ≤ s q)
    (hb : ∀ q ∈ Qh, β * ‖q‖ ≤ ‖b.flip q‖) (hmem : ∀ v, Pi v ∈ Vh) (hPi : ∀ v, ‖Pi v‖ ≤ C * ‖v‖)
    (herr : ∀ v, ∀ q ∈ Qh, |b (v - Pi v) q| ≤ s q * ‖v‖) :
    ∀ q ∈ Qh, β * ‖q‖ ≤ C * ‖(b.flip q).comp Vh.subtypeL‖ + s q := by
  intro q hq
  have h0 := hs q hq
  refine (hb q hq).trans (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_)
  have h1 : b.flip q v = b (v - Pi v) q + (b.flip q).comp Vh.subtypeL ⟨Pi v, hmem v⟩ := by
    change b v q = b (v - Pi v) q + b (Pi v) q
    rw [← add_apply, ← map_add, sub_add_cancel]
  rw [h1]
  calc _ ≤ ‖b (v - Pi v) q‖ + ‖(b.flip q).comp Vh.subtypeL ⟨Pi v, hmem v⟩‖ := norm_add_le _ _
    _ ≤ s q * ‖v‖ + ‖(b.flip q).comp Vh.subtypeL‖ * (C * ‖v‖) := by
        gcongr
        · exact herr v q hq
        · exact ((b.flip q).comp Vh.subtypeL).le_opNorm_of_le (hPi v)
    _ = _ := by ring

variable {a : V →L[ℝ] V →L[ℝ] ℝ} {b : V →L[ℝ] Q →L[ℝ] ℝ} {c : Q →L[ℝ] Q →L[ℝ] ℝ} {α β δ : ℝ}

/-- The bound `E` of `α ‖u‖ ^ 2 + c (p, p)`, with `F = ‖f‖` and `G = ‖g‖`. -/
noncomputable def stabilizedBound (a : V →L[ℝ] V →L[ℝ] ℝ) (α β δ F G : ℝ) : ℝ :=
  (F + ‖a‖ * G / β) ^ 2 / α + 2 * F * G / β + δ ^ 2 * G ^ 2 / β ^ 2

/-- **Stability of a stabilized problem.** -/
theorem stabilized_norm_le (hα : 0 < α) (hβ : 0 < β) (hδ : 0 ≤ δ)
    (ha : ∀ v, α * ‖v‖ ^ 2 ≤ a v v) (hc : ∀ q, 0 ≤ c q q)
    (hb : ∀ q, β * ‖q‖ ≤ ‖b.flip q‖ + δ * √(c q q)) {f : V →L[ℝ] ℝ} {g : Q →L[ℝ] ℝ} {u : V} {p : Q}
    (h : IsPerturbedSaddlePoint a b c f g u p) :
    α * ‖u‖ ^ 2 + c p p ≤ stabilizedBound a α β δ ‖f‖ ‖g‖ ∧
    ‖u‖ ≤ √(stabilizedBound a α β δ ‖f‖ ‖g‖ / α) ∧
    ‖p‖ ≤ (‖f‖ + ‖a‖ * √(stabilizedBound a α β δ ‖f‖ ‖g‖ / α) +
      δ * √(stabilizedBound a α β δ ‖f‖ ‖g‖)) / β := by
  set t := √(c p p) with ht
  have ht2 : t ^ 2 = c p p := Real.sq_sqrt (hc p)
  have hp : ‖p‖ ≤ (‖f‖ + ‖a‖ * ‖u‖ + δ * t) / β := by
    rw [le_div_iff₀ hβ, mul_comm]
    have h1 : b.flip p = f - a u := by
      ext v
      rw [sub_apply, ← h.momentum v]
      simp
    refine (hb p).trans ?_
    rw [h1]
    gcongr
    exact (norm_sub_le _ _).trans (by gcongr; exact a.le_opNorm u)
  have henergy : α * ‖u‖ ^ 2 + c p p ≤ stabilizedBound a α β δ ‖f‖ ‖g‖ := by
    have h1 : a u u + c p p = f u - g p := by linarith [h.momentum u, h.constraint p]
    have h2 : f u ≤ ‖f‖ * ‖u‖ := (Real.le_norm_self _).trans (f.le_opNorm u)
    have h3 : -g p ≤ ‖g‖ * ((‖f‖ + ‖a‖ * ‖u‖ + δ * t) / β) :=
      ((Real.norm_eq_abs _ ▸ neg_le_abs (g p)).trans (g.le_opNorm p)).trans (by gcongr)
    -- Young's inequality
    have h4 : (‖f‖ + ‖a‖ * ‖g‖ / β) * ‖u‖ ≤
        (‖f‖ + ‖a‖ * ‖g‖ / β) ^ 2 / (2 * α) + α / 2 * ‖u‖ ^ 2 := by
      have := young_eps ‖u‖ (‖f‖ + ‖a‖ * ‖g‖ / β) hα
      linarith
    have h5 : δ * ‖g‖ / β * t ≤ (δ * ‖g‖ / β) ^ 2 / 2 + t ^ 2 / 2 := by
      linarith [sq_nonneg (δ * ‖g‖ / β - t)]
    have h6 : ‖f‖ * ‖u‖ + ‖g‖ * ((‖f‖ + ‖a‖ * ‖u‖ + δ * t) / β) =
        (‖f‖ + ‖a‖ * ‖g‖ / β) * ‖u‖ + ‖f‖ * ‖g‖ / β + δ * ‖g‖ / β * t := by ring
    have h7 : stabilizedBound a α β δ ‖f‖ ‖g‖ = 2 * ((‖f‖ + ‖a‖ * ‖g‖ / β) ^ 2 / (2 * α) +
        ‖f‖ * ‖g‖ / β + (δ * ‖g‖ / β) ^ 2 / 2) := by
      rw [stabilizedBound]; field_simp
    linarith [ha u]
  have hu : ‖u‖ ≤ √(stabilizedBound a α β δ ‖f‖ ‖g‖ / α) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ hα]
    linarith [hc p]
  refine ⟨henergy, hu, hp.trans ?_⟩
  gcongr
  exact Real.sqrt_le_sqrt (by have := sq_nonneg ‖u‖; nlinarith)

/-- **Existence and uniqueness** in finite dimension. -/
theorem existsUnique_stabilized [FiniteDimensional ℝ V] [FiniteDimensional ℝ Q] (hα : 0 < α)
    (hβ : 0 < β) (hδ : 0 ≤ δ) (ha : ∀ v, α * ‖v‖ ^ 2 ≤ a v v) (hc : ∀ q, 0 ≤ c q q)
    (hb : ∀ q, β * ‖q‖ ≤ ‖b.flip q‖ + δ * √(c q q)) (f : V →L[ℝ] ℝ) (g : Q →L[ℝ] ℝ) :
    ∃! x : V × Q, IsPerturbedSaddlePoint a b c f g x.1 x.2 := by
  let M : V × Q →ₗ[ℝ] Module.Dual ℝ V × Module.Dual ℝ Q :=
    (LinearMap.coprod (ContinuousLinearMap.coeLM ℝ ∘ₗ a.toLinearMap)
      (ContinuousLinearMap.coeLM ℝ ∘ₗ b.flip.toLinearMap)).prod
    (LinearMap.coprod (ContinuousLinearMap.coeLM ℝ ∘ₗ b.toLinearMap)
      (-(ContinuousLinearMap.coeLM ℝ ∘ₗ c.toLinearMap)))
  have hM : ∀ (x : V × Q) (f : V →L[ℝ] ℝ) (g : Q →L[ℝ] ℝ),
      M x = (f.toLinearMap, g.toLinearMap) ↔ IsPerturbedSaddlePoint a b c f g x.1 x.2 := by
    intro x f g
    rw [Prod.ext_iff, LinearMap.ext_iff, LinearMap.ext_iff]
    exact ⟨fun h => ⟨h.1, fun q => (sub_eq_add_neg _ _).trans (h.2 q)⟩,
      fun h => ⟨h.momentum, fun q => (sub_eq_add_neg _ _).symm.trans (h.constraint q)⟩⟩
  have hinj : Function.Injective M := (injective_iff_map_eq_zero M).mpr fun x hx => by
    have h1 := (hM x 0 0).mp (by rw [hx]; rfl)
    obtain ⟨-, hu, hp⟩ := stabilized_norm_le hα hβ hδ ha hc hb h1
    have h0 : stabilizedBound a α β δ ‖(0 : V →L[ℝ] ℝ)‖ ‖(0 : Q →L[ℝ] ℝ)‖ = 0 := by
      simp [stabilizedBound]
    rw [h0, zero_div, Real.sqrt_zero] at hu
    rw [h0, zero_div, Real.sqrt_zero, norm_zero] at hp
    simp only [mul_zero, add_zero, zero_div] at hp
    exact Prod.ext (norm_le_zero_iff.mp hu) (norm_le_zero_iff.mp hp)
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    rw [Module.finrank_prod, Module.finrank_prod, Subspace.dual_finrank_eq,
      Subspace.dual_finrank_eq])).mp hinj
  obtain ⟨x, hx⟩ := hsurj (f.toLinearMap, g.toLinearMap)
  exact ⟨x, (hM x f g).mp hx, fun y hy => hinj (((hM y f g).mpr hy).trans hx.symm)⟩

/-- **Error of a stabilized Galerkin method**: `(u, p)` is the exact solution, without
stabilization, and the size of the stabilization at `qh` is a part of the consistency error. -/
theorem stabilized_galerkin_error {Vh : Submodule ℝ V} {Qh : Submodule ℝ Q} (hα : 0 < α)
    (hβ : 0 < β) (hδ : 0 ≤ δ) (ha : ∀ v ∈ Vh, α * ‖v‖ ^ 2 ≤ a v v) (hc : ∀ q ∈ Qh, 0 ≤ c q q)
    (hb : ∀ q ∈ Qh, β * ‖q‖ ≤ ‖(b.flip q).comp Vh.subtypeL‖ + δ * √(c q q)) {u uh : V} {p ph : Q}
    (huh : uh ∈ Vh) (hph : ph ∈ Qh) (h1 : ∀ v ∈ Vh, a (u - uh) v + b v (p - ph) = 0)
    (h2 : ∀ q ∈ Qh, b (u - uh) q + c ph q = 0) {vh : V} (hvh : vh ∈ Vh) {qh : Q} (hqh : qh ∈ Qh) :
    let F := ‖a‖ * ‖u - vh‖ + ‖b‖ * ‖p - qh‖
    let G := ‖b‖ * ‖u - vh‖ + ‖(c qh).comp Qh.subtypeL‖
    let E := stabilizedBound a α β δ F G
    ‖u - uh‖ ≤ ‖u - vh‖ + √(E / α) ∧
    ‖p - ph‖ ≤ ‖p - qh‖ + (F + ‖a‖ * √(E / α) + δ * √E) / β := by
  intro F G E
  let a' := a.bilinearComp Vh.subtypeL Vh.subtypeL
  let b' := b.bilinearComp Vh.subtypeL Qh.subtypeL
  let c' := c.bilinearComp Qh.subtypeL Qh.subtypeL
  let f' : Vh →L[ℝ] ℝ := (a (u - vh) + b.flip (p - qh)).comp Vh.subtypeL
  let g' : Qh →L[ℝ] ℝ := (b (u - vh)).comp Qh.subtypeL + (c qh).comp Qh.subtypeL
  have ha'n : ‖a'‖ ≤ ‖a‖ := norm_bilinearComp_le a Vh.subtypeL (Submodule.norm_subtypeL_le Vh)
  have hf' : ‖f'‖ ≤ F := by
    refine (norm_comp_subtypeL_le Vh _).trans
      ((norm_add_le _ _).trans (add_le_add (a.le_opNorm _) ?_))
    rw [← b.opNorm_flip]
    exact b.flip.le_opNorm _
  have hg' : ‖g'‖ ≤ G := (norm_add_le _ _).trans
    (add_le_add ((norm_comp_subtypeL_le Qh _).trans (b.le_opNorm _)) le_rfl)
  have hsol : IsPerturbedSaddlePoint a' b' c' f' g' ⟨uh - vh, Vh.sub_mem huh hvh⟩
      ⟨ph - qh, Qh.sub_mem hph hqh⟩ := by
    constructor
    · intro v
      have h := h1 v v.property
      change a (uh - vh) v + b v (ph - qh) = a (u - vh) v + b v (p - qh)
      simp only [map_sub, sub_apply] at h ⊢
      linarith
    · intro q
      have h := h2 q q.property
      change b (uh - vh) q - c (ph - qh) q = b (u - vh) q + c qh q
      simp only [map_sub, sub_apply] at h ⊢
      linarith
  obtain ⟨-, hu, hp⟩ := stabilized_norm_le (a := a') (b := b') (c := c') hα hβ hδ
    (fun v => ha v v.property) (fun q => hc q q.property) (fun q => hb q q.property) hsol
  have hE : stabilizedBound a' α β δ ‖f'‖ ‖g'‖ ≤ E := by
    simp only [E, stabilizedBound]
    gcongr
  have hu' : ‖uh - vh‖ ≤ √(E / α) := hu.trans (Real.sqrt_le_sqrt (by gcongr))
  have hp' : ‖ph - qh‖ ≤ (F + ‖a‖ * √(E / α) + δ * √E) / β := by
    refine hp.trans ?_
    gcongr
  constructor
  · rw [← sub_add_sub_cancel u vh uh]
    refine (norm_add_le _ _).trans (by rw [norm_sub_rev vh uh]; gcongr)
  · rw [← sub_add_sub_cancel p qh ph]
    refine (norm_add_le _ _).trans (by rw [norm_sub_rev qh ph]; gcongr)

end NumericalAnalysis
