/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Variational.Babuska

/-!
# Saddle point problems: necessary and sufficient conditions, minimization

`K = b.ker` is the kernel of the constraint, `α` the inf-sup constant of `a` on `K × K` and `β` that
of `b`.

## Main results

* `brezzi_inf_sup`: Brezzi's theorem with the inf-sup condition on the kernel.
* `le_of_isSaddlePoint_stable`, `brezzi_iff`: the conditions are necessary.
* `isSaddlePoint_iff_lagrangian`, `exists_isSaddlePoint_iff_minimizer`: for a symmetric positive
  semidefinite `a`, saddle points of the Lagrangian and constrained minimization.
-/

@[expose] public section

open scoped InnerProductSpace

namespace NumericalAnalysis

section Hilbert

variable {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]

/-- **Brezzi's theorem** with the inf-sup condition on the kernel in place of coercivity. -/
theorem brezzi_inf_sup (a : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] Q →L[ℝ] ℝ) (f : V →L[ℝ] ℝ)
    (g : Q →L[ℝ] ℝ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (ha : ∀ v ∈ b.ker, α * ‖v‖ ≤ ‖(a v).comp b.ker.subtypeL‖)
    (ha' : ∀ w ∈ b.ker, (∀ v ∈ b.ker, a v w = 0) → w = 0) (hb : ∀ q, β * ‖q‖ ≤ ‖b.flip q‖) :
    ∃ u p, IsSaddlePoint a b f g u p ∧
      ‖u‖ ≤ 1 / α * ‖f‖ + (1 + ‖a‖ / α) / β * ‖g‖ ∧
      ‖p‖ ≤ (1 + ‖a‖ / α) / β * ‖f‖ + ‖a‖ * (1 + ‖a‖ / α) / β ^ 2 * ‖g‖ ∧
      ∀ u' p', IsSaddlePoint a b f g u' p' → u' = u ∧ p' = p := by
  obtain ⟨hlift, hdual⟩ := inf_sup_solve b hβ hb
  obtain ⟨w, hw, hwn⟩ := hlift g
  have hK : ∀ v, v ∈ b.ker ↔ ∀ q, b v q = 0 := fun v => by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.ext_iff]
    rfl
  have : CompleteSpace b.ker := b.isClosed_ker.completeSpace_coe
  -- the component in the kernel
  obtain ⟨u₀, hu₀a, hu₀n, hu₀u⟩ := babuska (a.bilinearComp b.ker.subtypeL b.ker.subtypeL) hα
    (fun v => ha v v.property)
    (fun w hw => Subtype.ext (ha' w w.property fun v hv => hw ⟨v, hv⟩))
    ((f - a w).comp b.ker.subtypeL)
  have hu₀n' : ‖(u₀ : V)‖ ≤ (‖f‖ + ‖a‖ * ‖w‖) / α := by
    refine hu₀n.trans ?_
    gcongr
    exact (norm_comp_subtypeL_le _ _).trans ((norm_sub_le _ _).trans (by
      gcongr; exact a.le_opNorm w))
  have hu : ‖(u₀ : V) + w‖ ≤ 1 / α * ‖f‖ + (1 + ‖a‖ / α) / β * ‖g‖ := calc
    ‖(u₀ : V) + w‖ ≤ (‖f‖ + ‖a‖ * ‖w‖) / α + ‖w‖ := (norm_add_le _ _).trans (by gcongr)
    _ = 1 / α * ‖f‖ + (1 + ‖a‖ / α) * ‖w‖ := by ring
    _ ≤ 1 / α * ‖f‖ + (1 + ‖a‖ / α) * (‖g‖ / β) := by gcongr
    _ = _ := by ring
  -- the multiplier
  obtain ⟨p, hp, hpn⟩ := hdual (f - a (u₀ + w)) fun v hv => by
    have h : a u₀ v = f v - a w v := hu₀a ⟨v, (hK v).mpr hv⟩
    simp only [sub_apply, map_add, add_apply, h]
    ring
  have hsol : IsSaddlePoint a b f g (u₀ + w) p :=
    ⟨fun v => by rw [hp, sub_apply]; ring, fun q => by
      rw [map_add, add_apply, (hK u₀).mp u₀.property q, hw, zero_add]⟩
  refine ⟨u₀ + w, p, hsol, hu, ?_, fun u' p' h' => ?_⟩
  · calc ‖p‖ ≤ (‖f‖ + ‖a‖ * ‖(u₀ : V) + w‖) / β :=
          hpn.trans (by gcongr; exact (norm_sub_le _ _).trans (by gcongr; exact a.le_opNorm _))
      _ ≤ (‖f‖ + ‖a‖ * (1 / α * ‖f‖ + (1 + ‖a‖ / α) / β * ‖g‖)) / β := by gcongr
      _ = _ := by field_simp; ring
  · have hd : u' - w ∈ b.ker := (hK _).mpr fun q => by
      rw [map_sub, sub_apply, h'.constraint, hw, sub_self]
    have h1 : (⟨u' - w, hd⟩ : b.ker) = u₀ := hu₀u _ fun v => by
      have h2 := h'.momentum v
      rw [(hK v).mp v.property, add_zero] at h2
      change a (u' - w) v = f v - a w v
      rw [map_sub, sub_apply, h2]
    have h2 : u' = u₀ + w := by rw [← h1]; simp
    refine ⟨h2, sub_eq_zero.mp (norm_eq_zero.mp ?_)⟩
    have h4 : b.flip (p' - p) = 0 := by
      ext v
      have h5 := h'.momentum v
      have h6 := hsol.momentum v
      rw [h2] at h5
      change b v (p' - p) = 0
      rw [map_sub]
      linarith
    have h6 := hb (p' - p)
    rw [h4, norm_zero] at h6
    nlinarith [norm_nonneg (p' - p)]

/-- **The conditions of Brezzi are necessary**, with constants: if the problem with `g = 0` has a
solution for every `f`, and all these solutions satisfy `‖u‖ ≤ C ‖f‖` and `‖p‖ ≤ D ‖f‖`, then `a`
has inf-sup constant `1 / C` on the kernel and `b` has inf-sup constant `1 / D`. -/
theorem le_of_isSaddlePoint_stable (a : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] Q →L[ℝ] ℝ) {C D : ℝ}
    (hD : 0 < D) (hex : ∀ f, ∃ u p, IsSaddlePoint a b f 0 u p)
    (hst : ∀ f u p, IsSaddlePoint a b f 0 u p → ‖u‖ ≤ C * ‖f‖ ∧ ‖p‖ ≤ D * ‖f‖) :
    (∀ q, ‖q‖ ≤ D * ‖b.flip q‖) ∧
    (∀ v ∈ b.ker, ‖v‖ ≤ C * ‖(a v).comp b.ker.subtypeL‖) ∧
    ∀ w ∈ b.ker, (∀ v ∈ b.ker, a v w = 0) → w = 0 := by
  have hK : ∀ v, v ∈ b.ker ↔ ∀ q, b v q = 0 := fun v => by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.ext_iff]
    rfl
  -- `(0, q)` is the solution for `f = b (·, q)`
  have hb : ∀ q, ‖q‖ ≤ D * ‖b.flip q‖ := fun q =>
    (hst (b.flip q) 0 q ⟨fun v => by simp, fun r => by simp⟩).2
  refine ⟨hb, fun v hv => ?_, fun w hw h => ?_⟩
  · -- extend `a v` from the kernel to `V` with the same norm
    obtain ⟨f, hf, hfn⟩ := exists_extension_norm_eq b.ker ((a v).comp b.ker.subtypeL)
    obtain ⟨p, hp, -⟩ := (inf_sup_solve b (β := 1 / D) (by positivity) fun q => by
      rw [one_div, inv_mul_le_iff₀ hD]; exact hb q).2 (f - a v) fun w hw => by
        have h1 : f w = a v w := hf ⟨w, (hK w).mpr hw⟩
        rw [sub_apply, h1, sub_self]
    rw [← hfn]
    refine (hst f v p ⟨fun w => ?_, fun q => (hK v).mp hv q⟩).1
    rw [hp, sub_apply]
    ring
  · obtain ⟨u, p, hup⟩ := hex (innerSL ℝ w)
    have h1 := hup.momentum w
    rw [h u ((hK u).mpr hup.constraint), (hK w).mp hw, add_zero, innerSL_apply_apply] at h1
    exact inner_self_eq_zero.mp h1.symm

/-- The operator `(u, p) ↦ (a (u, ·) + b (·, p), b (u, ·))` of the problem. -/
noncomputable def saddleMap (a : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] Q →L[ℝ] ℝ) :
    V × Q →L[ℝ] (V →L[ℝ] ℝ) × (Q →L[ℝ] ℝ) :=
  (a.coprod b.flip).prod (b.comp (ContinuousLinearMap.fst ℝ V Q))

omit [CompleteSpace V] [CompleteSpace Q] in
theorem saddleMap_eq_iff {a : V →L[ℝ] V →L[ℝ] ℝ} {b : V →L[ℝ] Q →L[ℝ] ℝ} {f : V →L[ℝ] ℝ}
    {g : Q →L[ℝ] ℝ} {u : V} {p : Q} :
    saddleMap a b (u, p) = (f, g) ↔ IsSaddlePoint a b f g u p := by
  rw [Prod.ext_iff, ContinuousLinearMap.ext_iff, ContinuousLinearMap.ext_iff]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.momentum, h.constraint⟩⟩

/-- **The problem is uniquely solvable for all data if and only if** `a` satisfies the inf-sup
condition on the kernel, in both variables, and `b` satisfies the inf-sup condition. -/
theorem brezzi_iff (a : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] Q →L[ℝ] ℝ) :
    (∀ f g, ∃! x : V × Q, IsSaddlePoint a b f g x.1 x.2) ↔
    (∃ α > 0, ∀ v ∈ b.ker, α * ‖v‖ ≤ ‖(a v).comp b.ker.subtypeL‖) ∧
    (∀ w ∈ b.ker, (∀ v ∈ b.ker, a v w = 0) → w = 0) ∧ ∃ β > 0, ∀ q, β * ‖q‖ ≤ ‖b.flip q‖ := by
  constructor
  · intro h
    have hbij : Function.Bijective (saddleMap a b) := by
      refine ⟨fun x y hxy => ?_, fun y => ?_⟩
      · obtain ⟨z, -, hz⟩ := h (saddleMap a b y).1 (saddleMap a b y).2
        exact (hz x (saddleMap_eq_iff.mp hxy)).trans (hz y (saddleMap_eq_iff.mp rfl)).symm
      · obtain ⟨x, hx, -⟩ := h y.1 y.2
        exact ⟨x, saddleMap_eq_iff.mpr hx⟩
    let e := ContinuousLinearEquiv.ofBijective (saddleMap a b)
      (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
    set C : ℝ := ‖(e.symm : (V →L[ℝ] ℝ) × (Q →L[ℝ] ℝ) →L[ℝ] V × Q)‖ + 1
    have hC : 0 < C := by positivity
    have hst : ∀ f u p, IsSaddlePoint a b f 0 u p → ‖u‖ ≤ C * ‖f‖ ∧ ‖p‖ ≤ C * ‖f‖ :=
      fun f u p hup => by
        have h1 : e.symm (f, 0) = (u, p) := by
          rw [ContinuousLinearEquiv.symm_apply_eq]
          exact (saddleMap_eq_iff.mpr hup).symm
        have h2 : ‖(u, p)‖ ≤ C * ‖f‖ := by
          have h3 := (e.symm : (V →L[ℝ] ℝ) × (Q →L[ℝ] ℝ) →L[ℝ] V × Q).le_opNorm (f, 0)
          rw [ContinuousLinearEquiv.coe_coe, h1, Prod.norm_mk f, norm_zero,
            max_eq_left (norm_nonneg f)] at h3
          exact h3.trans (by gcongr; exact le_add_of_nonneg_right zero_le_one)
        exact ⟨(norm_fst_le (u, p)).trans h2, (norm_snd_le (u, p)).trans h2⟩
    obtain ⟨h1, h2, h3⟩ := le_of_isSaddlePoint_stable a b hC
      (fun f => by obtain ⟨x, hx, -⟩ := h f 0; exact ⟨x.1, x.2, hx⟩) hst
    refine ⟨⟨C⁻¹, by positivity, fun v hv => ?_⟩, h3, ⟨C⁻¹, by positivity, fun q => ?_⟩⟩
    · rw [inv_mul_le_iff₀ hC]; exact h2 v hv
    · rw [inv_mul_le_iff₀ hC]; exact h1 q
  · rintro ⟨⟨α, hα, ha⟩, ha', β, hβ, hb⟩ f g
    obtain ⟨u, p, hup, -, -, huniq⟩ := brezzi_inf_sup a b f g hα hβ ha ha' hb
    exact ⟨(u, p), hup, fun x hx => Prod.ext (huniq _ _ hx).1 (huniq _ _ hx).2⟩

end Hilbert

/-! ### Minimization -/

section Minimization

variable {V Q : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Q]
  [NormedSpace ℝ Q]

/-- The energy `a (v, v) / 2 - f v`. -/
noncomputable def energy (a : V →L[ℝ] V →L[ℝ] ℝ) (f : V →L[ℝ] ℝ) (v : V) : ℝ :=
  a v v / 2 - f v

/-- The Lagrangian `a (v, v) / 2 - f v + b (v, q) - g q`. -/
noncomputable def lagrangian (a : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] Q →L[ℝ] ℝ) (f : V →L[ℝ] ℝ)
    (g : Q →L[ℝ] ℝ) (v : V) (q : Q) : ℝ :=
  energy a f v + (b v q - g q)

theorem energy_add (a : V →L[ℝ] V →L[ℝ] ℝ) (hsymm : ∀ v w, a v w = a w v) (f : V →L[ℝ] ℝ)
    (u w : V) : energy a f (u + w) = energy a f u + (a u w - f w) + a w w / 2 := by
  simp only [energy, map_add, add_apply, hsymm w u]
  ring

/-- A nonnegative parabola through the origin has zero slope there. -/
theorem eq_zero_of_forall_le_sq {r s : ℝ} (h : ∀ t : ℝ, 0 ≤ t * r + t ^ 2 * s) : r = 0 := by
  have h1 := h (-r / (2 * (|s| + 1)))
  have h2 : s ≤ |s| := le_abs_self s
  have h3 : 0 ≤ |s| := abs_nonneg s
  have h4 : -r / (2 * (|s| + 1)) * r + (-r / (2 * (|s| + 1))) ^ 2 * s =
      r ^ 2 * (s - 2 * (|s| + 1)) / (2 * (|s| + 1)) ^ 2 := by
    field_simp
    ring
  rw [h4, le_div_iff₀ (by positivity), zero_mul] at h1
  have h5 : r ^ 2 ≤ 0 := by nlinarith [sq_nonneg r]
  exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h5 (sq_nonneg r))

/-- On a subspace, minimization is equivalent to the variational equation. -/
theorem energy_le_iff (a : V →L[ℝ] V →L[ℝ] ℝ) (hsymm : ∀ v w, a v w = a w v)
    (hpos : ∀ v, 0 ≤ a v v) (f : V →L[ℝ] ℝ) (S : Submodule ℝ V) (u : V) :
    (∀ w ∈ S, energy a f u ≤ energy a f (u + w)) ↔ ∀ w ∈ S, a u w = f w := by
  constructor
  · intro h w hw
    refine sub_eq_zero.mp (eq_zero_of_forall_le_sq (s := a w w / 2) fun t => ?_)
    have h1 := h (t • w) (S.smul_mem t hw)
    rw [energy_add a hsymm] at h1
    simp only [map_smul, smul_apply, smul_eq_mul] at h1
    linarith
  · intro h w hw
    rw [energy_add a hsymm, h w hw]
    linarith [hpos w]

/-- **Saddle points of the Lagrangian** are the solutions of the mixed problem. -/
theorem isSaddlePoint_iff_lagrangian (a : V →L[ℝ] V →L[ℝ] ℝ) (hsymm : ∀ v w, a v w = a w v)
    (hpos : ∀ v, 0 ≤ a v v) (b : V →L[ℝ] Q →L[ℝ] ℝ) (f : V →L[ℝ] ℝ) (g : Q →L[ℝ] ℝ) (u : V)
    (p : Q) : IsSaddlePoint a b f g u p ↔
      (∀ q, lagrangian a b f g u q ≤ lagrangian a b f g u p) ∧
      ∀ v, lagrangian a b f g u p ≤ lagrangian a b f g v p := by
  -- in `v` the Lagrangian is the energy with load `f - b (·, p)`
  have hL : ∀ v, lagrangian a b f g v p = energy a (f - b.flip p) v - g p := fun v => by
    simp only [lagrangian, energy, sub_apply, ContinuousLinearMap.flip_apply]
    ring
  have h1 : (∀ v, lagrangian a b f g u p ≤ lagrangian a b f g v p) ↔ ∀ v, a u v + b v p = f v := by
    have h2 := energy_le_iff a hsymm hpos (f - b.flip p) ⊤ u
    simp only [Submodule.mem_top, forall_const, sub_apply, ContinuousLinearMap.flip_apply,
      eq_sub_iff_add_eq] at h2
    rw [← h2]
    simp only [hL, sub_le_sub_iff_right]
    exact ⟨fun h w => h (u + w), fun h v => by simpa using h (v - u)⟩
  have h2 : (∀ q, lagrangian a b f g u q ≤ lagrangian a b f g u p) ↔ ∀ q, b u q = g q := by
    simp only [lagrangian, add_le_add_iff_left]
    constructor
    · intro h q
      refine sub_eq_zero.mp (eq_zero_of_forall_le_sq (s := 0) fun t => ?_)
      have h3 := h (p - t • q)
      simp only [map_sub, map_smul, smul_eq_mul] at h3
      linarith
    · intro h q
      rw [h q, h p, sub_self, sub_self]
  rw [h1, h2]
  exact ⟨fun h => ⟨h.constraint, h.momentum⟩, fun h => ⟨h.2, h.1⟩⟩

/-- **Constrained minimization**: if `b` satisfies the inf-sup condition, `u` minimizes the energy
under the constraint `b (u, ·) = g` if and only if it has a multiplier. -/
theorem exists_isSaddlePoint_iff_minimizer {V Q : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    [CompleteSpace Q] (a : V →L[ℝ] V →L[ℝ] ℝ) (hsymm : ∀ v w, a v w = a w v)
    (hpos : ∀ v, 0 ≤ a v v) (b : V →L[ℝ] Q →L[ℝ] ℝ) {β : ℝ} (hβ : 0 < β)
    (hb : ∀ q, β * ‖q‖ ≤ ‖b.flip q‖) (f : V →L[ℝ] ℝ) (g : Q →L[ℝ] ℝ) (u : V) :
    (∃ p, IsSaddlePoint a b f g u p) ↔
      b u = g ∧ ∀ v, b v = g → energy a f u ≤ energy a f v := by
  constructor
  · rintro ⟨p, hp⟩
    have hu : b u = g := by ext q; exact hp.constraint q
    refine ⟨hu, fun v hv => ?_⟩
    have h := (energy_le_iff a hsymm hpos f b.ker u).mpr (fun w hw => ?_) (v - u) (by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, hv, hu, sub_self])
    · simpa using h
    · have h1 := hp.momentum w
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hw
      rwa [hw, zero_apply, add_zero] at h1
  · rintro ⟨hu, hmin⟩
    have h := (energy_le_iff a hsymm hpos f b.ker u).mp fun w hw => hmin _ (by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hw
      rw [map_add, hw, hu, add_zero])
    obtain ⟨p, hp, -⟩ := (inf_sup_solve b hβ hb).2 (f - a u) fun v hv => by
      rw [sub_apply, h v (by ext q; exact hv q), sub_self]
    exact ⟨p, fun v => by rw [hp, sub_apply]; ring, fun q => by rw [hu]⟩

end Minimization

end NumericalAnalysis
