/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Variational.Brezzi

/-!
# The stationary Oseen and Navier-Stokes problems, abstract form

`a` is coercive with constant `α`, and `c` is a bounded trilinear form with `c (w; v, v) = 0`. The
problem is `a (u, v) + c (u; u, v) = f v`, on the space of the fields without divergence; the
pressure is recovered with the inf-sup condition. The small data condition is
`κ = ‖c‖ ‖f‖ / α ^ 2 < 1`.

## Main results

* `oseen_existsUnique`, `norm_oseen_sub_le`: the problem linearized at `w`, and its dependence on
  `w`.
* `navierStokes_norm_le`, `navierStokes_unique`, `navierStokes_exists`: bound, uniqueness and
  existence for small data.
* `navierStokes_picard`: convergence of the iteration with Oseen problems.
* `navierStokes_mixed`: velocity and pressure.
* `navierStokes_galerkin_error`: error estimate for small data.
-/

@[expose] public section

namespace NumericalAnalysis

section Kernel

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {a : V →L[ℝ] V →L[ℝ] ℝ}
  {c : V →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ} {f : V →L[ℝ] ℝ} {α : ℝ}

/-- `|c (w; u, v)| ≤ ‖c‖ ‖w‖ ‖u‖ ‖v‖`. -/
theorem abs_trilinear_le (w u v : V) : |c w u v| ≤ ‖c‖ * ‖w‖ * ‖u‖ * ‖v‖ :=
  ((c w).le_opNorm₂ u v).trans (by gcongr; exact c.le_opNorm w)

/-- **The Oseen problem** has exactly one solution, bounded independently of the field `w`. -/
theorem oseen_existsUnique [CompleteSpace V] (hα : 0 < α) (ha : ∀ v, α * ‖v‖ ^ 2 ≤ a v v)
    (hc : ∀ w v, c w v v = 0) (f : V →L[ℝ] ℝ) (w : V) :
    ∃ u, (∀ v, a u v + c w u v = f v) ∧ ‖u‖ ≤ ‖f‖ / α ∧
      ∀ u', (∀ v, a u' v + c w u' v = f v) → u' = u :=
  lax_milgram (a + c w) f hα fun v => by
    rw [add_apply, add_apply, hc, add_zero]
    exact ha v

/-- **Dependence on the linearization point**: `u` and `u'` solve the Oseen problems with fields `w`
and `w'`. -/
theorem norm_oseen_sub_le (hα : 0 < α) (ha : ∀ v, α * ‖v‖ ^ 2 ≤ a v v) (hc : ∀ w v, c w v v = 0)
    {w w' u u' : V} (hu : ∀ v, a u v + c w u v = f v) (hu' : ∀ v, a u' v + c w' u' v = f v)
    (hn : ‖u'‖ ≤ ‖f‖ / α) : ‖u - u'‖ ≤ ‖c‖ * ‖f‖ / α ^ 2 * ‖w - w'‖ := by
  have h1 : a (u - u') (u - u') = -c (w - w') u' (u - u') := by
    have h2 := hu (u - u')
    have h3 := hu' (u - u')
    have h4 := hc w (u - u')
    have h5 : c w (u - u') (u - u') = c w u (u - u') - c w u' (u - u') := by
      rw [map_sub (c w), sub_apply]
    have h6 : c (w - w') u' (u - u') = c w u' (u - u') - c w' u' (u - u') := by
      rw [map_sub c, sub_apply, sub_apply]
    rw [map_sub a, sub_apply]
    linarith
  have h2 : α * ‖u - u'‖ ≤ ‖c‖ * ‖w - w'‖ * ‖u'‖ := by
    refine mul_le_of_mul_sq_le (norm_nonneg _) (by positivity) ((ha _).trans ?_)
    rw [h1]
    exact (neg_le_abs _).trans (abs_trilinear_le _ _ _)
  calc ‖u - u'‖ ≤ ‖c‖ * ‖w - w'‖ * ‖u'‖ / α := by rw [le_div_iff₀ hα, mul_comm]; exact h2
    _ ≤ ‖c‖ * ‖w - w'‖ * (‖f‖ / α) / α := by gcongr
    _ = _ := by field_simp

/-- **A priori bound** for every solution of the Navier-Stokes problem. -/
theorem navierStokes_norm_le (hα : 0 < α) (ha : ∀ v, α * ‖v‖ ^ 2 ≤ a v v)
    (hc : ∀ w v, c w v v = 0) {u : V} (hu : ∀ v, a u v + c u u v = f v) : ‖u‖ ≤ ‖f‖ / α := by
  rw [le_div_iff₀ hα, mul_comm]
  refine mul_le_of_mul_sq_le (norm_nonneg u) (norm_nonneg f) ((ha u).trans ?_)
  have h := hu u
  rw [hc, add_zero] at h
  rw [h]
  exact (Real.le_norm_self _).trans (f.le_opNorm u)

/-- **Uniqueness for small data.** -/
theorem navierStokes_unique (hα : 0 < α) (ha : ∀ v, α * ‖v‖ ^ 2 ≤ a v v)
    (hc : ∀ w v, c w v v = 0) (hsmall : ‖c‖ * ‖f‖ / α ^ 2 < 1) {u u' : V}
    (hu : ∀ v, a u v + c u u v = f v) (hu' : ∀ v, a u' v + c u' u' v = f v) : u = u' := by
  have h := norm_oseen_sub_le hα ha hc hu hu' (navierStokes_norm_le hα ha hc hu')
  have h1 : ‖u - u'‖ ≤ 0 := by nlinarith [norm_nonneg (u - u')]
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h1)

/-- **Existence and uniqueness for small data.** -/
theorem navierStokes_exists [CompleteSpace V] (hα : 0 < α) (ha : ∀ v, α * ‖v‖ ^ 2 ≤ a v v)
    (hc : ∀ w v, c w v v = 0) (hsmall : ‖c‖ * ‖f‖ / α ^ 2 < 1) :
    ∃! u, ∀ v, a u v + c u u v = f v := by
  choose T hT hTn _ using oseen_existsUnique hα ha hc f
  have hcontr : ContractingWith ⟨‖c‖ * ‖f‖ / α ^ 2, by positivity⟩ T :=
    ⟨hsmall, LipschitzWith.of_dist_le_mul fun w w' => by
      rw [dist_eq_norm, dist_eq_norm]
      exact norm_oseen_sub_le hα ha hc (hT w) (hT w') (hTn w')⟩
  have hfix : T hcontr.fixedPoint = hcontr.fixedPoint := hcontr.fixedPoint_isFixedPt
  have hsol : ∀ v, a hcontr.fixedPoint v + c hcontr.fixedPoint hcontr.fixedPoint v = f v := by
    have h := hT hcontr.fixedPoint
    rwa [hfix] at h
  exact ⟨_, hsol, fun u hu => navierStokes_unique hα ha hc hsmall hu hsol⟩

/-- **Picard's iteration** `a (u (k + 1), v) + c (u k; u (k + 1), v) = f v` converges linearly from
any initial field. -/
theorem navierStokes_picard (hα : 0 < α) (ha : ∀ v, α * ‖v‖ ^ 2 ≤ a v v) (hc : ∀ w v, c w v v = 0)
    {u : V} (hu : ∀ v, a u v + c u u v = f v) {U : ℕ → V}
    (hU : ∀ k v, a (U (k + 1)) v + c (U k) (U (k + 1)) v = f v) (k : ℕ) :
    ‖U k - u‖ ≤ (‖c‖ * ‖f‖ / α ^ 2) ^ k * ‖U 0 - u‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc _ ≤ ‖c‖ * ‖f‖ / α ^ 2 * ‖U k - u‖ :=
          norm_oseen_sub_le hα ha hc (hU k) hu (navierStokes_norm_le hα ha hc hu)
      _ ≤ ‖c‖ * ‖f‖ / α ^ 2 * ((‖c‖ * ‖f‖ / α ^ 2) ^ k * ‖U 0 - u‖) := by gcongr
      _ = _ := by ring

/-- **Galerkin error for small data.** `Vh` is the discrete kernel, `R` bounds the term with the
pressure, which is absent if the discrete fields have no divergence. -/
theorem navierStokes_galerkin_error (hα : 0 < α) (ha : ∀ v, α * ‖v‖ ^ 2 ≤ a v v)
    (hsmall : ‖c‖ * ‖f‖ / α ^ 2 < 1) {Vh : Submodule ℝ V}
    (hc : ∀ w ∈ Vh, ∀ v ∈ Vh, c w v v = 0) {u uh vh : V} {R : ℝ} (hR : 0 ≤ R)
    (hu : ∀ v ∈ Vh, |a u v + c u u v - f v| ≤ R * ‖v‖) (hun : ‖u‖ ≤ ‖f‖ / α) (huh : uh ∈ Vh)
    (hh : ∀ v ∈ Vh, a uh v + c uh uh v = f v) (hvh : vh ∈ Vh) :
    ‖u - uh‖ ≤ (1 + (‖a‖ / α + 2 * (‖c‖ * ‖f‖ / α ^ 2)) / (1 - ‖c‖ * ‖f‖ / α ^ 2)) * ‖u - vh‖ +
      R / (α * (1 - ‖c‖ * ‖f‖ / α ^ 2)) := by
  set κ := ‖c‖ * ‖f‖ / α ^ 2 with hκ
  have huhn : ‖uh‖ ≤ ‖f‖ / α := by
    rw [le_div_iff₀ hα, mul_comm]
    refine mul_le_of_mul_sq_le (norm_nonneg uh) (norm_nonneg f) ((ha uh).trans ?_)
    have h := hh uh huh
    rw [hc uh huh uh huh, add_zero] at h
    rw [h]
    exact (Real.le_norm_self _).trans (f.le_opNorm uh)
  have hd : uh - vh ∈ Vh := Vh.sub_mem huh hvh
  set d := uh - vh with hddef
  set e := u - vh with hedef
  -- the error equation
  have h1 : a d d = a e d + (c e u d - c d u d + c uh e d) - (a u d + c u u d - f d) := by
    have h2 := hh d hd
    have h3 := hc uh huh d hd
    have e1 : a d d = a uh d - a vh d := by rw [hddef, map_sub a, sub_apply]
    have e2 : a e d = a u d - a vh d := by rw [hedef, map_sub a, sub_apply]
    have e3 : c e u d - c d u d = c u u d - c uh u d := by
      rw [hedef, hddef, map_sub c, map_sub c, sub_apply, sub_apply, sub_apply, sub_apply]
      ring
    have e4 : c uh e d = c uh u d - c uh vh d := by rw [hedef, map_sub (c uh), sub_apply]
    have e5 : c uh d d = c uh uh d - c uh vh d := by
      conv_lhs => rw [hddef, map_sub (c uh), sub_apply, ← hddef]
    linarith
  have h2 : α * ‖d‖ ≤ (‖a‖ + 2 * (‖c‖ * (‖f‖ / α))) * ‖e‖ + ‖c‖ * (‖f‖ / α) * ‖d‖ + R := by
    refine mul_le_of_mul_sq_le (norm_nonneg _) (by positivity) ((ha d).trans ?_)
    have b1 : a e d ≤ ‖a‖ * ‖e‖ * ‖d‖ := (Real.le_norm_self _).trans (a.le_opNorm₂ e d)
    have b2 : c e u d ≤ ‖c‖ * ‖e‖ * (‖f‖ / α) * ‖d‖ :=
      (le_abs_self _).trans ((abs_trilinear_le _ _ _).trans (by gcongr))
    have b3 : -c d u d ≤ ‖c‖ * ‖d‖ * (‖f‖ / α) * ‖d‖ :=
      (neg_le_abs _).trans ((abs_trilinear_le _ _ _).trans (by gcongr))
    have b4 : c uh e d ≤ ‖c‖ * (‖f‖ / α) * ‖e‖ * ‖d‖ :=
      (le_abs_self _).trans ((abs_trilinear_le _ _ _).trans (by gcongr))
    have b5 := (neg_le_abs _).trans (hu d hd)
    rw [h1]
    linarith
  have h3 : (1 - κ) * ‖d‖ ≤ (‖a‖ / α + 2 * κ) * ‖e‖ + R / α := by
    have h4 : ‖d‖ ≤ ((‖a‖ + 2 * (‖c‖ * (‖f‖ / α))) * ‖e‖ + ‖c‖ * (‖f‖ / α) * ‖d‖ + R) / α := by
      rw [le_div_iff₀ hα, mul_comm]; exact h2
    have h5 : ((‖a‖ + 2 * (‖c‖ * (‖f‖ / α))) * ‖e‖ + ‖c‖ * (‖f‖ / α) * ‖d‖ + R) / α =
        (‖a‖ / α + 2 * κ) * ‖e‖ + κ * ‖d‖ + R / α := by
      rw [hκ]; field_simp
    linarith
  have h6 : 0 < 1 - κ := sub_pos.mpr hsmall
  have h7 : ‖d‖ ≤ ((‖a‖ / α + 2 * κ) * ‖e‖ + R / α) / (1 - κ) := by
    rw [le_div_iff₀ h6, mul_comm]; exact h3
  calc ‖u - uh‖ = ‖e - d‖ := by rw [hedef, hddef, sub_sub_sub_cancel_right]
    _ ≤ ‖e‖ + ((‖a‖ / α + 2 * κ) * ‖e‖ + R / α) / (1 - κ) := (norm_sub_le _ _).trans (by gcongr)
    _ = _ := by field_simp; ring

end Kernel

/-- **Velocity and pressure** of the Navier-Stokes problem for small data: `b` satisfies the inf-sup
condition with constant `β`, and `a`, `c` have the properties above on the kernel of `b`. -/
theorem navierStokes_mixed {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    {a : V →L[ℝ] V →L[ℝ] ℝ} {b : V →L[ℝ] Q →L[ℝ] ℝ} {c : V →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ}
    {f : V →L[ℝ] ℝ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hb : ∀ q, β * ‖q‖ ≤ ‖b.flip q‖)
    (ha : ∀ v ∈ b.ker, α * ‖v‖ ^ 2 ≤ a v v) (hc : ∀ w ∈ b.ker, ∀ v ∈ b.ker, c w v v = 0)
    (hsmall : ‖c‖ * ‖f‖ / α ^ 2 < 1) :
    ∃! x : V × Q, (∀ v, a x.1 v + c x.1 x.1 v + b v x.2 = f v) ∧ ∀ q, b x.1 q = 0 := by
  have : CompleteSpace b.ker := b.isClosed_ker.completeSpace_coe
  let i := b.ker.subtypeL
  have hi : ‖i‖ ≤ 1 := Submodule.norm_subtypeL_le _
  let c' : b.ker →L[ℝ] b.ker →L[ℝ] b.ker →L[ℝ] ℝ := LinearMap.mkContinuous
    { toFun := fun w => (c w).bilinearComp i i
      map_add' := fun w w' => by ext u v; simp
      map_smul' := fun r w => by ext u v; simp } ‖c‖ fun w =>
    (norm_bilinearComp_le (c w) i hi).trans (c.le_opNorm w)
  have hc'n : ‖c'‖ ≤ ‖c‖ := LinearMap.mkContinuous_norm_le _ (norm_nonneg c) _
  have hf'n : ‖f.comp i‖ ≤ ‖f‖ := norm_comp_subtypeL_le _ f
  obtain ⟨u, hu, huniq⟩ := navierStokes_exists (a := a.bilinearComp i i) (c := c')
    (f := f.comp i) hα (fun v => ha v v.property) (fun w v => hc w w.property v v.property)
    (lt_of_le_of_lt (by gcongr) hsmall)
  obtain ⟨p, hp, -⟩ := (inf_sup_solve b hβ hb).2 (f - a u - c u u) fun v hv => by
    have h : a u v + c u u v = f v := hu ⟨v, mem_ker_iff_forall.mpr hv⟩
    rw [sub_apply, sub_apply, ← h]
    ring
  refine ⟨(u, p), ⟨fun v => ?_, fun q => mem_ker_iff_forall.mp u.property q⟩, ?_⟩
  · simp only [hp, sub_apply]
    ring
  · rintro ⟨u', p'⟩ ⟨h1, h2⟩
    have hu' : (⟨u', mem_ker_iff_forall.mpr h2⟩ : b.ker) = u := huniq _ fun v => by
      have h := h1 v
      rwa [mem_ker_iff_forall.mp v.property, add_zero] at h
    have hu'' : u' = u := congrArg Subtype.val hu'
    subst hu''
    refine Prod.ext rfl (sub_eq_zero.mp (norm_le_zero_iff.mp ?_))
    have h3 : b.flip (p' - p) = 0 := by
      ext v
      have h4 := h1 v
      have h5 := hp v
      simp only [sub_apply] at h4 h5
      change b v (p' - p) = 0
      rw [map_sub]
      linarith
    have h4 := hb (p' - p)
    rw [h3, norm_zero] at h4
    exact nonpos_of_mul_nonpos_right h4 hβ

end NumericalAnalysis
