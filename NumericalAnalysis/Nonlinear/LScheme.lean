/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Variational.LaxMilgram
public import NumericalAnalysis.Variational.PerturbedSaddlePoint

/-!
# The L-scheme and related linearizations

One implicit time step of a degenerate parabolic equation, such as Richards' equation
`∂ₜ b(u) - div (K(b(u)) (∇u + g)) = f`, is the nonlinear problem
`(b(ιu), ιv) + A(ιu)(u, v) = F(ιu)(v)`, where `ι : V → H` is the inclusion of the energy space in
`L²`, `b` is monotone and Lipschitz, and `A`, `F` contain the time step. The L-scheme replaces `b`
at the new iterate with `b` at the old one plus `L` times the increment: every step is linear and
coercive, no derivative is needed, and the iteration converges from any initial guess as soon as
`L ≥ Lb / 2`, for the constant `Lb` of `‖b u - b w‖² ≤ Lb (b u - b w, u - w)`.

The proofs go through one energy estimate, `lScheme_energy`, that serves also the mixed form and the
splitting schemes. The iteration with a variable weight (`weighted_step`) contains the modified
L-scheme, whose rate does not degenerate for small time steps.
-/

@[expose] public section

namespace NumericalAnalysis

open scoped RealInnerProductSpace NNReal
open MeasureTheory

/-! ### Monotone Lipschitz nonlinearities -/

/-- A nondecreasing Lipschitz function is cocoercive. -/
theorem sq_sub_le_of_monotone {β : ℝ → ℝ} {Lb : ℝ≥0} (hm : Monotone β) (hL : LipschitzWith Lb β)
    (s t : ℝ) : (β s - β t) ^ 2 ≤ Lb * ((β s - β t) * (s - t)) := by
  have h : |β s - β t| ≤ Lb * |s - t| := by simpa [Real.dist_eq] using hL.dist_le_mul s t
  have h0 : 0 ≤ (β s - β t) * (s - t) := by
    rcases le_total s t with hst | hst
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (hm hst)) (sub_nonpos.2 hst)
    · exact mul_nonneg (sub_nonneg.2 (hm hst)) (sub_nonneg.2 hst)
  calc (β s - β t) ^ 2 = |β s - β t| * |β s - β t| := by rw [← sq, sq_abs]
    _ ≤ |β s - β t| * (Lb * |s - t|) := by gcongr
    _ = Lb * |(β s - β t) * (s - t)| := by rw [abs_mul]; ring
    _ = _ := by rw [abs_of_nonneg h0]

/-- The same property for the superposition operator on `L²`. -/
theorem norm_sq_compLp_sub_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {β : ℝ → ℝ}
    {Lb : ℝ≥0} (hm : Monotone β) (hL : LipschitzWith Lb β) (h0 : β 0 = 0) (u w : Lp ℝ 2 μ) :
    ‖hL.compLp h0 u - hL.compLp h0 w‖ ^ 2
      ≤ Lb * ⟪hL.compLp h0 u - hL.compLp h0 w, u - w⟫ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def, ← integral_const_mul]
  refine integral_mono_ae (L2.integrable_inner _ _) ((L2.integrable_inner _ _).const_mul _) ?_
  filter_upwards [hL.coeFn_compLp h0 u, hL.coeFn_compLp h0 w,
    Lp.coeFn_sub (hL.compLp h0 u) (hL.compLp h0 w), Lp.coeFn_sub u w] with x h1 h2 h3 h4
  simp only [h3, h4, Pi.sub_apply, h1, h2, Function.comp_apply, RCLike.inner_apply,
    conj_trivial]
  have := sq_sub_le_of_monotone hm hL (u x) (w x)
  nlinarith

/-- The variation of a flux `K(s) G` with a Lipschitz `K` and a bounded field `G`: this is the
constant `κ` of `lScheme_step` for Richards' equation, with `G = ∇u₀ + g` at the solution. -/
theorem abs_integral_flux_le {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : ℝ → ℝ} {LK : ℝ≥0}
    (hK : LipschitzWith LK K) {M : ℝ} (hM : 0 ≤ M) {G : Ω → E} (hG : ∀ᵐ x ∂μ, ‖G x‖ ≤ M)
    (s t : Lp ℝ 2 μ) (v : Lp E 2 μ) :
    |∫ x, ⟪(K (s x) - K (t x)) • G x, v x⟫ ∂μ| ≤ LK * M * ‖s - t‖ * ‖v‖ := by
  let f := (Lp.memLp (s - t)).norm.toLp
  let h := (Lp.memLp v).norm.toLp
  have hf : ‖f‖ = ‖s - t‖ := by
    rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable _), Lp.norm_def]
  have hh : ‖h‖ = ‖v‖ := by
    rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable _), Lp.norm_def]
  rw [← Real.norm_eq_abs]
  calc ‖∫ x, ⟪(K (s x) - K (t x)) • G x, v x⟫ ∂μ‖
      ≤ ∫ x, LK * M * ⟪f x, h x⟫ ∂μ := by
        refine norm_integral_le_of_norm_le ((L2.integrable_inner f h).const_mul _) ?_
        filter_upwards [hG, (Lp.memLp (s - t)).norm.coeFn_toLp, (Lp.memLp v).norm.coeFn_toLp,
          Lp.coeFn_sub s t] with x hx h1 h2 h3
        have h4 : |K (s x) - K (t x)| ≤ LK * |s x - t x| := by
          simpa [Real.dist_eq] using hK.dist_le_mul (s x) (t x)
        have h5 : ⟪f x, h x⟫ = |s x - t x| * ‖v x‖ := by
          rw [show f x = |s x - t x| from h1.trans (by rw [h3, Pi.sub_apply, Real.norm_eq_abs]),
            show h x = ‖v x‖ from h2]
          simp [mul_comm]
        rw [h5]
        calc ‖⟪(K (s x) - K (t x)) • G x, v x⟫‖ ≤ ‖(K (s x) - K (t x)) • G x‖ * ‖v x‖ :=
              norm_inner_le_norm _ _
          _ ≤ LK * |s x - t x| * M * ‖v x‖ := by
              rw [norm_smul, Real.norm_eq_abs]
              gcongr
          _ = _ := by ring
    _ = LK * M * ⟪f, h⟫ := by rw [integral_const_mul, L2.inner_def]
    _ ≤ LK * M * (‖f‖ * ‖h‖) := by gcongr; exact real_inner_le_norm f h
    _ = _ := by rw [hf, hh, mul_assoc _ ‖s - t‖]

/-! ### The energy estimate -/

section Energy

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The estimate behind the L-scheme: `e`, `e'` are the errors before and after the step, `d` that
of the nonlinear term, `D` the dissipation. -/
theorem lScheme_energy {e e' d : H} {L Lb D : ℝ} (hL : 0 < L) (hLb : 0 < Lb)
    (hd : ‖d‖ ^ 2 ≤ Lb * ⟪d, e⟫) (h : L * ⟪e' - e, e'⟫ + ⟪d, e'⟫ + D ≤ 0) :
    L * ‖e'‖ ^ 2 + 2 * D + (2 / Lb - 1 / L) * ‖d‖ ^ 2 ≤ L * ‖e‖ ^ 2 := by
  have h1 : 0 ≤ L * ‖e' - e‖ ^ 2 + 2 * ⟪d, e' - e⟫ + 1 / L * ‖d‖ ^ 2 := by
    have h2 : ‖L • (e' - e) + d‖ ^ 2 =
        L * (L * ‖e' - e‖ ^ 2 + 2 * ⟪d, e' - e⟫ + 1 / L * ‖d‖ ^ 2) := by
      rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hL.le, real_inner_smul_left,
        real_inner_comm d]
      field_simp
    exact nonneg_of_mul_nonneg_right (h2 ▸ sq_nonneg _) hL
  have h3 : 2 / Lb * ‖d‖ ^ 2 ≤ 2 * ⟪d, e⟫ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hLb]
    linarith
  have h4 : ‖e‖ ^ 2 = ‖e'‖ ^ 2 - 2 * ⟪e' - e, e'⟫ + ‖e' - e‖ ^ 2 := by
    rw [real_inner_comm, ← norm_sub_sq_real, sub_sub_cancel]
  rw [inner_sub_right] at h1
  rw [h4]
  linarith

/-- The factor of the L-scheme with dissipation `D`. -/
noncomputable def lSchemeRate (L D : ℝ) : ℝ := √(L / (L + D))

theorem lSchemeRate_nonneg (L D : ℝ) : 0 ≤ lSchemeRate L D := Real.sqrt_nonneg _

theorem lSchemeRate_lt_one {L D : ℝ} (hL : 0 < L) (hD : 0 < D) : lSchemeRate L D < 1 := by
  rw [lSchemeRate, Real.sqrt_lt' one_pos, one_pow, div_lt_one (by positivity)]
  linarith

theorem le_lSchemeRate_mul {L D x y : ℝ} (hL : 0 < L) (hD : 0 ≤ D) (hy : 0 ≤ y)
    (h : (L + D) * x ^ 2 ≤ L * y ^ 2) : x ≤ lSchemeRate L D * y := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (lSchemeRate_nonneg _ _) hy)
  rw [mul_pow, lSchemeRate, Real.sq_sqrt (by positivity), div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)]
  linarith

/-- A product is absorbed by two squares when the discriminant is nonpositive. -/
theorem two_mul_le_of_sq_le {k p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : k ^ 2 ≤ p * q) (x y : ℝ) :
    2 * (k * x * y) ≤ p * x ^ 2 + q * y ^ 2 := by
  rcases hp.eq_or_lt with rfl | hp
  · have hk : k = 0 := by nlinarith [sq_nonneg k]
    subst hk
    nlinarith [mul_nonneg hq (sq_nonneg y)]
  · refine le_of_mul_le_mul_left ?_ hp
    nlinarith [sq_nonneg (p * x - k * y), mul_nonneg (sub_nonneg.2 h) (sq_nonneg y)]

end Energy

/-! ### The L-scheme -/

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H]

/-- `u` solves the nonlinear problem `(b(ιu), ιv) + A(ιu)(u, v) = F(ιu)(v)`. -/
def IsNonlinearSolution (ι : V →L[ℝ] H) (b : H → H) (A : H → V →L[ℝ] V →L[ℝ] ℝ)
    (F : H → V →L[ℝ] ℝ) (u : V) : Prop :=
  ∀ v, ⟪b (ι u), ι v⟫ + A (ι u) u v = F (ι u) v

/-- `u` is the iterate that follows `w` in the L-scheme. -/
def IsLSchemeStep (ι : V →L[ℝ] H) (b : H → H) (A : H → V →L[ℝ] V →L[ℝ] ℝ)
    (F : H → V →L[ℝ] ℝ) (L : ℝ) (w : H) (u : V) : Prop :=
  ∀ v, L * ⟪ι u - w, ι v⟫ + ⟪b w, ι v⟫ + A w u v = F w v

variable {ι : V →L[ℝ] H} {b : H → H} {A : H → V →L[ℝ] V →L[ℝ] ℝ} {F : H → V →L[ℝ] ℝ}
  {L Lb α κ : ℝ}

/-- The solutions are the fixed points of the L-scheme. -/
theorem isLSchemeStep_self_iff {u : V} :
    IsLSchemeStep ι b A F L (ι u) u ↔ IsNonlinearSolution ι b A F u := by
  simp [IsLSchemeStep, IsNonlinearSolution]

/-- Every step of the L-scheme is a well-posed linear problem. -/
theorem existsUnique_lSchemeStep [CompleteSpace V] (hL : 0 ≤ L) (hα : 0 < α)
    (hA : ∀ w v, α * ‖v‖ ^ 2 ≤ A w v v) (w : H) : ∃! u, IsLSchemeStep ι b A F L w u := by
  let i : H →L[ℝ] H →L[ℝ] ℝ := innerSL ℝ
  have hi : ∀ x y, i x y = ⟪x, y⟫ := fun _ _ => rfl
  let a := L • i.bilinearComp ι ι + A w
  let f := F w + (innerSL ℝ (L • w - b w)).comp ι
  have key : ∀ u, IsLSchemeStep ι b A F L w u ↔ ∀ v, a u v = f v := fun u => by
    refine forall_congr' fun v => ?_
    simp only [hi, a, f, add_apply, smul_apply, ContinuousLinearMap.bilinearComp_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, inner_sub_left, real_inner_smul_left,
      smul_eq_mul]
    constructor <;> intro h <;> linarith
  obtain ⟨u, hu, -, huniq⟩ := lax_milgram a f hα fun v => by
    simp only [hi, a, add_apply, smul_apply, ContinuousLinearMap.bilinearComp_apply,
      real_inner_self_eq_norm_sq, smul_eq_mul]
    linarith [hA w v, mul_nonneg hL (sq_nonneg ‖ι v‖)]
  exact ⟨u, (key u).2 hu, fun z hz => huniq z ((key z).1 hz)⟩

/-- Two steps of the L-scheme, from `w` and from `w₀`. The coefficients enter through `κ`, that
bounds the variation of the flux at `u₀` with that of `b`; `θ` and `ε` balance the terms, and for
coefficients that do not depend on the solution they are `0`. -/
theorem lScheme_step {ε θ : ℝ} {w w₀ : H} {u u₀ : V} (hL : 0 < L) (hLb : 0 < Lb)
    (hb : ∀ s t, ‖b s - b t‖ ^ 2 ≤ Lb * ⟪b s - b t, s - t⟫) (hα : 0 ≤ α)
    (hA : ∀ w v, α * ‖v‖ ^ 2 ≤ A w v v) (hε : 0 ≤ ε) (hθ : 0 ≤ θ) (hκθ : κ ^ 2 ≤ θ * (ε * α))
    (hκ : ∀ v, |(A w u₀ v - F w v) - (A w₀ u₀ v - F w₀ v)| ≤ κ * ‖b w - b w₀‖ * ‖v‖)
    (h₀ : IsLSchemeStep ι b A F L w₀ u₀) (h : IsLSchemeStep ι b A F L w u) :
    L * ‖ι u - ι u₀‖ ^ 2 + (2 - ε) * α * ‖u - u₀‖ ^ 2
      + (2 / Lb - 1 / L - θ) * ‖b w - b w₀‖ ^ 2 ≤ L * ‖w - w₀‖ ^ 2 := by
  have h1 := lScheme_energy (e := w - w₀) (e' := ι u - ι u₀) (d := b w - b w₀)
    (D := A w (u - u₀) (u - u₀)
      + ((A w u₀ (u - u₀) - F w (u - u₀)) - (A w₀ u₀ (u - u₀) - F w₀ (u - u₀)))) hL hLb (hb w w₀) ?_
  · have h2 := (abs_le.1 (hκ (u - u₀))).1
    have h3 := two_mul_le_of_sq_le hθ (mul_nonneg hε hα) hκθ ‖b w - b w₀‖ ‖u - u₀‖
    have h4 := hA w (u - u₀)
    linarith
  · have h2 := h (u - u₀)
    have h3 := h₀ (u - u₀)
    have h4 : A w (u - u₀) (u - u₀) = A w u (u - u₀) - A w u₀ (u - u₀) := by
      rw [map_sub (A w), sub_apply]
    have h5 : ι u - ι u₀ - (w - w₀) = (ι u - w) - (ι u₀ - w₀) := by abel
    rw [h4, h5, ← map_sub, inner_sub_left (ι u - w), inner_sub_left (b w)]
    linarith

/-- **Convergence of the L-scheme**: one step reduces the error in `H` by the factor
`√(L / (L + (2 - ε) α / C²))`, `C` the constant of Poincare's inequality. -/
theorem lScheme_contraction {ε θ C : ℝ} {w w₀ : H} {u u₀ : V} (hL : 0 < L) (hLb : 0 < Lb)
    (hb : ∀ s t, ‖b s - b t‖ ^ 2 ≤ Lb * ⟪b s - b t, s - t⟫) (hα : 0 ≤ α)
    (hA : ∀ w v, α * ‖v‖ ^ 2 ≤ A w v v) (hε : 0 ≤ ε) (hε2 : ε ≤ 2) (hθ : 0 ≤ θ)
    (hκθ : κ ^ 2 ≤ θ * (ε * α))
    (hκ : ∀ v, |(A w u₀ v - F w v) - (A w₀ u₀ v - F w₀ v)| ≤ κ * ‖b w - b w₀‖ * ‖v‖)
    (hLθ : 1 / L + θ ≤ 2 / Lb) (hC : 0 < C) (hι : ∀ v, ‖ι v‖ ≤ C * ‖v‖)
    (h₀ : IsLSchemeStep ι b A F L w₀ u₀) (h : IsLSchemeStep ι b A F L w u) :
    ‖ι u - ι u₀‖ ≤ lSchemeRate L ((2 - ε) * α / C ^ 2) * ‖w - w₀‖ := by
  have hD : 0 ≤ (2 - ε) * α := mul_nonneg (sub_nonneg.2 hε2) hα
  refine le_lSchemeRate_mul hL (by positivity) (norm_nonneg _) ?_
  have h1 := lScheme_step hL hLb hb hα hA hε hθ hκθ hκ h₀ h
  have h2 : 0 ≤ (2 / Lb - 1 / L - θ) * ‖b w - b w₀‖ ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  have h3 : (2 - ε) * α / C ^ 2 * ‖ι u - ι u₀‖ ^ 2 ≤ (2 - ε) * α * ‖u - u₀‖ ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_assoc _ (‖u - u₀‖ ^ 2), ← mul_pow,
      mul_comm ‖u - u₀‖, ← map_sub]
    gcongr
    exact hι _
  linarith

/-- The iterates converge linearly in `H`, from any initial guess. -/
theorem lScheme_norm_sub_le {ε θ C : ℝ} {u₀ : V} (hL : 0 < L) (hLb : 0 < Lb)
    (hb : ∀ s t, ‖b s - b t‖ ^ 2 ≤ Lb * ⟪b s - b t, s - t⟫) (hα : 0 ≤ α)
    (hA : ∀ w v, α * ‖v‖ ^ 2 ≤ A w v v) (hε : 0 ≤ ε) (hε2 : ε ≤ 2) (hθ : 0 ≤ θ)
    (hκθ : κ ^ 2 ≤ θ * (ε * α))
    (hκ : ∀ w v, |(A w u₀ v - F w v) - (A (ι u₀) u₀ v - F (ι u₀) v)| ≤
      κ * ‖b w - b (ι u₀)‖ * ‖v‖)
    (hLθ : 1 / L + θ ≤ 2 / Lb) (hC : 0 < C) (hι : ∀ v, ‖ι v‖ ≤ C * ‖v‖)
    (h₀ : IsNonlinearSolution ι b A F u₀) {u : ℕ → V}
    (h : ∀ n, IsLSchemeStep ι b A F L (ι (u n)) (u (n + 1))) (n : ℕ) :
    ‖ι (u n) - ι u₀‖ ≤ lSchemeRate L ((2 - ε) * α / C ^ 2) ^ n * ‖ι (u 0) - ι u₀‖ :=
  le_geom (u := fun k => ‖ι (u k) - ι u₀‖) (lSchemeRate_nonneg _ _) n fun k _ =>
    lScheme_contraction hL hLb hb hα hA hε hε2 hθ hκθ (hκ _) hLθ hC hι
      (isLSchemeStep_self_iff.2 h₀) (h k)

/-- Convergence in the energy norm follows. -/
theorem lScheme_energy_norm_sub_le {ε θ : ℝ} {w : H} {u u₀ : V} (hL : 0 < L) (hLb : 0 < Lb)
    (hb : ∀ s t, ‖b s - b t‖ ^ 2 ≤ Lb * ⟪b s - b t, s - t⟫) (hα : 0 < α)
    (hA : ∀ w v, α * ‖v‖ ^ 2 ≤ A w v v) (hε : 0 ≤ ε) (hε2 : ε < 2) (hθ : 0 ≤ θ)
    (hκθ : κ ^ 2 ≤ θ * (ε * α))
    (hκ : ∀ v, |(A w u₀ v - F w v) - (A (ι u₀) u₀ v - F (ι u₀) v)| ≤
      κ * ‖b w - b (ι u₀)‖ * ‖v‖)
    (hLθ : 1 / L + θ ≤ 2 / Lb) (h₀ : IsNonlinearSolution ι b A F u₀)
    (h : IsLSchemeStep ι b A F L w u) :
    ‖u - u₀‖ ≤ √(L / ((2 - ε) * α)) * ‖w - ι u₀‖ := by
  have hD : 0 < (2 - ε) * α := mul_pos (by linarith) hα
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, le_div_iff₀ hD]
  have h1 := lScheme_step hL hLb hb hα.le hA hε hθ hκθ hκ (isLSchemeStep_self_iff.2 h₀) h
  have h2 : 0 ≤ (2 / Lb - 1 / L - θ) * ‖b w - b (ι u₀)‖ ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  linarith [mul_nonneg hL.le (sq_nonneg ‖ι u - ι u₀‖)]

/-! ### Well-posedness of the nonlinear problem -/

/-- Uniqueness, when the coefficients vary little with respect to the coercivity. For an implicit
step of length `τ` this bounds `τ`; there is no condition if the coefficients are constant. -/
theorem nonlinear_unique {u u₀ : V} (hLb : 0 < Lb)
    (hb : ∀ s t, ‖b s - b t‖ ^ 2 ≤ Lb * ⟪b s - b t, s - t⟫)
    (hA : ∀ w v, α * ‖v‖ ^ 2 ≤ A w v v) (hκα : κ ^ 2 * Lb < 4 * α)
    (hκ : ∀ w v, |(A w u₀ v - F w v) - (A (ι u₀) u₀ v - F (ι u₀) v)| ≤
      κ * ‖b w - b (ι u₀)‖ * ‖v‖)
    (h₀ : IsNonlinearSolution ι b A F u₀) (h : IsNonlinearSolution ι b A F u) : u = u₀ := by
  -- the dissipation exceeds by `δ ‖v‖²` what is needed to absorb the mixed term
  have hδ : 0 < α - κ ^ 2 * Lb / 4 := by linarith
  have h1 := h (u - u₀)
  have h2 := h₀ (u - u₀)
  have h3 := (abs_le.1 (hκ (ι u) (u - u₀))).1
  have h4 := hA (ι u) (u - u₀)
  have h5 := hb (ι u) (ι u₀)
  rw [map_sub (A (ι u)), sub_apply] at h4
  rw [← map_sub, inner_sub_left] at h5
  have h6 := two_mul_le_of_sq_le (k := κ / 2) (p := 1 / Lb) (q := κ ^ 2 * Lb / 4) (by positivity)
    (by positivity) (by field_simp; norm_num) ‖b (ι u) - b (ι u₀)‖ ‖u - u₀‖
  have h7 : 1 / Lb * ‖b (ι u) - b (ι u₀)‖ ^ 2 ≤
      ⟪b (ι u), ι (u - u₀)⟫ - ⟪b (ι u₀), ι (u - u₀)⟫ := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hLb]
    linarith
  have h8 : (α - κ ^ 2 * Lb / 4) * ‖u - u₀‖ ^ 2 ≤ 0 := by linarith
  have h9 : ‖u - u₀‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right h8 hδ
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
    (le_antisymm h9 (sq_nonneg _))))

/-- **Well-posedness** for coefficients that do not depend on the solution: the L-scheme is a
contraction of `H` and its fixed point is the solution. -/
theorem existsUnique_nonlinear [CompleteSpace V] [CompleteSpace H] {a : V →L[ℝ] V →L[ℝ] ℝ}
    {f : V →L[ℝ] ℝ} (hLb : 0 < Lb)
    (hb : ∀ s t, ‖b s - b t‖ ^ 2 ≤ Lb * ⟪b s - b t, s - t⟫) (hα : 0 < α)
    (ha : ∀ v, α * ‖v‖ ^ 2 ≤ a v v) : ∃! u, ∀ v, ⟪b (ι u), ι v⟫ + a u v = f v := by
  have hstep := existsUnique_lSchemeStep (ι := ι) (b := b) (A := fun _ => a) (F := fun _ => f)
    hLb.le hα (fun _ => ha)
  choose T hT _ using hstep
  have hC : 0 < ‖ι‖ + 1 := by positivity
  have hD : 0 < (2 - 0) * α / (‖ι‖ + 1) ^ 2 := by positivity
  have hcon : ContractingWith (lSchemeRate Lb ((2 - 0) * α / (‖ι‖ + 1) ^ 2)).toNNReal
      fun w => ι (T w) := by
    refine ⟨by simpa using lSchemeRate_lt_one hLb hD, LipschitzWith.of_dist_le_mul fun w w₀ => ?_⟩
    rw [Real.coe_toNNReal _ (lSchemeRate_nonneg _ _), dist_eq_norm, dist_eq_norm]
    refine lScheme_contraction (κ := 0) (θ := 0) hLb hLb hb hα.le (fun _ => ha) le_rfl two_pos.le
      le_rfl (by simp) (by simp) ?_ hC (fun v => (ι.le_opNorm v).trans ?_) (hT w₀) (hT w)
    · rw [add_zero]
      gcongr
      norm_num
    · gcongr
      linarith
  obtain ⟨w, hw⟩ : ∃ w, ι (T w) = w := ⟨_, hcon.fixedPoint_isFixedPt⟩
  have hsol : IsNonlinearSolution ι b (fun _ => a) (fun _ => f) (T w) :=
    isLSchemeStep_self_iff.1 (hw.symm ▸ hT w : IsLSchemeStep ι b _ _ Lb (ι (T w)) (T w))
  exact ⟨T w, hsol, fun z hz => nonlinear_unique (κ := 0) (A := fun _ => a) (F := fun _ => f) hLb hb
    (fun _ => ha) (by simpa using hα) (by simp) hsol hz⟩

/-! ### Variable weights: the modified L-scheme, Picard's and Newton's iterations -/

/-- One step with a weight `W`, an operator that may depend on the old iterate `w`. If `B` is the
secant of `b` between `w` and the solution, `0 ≤ W - B ≤ m` and `m ≤ W`, then the error decreases as
for the L-scheme with constant `m`. -/
theorem weighted_step {a : V →L[ℝ] V →L[ℝ] ℝ} {f : V →L[ℝ] ℝ} {W B : H →L[ℝ] H} {m : ℝ} {w : H}
    {u u₀ : V} (hsymm : ∀ x y, ⟪(W - B) x, y⟫ = ⟪x, (W - B) y⟫) (hB : ∀ x, 0 ≤ ⟪B x, x⟫)
    (hWB : ∀ x, 0 ≤ ⟪(W - B) x, x⟫) (hWBm : ∀ x, ⟪(W - B) x, x⟫ ≤ m * ‖x‖ ^ 2)
    (hWm : ∀ x, m * ‖x‖ ^ 2 ≤ ⟪W x, x⟫) (ha : ∀ v, α * ‖v‖ ^ 2 ≤ a v v)
    (hsec : b w - b (ι u₀) = B (w - ι u₀)) (h₀ : ∀ v, ⟪b (ι u₀), ι v⟫ + a u₀ v = f v)
    (h : ∀ v, ⟪W (ι u - w), ι v⟫ + ⟪b w, ι v⟫ + a u v = f v) :
    m * ‖ι u - ι u₀‖ ^ 2 + 2 * α * ‖u - u₀‖ ^ 2 ≤ m * ‖w - ι u₀‖ ^ 2 := by
  have h1 := h (u - u₀)
  have h2 := h₀ (u - u₀)
  have h3 := ha (u - u₀)
  rw [map_sub a, sub_apply] at h3
  have h4 : ⟪b w, ι (u - u₀)⟫ - ⟪b (ι u₀), ι (u - u₀)⟫ = ⟪B (w - ι u₀), ι (u - u₀)⟫ := by
    rw [← inner_sub_left, hsec]
  have h5 : ι u - w = ι (u - u₀) - (w - ι u₀) := by rw [map_sub]; abel
  rw [← map_sub]
  rw [h5] at h1
  generalize ι (u - u₀) = e' at *
  generalize w - ι u₀ = e at *
  have h6 := hWB (e - e')
  have h7 := (hsymm e e').trans (real_inner_comm _ _)
  have h8 := hWBm e
  have h9 := hWm e'
  have h10 := hB e'
  simp only [map_sub, sub_apply, inner_sub_left, inner_sub_right] at *
  linarith

/-- The weight of the modified L-scheme satisfies the hypotheses of `weighted_step`: `σ` is the
slope of the secant, `s` that of the tangent at the old iterate. -/
theorem modified_weight {s σ m : ℝ} (hσ : 0 ≤ σ) (h : |s - σ| ≤ m / 2) :
    m ≤ max (s + m / 2) m ∧ 0 ≤ max (s + m / 2) m - σ ∧ max (s + m / 2) m - σ ≤ m := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  refine ⟨le_max_right _ _, ?_, ?_⟩
  · linarith [le_max_left (s + m / 2) m]
  · rcases max_cases (s + m / 2) m with ⟨h3, -⟩ | ⟨h3, -⟩ <;> rw [h3] <;> linarith

/-- One step with any nonnegative weight: the error is bounded by the linearization error
`b w - b (ιu₀) - W (w - ιu₀)`. For the derivative of `b` this is Newton's method. -/
theorem norm_sub_le_linearization {a : V →L[ℝ] V →L[ℝ] ℝ} {f : V →L[ℝ] ℝ} {W : H →L[ℝ] H} {C : ℝ}
    {w : H} {u u₀ : V} (hW : ∀ x, 0 ≤ ⟪W x, x⟫) (hα : 0 < α) (ha : ∀ v, α * ‖v‖ ^ 2 ≤ a v v)
    (hC : 0 ≤ C) (hι : ∀ v, ‖ι v‖ ≤ C * ‖v‖) (h₀ : ∀ v, ⟪b (ι u₀), ι v⟫ + a u₀ v = f v)
    (h : ∀ v, ⟪W (ι u - w), ι v⟫ + ⟪b w, ι v⟫ + a u v = f v) :
    ‖u - u₀‖ ≤ C / α * ‖b w - b (ι u₀) - W (w - ι u₀)‖ := by
  have h1 := h (u - u₀)
  have h2 := h₀ (u - u₀)
  have h3 := ha (u - u₀)
  rw [map_sub a, sub_apply] at h3
  have h4 := hW (ι (u - u₀))
  set r := b w - b (ι u₀) - W (w - ι u₀) with hr
  have h5 : ⟪W (ι u - w), ι (u - u₀)⟫ + ⟪b w, ι (u - u₀)⟫ - ⟪b (ι u₀), ι (u - u₀)⟫ =
      ⟪W (ι (u - u₀)), ι (u - u₀)⟫ + ⟪r, ι (u - u₀)⟫ := by
    rw [← inner_add_left, ← inner_sub_left, ← inner_add_left, hr]
    congr 1
    simp only [map_sub]
    abel
  have h6 : α * ‖u - u₀‖ ^ 2 ≤ C * ‖r‖ * ‖u - u₀‖ :=
    calc α * ‖u - u₀‖ ^ 2 ≤ -⟪r, ι (u - u₀)⟫ := by linarith
      _ ≤ ‖r‖ * ‖ι (u - u₀)‖ := (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
      _ ≤ ‖r‖ * (C * ‖u - u₀‖) := by gcongr; exact hι _
      _ = _ := by ring
  rw [div_mul_eq_mul_div, le_div_iff₀ hα, mul_comm]
  exact mul_le_of_mul_sq_le (norm_nonneg _) (by positivity) h6

/-- **Quadratic convergence of Newton's method** for the implicit step, when the linearization error
is quadratic in the energy norm. On a finite element space `γ` contains the constant of an inverse
inequality, and this is the origin of the restriction on the time step. -/
theorem newton_parabolic_step {a : V →L[ℝ] V →L[ℝ] ℝ} {f : V →L[ℝ] ℝ} {W : V → H →L[ℝ] H}
    {C γ : ℝ} {w u u₀ : V} (hW : ∀ x, 0 ≤ ⟪W w x, x⟫) (hα : 0 < α)
    (ha : ∀ v, α * ‖v‖ ^ 2 ≤ a v v) (hC : 0 ≤ C) (hι : ∀ v, ‖ι v‖ ≤ C * ‖v‖)
    (hγ : ‖b (ι w) - b (ι u₀) - W w (ι w - ι u₀)‖ ≤ γ * ‖w - u₀‖ ^ 2)
    (h₀ : ∀ v, ⟪b (ι u₀), ι v⟫ + a u₀ v = f v)
    (h : ∀ v, ⟪W w (ι u - ι w), ι v⟫ + ⟪b (ι w), ι v⟫ + a u v = f v) :
    ‖u - u₀‖ ≤ C * γ / α * ‖w - u₀‖ ^ 2 := by
  refine (norm_sub_le_linearization hW hα ha hC hι h₀ h).trans ?_
  calc C / α * ‖b (ι w) - b (ι u₀) - W w (ι w - ι u₀)‖ ≤ C / α * (γ * ‖w - u₀‖ ^ 2) := by gcongr
    _ = _ := by ring

/-! ### Mixed form -/

/-- **L-scheme for the mixed form**: flux `q` and pressure `p` with
`a(q, v) - c(v, p) = g(v)`, `(b(p), r) + τ c(q, r) = f(r)`. The step is the difference of two
iterations, from `w` to `(q, p)` and from `w₀` to `(q₀, p₀)`; for the latter one takes the solution.
No coercivity of `a` on `V` is needed, only the inf-sup condition of `c`. -/
theorem lScheme_mixed_step {a : V →L[ℝ] V →L[ℝ] ℝ} {c : V →L[ℝ] H →L[ℝ] ℝ} {g : V →L[ℝ] ℝ}
    {f : H →L[ℝ] ℝ} {τ β : ℝ} {w w₀ p p₀ : H} {q q₀ : V} (hL : 0 < L) (hLb : 0 < Lb)
    (hb : ∀ s t, ‖b s - b t‖ ^ 2 ≤ Lb * ⟪b s - b t, s - t⟫) (hLLb : Lb ≤ 2 * L) (hτ : 0 ≤ τ)
    (hsymm : ∀ v z, a v z = a z v) (hpos : ∀ v, 0 ≤ a v v) (ha : 0 < ‖a‖) (hβ : 0 ≤ β)
    (hc : ∀ r, β * ‖r‖ ≤ ‖c.flip r‖)
    (h₀q : ∀ v, a q₀ v - c v p₀ = g v)
    (h₀p : ∀ r, L * ⟪p₀ - w₀, r⟫ + ⟪b w₀, r⟫ + τ * c q₀ r = f r)
    (hq : ∀ v, a q v - c v p = g v)
    (hp : ∀ r, L * ⟪p - w, r⟫ + ⟪b w, r⟫ + τ * c q r = f r) :
    ‖p - p₀‖ ≤ lSchemeRate L (2 * τ * β ^ 2 / ‖a‖) * ‖w - w₀‖ ∧
      2 * τ * a (q - q₀) (q - q₀) ≤ L * ‖w - w₀‖ ^ 2 := by
  have hflux : ∀ v, a (q - q₀) v = c v (p - p₀) := fun v => by
    rw [map_sub a, sub_apply, map_sub]
    linarith [hq v, h₀q v]
  have h1 := lScheme_energy (e := w - w₀) (e' := p - p₀) (d := b w - b w₀)
    (D := τ * a (q - q₀) (q - q₀)) hL hLb (hb w w₀) <| by
      have h2 := hp (p - p₀)
      have h3 := h₀p (p - p₀)
      have h5 : p - p₀ - (w - w₀) = (p - w) - (p₀ - w₀) := by abel
      rw [hflux, map_sub c, sub_apply, h5, inner_sub_left (p - w), inner_sub_left (b w)]
      linarith
  have h2 : 0 ≤ (2 / Lb - 1 / L) * ‖b w - b w₀‖ ^ 2 := by
    refine mul_nonneg (sub_nonneg.2 ?_) (sq_nonneg _)
    rw [div_le_div_iff₀ hL hLb]
    linarith
  have h3 : β ^ 2 * ‖p - p₀‖ ^ 2 ≤ ‖a‖ * a (q - q₀) (q - q₀) := by
    refine le_trans ?_ (sq_norm_apply_le a hsymm hpos (q - q₀))
    rw [← mul_pow, show a (q - q₀) = c.flip (p - p₀) from ContinuousLinearMap.ext hflux]
    gcongr
    exact hc _
  refine ⟨le_lSchemeRate_mul hL (by positivity) (norm_nonneg _) ?_, ?_⟩
  · have h4 : 2 * τ * β ^ 2 / ‖a‖ * ‖p - p₀‖ ^ 2 ≤ 2 * (τ * a (q - q₀) (q - q₀)) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ ha]
      nlinarith
    linarith
  · linarith [mul_nonneg hL.le (sq_nonneg ‖p - p₀‖)]

end NumericalAnalysis
