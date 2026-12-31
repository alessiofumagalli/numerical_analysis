/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Variational.Babuska
public import NumericalAnalysis.Variational.HilbertComplex

/-!
# The mixed formulation of the Hodge Laplacian

Given `V₀ → V₁ → W₂` as in `HilbertComplex`, find `σ`, `u` and `p` harmonic with

* `(σ, τ) = (u, d₀ τ)` for every `τ`;
* `(d₀ σ, v) + (d₁ u, d₁ v) + (p, v) = F v` for every `v`;
* `(u, q) = 0` for every harmonic `q`.

The products are those of the larger spaces, `(σ, τ) = ⟪σ, τ⟫ - ⟪d₀ σ, d₀ τ⟫`; the others have a
closed argument, or are in the last space.

## Main results

* `hodge_inf_sup`: the inf-sup condition, with constant `1 / (2 √7 c²)`, where `c` is the constant
  of Poincare's inequality.
* `existsUnique_hodge`: well-posedness, with `‖(σ, u, p)‖ ≤ 6 c² ‖F‖`.
* `hodge_error`, `hodge_error_projection`: error of the Galerkin method on a subcomplex, with the
  consistency error due to the discrete harmonic forms.
* `hodge_norm_d_sigma_sub_le`: `d₀ σh` is the best approximation of `d₀ σ`.
-/

@[expose] public section

namespace NumericalAnalysis

open scoped RealInnerProductSpace

variable {V₀ V₁ W₂ : Type*} [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀]
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [NormedAddCommGroup W₂] [InnerProductSpace ℝ W₂]
  {d₀ : V₀ →L[ℝ] V₁} {d₁ : V₁ →L[ℝ] W₂} {c : ℝ}

/-- The bilinear form of the three equations together; the last two change sign, and it is
symmetric. -/
noncomputable def hodgeForm (d₀ : V₀ →L[ℝ] V₁) (d₁ : V₁ →L[ℝ] W₂) (σ : V₀) (u p : V₁) (τ : V₀)
    (v q : V₁) : ℝ :=
  ⟪σ, τ⟫ - ⟪d₀ σ, d₀ τ⟫ - ⟪u, d₀ τ⟫ - ⟪d₀ σ, v⟫ - ⟪d₁ u, d₁ v⟫ - ⟪p, v⟫ - ⟪u, q⟫

/-- The mixed formulation of the Hodge Laplacian. -/
structure IsHodgeSolution (d₀ : V₀ →L[ℝ] V₁) (d₁ : V₁ →L[ℝ] W₂) (F : V₁ →L[ℝ] ℝ) (σ : V₀)
    (u p : V₁) : Prop where
  harmonic : p ∈ harmonic d₀ d₁
  eq_sigma : ∀ τ, ⟪σ, τ⟫ - ⟪d₀ σ, d₀ τ⟫ = ⟪u, d₀ τ⟫
  eq_u : ∀ v, ⟪d₀ σ, v⟫ + ⟪d₁ u, d₁ v⟫ + ⟪p, v⟫ = F v
  orthogonal : ∀ q ∈ NumericalAnalysis.harmonic d₀ d₁, ⟪u, q⟫ = 0

theorem isHodgeSolution_iff {F : V₁ →L[ℝ] ℝ} {σ : V₀} {u p : V₁} :
    IsHodgeSolution d₀ d₁ F σ u p ↔ p ∈ harmonic d₀ d₁ ∧
      ∀ τ v, ∀ q ∈ harmonic d₀ d₁, hodgeForm d₀ d₁ σ u p τ v q = -F v := by
  constructor
  · intro h
    refine ⟨h.harmonic, fun τ v q hq => ?_⟩
    rw [hodgeForm]
    linarith [h.eq_sigma τ, h.eq_u v, h.orthogonal q hq]
  · rintro ⟨hp, h⟩
    refine ⟨hp, fun τ => ?_, fun v => ?_, fun q hq => ?_⟩
    · have h1 := h τ 0 0 (zero_mem _)
      simp only [hodgeForm, map_zero, inner_zero_right] at h1
      linarith
    · have h1 := h 0 v 0 (zero_mem _)
      simp only [hodgeForm, map_zero, inner_zero_right] at h1
      linarith
    · have h1 := h 0 0 q hq
      simp only [hodgeForm, map_zero, inner_zero_right] at h1
      linarith

theorem hodgeForm_comm (σ : V₀) (u p : V₁) (τ : V₀) (v q : V₁) :
    hodgeForm d₀ d₁ σ u p τ v q = hodgeForm d₀ d₁ τ v q σ u p := by
  simp only [hodgeForm]
  rw [real_inner_comm σ, real_inner_comm (d₀ σ), real_inner_comm u, real_inner_comm (d₀ σ) v,
    real_inner_comm (d₁ u), real_inner_comm p, real_inner_comm u q]
  ring

/-- **The inf-sup condition for the Hodge Laplacian.** The test functions come from the Hodge
decomposition of `u`. -/
theorem hodge_inf_sup [CompleteSpace V₀] [CompleteSpace V₁] (hdd : ∀ τ, d₁ (d₀ τ) = 0)
    (h₀ : ∀ τ, ‖d₀ τ‖ ≤ ‖τ‖) (hc : 1 ≤ c) (hP₀ : HasPoincare d₀ c) (hP₁ : HasPoincare d₁ c)
    (σ : V₀) (u : V₁) {p : V₁} (hp : p ∈ harmonic d₀ d₁) :
    ∃ τ v, ∃ q ∈ harmonic d₀ d₁,
      (‖σ‖ ^ 2 + ‖u‖ ^ 2 + ‖p‖ ^ 2) / (2 * c ^ 2) ≤ hodgeForm d₀ d₁ σ u p τ v q ∧
      ‖τ‖ ^ 2 + ‖v‖ ^ 2 + ‖q‖ ^ 2 ≤ 7 * (‖σ‖ ^ 2 + ‖u‖ ^ 2 + ‖p‖ ^ 2) := by
  have hc0 : 0 < c := by linarith
  obtain ⟨ρ, hρ, h, hh, t, ht, hu, h1, h2, h3, h4⟩ := hodge_decomposition hdd hc0 hP₀ u
  obtain ⟨hp1, hp2⟩ := mem_harmonic.1 hp
  obtain ⟨hh1, hh2⟩ := mem_harmonic.1 hh
  have hd : d₁ u = d₁ t := by rw [hu, map_add, map_add, hdd, hh1, zero_add, zero_add]
  have hρ' := hP₀ ρ hρ
  have ht' : ‖t‖ ≤ c * ‖d₁ u‖ := hd ▸ hP₁ t ht
  set k : ℝ := (c ^ 2)⁻¹ with hk
  have hk0 : 0 < k := by positivity
  have hkc : k * c ^ 2 = 1 := inv_mul_cancel₀ (by positivity)
  have hk1 : k ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hc)
  have hkρ : k ^ 2 * ‖ρ‖ ^ 2 ≤ k * ‖d₀ ρ‖ ^ 2 := by
    calc k ^ 2 * ‖ρ‖ ^ 2 ≤ k ^ 2 * (c * ‖d₀ ρ‖) ^ 2 := by gcongr
      _ = k * (k * c ^ 2) * ‖d₀ ρ‖ ^ 2 := by ring
      _ = k * ‖d₀ ρ‖ ^ 2 := by rw [hkc, mul_one]
  have hkt : k * ‖t‖ ^ 2 ≤ ‖d₁ u‖ ^ 2 := by
    calc k * ‖t‖ ^ 2 ≤ k * (c * ‖d₁ u‖) ^ 2 := by gcongr
      _ = (k * c ^ 2) * ‖d₁ u‖ ^ 2 := by ring
      _ = ‖d₁ u‖ ^ 2 := by rw [hkc, one_mul]
  refine ⟨σ - k • ρ, -u - d₀ σ - p, p - h, sub_mem hp hh, ?_, ?_⟩
  · have e1 : ⟪u, d₀ ρ⟫ = ‖d₀ ρ‖ ^ 2 := by
      rw [hu, inner_add_left, inner_add_left, real_inner_self_eq_norm_sq, real_inner_comm, h1,
        real_inner_comm, h2]
      ring
    have e2 : ⟪u, h⟫ = ‖h‖ ^ 2 := by
      rw [hu, inner_add_left, inner_add_left, real_inner_self_eq_norm_sq, h1, real_inner_comm, h3]
      ring
    have e3 : ⟪p, d₀ σ⟫ = 0 := by rw [real_inner_comm, hp2]
    -- the product of the larger space is semidefinite
    have e4 := pow_le_pow_left₀ (norm_nonneg _) (h₀ (σ - k • ρ)) 2
    rw [map_sub, map_smul, norm_sub_sq_real, norm_sub_sq_real, inner_smul_right, inner_smul_right,
      norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_of_nonneg hk0.le] at e4
    have e5 : hodgeForm d₀ d₁ σ u p (σ - k • ρ) (-u - d₀ σ - p) (p - h) =
        ‖σ‖ ^ 2 + ‖d₁ u‖ ^ 2 + ‖p‖ ^ 2 + k * ‖d₀ ρ‖ ^ 2 + ‖h‖ ^ 2 -
          k * (⟪σ, ρ⟫ - ⟪d₀ σ, d₀ ρ⟫) := by
      simp only [hodgeForm, map_sub, map_neg, map_smul, inner_sub_right, inner_neg_right,
        inner_smul_right, hdd, hp1, inner_zero_right, e1, e2, e3, hp2, real_inner_self_eq_norm_sq]
      rw [real_inner_comm u (d₀ σ), real_inner_comm u p]
      ring
    have e6 : (‖σ‖ ^ 2 + ‖u‖ ^ 2 + ‖p‖ ^ 2) / (2 * c ^ 2) =
        k * (‖σ‖ ^ 2 + ‖u‖ ^ 2 + ‖p‖ ^ 2) / 2 := by
      rw [hk]
      field_simp
    rw [e5, e6, h4]
    have e7 : ∀ x : ℝ, k * x ^ 2 ≤ x ^ 2 := fun x => mul_le_of_le_one_left (sq_nonneg x) hk1
    linarith [e7 ‖σ‖, e7 ‖p‖, e7 ‖h‖, sq_nonneg ‖d₀ σ‖, mul_nonneg (sq_nonneg k) (sq_nonneg ‖d₀ ρ‖),
      sq_nonneg ‖h‖, sq_nonneg ‖p‖, sq_nonneg ‖d₁ u‖]
  · have f1 : ‖σ - k • ρ‖ ≤ ‖σ‖ + ‖u‖ := by
      refine (norm_sub_le _ _).trans (add_le_add_right ?_ _)
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [norm_smul, mul_pow, Real.norm_of_nonneg hk0.le, h4]
      have := mul_le_of_le_one_left (sq_nonneg ‖d₀ ρ‖) hk1
      linarith [sq_nonneg ‖h‖, sq_nonneg ‖t‖]
    have f2 : ‖-u - d₀ σ - p‖ ≤ ‖u‖ + ‖σ‖ + ‖p‖ := by
      refine (norm_sub_le _ _).trans (add_le_add_left ((norm_sub_le _ _).trans ?_) _)
      rw [norm_neg]
      exact add_le_add_right (h₀ σ) _
    have f3 : ‖p - h‖ ≤ ‖p‖ + ‖u‖ := by
      refine (norm_sub_le _ _).trans (add_le_add_right (le_of_sq_le_sq ?_ (norm_nonneg _)) _)
      rw [h4]
      linarith [sq_nonneg ‖d₀ ρ‖, sq_nonneg ‖t‖]
    have g1 := pow_le_pow_left₀ (norm_nonneg _) f1 2
    have g2 := pow_le_pow_left₀ (norm_nonneg _) f2 2
    have g3 := pow_le_pow_left₀ (norm_nonneg _) f3 2
    nlinarith [sq_nonneg (‖σ‖ - ‖u‖), sq_nonneg (‖σ‖ - ‖p‖), sq_nonneg (‖u‖ - ‖p‖)]

/-- The bilinear form is bounded. -/
theorem abs_hodgeForm_le (h₀ : ∀ τ, ‖d₀ τ‖ ≤ ‖τ‖) (h₁ : ∀ v, ‖d₁ v‖ ≤ ‖v‖) (σ : V₀) (u p : V₁)
    (τ : V₀) (v q : V₁) :
    |hodgeForm d₀ d₁ σ u p τ v q| ≤ (‖σ‖ + ‖u‖ + ‖p‖) * (‖τ‖ + ‖v‖ + ‖q‖) := by
  have e1 : |⟪σ, τ⟫ - ⟪d₀ σ, d₀ τ⟫| ≤ ‖σ‖ * ‖τ‖ := by
    -- Cauchy-Schwarz for a semidefinite product
    let i₀ : V₀ →L[ℝ] V₀ →L[ℝ] ℝ := innerSL ℝ
    let i₁ : V₁ →L[ℝ] V₁ →L[ℝ] ℝ := innerSL ℝ
    let b := i₀ - i₁.bilinearComp d₀ d₀
    have hb : ∀ x y, b x y = ⟪x, y⟫ - ⟪d₀ x, d₀ y⟫ := fun _ _ => rfl
    have hb' : ∀ x, b x x = ‖x‖ ^ 2 - ‖d₀ x‖ ^ 2 := fun x => by
      rw [hb, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    have h2 : ∀ x, 0 ≤ b x x := fun x => by
      rw [hb', sub_nonneg]
      exact pow_le_pow_left₀ (norm_nonneg _) (h₀ x) 2
    have h3 : b σ τ ^ 2 ≤ b σ σ * b τ τ :=
      LinearMap.BilinForm.apply_sq_le_of_symm b.toBilinForm h2
        ⟨fun x y => by
          change b x y = b y x
          rw [hb, hb, real_inner_comm x, real_inner_comm (d₀ x)]⟩ σ τ
    refine abs_le_of_sq_le_sq (h3.trans ?_) (by positivity)
    rw [mul_pow, hb', hb']
    refine mul_le_mul ?_ ?_ (hb' τ ▸ h2 τ) (sq_nonneg _) <;>
      exact sub_le_self _ (sq_nonneg _)
  have e2 : |⟪u, d₀ τ⟫| ≤ ‖u‖ * ‖τ‖ := (abs_real_inner_le_norm _ _).trans (by gcongr; exact h₀ τ)
  have e3 : |⟪d₀ σ, v⟫| ≤ ‖σ‖ * ‖v‖ := (abs_real_inner_le_norm _ _).trans (by gcongr; exact h₀ σ)
  have e4 : |⟪d₁ u, d₁ v⟫| ≤ ‖u‖ * ‖v‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul (h₁ u) (h₁ v) (norm_nonneg _) (norm_nonneg _))
  have e5 := abs_real_inner_le_norm p v
  have e6 := abs_real_inner_le_norm u q
  have e7 : 0 ≤ ‖σ‖ * ‖q‖ + ‖p‖ * ‖τ‖ + ‖p‖ * ‖q‖ := by positivity
  rw [abs_le] at *
  rw [hodgeForm]
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, e4.1, e4.2, e5.1, e5.2, e6.1, e6.2]

/-- **Well-posedness of the mixed Hodge Laplacian**, with an explicit constant. -/
theorem existsUnique_hodge [CompleteSpace V₀] [CompleteSpace V₁] (hdd : ∀ τ, d₁ (d₀ τ) = 0)
    (h₀ : ∀ τ, ‖d₀ τ‖ ≤ ‖τ‖) (hc : 1 ≤ c) (hP₀ : HasPoincare d₀ c) (hP₁ : HasPoincare d₁ c)
    (F : V₁ →L[ℝ] ℝ) :
    ∃ σ u p, IsHodgeSolution d₀ d₁ F σ u p ∧
      ‖σ‖ ^ 2 + ‖u‖ ^ 2 + ‖p‖ ^ 2 ≤ (6 * c ^ 2 * ‖F‖) ^ 2 ∧
      ∀ σ' u' p', IsHodgeSolution d₀ d₁ F σ' u' p' → σ' = σ ∧ u' = u ∧ p' = p := by
  have hc0 : 0 < c := by linarith
  let H := harmonic d₀ d₁
  have hHc : IsClosed (H : Set V₁) := d₁.isClosed_ker.inter d₀.range.isClosed_orthogonal
  have : CompleteSpace H := hHc.completeSpace_coe
  let X := WithLp 2 (V₀ × WithLp 2 (V₁ × H))
  let s : X →L[ℝ] V₀ := WithLp.fstL 2 ℝ _ _
  let r : X →L[ℝ] WithLp 2 (V₁ × H) := WithLp.sndL 2 ℝ _ _
  let w : X →L[ℝ] V₁ := (WithLp.fstL 2 ℝ _ _).comp r
  let z : X →L[ℝ] V₁ := H.subtypeL.comp ((WithLp.sndL 2 ℝ _ _).comp r)
  let i₀ : V₀ →L[ℝ] V₀ →L[ℝ] ℝ := innerSL ℝ
  let i₁ : V₁ →L[ℝ] V₁ →L[ℝ] ℝ := innerSL ℝ
  let i₂ : W₂ →L[ℝ] W₂ →L[ℝ] ℝ := innerSL ℝ
  let a : X →L[ℝ] X →L[ℝ] ℝ := i₀.bilinearComp s s - i₁.bilinearComp (d₀.comp s) (d₀.comp s) -
    i₁.bilinearComp w (d₀.comp s) - i₁.bilinearComp (d₀.comp s) w -
    i₂.bilinearComp (d₁.comp w) (d₁.comp w) - i₁.bilinearComp z w - i₁.bilinearComp w z
  have ha : ∀ x y, a x y = hodgeForm d₀ d₁ (s x) (w x) (z x) (s y) (w y) (z y) := fun _ _ => rfl
  have hz : ∀ x, z x ∈ H := fun x => Subtype.property _
  have hn : ∀ x : X, ‖x‖ ^ 2 = ‖s x‖ ^ 2 + ‖w x‖ ^ 2 + ‖z x‖ ^ 2 := fun x => by
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, add_assoc]
    rfl
  let mk : V₀ → V₁ → H → X := fun τ v q => WithLp.toLp 2 (τ, WithLp.toLp 2 (v, q))
  have hβ : 0 < 1 / (6 * c ^ 2) := by positivity
  have hinf : ∀ x, 1 / (6 * c ^ 2) * ‖x‖ ≤ ‖a x‖ := fun x => by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    have hx0 := norm_pos_iff.2 hx
    obtain ⟨τ, v, q, hq, h1, h2⟩ := hodge_inf_sup hdd h₀ hc hP₀ hP₁ (s x) (w x) (hz x)
    let y := mk τ v ⟨q, hq⟩
    have h3 : ‖x‖ ^ 2 / (2 * c ^ 2) ≤ a x y := by rw [hn]; exact h1
    have h4 : ‖y‖ ≤ 3 * ‖x‖ := by
      refine le_of_sq_le_sq ?_ (by positivity)
      have h5 : ‖y‖ ^ 2 ≤ 7 * ‖x‖ ^ 2 := by rw [hn, hn]; exact h2
      linarith [mul_pow 3 ‖x‖ 2, sq_nonneg ‖x‖]
    have h5 : ‖x‖ ^ 2 / (2 * c ^ 2) ≤ ‖a x‖ * (3 * ‖x‖) :=
      h3.trans ((Real.le_norm_self _).trans (((a x).le_opNorm y).trans (by gcongr)))
    have h6 : ‖x‖ ^ 2 / (2 * c ^ 2) = 1 / (6 * c ^ 2) * ‖x‖ * (3 * ‖x‖) := by
      field_simp
      ring
    rw [h6] at h5
    exact le_of_mul_le_mul_right h5 (by positivity)
  have hsymm : ∀ x y, a x y = a y x := fun x y => by rw [ha, ha, hodgeForm_comm]
  obtain ⟨x, hx, hxn, hxu⟩ := babuska a hβ hinf (fun y hy => by
    have h1 : a y = 0 := by ext x; rw [hsymm, hy]; rfl
    have h2 := hinf y
    rw [h1, norm_zero] at h2
    exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h2 hβ)) (-(F.comp w))
  have hsol : ∀ x : X, (∀ y, a x y = (-(F.comp w)) y) ↔
      IsHodgeSolution d₀ d₁ F (s x) (w x) (z x) := fun x => by
    rw [isHodgeSolution_iff]
    exact ⟨fun h => ⟨hz x, fun τ v q hq => h (mk τ v ⟨q, hq⟩)⟩, fun h y => h.2 _ _ _ (hz y)⟩
  refine ⟨s x, w x, z x, (hsol x).1 hx, ?_, fun σ' u' p' h => ?_⟩
  · rw [← hn]
    refine pow_le_pow_left₀ (norm_nonneg _) (hxn.trans ?_) 2
    have h1 : ‖-(F.comp w)‖ ≤ ‖F‖ := by
      rw [norm_neg]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => ?_
      refine (F.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      have h2 : ‖w y‖ ^ 2 ≤ ‖y‖ ^ 2 := by linarith [hn y, sq_nonneg ‖s y‖, sq_nonneg ‖z y‖]
      exact le_of_sq_le_sq h2 (norm_nonneg _)
    rw [div_div_eq_mul_div, div_one, mul_comm]
    gcongr
  · have h1 := hxu (mk σ' u' ⟨p', h.harmonic⟩) ((hsol _).2 h)
    rw [← h1]
    exact ⟨rfl, rfl, rfl⟩

/-! ### Galerkin method -/

section Discrete

variable {V₀h : Submodule ℝ V₀} {V₁h : Submodule ℝ V₁} {π₀ : V₀ →L[ℝ] V₀} {π : V₁ →L[ℝ] V₁}
  {C μ : ℝ} {F : V₁ →L[ℝ] ℝ} {σ : V₀} {u p : V₁}

/-- **The solution is almost orthogonal to the discrete harmonic forms.** `d₀ ρ` is the exact part
of `u`, and `μ` measures the approximation of the harmonic forms. -/
theorem abs_inner_discrete_harmonic_le [CompleteSpace V₀] [CompleteSpace V₁]
    (hd : ∀ τ ∈ V₀h, d₀ τ ∈ V₁h) (hdd : ∀ τ, d₁ (d₀ τ) = 0) (hC : 0 < C) (hP₀ : HasPoincare d₀ C)
    (hπ : IsCochainProjection d₀ d₁ V₀h V₁h π₀ π) (hμ0 : 0 ≤ μ)
    (hμ : ∀ q ∈ harmonic d₀ d₁, ‖q - π q‖ ≤ μ * ‖q‖) (hu : ∀ q ∈ harmonic d₀ d₁, ⟪u, q⟫ = 0)
    {ρ : V₀} (hρ : ∀ τ, ⟪u - d₀ ρ, d₀ τ⟫ = 0) {w : V₀} (hw : w ∈ V₀h) {r : V₁h}
    (hr : r ∈ harmonic (restrictD d₀ V₀h V₁h hd) (d₁.comp V₁h.subtypeL)) :
    |⟪u, r⟫| ≤ μ * ‖d₀ ρ - d₀ w‖ * ‖r‖ := by
  obtain ⟨s, hs, h1, ⟨ρ', h2⟩, h3⟩ := norm_sub_harmonic_le' hd hdd hC hP₀ hπ hr
  have hs2 := (mem_harmonic.1 hs).2
  have h4 : ‖s‖ ≤ ‖r‖ := le_of_sq_le_sq
    (show ‖s‖ ^ 2 ≤ ‖(r : V₁)‖ ^ 2 by linarith [sq_nonneg ‖(r : V₁) - s‖]) (norm_nonneg _)
  have h5 := ((mem_harmonic_restrict hd).1 hr).2 w hw
  have h6 : ⟪u, r⟫ = ⟪d₀ ρ - d₀ w, (r : V₁) - s⟫ := by
    have e1 := hρ ρ'
    rw [← h2] at e1
    simp only [inner_sub_left, inner_sub_right, hs2, h5, hu s hs] at e1 ⊢
    linarith
  calc |⟪u, r⟫| ≤ ‖d₀ ρ - d₀ w‖ * ‖(r : V₁) - s‖ := h6 ▸ abs_real_inner_le_norm _ _
    _ ≤ ‖d₀ ρ - d₀ w‖ * (μ * ‖r‖) := by
      gcongr
      exact h1.trans ((hμ s hs).trans (by gcongr))
    _ = _ := by ring

/-- **Error of the Galerkin method for the mixed Hodge Laplacian**: distance of the discrete
solution from any `(τ, v, q)` of the discrete spaces. `c` is the constant of the discrete Poincare
inequalities. -/
theorem hodge_error [CompleteSpace V₀] [CompleteSpace V₁] [CompleteSpace V₀h] [CompleteSpace V₁h]
    (hd : ∀ τ ∈ V₀h, d₀ τ ∈ V₁h) (hdd : ∀ τ, d₁ (d₀ τ) = 0) (h₀ : ∀ τ, ‖d₀ τ‖ ≤ ‖τ‖)
    (h₁ : ∀ v, ‖d₁ v‖ ≤ ‖v‖) (hC : 0 < C) (hP₀ : HasPoincare d₀ C) (hc : 1 ≤ c)
    (hP₀h : HasPoincare (restrictD d₀ V₀h V₁h hd) c) (hP₁h : HasPoincare (d₁.comp V₁h.subtypeL) c)
    (hπ : IsCochainProjection d₀ d₁ V₀h V₁h π₀ π) (hμ0 : 0 ≤ μ)
    (hμ : ∀ q ∈ harmonic d₀ d₁, ‖q - π q‖ ≤ μ * ‖q‖) (h : IsHodgeSolution d₀ d₁ F σ u p)
    {σh : V₀h} {uh ph : V₁h} (hh : IsHodgeSolution (restrictD d₀ V₀h V₁h hd)
      (d₁.comp V₁h.subtypeL) (F.comp V₁h.subtypeL) σh uh ph)
    {ρ : V₀} (hρ : ∀ τ, ⟪u - d₀ ρ, d₀ τ⟫ = 0) {w : V₀} (hw : w ∈ V₀h) (τ : V₀h) (v : V₁h)
    {q : V₁h}
    (hq : q ∈ harmonic (restrictD d₀ V₀h V₁h hd) (d₁.comp V₁h.subtypeL)) :
    ‖σh - τ‖ ^ 2 + ‖uh - v‖ ^ 2 + ‖ph - q‖ ^ 2 ≤
      (c ^ 2 * (10 * (‖σ - τ‖ + ‖u - v‖ + ‖p - q‖) + 6 * (μ * ‖d₀ ρ - d₀ w‖))) ^ 2 := by
  obtain ⟨a, b, r, hr, h1, h2⟩ := hodge_inf_sup (d₀ := restrictD d₀ V₀h V₁h hd)
    (d₁ := d₁.comp V₁h.subtypeL) (fun τ => hdd τ) (fun τ => h₀ τ) hc hP₀h hP₁h (σh - τ)
    (uh - v) (sub_mem hh.harmonic hq)
  -- consistency
  have h3 : hodgeForm (restrictD d₀ V₀h V₁h hd) (d₁.comp V₁h.subtypeL) (σh - τ) (uh - v) (ph - q)
      a b r = hodgeForm d₀ d₁ (σ - τ) (u - v) (p - q) a b r + ⟪u, r⟫ := by
    have e1 := (isHodgeSolution_iff.1 hh).2 a b r hr
    change hodgeForm d₀ d₁ σh uh ph a b r = -F b at e1
    change hodgeForm d₀ d₁ (σh - τ) (uh - v) (ph - q) a b r = _
    have e2 := h.eq_sigma a
    have e3 := h.eq_u b
    simp only [hodgeForm, map_sub, inner_sub_left] at e1 ⊢
    linarith
  have h4 := (le_abs_self _).trans (abs_hodgeForm_le h₀ h₁ (σ - τ) (u - v) (p - q) a b r)
  have h5 := (le_abs_self _).trans
    (abs_inner_discrete_harmonic_le hd hdd hC hP₀ hπ hμ0 hμ h.orthogonal hρ hw hr)
  change _ ≤ _ * ‖(r : V₁)‖ at h5
  set E := ‖σ - τ‖ + ‖u - v‖ + ‖p - q‖ with hE
  set D := μ * ‖d₀ ρ - d₀ w‖ with hD
  have hE0 : 0 ≤ E := by positivity
  have hD0 : 0 ≤ D := by positivity
  set X := ‖σh - τ‖ ^ 2 + ‖uh - v‖ ^ 2 + ‖ph - q‖ ^ 2 with hX
  have hX0 : 0 ≤ X := by positivity
  set n := √X
  have hn : n ^ 2 = X := Real.sq_sqrt hX0
  have hn0 : 0 ≤ n := Real.sqrt_nonneg _
  have h6 : ‖(a : V₀)‖ + ‖(b : V₁)‖ + ‖(r : V₁)‖ ≤ 5 * n := by
    refine le_of_sq_le_sq ?_ (by positivity)
    change (‖a‖ + ‖b‖ + ‖r‖) ^ 2 ≤ _
    linarith [mul_pow 5 n 2, sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖a‖ - ‖r‖), sq_nonneg (‖b‖ - ‖r‖)]
  have h7 : ‖(r : V₁)‖ ≤ 3 * n := by
    refine le_of_sq_le_sq ?_ (by positivity)
    change ‖r‖ ^ 2 ≤ _
    linarith [mul_pow 3 n 2, sq_nonneg ‖a‖, sq_nonneg ‖b‖]
  have h8 : n ^ 2 / (2 * c ^ 2) ≤ (5 * E + 3 * D) * n := by
    rw [hn]
    refine h1.trans (h3.le.trans ?_)
    linarith [mul_le_mul_of_nonneg_left h6 hE0, mul_le_mul_of_nonneg_left h7 hD0]
  have hc0 : 0 < c := by linarith
  rw [div_le_iff₀ (by positivity)] at h8
  rw [← hn]
  refine pow_le_pow_left₀ hn0 ?_ 2
  have h9 : 1 * n ^ 2 ≤ c ^ 2 * (10 * E + 6 * D) * n := by linarith
  simpa using mul_le_of_mul_sq_le hn0 (by positivity) h9

/-- **The exact part of the data gives `d₀ σ`.** -/
theorem IsHodgeSolution.inner_d_sigma (hdd : ∀ τ, d₁ (d₀ τ) = 0)
    (h : IsHodgeSolution d₀ d₁ F σ u p) (τ : V₀) : ⟪d₀ σ, d₀ τ⟫ = F (d₀ τ) := by
  rw [← h.eq_u, hdd, inner_zero_right, real_inner_comm (d₀ τ) p, (mem_harmonic.1 h.harmonic).2]
  ring

/-- **`d₀ σh` is the best approximation of `d₀ σ`**, whatever the error on the other terms. -/
theorem hodge_norm_d_sigma_sub_le (hd : ∀ τ ∈ V₀h, d₀ τ ∈ V₁h) (hdd : ∀ τ, d₁ (d₀ τ) = 0)
    (h : IsHodgeSolution d₀ d₁ F σ u p) {σh : V₀h} {uh ph : V₁h}
    (hh : IsHodgeSolution (restrictD d₀ V₀h V₁h hd) (d₁.comp V₁h.subtypeL)
      (F.comp V₁h.subtypeL) σh uh ph) {τ : V₀} (hτ : τ ∈ V₀h) :
    ‖d₀ σ - d₀ σh‖ ≤ ‖d₀ σ - d₀ τ‖ := by
  have h1 : ⟪d₀ σ - d₀ σh, d₀ σh - d₀ τ⟫ = 0 := by
    have h2 := h.inner_d_sigma hdd (σh - τ)
    have h3 : ⟪d₀ σh, d₀ (σh - τ)⟫ = F (d₀ (σh - τ)) :=
      IsHodgeSolution.inner_d_sigma (d₀ := restrictD d₀ V₀h V₁h hd) (d₁ := d₁.comp V₁h.subtypeL)
        (fun τ => hdd τ) hh (σh - ⟨τ, hτ⟩)
    rw [← map_sub d₀ (σh : V₀), inner_sub_left, h2, h3, sub_self]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [← sub_add_sub_cancel (d₀ σ) (d₀ σh) (d₀ τ), norm_add_sq_real, h1]
  linarith [sq_nonneg ‖d₀ σh - d₀ τ‖]

/-- **Stability and convergence with a bounded cochain projection**: the constants depend only on
the constant `c` of Poincare's inequalities and on the bound `M` of the projections. -/
theorem hodge_error_projection [CompleteSpace V₀] [CompleteSpace V₁] [CompleteSpace V₀h]
    [CompleteSpace V₁h] (hd : ∀ τ ∈ V₀h, d₀ τ ∈ V₁h) (hdd : ∀ τ, d₁ (d₀ τ) = 0)
    (h₀ : ∀ τ, ‖d₀ τ‖ ≤ ‖τ‖) (h₁ : ∀ v, ‖d₁ v‖ ≤ ‖v‖) (hc : 1 ≤ c) (hP₀ : HasPoincare d₀ c)
    (hP₁ : HasPoincare d₁ c) (hπ : IsCochainProjection d₀ d₁ V₀h V₁h π₀ π) {M : ℝ} (hM : 1 ≤ M)
    (hM₀ : ‖π₀‖ ≤ M) (hM₁ : ‖π‖ ≤ M) (hμ0 : 0 ≤ μ)
    (hμ : ∀ q ∈ harmonic d₀ d₁, ‖q - π q‖ ≤ μ * ‖q‖) (h : IsHodgeSolution d₀ d₁ F σ u p)
    {σh : V₀h} {uh ph : V₁h} (hh : IsHodgeSolution (restrictD d₀ V₀h V₁h hd)
      (d₁.comp V₁h.subtypeL) (F.comp V₁h.subtypeL) σh uh ph)
    {ρ : V₀} (hρ : ∀ τ, ⟪u - d₀ ρ, d₀ τ⟫ = 0) :
    ‖σ - σh‖ + ‖u - uh‖ + ‖p - ph‖ ≤ (c * M) ^ 2 *
      (21 * (‖σ - π₀ σ‖ + ‖u - π u‖ + ‖p - π p‖) + 12 * (μ * ‖d₀ ρ - π (d₀ ρ)‖)) := by
  have hc0 : 0 < c := by linarith
  have hcM : 1 ≤ c * M := one_le_mul_of_one_le_of_one_le hc hM
  obtain ⟨q, hq, hpq, -⟩ := norm_sub_harmonic_le hd hdd hπ h.harmonic
  have h1 := hodge_error hd hdd h₀ h₁ hc0 hP₀ hcM ((hπ.hasPoincare₀ hd hP₀).mono (by gcongr))
    ((hπ.hasPoincare₁ hP₁).mono (by gcongr)) hπ hμ0 hμ h hh hρ (hπ.mem₀ ρ) ⟨π₀ σ, hπ.mem₀ σ⟩
    ⟨π u, hπ.mem₁ u⟩ hq
  rw [← hπ.comm] at h1
  change ‖(σh : V₀) - π₀ σ‖ ^ 2 + ‖(uh : V₁) - π u‖ ^ 2 + ‖(ph : V₁) - q‖ ^ 2 ≤ ((c * M) ^ 2 *
    (10 * (‖σ - π₀ σ‖ + ‖u - π u‖ + ‖p - q‖) + 6 * (μ * ‖d₀ ρ - π (d₀ ρ)‖))) ^ 2 at h1
  set D := μ * ‖d₀ ρ - π (d₀ ρ)‖
  have hD0 : 0 ≤ D := by positivity
  set x := ‖(σh : V₀) - π₀ σ‖
  set y := ‖(uh : V₁) - π u‖
  set z := ‖(ph : V₁) - q‖
  set E := ‖σ - π₀ σ‖ + ‖u - π u‖ + ‖p - q‖
  have hE0 : 0 ≤ E := by positivity
  have h2 : x + y + z ≤ 2 * ((c * M) ^ 2 * (10 * E + 6 * D)) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow]
    linarith [sq_nonneg (x - y), sq_nonneg (x - z), sq_nonneg (y - z), sq_nonneg x, sq_nonneg y,
      sq_nonneg z]
  have h3 : ‖σ - σh‖ ≤ ‖σ - π₀ σ‖ + x := by
    rw [show x = ‖π₀ σ - σh‖ from norm_sub_rev _ _]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  have h4 : ‖u - uh‖ ≤ ‖u - π u‖ + y := by
    rw [show y = ‖π u - uh‖ from norm_sub_rev _ _]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  have h5 : ‖p - ph‖ ≤ ‖p - q‖ + z := by
    rw [show z = ‖(q : V₁) - ph‖ from norm_sub_rev _ _]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  have h6 : E ≤ (c * M) ^ 2 * E := le_mul_of_one_le_left hE0 (one_le_pow₀ hcM)
  have h7 : E ≤ ‖σ - π₀ σ‖ + ‖u - π u‖ + ‖p - π p‖ := add_le_add_right hpq _
  calc ‖σ - σh‖ + ‖u - uh‖ + ‖p - ph‖ ≤ (c * M) ^ 2 * (21 * E + 12 * D) := by linarith
    _ ≤ _ := by gcongr

end Discrete

end NumericalAnalysis
