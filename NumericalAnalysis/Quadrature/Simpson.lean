/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Quadrature.MidpointTrapezoid

/-!
# Simpson's rule

Vector valued. The third derivative is assumed Lipschitz with constant `M`; for a `C⁴` function `M`
is a bound of the fourth derivative.
-/

@[expose] public section

open Set intervalIntegral MeasureTheory

namespace NumericalAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A function that vanishes at `0`, with derivative bounded by `K t ^ k`, is bounded by
`K / (k + 1) * t ^ (k + 1)`. -/
theorem norm_le_of_norm_deriv_le_pow {g g' : ℝ → E} {h K : ℝ} {k : ℕ}
    (hc : ContinuousOn g (Icc 0 h)) (hg : ∀ t ∈ Ico 0 h, HasDerivAt g (g' t) t) (h0 : g 0 = 0)
    (hK : ∀ t ∈ Ico 0 h, ‖g' t‖ ≤ K * t ^ k) {t : ℝ} (ht : t ∈ Icc 0 h) :
    ‖g t‖ ≤ K / (k + 1) * t ^ (k + 1) := by
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary hc
    (fun s hs => (hg s hs).hasDerivWithinAt) (B := fun t => K / (k + 1) * t ^ (k + 1))
    (B' := fun t => K * t ^ k) (by simp [h0]) (fun s => ?_) hK ht
  have h1 := (hasDerivAt_pow (k + 1) s).const_mul (K / (k + 1))
  convert h1 using 1
  push_cast
  field_simp

/-- **Simpson's rule** on one interval, constant `M / 2880`. -/
theorem norm_integral_sub_simpson_le [CompleteSpace E] {f f₁ f₂ f₃ : ℝ → E} {a b M : ℝ}
    (hab : a ≤ b) (hf : ∀ t ∈ Icc a b, HasDerivAt f (f₁ t) t)
    (hf₁ : ∀ t ∈ Icc a b, HasDerivAt f₁ (f₂ t) t) (hf₂ : ∀ t ∈ Icc a b, HasDerivAt f₂ (f₃ t) t)
    (hM : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ‖f₃ t - f₃ s‖ ≤ M * |t - s|) :
    ‖(∫ t in a..b, f t) - ((b - a) / 6) • (f a + (4 : ℝ) • f ((a + b) / 2) + f b)‖
      ≤ M / 2880 * (b - a) ^ 5 := by
  set c := (a + b) / 2 with hcdef
  set h := (b - a) / 2 with hhdef
  have hh : 0 ≤ h := by simp only [h]; linarith
  have hca : c - h = a := by simp only [c, h]; ring
  have hcb : c + h = b := by simp only [c, h]; ring
  have hp : ∀ t ∈ Icc 0 h, c + t ∈ Icc a b := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hn : ∀ t ∈ Icc 0 h, c - t ∈ Icc a b := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  -- derivatives of `u (c + t)` and `u (c - t)`
  have dp : ∀ {u u' : ℝ → E}, (∀ t ∈ Icc a b, HasDerivAt u (u' t) t) → ∀ t ∈ Icc 0 h,
      HasDerivAt (fun t => u (c + t)) (u' (c + t)) t := fun hu t ht =>
    (hu _ (hp t ht)).comp_const_add c t
  have dn : ∀ {u u' : ℝ → E}, (∀ t ∈ Icc a b, HasDerivAt u (u' t) t) → ∀ t ∈ Icc 0 h,
      HasDerivAt (fun t => u (c - t)) (-u' (c - t)) t := fun hu t ht =>
    (hu _ (hn t ht)).comp_const_sub c t
  have hfc : ContinuousOn f (Icc a b) := fun t ht => (hf t ht).continuousAt.continuousWithinAt
  have hfi : IntervalIntegrable f volume a b := by
    rw [← uIcc_of_le hab] at hfc
    exact hfc.intervalIntegrable
  -- error of the rule on `[c - t, c + t]` and its first two derivatives
  let F : ℝ → E := fun u => ∫ s in a..u, f s
  let g : ℝ → E := fun t =>
    F (c + t) - F (c - t) - (t / 3) • (f (c - t) + (4 : ℝ) • f c + f (c + t))
  let g₁ : ℝ → E := fun t =>
    (2 / 3 : ℝ) • (f (c + t) + f (c - t)) - (4 / 3 : ℝ) • f c - (t / 3) • (f₁ (c + t) - f₁ (c - t))
  let g₂ : ℝ → E := fun t =>
    (1 / 3 : ℝ) • (f₁ (c + t) - f₁ (c - t)) - (t / 3) • (f₂ (c + t) + f₂ (c - t))
  have hthird : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t / 3) (1 / 3) t := fun t =>
    (hasDerivAt_id t).div_const 3
  have dg₂ : ∀ t ∈ Icc 0 h, HasDerivAt g₂ (-((t / 3) • (f₃ (c + t) - f₃ (c - t)))) t := by
    intro t ht
    have h1 := (((dp hf₁ t ht).sub (dn hf₁ t ht)).const_smul (1 / 3 : ℝ)).sub
      ((hthird t).smul ((dp hf₂ t ht).add (dn hf₂ t ht)))
    convert h1 using 1
    simp only [Pi.add_apply]
    module
  have dg₁ : ∀ t ∈ Icc 0 h, HasDerivAt g₁ (g₂ t) t := by
    intro t ht
    have h1 := ((((dp hf t ht).add (dn hf t ht)).const_smul (2 / 3 : ℝ)).sub_const
      ((4 / 3 : ℝ) • f c)).sub ((hthird t).smul ((dp hf₁ t ht).sub (dn hf₁ t ht)))
    convert h1 using 1
    simp only [g₂, Pi.sub_apply]
    module
  have hF : ∀ u ∈ Ioo a b, HasDerivAt F (f u) u := fun u hu =>
    intervalIntegral.integral_hasDerivAt_right
      (hfi.mono_set (uIcc_subset_uIcc left_mem_uIcc
        (by rw [uIcc_of_le hab]; exact Ioo_subset_Icc_self hu)))
      ((hfc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo u hu)
      (hf u (Ioo_subset_Icc_self hu)).continuousAt
  have dg : ∀ t ∈ Ico 0 h, HasDerivAt g (g₁ t) t := by
    intro t ht
    have ht' := Ico_subset_Icc_self ht
    have h1 := (hF (c + t) ⟨by linarith [ht.1, ht.2], by linarith [ht.2]⟩).comp_const_add c t
    have h2 := (hF (c - t) ⟨by linarith [ht.2], by linarith [ht.1, ht.2]⟩).comp_const_sub c t
    have h3 := (h1.sub h2).sub
      ((hthird t).smul (((dn hf t ht').add_const ((4 : ℝ) • f c)).add (dp hf t ht')))
    convert h3 using 1
    simp only [g₁, Pi.add_apply]
    module
  have cp : ContinuousOn (fun t => c + t) (Icc 0 h) := by fun_prop
  have cn : ContinuousOn (fun t => c - t) (Icc 0 h) := by fun_prop
  have cF : ContinuousOn F (Icc a b) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := f)
      (a := a) (b := b) (by rw [uIcc_of_le hab]; exact hfc.integrableOn_Icc)
    rwa [uIcc_of_le hab] at h1
  have cg : ContinuousOn g (Icc 0 h) :=
    ((cF.comp cp hp).sub (cF.comp cn hn)).sub (ContinuousOn.smul (by fun_prop)
      (((hfc.comp cn hn).add continuousOn_const).add (hfc.comp cp hp)))
  -- integrate the bound of the third derivative three times
  have b₂ : ∀ t ∈ Icc 0 h, ‖g₂ t‖ ≤ 2 * M / 3 / ((2 : ℕ) + 1) * t ^ (2 + 1) := fun t ht =>
    norm_le_of_norm_deriv_le_pow (fun s hs => (dg₂ s hs).continuousAt.continuousWithinAt)
      (fun s hs => dg₂ s (Ico_subset_Icc_self hs)) (by simp [g₂]) (fun s hs => by
        have hs' := Ico_subset_Icc_self hs
        have h1 := hM _ (hn s hs') _ (hp s hs')
        rw [show c + s - (c - s) = 2 * s by ring, abs_of_nonneg (by linarith [hs.1])] at h1
        rw [norm_neg, norm_smul, Real.norm_of_nonneg (by linarith [hs.1])]
        calc s / 3 * ‖f₃ (c + s) - f₃ (c - s)‖ ≤ s / 3 * (M * (2 * s)) := by
              gcongr
              linarith [hs.1]
          _ = 2 * M / 3 * s ^ 2 := by ring) ht
  have b₁ : ∀ t ∈ Icc 0 h,
      ‖g₁ t‖ ≤ 2 * M / 3 / ((2 : ℕ) + 1) / ((3 : ℕ) + 1) * t ^ (3 + 1) := fun t ht =>
    norm_le_of_norm_deriv_le_pow (fun s hs => (dg₁ s hs).continuousAt.continuousWithinAt)
      (fun s hs => dg₁ s (Ico_subset_Icc_self hs)) (by simp only [g₁, add_zero, sub_zero]; module)
      (fun s hs => b₂ s (Ico_subset_Icc_self hs)) ht
  have b₀ := norm_le_of_norm_deriv_le_pow cg dg (by simp [g])
    (fun s hs => b₁ s (Ico_subset_Icc_self hs)) (right_mem_Icc.mpr hh)
  have hgh : g h = (∫ t in a..b, f t)
      - ((b - a) / 6) • (f a + (4 : ℝ) • f c + f b) := by
    simp only [g, F, hca, hcb, integral_same, sub_zero]
    rw [show h / 3 = (b - a) / 6 by simp only [h]; ring]
  rw [← hgh]
  refine b₀.trans (le_of_eq ?_)
  simp only [h]
  push_cast
  ring

/-- **Composite Simpson's rule** on `N` intervals of length `h`: order `h ^ 4`, constant
`M / 2880` times the length of the interval. -/
theorem norm_integral_sub_composite_simpson_le [CompleteSpace E] {f f₁ f₂ f₃ : ℝ → E} {a h M : ℝ}
    {N : ℕ} (hh : 0 ≤ h) (hf : ∀ t ∈ Icc a (a + N * h), HasDerivAt f (f₁ t) t)
    (hf₁ : ∀ t ∈ Icc a (a + N * h), HasDerivAt f₁ (f₂ t) t)
    (hf₂ : ∀ t ∈ Icc a (a + N * h), HasDerivAt f₂ (f₃ t) t)
    (hM : ∀ s ∈ Icc a (a + N * h), ∀ t ∈ Icc a (a + N * h), ‖f₃ t - f₃ s‖ ≤ M * |t - s|) :
    ‖(∫ t in a..(a + N * h), f t) - ∑ k ∈ Finset.range N, (h / 6) • (f (a + k * h)
      + (4 : ℝ) • f (a + (k + 1 / 2) * h) + f (a + (k + 1 : ℕ) * h))‖
      ≤ M / 2880 * (N * h) * h ^ 4 := by
  have h1 := norm_integral_sub_composite_le (f := f) (K := M / 2880) (p := 4) (N := N) hh
    (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
    (fun u v => ((v - u) / 6) • (f u + (4 : ℝ) • f ((u + v) / 2) + f v)) (fun k hk => by
      have hk1 : ((k + 1 : ℕ) : ℝ) * h ≤ N * h := by
        gcongr
        exact_mod_cast hk
      have hk0 : 0 ≤ (k : ℝ) * h := by positivity
      have hsub : Icc (a + k * h) (a + (k + 1 : ℕ) * h) ⊆ Icc a (a + N * h) :=
        Icc_subset_Icc (by linarith) (by linarith)
      have h2 := norm_integral_sub_simpson_le (M := M)
        (by push_cast; linarith : a + k * h ≤ a + (k + 1 : ℕ) * h)
        (fun t ht => hf t (hsub ht)) (fun t ht => hf₁ t (hsub ht)) (fun t ht => hf₂ t (hsub ht))
        (fun s hs t ht => hM s (hsub hs) t (hsub ht))
      rw [show a + (k + 1 : ℕ) * h - (a + k * h) = h by push_cast; ring] at h2 ⊢
      exact h2)
  convert h1 using 6 with k hk
  · push_cast; ring
  · push_cast; ring_nf

end NumericalAnalysis
