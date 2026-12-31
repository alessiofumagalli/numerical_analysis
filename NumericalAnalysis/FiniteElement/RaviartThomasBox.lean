/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import Mathlib

/-!
# The element RT0 on a box

The box `[a, b]` has any dimension `n + 1`. The component `k` of a field of RT0 is affine in `x k`
and does not depend on the other variables; the degrees of freedom are the mean normal components on
the faces.

## Main results

* `existsUnique_boxRT0`: unisolvence.
* `integral_divergence_boxRT0`: the interpolant has the divergence of the field in the mean (the
  commuting property).
* `abs_boxRT0_interp_sub_le`: interpolation error `L h`.
-/

@[expose] public section

open Finset MeasureTheory

namespace NumericalAnalysis

variable {n : ℕ} {a b : Fin (n + 1) → ℝ}

/-- The field of RT0 with component `k` equal to `m k` on the face `x k = a k` and to `p k` on the
face `x k = b k`. -/
noncomputable def boxRT0 (a b m p : Fin (n + 1) → ℝ) (k : Fin (n + 1)) (x : Fin (n + 1) → ℝ) : ℝ :=
  ((b k - x k) * m k + (x k - a k) * p k) / (b k - a k)

/-- **Unisolvence of RT0 on a box.** -/
theorem existsUnique_boxRT0 (hab : ∀ i, a i < b i) (m p : Fin (n + 1) → ℝ) :
    ∃! v : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ, (∀ k, ∃ α β, ∀ x, v k x = α + β * x k) ∧
      ∀ k x, (x k = a k → v k x = m k) ∧ (x k = b k → v k x = p k) := by
  have hd : ∀ k, b k - a k ≠ 0 := fun k => (sub_pos.mpr (hab k)).ne'
  refine ⟨boxRT0 a b m p, ⟨fun k => ⟨(b k * m k - a k * p k) / (b k - a k),
    (p k - m k) / (b k - a k), fun x => by rw [boxRT0]; ring⟩,
    fun k x => ⟨fun h => ?_, fun h => ?_⟩⟩, fun v hv => ?_⟩
  · rw [boxRT0, h]; field_simp [hd k]; ring
  · rw [boxRT0, h]; field_simp [hd k]; ring
  · ext k x
    obtain ⟨α, β, h⟩ := hv.1 k
    have h1 := (hv.2 k a).1 rfl
    have h2 := (hv.2 k b).2 rfl
    rw [h] at h1 h2
    rw [h, boxRT0, eq_div_iff (hd k), ← h1, ← h2]
    ring

/-- Mean of `f` on the section `x k = c` of the box. -/
noncomputable def faceMean (a b : Fin (n + 1) → ℝ) (k : Fin (n + 1)) (c : ℝ)
    (f : (Fin (n + 1) → ℝ) → ℝ) : ℝ :=
  (∫ x in Set.Icc (a ∘ k.succAbove) (b ∘ k.succAbove), f (k.insertNth c x)) /
    ∏ i, (b (k.succAbove i) - a (k.succAbove i))

/-- The interpolant in RT0. -/
noncomputable def boxRT0Interp (a b : Fin (n + 1) → ℝ) (v : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ) :
    Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ :=
  boxRT0 a b (fun k => faceMean a b k (a k) (v k)) fun k => faceMean a b k (b k) (v k)

/-- The derivative of the component `k` in its own direction; the divergence is the sum. -/
theorem hasFDerivAt_boxRT0 (m p : Fin (n + 1) → ℝ) (k : Fin (n + 1)) (x : Fin (n + 1) → ℝ) :
    HasFDerivAt (boxRT0 a b m p k)
      (((p k - m k) / (b k - a k)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) k) x := by
  have h := ((hasFDerivAt_apply (𝕜 := ℝ) k x).const_mul ((p k - m k) / (b k - a k))).const_add
    ((b k * m k - a k * p k) / (b k - a k))
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
  simp only [boxRT0]
  ring

/-- **Commuting property**: the constant divergence of the interpolant, times the volume of the box,
is the integral of the divergence of the field. -/
theorem integral_divergence_boxRT0 (hab : ∀ i, a i < b i)
    {v : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ}
    {v' : Fin (n + 1) → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] ℝ}
    (hc : ∀ i, ContinuousOn (v i) (Set.Icc a b))
    (hd : ∀ x ∈ Set.univ.pi fun i => Set.Ioo (a i) (b i), ∀ i, HasFDerivAt (v i) (v' i x) x)
    (hi : IntegrableOn (fun x => ∑ i, v' i x (Pi.single i 1)) (Set.Icc a b)) (x : Fin (n + 1) → ℝ) :
    (∏ i, (b i - a i)) * ∑ k, fderiv ℝ (boxRT0Interp a b v k) x (Pi.single k 1) =
      ∫ x in Set.Icc a b, ∑ i, v' i x (Pi.single i 1) := by
  rw [integral_divergence_of_hasFDerivAt_off_countable' a b (fun i => (hab i).le) v v' ∅
    Set.countable_empty hc (fun x hx => hd x hx.1) hi, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have h1 : ∏ i, (b (k.succAbove i) - a (k.succAbove i)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ => (sub_pos.mpr (hab _)).ne'
  have h2 : b k - a k ≠ 0 := (sub_pos.mpr (hab k)).ne'
  rw [boxRT0Interp, (hasFDerivAt_boxRT0 _ _ k x).fderiv, Fin.prod_univ_succAbove _ k]
  simp only [smul_apply, ContinuousLinearMap.proj_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
    faceMean]
  field_simp

/-- The mean on a face differs from a value by at most the largest difference. -/
theorem abs_faceMean_sub_le (hab : ∀ i, a i < b i) (k : Fin (n + 1)) {c C r : ℝ}
    (hc : c ∈ Set.Icc (a k) (b k)) {f : (Fin (n + 1) → ℝ) → ℝ} (hf : ContinuousOn f (Set.Icc a b))
    (hC : ∀ y ∈ Set.Icc a b, |f y - r| ≤ C) : |faceMean a b k c f - r| ≤ C := by
  have hins : ∀ y ∈ Set.Icc (a ∘ k.succAbove) (b ∘ k.succAbove), k.insertNth c y ∈ Set.Icc a b :=
    fun y hy => by
      rw [Fin.insertNth_mem_Icc]
      exact ⟨hc, hy⟩
  set P := ∏ i, (b (k.succAbove i) - a (k.succAbove i))
  have hP : 0 < P := prod_pos fun i _ => sub_pos.mpr (hab _)
  have hvol : volume.real (Set.Icc (a ∘ k.succAbove) (b ∘ k.succAbove)) = P := by
    exact Real.volume_Icc_pi_toReal (a := a ∘ k.succAbove) (b := b ∘ k.succAbove)
      fun i => (hab _).le
  have hint : IntegrableOn (fun y => f (k.insertNth c y))
      (Set.Icc (a ∘ k.succAbove) (b ∘ k.succAbove)) :=
    (hf.comp (by fun_prop) hins).integrableOn_compact isCompact_Icc
  have h1 : faceMean a b k c f - r =
      (∫ y in Set.Icc (a ∘ k.succAbove) (b ∘ k.succAbove), (f (k.insertNth c y) - r)) / P := by
    rw [integral_sub hint (integrableOn_const (by simp [isCompact_Icc.measure_lt_top.ne])),
      setIntegral_const, hvol, faceMean, smul_eq_mul, sub_div,
      mul_div_cancel_left₀ _ hP.ne']
  rw [h1, abs_div, abs_of_pos hP, div_le_iff₀ hP, ← hvol, ← Real.norm_eq_abs]
  exact norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top
    fun y hy => hC _ (hins y hy)

/-- **Interpolation error of RT0 on a box**: `L` is a Lipschitz constant of the component `k` in the
maximum norm and `h` bounds the sides. -/
theorem abs_boxRT0_interp_sub_le (hab : ∀ i, a i < b i) {h L : ℝ} (hh : ∀ i, b i - a i ≤ h)
    (hL0 : 0 ≤ L) {v : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ} {k : Fin (n + 1)}
    (hv : ContinuousOn (v k) (Set.Icc a b))
    (hL : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |v k y - v k x| ≤ L * ‖y - x‖)
    {x : Fin (n + 1) → ℝ} (hx : x ∈ Set.Icc a b) : |boxRT0Interp a b v k x - v k x| ≤ L * h := by
  have hd := sub_pos.mpr (hab k)
  have hdiam : ∀ y ∈ Set.Icc a b, |v k y - v k x| ≤ L * h := fun y hy => by
    refine (hL x hx y hy).trans (mul_le_mul_of_nonneg_left ?_ hL0)
    refine (pi_norm_le_iff_of_nonneg (hd.le.trans (hh k))).mpr fun i => ?_
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hy.1 i, hy.2 i, hx.1 i, hx.2 i, hh i]
  have h1 := abs_faceMean_sub_le hab k (Set.left_mem_Icc.mpr (hab k).le) hv hdiam
  have h2 := abs_faceMean_sub_le hab k (Set.right_mem_Icc.mpr (hab k).le) hv hdiam
  set m := faceMean a b k (a k) (v k)
  set p := faceMean a b k (b k) (v k)
  have h3 : boxRT0Interp a b v k x - v k x =
      ((b k - x k) * (m - v k x) + (x k - a k) * (p - v k x)) / (b k - a k) := by
    change ((b k - x k) * m + (x k - a k) * p) / (b k - a k) - v k x = _
    field_simp
    ring
  have h4 := sub_nonneg.mpr (hx.1 k)
  have h5 := sub_nonneg.mpr (hx.2 k)
  rw [h3, abs_div, abs_of_pos hd, div_le_iff₀ hd]
  calc _ ≤ (b k - x k) * (L * h) + (x k - a k) * (L * h) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg h4, abs_of_nonneg h5]
        gcongr
    _ = _ := by ring

end NumericalAnalysis
