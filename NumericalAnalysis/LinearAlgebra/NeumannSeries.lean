/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import Mathlib

/-!
# Neumann series and spectral radius

Stated in normed rings / Banach algebras, so that matrices with an induced norm and bounded
operators on a Banach space are both covered.
-/

@[expose] public section

open Filter Topology

namespace NumericalAnalysis

section Ring

variable {R : Type*} [NormedRing R] [NormOneClass R] [CompleteSpace R]

/-- Lower bound for the inverse of `1 - a`, constant `1 / (1 + ‖a‖)`. -/
theorem le_norm_inverse_one_sub {a : R} (ha : ‖a‖ < 1) :
    1 / (1 + ‖a‖) ≤ ‖Ring.inverse (1 - a)‖ := by
  have hu : (1 - a) * Ring.inverse (1 - a) = 1 :=
    Ring.mul_inverse_cancel _ (isUnit_one_sub_of_norm_lt_one ha)
  rw [div_le_iff₀ (by positivity)]
  calc (1 : ℝ) = ‖(1 - a) * Ring.inverse (1 - a)‖ := by rw [hu, norm_one]
    _ ≤ ‖1 - a‖ * ‖Ring.inverse (1 - a)‖ := norm_mul_le _ _
    _ ≤ (1 + ‖a‖) * ‖Ring.inverse (1 - a)‖ := by
        gcongr
        simpa using norm_sub_le (1 : R) a
    _ = ‖Ring.inverse (1 - a)‖ * (1 + ‖a‖) := mul_comm _ _

/-- Upper bound for the inverse of `1 - a`, constant `1 / (1 - ‖a‖)`. -/
theorem norm_inverse_one_sub_le {a : R} (ha : ‖a‖ < 1) :
    ‖Ring.inverse (1 - a)‖ ≤ 1 / (1 - ‖a‖) := by
  -- the inverse solves `z = 1 + a z`
  have hz : Ring.inverse (1 - a) = 1 + a * Ring.inverse (1 - a) := by
    simpa using NormedRing.inverse_one_sub_nth_order' 1 ha
  have h : ‖Ring.inverse (1 - a)‖ ≤ 1 + ‖a‖ * ‖Ring.inverse (1 - a)‖ := calc
    ‖Ring.inverse (1 - a)‖ = ‖1 + a * Ring.inverse (1 - a)‖ := congrArg _ hz
    _ ≤ ‖(1 : R)‖ + ‖a * Ring.inverse (1 - a)‖ := norm_add_le _ _
    _ ≤ 1 + ‖a‖ * ‖Ring.inverse (1 - a)‖ := by
        rw [norm_one]
        gcongr
        exact norm_mul_le _ _
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- Truncation error of the Neumann series after `n` terms. -/
theorem norm_inverse_one_sub_sub_sum_le {a : R} (ha : ‖a‖ < 1) (n : ℕ) :
    ‖Ring.inverse (1 - a) - ∑ k ∈ Finset.range n, a ^ k‖ ≤ ‖a‖ ^ n / (1 - ‖a‖) := by
  rw [sub_eq_iff_eq_add'.mpr (NormedRing.inverse_one_sub_nth_order' n ha), div_eq_mul_one_div]
  calc ‖a ^ n * Ring.inverse (1 - a)‖ ≤ ‖a ^ n‖ * ‖Ring.inverse (1 - a)‖ := norm_mul_le _ _
    _ ≤ ‖a‖ ^ n * (1 / (1 - ‖a‖)) := by
        gcongr
        · exact norm_pow_le a n
        · exact norm_inverse_one_sub_le ha

end Ring

section Algebra

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]

/-- Geometric decay at any rate `r` above the spectral radius. The constant `C` depends on `a`
and `r` and cannot be bounded by a function of `r` and the spectral radius alone. -/
theorem exists_norm_pow_le_of_spectralRadius_lt (a : R) {r : NNReal}
    (hr : spectralRadius ℂ a < r) : ∃ C > 0, ∀ k : ℕ, ‖a ^ k‖ ≤ C * (r : ℝ) ^ k := by
  have hr0 : (0 : ℝ) < r := by
    have : (0 : ENNReal) < r := zero_le.trans_lt hr
    exact_mod_cast this
  -- Gelfand: `‖a ^ k‖ ≤ r ^ k` from some index `N` on
  have hev : ∀ᶠ k : ℕ in atTop, ‖a ^ k‖ ≤ (r : ℝ) ^ k := by
    filter_upwards [(pow_eNorm_pow_one_div_tendsto_nhds_spectralRadius a).eventually_lt_const hr,
      eventually_gt_atTop 0] with k hk hk0
    have h1 : ‖a ^ k‖ₑ ≤ (r : ENNReal) ^ k := calc
      ‖a ^ k‖ₑ = (‖a ^ k‖ₑ ^ (1 / k : ℝ)) ^ k := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
          one_div_mul_cancel (by exact_mod_cast hk0.ne'), ENNReal.rpow_one]
      _ ≤ (r : ENNReal) ^ k := by gcongr
    have h2 : ‖a ^ k‖₊ ≤ r ^ k := by
      rw [← ENNReal.coe_pow] at h1
      exact eNorm_le_coe.mp h1
    exact_mod_cast h2
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  have hS : 0 ≤ ∑ j ∈ Finset.range N, ‖a ^ j‖ / (r : ℝ) ^ j :=
    Finset.sum_nonneg fun _ _ => by positivity
  refine ⟨1 + ∑ j ∈ Finset.range N, ‖a ^ j‖ / (r : ℝ) ^ j, by linarith, fun k => ?_⟩
  rcases lt_or_ge k N with hk | hk
  · rw [← div_le_iff₀ (by positivity)]
    have := Finset.single_le_sum (f := fun j => ‖a ^ j‖ / (r : ℝ) ^ j)
      (fun _ _ => by positivity) (Finset.mem_range.mpr hk)
    linarith
  · exact (hN k hk).trans (le_mul_of_one_le_left (by positivity) (by linarith))

/-- The powers of `a` vanish in the limit iff its spectral radius is below one. -/
theorem tendsto_pow_zero_iff_spectralRadius_lt_one (a : R) :
    Tendsto (fun k : ℕ => a ^ k) atTop (𝓝 0) ↔ spectralRadius ℂ a < 1 := by
  constructor
  · intro h
    obtain ⟨k, hk, hk0⟩ := ((h.norm.eventually_lt_const (by simp : ‖(0 : R)‖ < 1)).and
      (eventually_gt_atTop 0)).exists
    have hk' : ‖a ^ k‖ₑ < 1 := by
      rw [← ofReal_norm, ← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr hk
    by_contra hge
    exact absurd ((spectralRadius_pow_le a k hk0.ne').trans (spectralRadius_le_eNorm ℂ (a ^ k)))
      (not_le.mpr (hk'.trans_le (one_le_pow₀ (not_lt.mp hge))))
  · intro h
    obtain ⟨r, hr, hr1⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h
    obtain ⟨C, -, hC⟩ := exists_norm_pow_le_of_spectralRadius_lt a hr
    have hr1' : (r : ℝ) < 1 := by exact_mod_cast hr1
    refine squeeze_zero_norm hC ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one r.coe_nonneg hr1').const_mul C

end Algebra

end NumericalAnalysis
