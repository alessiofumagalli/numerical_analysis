/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import Mathlib

/-!
# Backward error of an approximate solution

Given `y`, which perturbations of the data of `A x = b` make `y` an exact solution? The residual
`b - A y` gives the smallest ones, in norm and by components.

## Main results

* `exists_perturbation_iff_norm_le`: theorem of Rigal and Gaches, in normed spaces.
* `exists_perturbation_iff_forall_norm_le`: theorem of Oettli and Prager, for matrices.
-/

@[expose] public section

open Matrix Finset

namespace NumericalAnalysis

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **Backward error in norm** (Rigal and Gaches): `y` solves a problem with perturbations at most
`ε α` of the operator and `ε β` of the right-hand side if and only if the residual is at most
`ε (α ‖y‖ + β)`. -/
theorem exists_perturbation_iff_norm_le {V W : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    [NormedAddCommGroup W] [NormedSpace 𝕜 W] (A : V →L[𝕜] W) (b : W) (y : V) {ε α β : ℝ}
    (hε : 0 ≤ ε) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    (∃ (E : V →L[𝕜] W) (e : W), ‖E‖ ≤ ε * α ∧ ‖e‖ ≤ ε * β ∧ (A + E) y = b + e) ↔
      ‖b - A y‖ ≤ ε * (α * ‖y‖ + β) := by
  constructor
  · rintro ⟨E, e, hE, he, h⟩
    have h1 : b - A y = E y - e := by
      rw [_root_.add_apply] at h
      rw [sub_eq_sub_iff_add_eq_add, ← h, add_comm]
    calc ‖b - A y‖ ≤ ‖E‖ * ‖y‖ + ‖e‖ := by
          rw [h1]
          exact (norm_sub_le _ _).trans (by gcongr; exact E.le_opNorm y)
      _ ≤ ε * α * ‖y‖ + ε * β := by gcongr
      _ = _ := by ring
  · intro h
    obtain ⟨g, hg, hgy⟩ := exists_dual_vector'' 𝕜 y
    set r := b - A y with hr
    set s := α * ‖y‖ + β with hs
    have hs0 : 0 ≤ s := by positivity
    have hrs : ‖r‖ / s ≤ ε := div_le_of_le_mul₀ hs0 hε h
    have hcoef : ∀ {t : ℝ}, 0 ≤ t → ‖((t / s : ℝ) : 𝕜) • r‖ ≤ ε * t := fun {t} ht => by
      rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
      calc t / s * ‖r‖ = ‖r‖ / s * t := by ring
        _ ≤ ε * t := by gcongr
    refine ⟨g.smulRight (((α / s : ℝ) : 𝕜) • r), -(((β / s : ℝ) : 𝕜) • r), ?_, ?_, ?_⟩
    · rw [ContinuousLinearMap.norm_smulRight_apply]
      exact (mul_le_of_le_one_left (norm_nonneg _) hg).trans (hcoef hα)
    · rw [norm_neg]
      exact hcoef hβ
    · have h1 : ((‖y‖ : 𝕜) * ((α / s : ℝ) : 𝕜)) • r + ((β / s : ℝ) : 𝕜) • r = r := by
        rcases hs0.eq_or_lt with h0 | h0
        · rw [← h0, mul_zero] at h
          simp [norm_le_zero_iff.mp h]
        · rw [← add_smul]
          have h2 : ‖y‖ * (α / s) + β / s = 1 := by
            rw [← mul_div_assoc, ← add_div, mul_comm ‖y‖, ← hs, div_self h0.ne']
          rw [show (‖y‖ : 𝕜) * ((α / s : ℝ) : 𝕜) + ((β / s : ℝ) : 𝕜) = 1 by exact_mod_cast h2,
            one_smul]
      rw [_root_.add_apply, ContinuousLinearMap.smulRight_apply, hgy, smul_smul,
        ← sub_eq_iff_eq_add', ← sub_eq_zero]
      rw [← sub_eq_zero.mpr h1, hr]
      abel

/-- **Backward error by components** (Oettli and Prager): `y` solves a system with perturbations at
most `ε G` of the matrix and `ε g` of the right-hand side if and only if `|b - A y|` is at most
`ε (G |y| + g)`. -/
theorem exists_perturbation_iff_forall_norm_le {m n : Type*} [Fintype n] (A : Matrix m n 𝕜)
    (b : m → 𝕜) (y : n → 𝕜) {ε : ℝ} {G : Matrix m n ℝ} {g : m → ℝ} (hε : 0 ≤ ε)
    (hG : ∀ i j, 0 ≤ G i j) (hg : ∀ i, 0 ≤ g i) :
    (∃ (E : Matrix m n 𝕜) (e : m → 𝕜), (∀ i j, ‖E i j‖ ≤ ε * G i j) ∧ (∀ i, ‖e i‖ ≤ ε * g i) ∧
      (A + E) *ᵥ y = b + e) ↔
        ∀ i, ‖b i - (A *ᵥ y) i‖ ≤ ε * (∑ j, G i j * ‖y j‖ + g i) := by
  constructor
  · rintro ⟨E, e, hE, he, h⟩ i
    have h1 : b i - (A *ᵥ y) i = (E *ᵥ y) i - e i := by
      have h2 := congrFun h i
      rw [add_mulVec, Pi.add_apply, Pi.add_apply] at h2
      rw [sub_eq_sub_iff_add_eq_add, ← h2, add_comm]
    calc ‖b i - (A *ᵥ y) i‖ ≤ ∑ j, ‖E i j‖ * ‖y j‖ + ‖e i‖ := by
          rw [h1]
          refine (norm_sub_le _ _).trans ?_
          gcongr
          exact (norm_sum_le _ _).trans_eq (sum_congr rfl fun j _ => norm_mul _ _)
      _ ≤ ∑ j, ε * G i j * ‖y j‖ + ε * g i := by gcongr with j; exacts [hE i j, he i]
      _ = _ := by simp only [mul_add, mul_sum, mul_assoc]
  · intro h
    let s i := ∑ j, G i j * ‖y j‖ + g i
    let r i := b i - (A *ᵥ y) i
    have hs0 : ∀ i, 0 ≤ s i := fun i =>
      add_nonneg (sum_nonneg fun j _ => mul_nonneg (hG i j) (norm_nonneg _)) (hg i)
    have hrs : ∀ i, ‖r i / (s i : 𝕜)‖ ≤ ε := fun i => by
      rw [norm_div, RCLike.norm_ofReal, abs_of_nonneg (hs0 i)]
      exact div_le_of_le_mul₀ (hs0 i) hε (h i)
    -- a number of modulus at most one which makes `y j` real
    have hc : ∀ j, ∃ c : 𝕜, ‖c‖ ≤ 1 ∧ c * y j = ‖y j‖ := fun j => by
      obtain ⟨c, hc, hcy⟩ := exists_dual_vector'' 𝕜 (y j)
      exact ⟨c 1, (c.le_opNorm 1).trans (by simpa using hc), by
        rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one, hcy]⟩
    choose c hc1 hcy using hc
    refine ⟨of fun i j => r i / (s i : 𝕜) * G i j * c j, fun i => -(r i / (s i : 𝕜) * g i),
      fun i j => ?_, fun i => ?_, ?_⟩
    · rw [of_apply, norm_mul, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (hG i j)]
      exact (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (hG i j)) (hc1 j)).trans
        (mul_le_mul_of_nonneg_right (hrs i) (hG i j))
    · rw [norm_neg, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (hg i)]
      gcongr
      exacts [hg i, hrs i]
    · ext i
      have h1 : r i / (s i : 𝕜) * (s i : 𝕜) = r i := by
        rcases (hs0 i).eq_or_lt with h0 | h0
        · have h2 := h i
          rw [show ∑ j, G i j * ‖y j‖ + g i = 0 from h0.symm, mul_zero] at h2
          rw [show r i = 0 from norm_le_zero_iff.mp h2, zero_div, zero_mul]
        · exact div_mul_cancel₀ _ (RCLike.ofReal_ne_zero.mpr h0.ne')
      have h3 : ∑ j, r i / (s i : 𝕜) * G i j * c j * y j =
          r i / (s i : 𝕜) * (∑ j, (G i j : 𝕜) * (‖y j‖ : 𝕜)) := by
        rw [mul_sum]
        exact sum_congr rfl fun j _ => by rw [mul_assoc, hcy, mul_assoc]
      rw [add_mulVec, Pi.add_apply, Pi.add_apply]
      change (A *ᵥ y) i + ∑ j, r i / (s i : 𝕜) * G i j * c j * y j = b i + -(r i / (s i : 𝕜) * g i)
      have h4 : (s i : 𝕜) = ∑ j, (G i j : 𝕜) * (‖y j‖ : 𝕜) + g i := by
        simp only [s]
        push_cast
        rfl
      rw [h4, mul_add, ← h4] at h1
      rw [h3, eq_add_neg_iff_add_eq, add_assoc, h1]
      exact add_sub_cancel _ _

end NumericalAnalysis
