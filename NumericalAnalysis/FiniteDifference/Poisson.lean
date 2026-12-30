/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Quadrature.Simpson

/-!
# Centered finite differences for the Poisson problem in one dimension

`-u'' = f` on `[a, a + n h]` with `n` intervals of length `h`. Grid functions are maps `ℕ → ℝ`, used
at the indices `0, …, n`.

## Main results

* `norm_second_difference_sub_le`: truncation error of the centered second difference, `M h⁴ / 12`.
* `discrete_max_principle`: a grid function with nonnegative second differences is bounded by its
  boundary values.
* `abs_le_of_abs_second_difference_le`: stability in the maximum norm with constant `(n h)² / 8`.
* `abs_poisson_sub_le`: error at most `M (n h)² h² / 96`.
-/

@[expose] public section

open Set

namespace NumericalAnalysis

/-- **Truncation error** of the centered second difference: `u'''` is Lipschitz with constant
`M`. -/
theorem norm_second_difference_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u u₁ u₂ u₃ : ℝ → E} {x h M : ℝ} (hh : 0 ≤ h)
    (hu : ∀ t ∈ Icc (x - h) (x + h), HasDerivAt u (u₁ t) t)
    (hu₁ : ∀ t ∈ Icc (x - h) (x + h), HasDerivAt u₁ (u₂ t) t)
    (hu₂ : ∀ t ∈ Icc (x - h) (x + h), HasDerivAt u₂ (u₃ t) t)
    (hM : ∀ s ∈ Icc (x - h) (x + h), ∀ t ∈ Icc (x - h) (x + h), ‖u₃ t - u₃ s‖ ≤ M * |t - s|) :
    ‖u (x + h) - (2 : ℝ) • u x + u (x - h) - (h ^ 2) • u₂ x‖ ≤ M / 12 * h ^ 4 := by
  have hp : ∀ t ∈ Icc 0 h, x + t ∈ Icc (x - h) (x + h) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hn : ∀ t ∈ Icc 0 h, x - t ∈ Icc (x - h) (x + h) := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have dp : ∀ {v v' : ℝ → E}, (∀ t ∈ Icc (x - h) (x + h), HasDerivAt v (v' t) t) →
      ∀ t ∈ Icc 0 h, HasDerivAt (fun t => v (x + t)) (v' (x + t)) t := fun hv t ht =>
    (hv _ (hp t ht)).comp_const_add x t
  have dn : ∀ {v v' : ℝ → E}, (∀ t ∈ Icc (x - h) (x + h), HasDerivAt v (v' t) t) →
      ∀ t ∈ Icc 0 h, HasDerivAt (fun t => v (x - t)) (-v' (x - t)) t := fun hv t ht =>
    (hv _ (hn t ht)).comp_const_sub x t
  let g : ℝ → E := fun t => u (x + t) - (2 : ℝ) • u x + u (x - t) - (t ^ 2) • u₂ x
  let g₁ : ℝ → E := fun t => u₁ (x + t) - u₁ (x - t) - (2 * t) • u₂ x
  let g₂ : ℝ → E := fun t => u₂ (x + t) + u₂ (x - t) - (2 : ℝ) • u₂ x
  have dg₂ : ∀ t ∈ Icc 0 h, HasDerivAt g₂ (u₃ (x + t) - u₃ (x - t)) t := fun t ht => by
    have h1 := ((dp hu₂ t ht).add (dn hu₂ t ht)).sub_const ((2 : ℝ) • u₂ x)
    rw [← sub_eq_add_neg] at h1
    exact h1
  have dg₁ : ∀ t ∈ Icc 0 h, HasDerivAt g₁ (g₂ t) t := fun t ht => by
    have h1 := ((dp hu₁ t ht).sub (dn hu₁ t ht)).sub
      (((hasDerivAt_id t).const_mul (2 : ℝ)).smul_const (u₂ x))
    rw [sub_neg_eq_add, mul_one] at h1
    exact h1
  have dg : ∀ t ∈ Icc 0 h, HasDerivAt g (g₁ t) t := fun t ht => by
    have h1 := (((dp hu t ht).sub_const ((2 : ℝ) • u x)).add (dn hu t ht)).sub
      ((hasDerivAt_pow 2 t).smul_const (u₂ x))
    convert h1 using 1
    simp only [g₁]
    push_cast
    module
  have b₂ : ∀ t ∈ Icc 0 h, ‖g₂ t‖ ≤ 2 * M / ((1 : ℕ) + 1) * t ^ (1 + 1) := fun t ht =>
    norm_le_of_norm_deriv_le_pow (fun s hs => (dg₂ s hs).continuousAt.continuousWithinAt)
      (fun s hs => dg₂ s (Ico_subset_Icc_self hs))
      (by simp only [g₂, add_zero, sub_zero]; module) (fun s hs => by
        have hs' := Ico_subset_Icc_self hs
        have h1 := hM _ (hn s hs') _ (hp s hs')
        rw [show x + s - (x - s) = 2 * s by ring, abs_of_nonneg (by linarith [hs.1])] at h1
        exact h1.trans (le_of_eq (by ring))) ht
  have b₁ : ∀ t ∈ Icc 0 h, ‖g₁ t‖ ≤ 2 * M / ((1 : ℕ) + 1) / ((2 : ℕ) + 1) * t ^ (2 + 1) :=
    fun t ht => norm_le_of_norm_deriv_le_pow
      (fun s hs => (dg₁ s hs).continuousAt.continuousWithinAt)
      (fun s hs => dg₁ s (Ico_subset_Icc_self hs)) (by simp [g₁])
      (fun s hs => b₂ s (Ico_subset_Icc_self hs)) ht
  have b₀ := norm_le_of_norm_deriv_le_pow
    (fun s hs => (dg s hs).continuousAt.continuousWithinAt)
    (fun s hs => dg s (Ico_subset_Icc_self hs))
    (by simp only [g, add_zero, sub_zero]; module)
    (fun s hs => b₁ s (Ico_subset_Icc_self hs)) (right_mem_Icc.mpr hh)
  refine b₀.trans (le_of_eq ?_)
  push_cast
  ring

/-- **Discrete maximum principle**: if the second differences are nonnegative, the maximum is at the
boundary. -/
theorem discrete_max_principle {n : ℕ} {v : ℕ → ℝ} {C : ℝ}
    (hv : ∀ j, 0 < j → j < n → 0 ≤ v (j + 1) - 2 * v j + v (j - 1)) (h0 : v 0 ≤ C) (hn : v n ≤ C) :
    ∀ j ≤ n, v j ≤ C := by
  -- the first point where the maximum is attained is on the boundary
  obtain ⟨m, hm, hmax⟩ := (Finset.range (n + 1)).exists_max_image v ⟨0, by simp⟩
  have hex : ∃ m, m ≤ n ∧ ∀ j ≤ n, v j ≤ v m :=
    ⟨m, Nat.lt_succ_iff.mp (Finset.mem_range.mp hm),
      fun j hj => hmax j (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hj))⟩
  classical
  let k := Nat.find hex
  obtain ⟨hk, hkmax⟩ : k ≤ n ∧ ∀ j ≤ n, v j ≤ v k := Nat.find_spec hex
  suffices h : v k ≤ C from fun j hj => (hkmax j hj).trans h
  rcases Nat.eq_zero_or_pos k with hk0 | hk0
  · rwa [hk0]
  rcases hk.eq_or_lt with hkn | hkn
  · rwa [hkn]
  exfalso
  have h1 := hv k hk0 hkn
  have h2 := hkmax (k + 1) hkn
  have h3 : v (k - 1) < v k := by
    refine lt_of_le_of_ne (hkmax (k - 1) (by omega)) fun h => ?_
    exact Nat.find_min hex (Nat.sub_lt hk0 one_pos) ⟨by omega, fun j hj => h ▸ hkmax j hj⟩
  linarith

/-- **Stability in the maximum norm**: a grid function that vanishes at the boundary, with second
differences at most `h² F`, is bounded by `(n h)² / 8 * F`. -/
theorem abs_le_of_abs_second_difference_le {n : ℕ} {v : ℕ → ℝ} {h F : ℝ} (hF : 0 ≤ F)
    (hv : ∀ j, 0 < j → j < n → |v (j + 1) - 2 * v j + v (j - 1)| ≤ h ^ 2 * F) (h0 : v 0 = 0)
    (hn : v n = 0) : ∀ j ≤ n, |v j| ≤ (n * h) ^ 2 / 8 * F := by
  -- comparison with the parabola that has second differences `-h² F`
  let w : ℕ → ℝ := fun j => h ^ 2 * F / 2 * (j * (n - j))
  have hw : ∀ j, 0 < j → w (j + 1) - 2 * w j + w (j - 1) = -(h ^ 2 * F) := fun j hj => by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    simp only [w, Nat.succ_eq_add_one, Nat.add_sub_cancel]
    push_cast
    ring
  have hwle : ∀ j, w j ≤ (n * h) ^ 2 / 8 * F := fun j => by
    have : (n * h) ^ 2 / 8 * F - w j = h ^ 2 * F / 8 * (n - 2 * j) ^ 2 := by simp only [w]; ring
    have h1 : 0 ≤ h ^ 2 * F / 8 * ((n : ℝ) - 2 * j) ^ 2 := by positivity
    linarith
  have hw0 : w 0 = 0 := by simp [w]
  have hwn : w n = 0 := by simp [w]
  intro j hj
  have h1 := discrete_max_principle (v := fun j => v j - w j) (C := 0) (fun i hi hin => by
    have := (abs_le.mp (hv i hi hin)).1
    have := hw i hi
    linarith) (by simp [h0, hw0]) (by simp [hn, hwn]) j hj
  have h2 := discrete_max_principle (v := fun j => -v j - w j) (C := 0) (fun i hi hin => by
    have := (abs_le.mp (hv i hi hin)).2
    have := hw i hi
    linarith) (by simp [h0, hw0]) (by simp [hn, hwn]) j hj
  rw [abs_le]
  constructor <;> linarith [hwle j]

/-- **Convergence of centered finite differences** for `-u'' = f` with Dirichlet conditions, where
`u'''` is Lipschitz with constant `M`: second order, constant `(n h)² / 96`. -/
theorem abs_poisson_sub_le {u u₁ u₂ u₃ f : ℝ → ℝ} {a h M : ℝ} {n : ℕ} {U : ℕ → ℝ} (hh : 0 ≤ h)
    (hM0 : 0 ≤ M) (hu : ∀ t ∈ Icc a (a + n * h), HasDerivAt u (u₁ t) t)
    (hu₁ : ∀ t ∈ Icc a (a + n * h), HasDerivAt u₁ (u₂ t) t)
    (hu₂ : ∀ t ∈ Icc a (a + n * h), HasDerivAt u₂ (u₃ t) t)
    (hM : ∀ s ∈ Icc a (a + n * h), ∀ t ∈ Icc a (a + n * h), ‖u₃ t - u₃ s‖ ≤ M * |t - s|)
    (hf : ∀ t ∈ Icc a (a + n * h), -u₂ t = f t)
    (hU : ∀ j, 0 < j → j < n → -(U (j + 1) - 2 * U j + U (j - 1)) = h ^ 2 * f (a + j * h))
    (hU0 : U 0 = u a) (hUn : U n = u (a + n * h)) :
    ∀ j ≤ n, |u (a + j * h) - U j| ≤ M * (n * h) ^ 2 * h ^ 2 / 96 := by
  intro j hj
  have h1 := abs_le_of_abs_second_difference_le (v := fun j => u (a + j * h) - U j) (h := h)
    (F := M / 12 * h ^ 2) (by positivity) (fun i hi hin => ?_) (by simp [hU0]) (by simp [hUn]) j hj
  · exact h1.trans (le_of_eq (by ring))
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at hin ⊢
  set x := a + (i + 1 : ℕ) * h with hx
  have hi2 : ((i + 1 + 1 : ℕ) : ℝ) * h ≤ n * h := by
    gcongr
    exact_mod_cast hin
  have hi0 : 0 ≤ (i : ℝ) * h := by positivity
  have hxp : a + (i + 1 + 1 : ℕ) * h = x + h := by rw [hx]; push_cast; ring
  have hxm : a + (i : ℝ) * h = x - h := by rw [hx]; push_cast; ring
  have hsub : Icc (x - h) (x + h) ⊆ Icc a (a + n * h) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have h2 := norm_second_difference_sub_le hh (fun t ht => hu t (hsub ht))
    (fun t ht => hu₁ t (hsub ht)) (fun t ht => hu₂ t (hsub ht))
    (fun s hs t ht => hM s (hsub hs) t (hsub ht))
  have h3 := hU (i + 1) i.succ_pos hin
  have h4 := hf x (hsub ⟨by linarith, by linarith⟩)
  simp only [Nat.add_sub_cancel] at h3
  rw [← hx, ← h4] at h3
  rw [hxp, hxm]
  rw [Real.norm_eq_abs, smul_eq_mul, smul_eq_mul] at h2
  refine le_trans (le_of_eq (congrArg abs ?_)) (h2.trans (le_of_eq (by ring)))
  linarith

end NumericalAnalysis
