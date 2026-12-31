/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FiniteDifference.Poisson

/-!
# Finite differences for the Poisson problem in any dimension

`-Δu = f` on a grid with spacing `h i` in the direction `i`. The interior nodes are a finite set `Ω`
of multi-indices, of any shape, contained in a slab of width `L = N h i₀`.

## Main results

* `abs_le_of_abs_gridLaplacian_le`: stability in the maximum norm with constant `L² / 8`.
* `abs_poisson_grid_sub_le`: error at most `L² / 96 ∑ M i (h i)²`.
-/

@[expose] public section

open Finset

namespace NumericalAnalysis

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The centred discrete Laplacian, with `2 d + 1` points in dimension `d`. -/
noncomputable def gridLaplacian (h : ι → ℝ) (v : (ι → ℤ) → ℝ) (j : ι → ℤ) : ℝ :=
  ∑ i, (v (j + Pi.single i 1) - 2 * v j + v (j - Pi.single i 1)) / h i ^ 2

/-- A grid function with positive discrete Laplacian in `Ω`, nonpositive outside `Ω`, is nonpositive
in `Ω`. -/
theorem nonpos_of_gridLaplacian_pos {h : ι → ℝ} {Ω : Finset (ι → ℤ)} {w : (ι → ℤ) → ℝ}
    (hw : ∀ j ∈ Ω, 0 < gridLaplacian h w j)
    (hb : ∀ j ∈ Ω, ∀ i, (j + Pi.single i 1 ∉ Ω → w (j + Pi.single i 1) ≤ 0) ∧
      (j - Pi.single i 1 ∉ Ω → w (j - Pi.single i 1) ≤ 0)) : ∀ j ∈ Ω, w j ≤ 0 := by
  intro j hj
  obtain ⟨m, hm, hmax⟩ := Ω.exists_max_image w ⟨j, hj⟩
  refine (hmax j hj).trans ?_
  by_contra! hpos
  refine (hw m hm).not_ge (sum_nonpos fun i _ => div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _))
  have h1 : w (m + Pi.single i 1) ≤ w m := by
    by_cases h : m + Pi.single i 1 ∈ Ω
    · exact hmax _ h
    · exact ((hb m hm i).1 h).trans hpos.le
  have h2 : w (m - Pi.single i 1) ≤ w m := by
    by_cases h : m - Pi.single i 1 ∈ Ω
    · exact hmax _ h
    · exact ((hb m hm i).2 h).trans hpos.le
  linarith

/-- The parabola in the direction `i₀` that vanishes on the two faces of the slab. -/
noncomputable def slabParabola (h : ι → ℝ) (i₀ : ι) (N : ℕ) (j : ι → ℤ) : ℝ :=
  h i₀ ^ 2 / 2 * (j i₀ * (N - j i₀))

theorem gridLaplacian_slabParabola {h : ι → ℝ} {i₀ : ι} (hh : h i₀ ≠ 0) (N : ℕ) (j : ι → ℤ) :
    gridLaplacian h (slabParabola h i₀ N) j = -1 := by
  rw [gridLaplacian, sum_eq_single_of_mem i₀ (mem_univ _)]
  · simp only [slabParabola, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
    push_cast
    field_simp
    ring
  · intro i _ hi
    simp only [slabParabola, Pi.add_apply, Pi.sub_apply, Pi.single_eq_of_ne hi.symm, add_zero,
      sub_zero]
    ring

/-- **Stability in the maximum norm** on any set of nodes in a slab of width `N h i₀`. -/
theorem abs_le_of_abs_gridLaplacian_le {h : ι → ℝ} {i₀ : ι} (hh : 0 < h i₀) {N : ℕ}
    {Ω : Finset (ι → ℤ)} (hΩ : ∀ j ∈ Ω, 0 < j i₀ ∧ j i₀ < N) {v : (ι → ℤ) → ℝ} {F : ℝ}
    (hF : 0 ≤ F) (hv : ∀ j ∈ Ω, |gridLaplacian h v j| ≤ F) (hv0 : ∀ j ∉ Ω, v j = 0) :
    ∀ j, |v j| ≤ (N * h i₀) ^ 2 / 8 * F := by
  have hφ : ∀ j, slabParabola h i₀ N j ≤ (N * h i₀) ^ 2 / 8 := fun j => by
    have h1 : (N * h i₀) ^ 2 / 8 - slabParabola h i₀ N j =
        h i₀ ^ 2 / 8 * (N - 2 * j i₀) ^ 2 := by rw [slabParabola]; ring
    have h2 : 0 ≤ h i₀ ^ 2 / 8 * ((N : ℝ) - 2 * j i₀) ^ 2 := by positivity
    linarith
  have hφ0 : ∀ j : ι → ℤ, 0 ≤ j i₀ → j i₀ ≤ N → 0 ≤ slabParabola h i₀ N j := fun j h1 h2 => by
    have h3 : (0 : ℝ) ≤ j i₀ := by exact_mod_cast h1
    have h4 : (0 : ℝ) ≤ N - j i₀ := sub_nonneg.mpr (by exact_mod_cast h2)
    unfold slabParabola
    positivity
  -- comparison, for every constant larger than `F`
  have key : ∀ v : (ι → ℤ) → ℝ, (∀ j ∈ Ω, -F ≤ gridLaplacian h v j) → (∀ j ∉ Ω, v j = 0) →
      ∀ j ∈ Ω, v j ≤ (N * h i₀) ^ 2 / 8 * F := by
    intro v hv hv0 j hj
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨δ, hδ, hδε⟩ : ∃ δ, 0 < δ ∧ (N * h i₀) ^ 2 / 8 * δ ≤ ε := by
      refine ⟨ε / ((N * h i₀) ^ 2 / 8 + 1), by positivity, ?_⟩
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    have hlin : ∀ j, gridLaplacian h (fun j => v j - (F + δ) * slabParabola h i₀ N j) j =
        gridLaplacian h v j + (F + δ) := fun j => by
      have h1 := gridLaplacian_slabParabola hh.ne' N j
      have h2 : gridLaplacian h (fun j => v j - (F + δ) * slabParabola h i₀ N j) j =
          gridLaplacian h v j - (F + δ) * gridLaplacian h (slabParabola h i₀ N) j := by
        simp only [gridLaplacian, mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun i _ => by ring
      rw [h2, h1]
      ring
    have hout : ∀ j : ι → ℤ, 0 ≤ j i₀ → j i₀ ≤ N → j ∉ Ω →
        v j - (F + δ) * slabParabola h i₀ N j ≤ 0 := fun j h1 h2 h3 => by
      rw [hv0 j h3, zero_sub, neg_nonpos]
      exact mul_nonneg (by linarith) (hφ0 j h1 h2)
    have h1 := nonpos_of_gridLaplacian_pos (h := h) (Ω := Ω)
      (w := fun j => v j - (F + δ) * slabParabola h i₀ N j)
      (fun j hj => by rw [hlin]; linarith [hv j hj])
      (fun j hj i => by
        obtain ⟨h1, h2⟩ := hΩ j hj
        have h3 : (Pi.single i 1 : ι → ℤ) i₀ = 0 ∨ (Pi.single i 1 : ι → ℤ) i₀ = 1 := by
          rcases eq_or_ne i₀ i with rfl | hi
          · exact Or.inr (Pi.single_eq_same _ _)
          · exact Or.inl (Pi.single_eq_of_ne hi _)
        constructor <;> refine hout _ ?_ ?_ <;>
          simp only [Pi.add_apply, Pi.sub_apply] <;> omega) j hj
    have h2 := mul_le_mul_of_nonneg_left (hφ j) (by linarith : 0 ≤ F + δ)
    linarith
  intro j
  by_cases hj : j ∈ Ω
  · refine abs_le.mpr ⟨?_, key v (fun j hj => (abs_le.mp (hv j hj)).1) hv0 j hj⟩
    have hneg : ∀ j, gridLaplacian h (fun j => -v j) j = -gridLaplacian h v j := fun j => by
      simp only [gridLaplacian, ← sum_neg_distrib]
      exact sum_congr rfl fun i _ => by ring
    have := key (fun j => -v j) (fun j hj => by
      rw [hneg]; linarith [(abs_le.mp (hv j hj)).2]) (fun j hj => by simp [hv0 j hj]) j hj
    linarith
  · rw [hv0 j hj, abs_zero]
    positivity

/-- **Consistency of the discrete Laplacian**: `u₂ i` is the second derivative of `u` in the
direction `i`, whose derivative `u₃ i` is Lipschitz with constant `M i` in the same direction. -/
theorem abs_gridLaplacian_sub_le {h M : ι → ℝ} (hh : ∀ i, 0 < h i) {u : (ι → ℝ) → ℝ}
    {u₁ u₂ u₃ : ι → (ι → ℝ) → ℝ} {x : (ι → ℤ) → ι → ℝ} (hx : ∀ j i, x j i = j i * h i) {j : ι → ℤ}
    (hu : ∀ i, ∀ t ∈ Set.Icc (-h i) (h i),
      HasDerivAt (fun t => u (x j + Pi.single i t)) (u₁ i (x j + Pi.single i t)) t ∧
      HasDerivAt (fun t => u₁ i (x j + Pi.single i t)) (u₂ i (x j + Pi.single i t)) t ∧
      HasDerivAt (fun t => u₂ i (x j + Pi.single i t)) (u₃ i (x j + Pi.single i t)) t)
    (hM : ∀ i, ∀ s ∈ Set.Icc (-h i) (h i), ∀ t ∈ Set.Icc (-h i) (h i),
      |u₃ i (x j + Pi.single i t) - u₃ i (x j + Pi.single i s)| ≤ M i * |t - s|) :
    |gridLaplacian h (fun j => u (x j)) j - ∑ i, u₂ i (x j)| ≤ ∑ i, M i / 12 * h i ^ 2 := by
  have hxp : ∀ i, x (j + Pi.single i 1) = x j + Pi.single i (h i) := fun i => by
    ext k
    rcases eq_or_ne k i with rfl | hk
    · simp [hx, add_mul]
    · simp [hx, hk]
  have hxm : ∀ i, x (j - Pi.single i 1) = x j + Pi.single i (-h i) := fun i => by
    ext k
    rcases eq_or_ne k i with rfl | hk
    · simp [hx, sub_eq_add_neg, add_mul]
    · simp [hx, hk]
  have h2 : gridLaplacian h (fun j => u (x j)) j - ∑ i, u₂ i (x j) =
      ∑ i, (u (x (j + Pi.single i 1)) - 2 * u (x j) + u (x (j - Pi.single i 1)) -
        h i ^ 2 * u₂ i (x j)) / h i ^ 2 := by
    simp only [gridLaplacian, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by have := (hh i).ne'; field_simp
  rw [h2]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  have h5 := norm_second_difference_sub_le (x := 0) (hh i).le
    (u := fun t => u (x j + Pi.single i t)) (u₁ := fun t => u₁ i (x j + Pi.single i t))
    (u₂ := fun t => u₂ i (x j + Pi.single i t)) (u₃ := fun t => u₃ i (x j + Pi.single i t))
    (fun t ht => (hu i t (by simpa using ht)).1)
    (fun t ht => (hu i t (by simpa using ht)).2.1)
    (fun t ht => (hu i t (by simpa using ht)).2.2)
    (fun s hs t ht => hM i s (by simpa using hs) t (by simpa using ht))
  simp only [zero_add, zero_sub, Pi.single_zero, add_zero, smul_eq_mul, Real.norm_eq_abs] at h5
  rw [hxp, hxm, abs_div, abs_of_pos (pow_pos (hh i) 2), div_le_iff₀ (pow_pos (hh i) 2)]
  exact h5.trans (le_of_eq (by ring))

/-- **Convergence of centred finite differences in any dimension.** `u₂ i` is the second derivative
of `u` in the direction `i`, whose derivative `u₃ i` is Lipschitz with constant `M i` in the same
direction. Outside `Ω` the grid function `U` has the boundary values. -/
theorem abs_poisson_grid_sub_le {h M : ι → ℝ} {i₀ : ι} (hh : ∀ i, 0 < h i) (hM0 : ∀ i, 0 ≤ M i)
    {N : ℕ} {Ω : Finset (ι → ℤ)} (hΩ : ∀ j ∈ Ω, 0 < j i₀ ∧ j i₀ < N) {u f : (ι → ℝ) → ℝ}
    {u₁ u₂ u₃ : ι → (ι → ℝ) → ℝ} {x : (ι → ℤ) → ι → ℝ} (hx : ∀ j i, x j i = j i * h i)
    (hu : ∀ j ∈ Ω, ∀ i, ∀ t ∈ Set.Icc (-h i) (h i),
      HasDerivAt (fun t => u (x j + Pi.single i t)) (u₁ i (x j + Pi.single i t)) t ∧
      HasDerivAt (fun t => u₁ i (x j + Pi.single i t)) (u₂ i (x j + Pi.single i t)) t ∧
      HasDerivAt (fun t => u₂ i (x j + Pi.single i t)) (u₃ i (x j + Pi.single i t)) t)
    (hM : ∀ j ∈ Ω, ∀ i, ∀ s ∈ Set.Icc (-h i) (h i), ∀ t ∈ Set.Icc (-h i) (h i),
      |u₃ i (x j + Pi.single i t) - u₃ i (x j + Pi.single i s)| ≤ M i * |t - s|)
    (hf : ∀ j ∈ Ω, -∑ i, u₂ i (x j) = f (x j)) {U : (ι → ℤ) → ℝ}
    (hU : ∀ j ∈ Ω, -gridLaplacian h U j = f (x j)) (hUb : ∀ j ∉ Ω, U j = u (x j)) (j : ι → ℤ) :
    |u (x j) - U j| ≤ (N * h i₀) ^ 2 / 96 * ∑ i, M i * h i ^ 2 := by
  have h1 := abs_le_of_abs_gridLaplacian_le (hh i₀) hΩ (v := fun j => u (x j) - U j)
    (F := ∑ i, M i / 12 * h i ^ 2)
    (sum_nonneg fun i _ => mul_nonneg (div_nonneg (hM0 i) (by norm_num)) (sq_nonneg _))
    (fun j hj => ?_) (fun j hj => by simp [hUb j hj]) j
  · refine h1.trans (le_of_eq ?_)
    rw [mul_sum, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  have h2 : gridLaplacian h (fun j => u (x j) - U j) j =
      gridLaplacian h (fun j => u (x j)) j - ∑ i, u₂ i (x j) := by
    have h3 : gridLaplacian h (fun j => u (x j) - U j) j =
        gridLaplacian h (fun j => u (x j)) j - gridLaplacian h U j := by
      simp only [gridLaplacian, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [h3, neg_inj.mp ((hU j hj).trans (hf j hj).symm)]
  rw [h2]
  exact abs_gridLaplacian_sub_le hh hx (hu j hj) (hM j hj)

end NumericalAnalysis
