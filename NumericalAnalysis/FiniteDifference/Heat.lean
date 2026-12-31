/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FiniteDifference.PoissonGrid
public import NumericalAnalysis.ODE.ThetaTruncation

/-!
# The theta method for the heat equation on a grid, in any dimension

The equation is `∂ₜ u = Δ u + f`, discretized by `gridLaplacian` in space and by the theta method in
time: `θ = 0` is the explicit Euler method, `θ = 1 / 2` Crank-Nicolson, `θ = 1` the implicit Euler
method. The estimates are in the maximum norm.

## Main results

* `abs_theta_heat_step_le`: stability of one step if `2 k (1 - θ) ∑ i, 1 / h i ^ 2 ≤ 1`, without
  condition for `θ = 1`.
* `abs_heat_sub_le`: convergence.
-/

@[expose] public section

open Finset

namespace NumericalAnalysis

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Stability of one step in the maximum norm.** The explicit part must have nonnegative
coefficients. -/
theorem abs_theta_heat_step_le {h : ι → ℝ} {Ω : Finset (ι → ℤ)} {θ k A D : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hk : 0 ≤ k) (hcfl : 2 * k * (1 - θ) * ∑ i, 1 / h i ^ 2 ≤ 1)
    {v w δ : (ι → ℤ) → ℝ} (hv : ∀ j, |v j| ≤ A) (hδ : ∀ j ∈ Ω, |δ j| ≤ k * D) (hD : 0 ≤ D)
    (hw0 : ∀ j ∉ Ω, w j = 0)
    (hw : ∀ j ∈ Ω, w j - v j =
      k * (θ * gridLaplacian h w j + (1 - θ) * gridLaplacian h v j) + δ j) (j : ι → ℤ) :
    |w j| ≤ A + k * D := by
  have hA : 0 ≤ A := (abs_nonneg _).trans (hv j)
  have hB : 0 ≤ A + k * D := by positivity
  -- upper bound, applied then to the opposite functions
  have key : ∀ v w δ : (ι → ℤ) → ℝ, (∀ j, |v j| ≤ A) → (∀ j ∈ Ω, |δ j| ≤ k * D) →
      (∀ j ∉ Ω, w j = 0) → (∀ j ∈ Ω, w j - v j =
        k * (θ * gridLaplacian h w j + (1 - θ) * gridLaplacian h v j) + δ j) →
      ∀ j ∈ Ω, w j ≤ A + k * D := by
    intro v w δ hv hδ hw0 hw j hj
    obtain ⟨m, hm, hmax⟩ := Ω.exists_max_image w ⟨j, hj⟩
    refine (hmax j hj).trans ?_
    by_contra! hlt
    have hle : ∀ l, w l ≤ w m := fun l => by
      by_cases hl : l ∈ Ω
      · exact hmax l hl
      · rw [hw0 l hl]; linarith
    have h1 : gridLaplacian h w m ≤ 0 := sum_nonpos fun i _ =>
      div_nonpos_of_nonpos_of_nonneg (by
        linarith [hle (m + Pi.single i 1), hle (m - Pi.single i 1)]) (sq_nonneg _)
    have h2 : gridLaplacian h v m ≤ 2 * (A - v m) * ∑ i, 1 / h i ^ 2 := by
      rw [gridLaplacian, mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [mul_one_div]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
      linarith [(abs_le.mp (hv (m + Pi.single i 1))).2, (abs_le.mp (hv (m - Pi.single i 1))).2]
    have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hk (sub_nonneg.mpr hθ.2))
    have h4 := mul_le_mul_of_nonneg_right hcfl (sub_nonneg.mpr (abs_le.mp (hv m)).2)
    have h5 := mul_nonneg (mul_nonneg hk hθ.1) (neg_nonneg.mpr h1)
    linarith [hw m hm, (abs_le.mp (hδ m hm)).2]
  by_cases hj : j ∈ Ω
  · have hneg : ∀ v : (ι → ℤ) → ℝ, ∀ j,
        gridLaplacian h (fun j => -v j) j = -gridLaplacian h v j := fun v j => by
      simp only [gridLaplacian, ← sum_neg_distrib]
      exact sum_congr rfl fun i _ => by ring
    have h1 := key v w δ hv hδ hw0 hw j hj
    have h2 := key (fun j => -v j) (fun j => -w j) (fun j => -δ j) (fun j => by simpa using hv j)
      (fun j hj => by simpa using hδ j hj) (fun j hj => by simp [hw0 j hj])
      (fun j hj => by rw [hneg, hneg]; linarith [hw j hj]) j hj
    exact abs_le.mpr ⟨by linarith, h1⟩
  · rwa [hw0 j hj, abs_zero]

/-- **Convergence of the theta method for the heat equation.** `T` bounds the truncation error in
time divided by `k`, see `norm_sub_theta_rule_le` and `norm_sub_trapezoidal_rule_le`. Outside `Ω`
the discrete solution `U` has the boundary values. -/
theorem abs_heat_sub_le {h M : ι → ℝ} (hh : ∀ i, 0 < h i) (hM0 : ∀ i, 0 ≤ M i)
    {Ω : Finset (ι → ℤ)} {θ k T : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hk : 0 ≤ k) (hT0 : 0 ≤ T)
    (hcfl : 2 * k * (1 - θ) * ∑ i, 1 / h i ^ 2 ≤ 1) {u u' f : ℝ → (ι → ℝ) → ℝ}
    {u₁ u₂ u₃ : ℝ → ι → (ι → ℝ) → ℝ} {x : (ι → ℤ) → ι → ℝ} (hx : ∀ j i, x j i = j i * h i) {N : ℕ}
    (hu : ∀ n ≤ N, ∀ j ∈ Ω, ∀ i, ∀ t ∈ Set.Icc (-h i) (h i),
      HasDerivAt (fun t => u (n * k) (x j + Pi.single i t)) (u₁ (n * k) i (x j + Pi.single i t)) t ∧
      HasDerivAt (fun t => u₁ (n * k) i (x j + Pi.single i t))
        (u₂ (n * k) i (x j + Pi.single i t)) t ∧
      HasDerivAt (fun t => u₂ (n * k) i (x j + Pi.single i t))
        (u₃ (n * k) i (x j + Pi.single i t)) t)
    (hM : ∀ n ≤ N, ∀ j ∈ Ω, ∀ i, ∀ s ∈ Set.Icc (-h i) (h i), ∀ t ∈ Set.Icc (-h i) (h i),
      |u₃ (n * k) i (x j + Pi.single i t) - u₃ (n * k) i (x j + Pi.single i s)| ≤ M i * |t - s|)
    (hf : ∀ n ≤ N, ∀ j ∈ Ω,
      u' (n * k) (x j) = ∑ i, u₂ (n * k) i (x j) + f (n * k) (x j))
    (hT : ∀ n < N, ∀ j ∈ Ω, |u (n * k + k) (x j) - u (n * k) (x j) -
      k * (θ * u' (n * k + k) (x j) + (1 - θ) * u' (n * k) (x j))| ≤ k * T)
    {U : ℕ → (ι → ℤ) → ℝ} (hU0 : ∀ j, U 0 j = u 0 (x j))
    (hUb : ∀ n ≤ N, ∀ j ∉ Ω, U n j = u (n * k) (x j))
    (hU : ∀ n < N, ∀ j ∈ Ω, U (n + 1) j - U n j =
      k * (θ * (gridLaplacian h (U (n + 1)) j + f (n * k + k) (x j)) +
        (1 - θ) * (gridLaplacian h (U n) j + f (n * k) (x j)))) (j : ι → ℤ) :
    |u (N * k) (x j) - U N j| ≤ N * k * (T + ∑ i, M i / 12 * h i ^ 2) := by
  have hC0 : 0 ≤ ∑ i, M i / 12 * h i ^ 2 :=
    sum_nonneg fun i _ => mul_nonneg (div_nonneg (hM0 i) (by norm_num)) (sq_nonneg _)
  have hsucc : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) * k = n * k + k := fun n => by push_cast; ring
  have hcons : ∀ n ≤ N, ∀ j ∈ Ω, |gridLaplacian h (fun j => u (n * k) (x j)) j -
      ∑ i, u₂ (n * k) i (x j)| ≤ ∑ i, M i / 12 * h i ^ 2 := fun n hn j hj =>
    abs_gridLaplacian_sub_le hh hx (hu n hn j hj) (hM n hn j hj)
  have hsub : ∀ (v w : (ι → ℤ) → ℝ) (j), gridLaplacian h (fun j => v j - w j) j =
      gridLaplacian h v j - gridLaplacian h w j := fun v w j => by
    simp only [gridLaplacian, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  have key : ∀ n ≤ N, ∀ j, |u (n * k) (x j) - U n j| ≤
      n * k * (T + ∑ i, M i / 12 * h i ^ 2) := by
    intro n
    induction n with
    | zero => intro _ j; simp [hU0]
    | succ n ih =>
      intro hn j
      have hn' : n < N := hn
      refine (abs_theta_heat_step_le hθ hk hcfl (ih hn'.le) (Ω := Ω)
        (w := fun j => u ((n + 1 : ℕ) * k) (x j) - U (n + 1) j)
        (δ := fun j => (u ((n + 1 : ℕ) * k) (x j) - u (n * k) (x j)) - (U (n + 1) j - U n j) -
          k * (θ * gridLaplacian h (fun j => u ((n + 1 : ℕ) * k) (x j) - U (n + 1) j) j +
            (1 - θ) * gridLaplacian h (fun j => u (n * k) (x j) - U n j) j))
        (D := T + ∑ i, M i / 12 * h i ^ 2) (fun j hj => ?_) (by positivity)
        (fun j hj => by simp [hUb (n + 1) hn j hj]) (fun j _ => by ring) j).trans_eq
        (by push_cast; ring)
      have h1 := abs_le.mp (hcons (n + 1) hn j hj)
      have h2 := abs_le.mp (hcons n hn'.le j hj)
      have h3 := abs_le.mp (hT n hn' j hj)
      have h4 := hf (n + 1) hn j hj
      have h5 := hf n hn'.le j hj
      rw [hsub, hsub, hU n hn' j hj]
      rw [hsucc] at h1 h4 ⊢
      set C := ∑ i, M i / 12 * h i ^ 2
      have h6 := mul_nonneg hk hθ.1
      have h7 := mul_nonneg hk (sub_nonneg.mpr hθ.2)
      rw [h4, h5] at h3
      have a1 := mul_le_mul_of_nonneg_left h1.1 h6
      have a2 := mul_le_mul_of_nonneg_left h1.2 h6
      have a3 := mul_le_mul_of_nonneg_left h2.1 h7
      have a4 := mul_le_mul_of_nonneg_left h2.2 h7
      rw [abs_le]
      constructor <;> linarith [h3.1, h3.2]
  exact key N le_rfl j

end NumericalAnalysis
