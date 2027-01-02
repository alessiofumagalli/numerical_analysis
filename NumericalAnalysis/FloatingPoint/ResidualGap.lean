/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.LinearAlgebra.Matrix.ComponentwiseConditioning

/-!
# Residuals computed by recurrences

The conjugate gradients and many other iterative methods update the approximation and its residual
with the same corrections: `x (j + 1) = x j + s j` and `r (j + 1) = r j - A (s j)`. With errors in
these operations `r k` often goes to zero, while the true residual `b - A (x k)` does not. Their
difference, the residual gap, limits the attainable accuracy. Nothing is assumed on the corrections
`s j`, which can have any error.

## Main results

* `residual_gap_eq`: the gap is the sum of the errors, without amplification.
* `norm_residual_gap_le`, `norm_residual_gap_le_of_norm_le`: theorem of Greenbaum, with the
  constants.
* `norm_residual_gap_float_le`: the case of matrices, with the products by `A` and the sums in two
  precisions.
-/

@[expose] public section

open Finset

namespace NumericalAnalysis

/-- **The residual gap** is the sum of the errors of the two recurrences. -/
theorem residual_gap_eq {R V W : Type*} [Ring R] [AddCommGroup V] [Module R V] [AddCommGroup W]
    [Module R W] (A : V →ₗ[R] W) (b : W) (x s : ℕ → V) (r : ℕ → W) (k : ℕ) :
    b - A (x k) - r k = b - A (x 0) - r 0 -
      ∑ j ∈ range k, (A (x (j + 1) - (x j + s j)) + (r (j + 1) - (r j - A (s j)))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ← sub_sub, ← ih]
    simp only [map_sub, map_add]
    abel

variable {𝕜 V W : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W] {A : V →L[𝕜] W} {b : W} {x s : ℕ → V} {r : ℕ → W} {k : ℕ}

/-- **Bound of the residual gap** (Greenbaum). The sums have the relative errors `u` and `u'` with
respect to the previous values, `v` and `w j` with respect to the corrections: `w j` contains the
error of the product by `A`, which can change at each step. -/
theorem norm_residual_gap_le {u v u' : ℝ} {w : ℕ → ℝ} (hu' : 0 ≤ u') (hw : ∀ j, 0 ≤ w j)
    (hx : ∀ j < k, ‖x (j + 1) - (x j + s j)‖ ≤ u * ‖x j‖ + v * ‖s j‖)
    (hr : ∀ j < k, ‖r (j + 1) - (r j - A (s j))‖ ≤ u' * ‖r j‖ + w j * ‖s j‖) :
    ‖b - A (x k) - r k‖ ≤ (1 + u') ^ k * (‖b - A (x 0) - r 0‖ +
      ∑ j ∈ range k, (‖A‖ * (u * ‖x j‖ + v * ‖s j‖) + u' * ‖b - A (x j)‖ + w j * ‖s j‖)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := ih (fun j hj => hx j (by omega)) (fun j hj => hr j (by omega))
    have h2 := hx k k.lt_succ_self
    have h3 := hr k k.lt_succ_self
    have h4 : b - A (x (k + 1)) - r (k + 1) = b - A (x k) - r k -
        (A (x (k + 1) - (x k + s k)) + (r (k + 1) - (r k - A (s k)))) := by
      simp only [map_sub, map_add]
      abel
    have h5 : ‖r k‖ ≤ ‖b - A (x k)‖ + ‖b - A (x k) - r k‖ := by
      simpa using norm_sub_le (b - A (x k)) (b - A (x k) - r k)
    have h6 := (A.le_opNorm (x (k + 1) - (x k + s k))).trans
      (mul_le_mul_of_nonneg_left h2 (norm_nonneg A))
    have h7 : 0 ≤ ‖A‖ * (u * ‖x k‖ + v * ‖s k‖) + u' * ‖b - A (x k)‖ + w k * ‖s k‖ := by
      have := (norm_nonneg _).trans h6
      have := hw k
      positivity
    have h8 : 1 ≤ (1 + u') ^ (k + 1) := one_le_pow₀ (by linarith)
    rw [sum_range_succ, h4]
    calc _ ≤ ‖b - A (x k) - r k‖ + (‖A (x (k + 1) - (x k + s k))‖ +
          ‖r (k + 1) - (r k - A (s k))‖) :=
          (norm_sub_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
      _ ≤ (1 + u') * ‖b - A (x k) - r k‖ + (‖A‖ * (u * ‖x k‖ + v * ‖s k‖) +
          u' * ‖b - A (x k)‖ + w k * ‖s k‖) := by
          linarith [mul_le_mul_of_nonneg_left h5 hu']
      _ ≤ (1 + u') * ((1 + u') ^ k * (‖b - A (x 0) - r 0‖ + ∑ j ∈ range k, (‖A‖ *
          (u * ‖x j‖ + v * ‖s j‖) + u' * ‖b - A (x j)‖ + w j * ‖s j‖))) + (1 + u') ^ (k + 1) *
          (‖A‖ * (u * ‖x k‖ + v * ‖s k‖) + u' * ‖b - A (x k)‖ + w k * ‖s k‖) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 (by linarith)) (le_mul_of_one_le_left h7 h8)
      _ = _ := by ring

/-- **Bound of the residual gap with the largest iterate** (Greenbaum): it is proportional to the
number of steps, to the errors and to the largest norm of an iterate, which can be much larger than
the norm of the solution. -/
theorem norm_residual_gap_le_of_norm_le {u v u' w X D : ℝ} (hu : 0 ≤ u) (hu' : 0 ≤ u') (hw : 0 ≤ w)
    (hv : 0 ≤ v) (hv1 : v < 1) (hX : ∀ j ≤ k, ‖x j‖ ≤ X) (hD : ∀ j < k, ‖b - A (x j)‖ ≤ D)
    (hx : ∀ j < k, ‖x (j + 1) - (x j + s j)‖ ≤ u * ‖x j‖ + v * ‖s j‖)
    (hr : ∀ j < k, ‖r (j + 1) - (r j - A (s j))‖ ≤ u' * ‖r j‖ + w * ‖s j‖) :
    ‖b - A (x k) - r k‖ ≤ (1 + u') ^ k * (‖b - A (x 0) - r 0‖ +
      k * (‖A‖ * u * X + u' * D + (‖A‖ * v + w) * ((2 + u) / (1 - v) * X))) := by
  have hA := norm_nonneg A
  have hs : ∀ j < k, ‖s j‖ ≤ (2 + u) / (1 - v) * X := fun j hj => by
    have h1 : ‖s j‖ ≤ ‖x (j + 1)‖ + ‖x j‖ + ‖x (j + 1) - (x j + s j)‖ := by
      have h2 := norm_sub_le (x (j + 1) - x j) (x (j + 1) - (x j + s j))
      have h3 := norm_sub_le (x (j + 1)) (x j)
      rw [show x (j + 1) - x j - (x (j + 1) - (x j + s j)) = s j by abel] at h2
      linarith
    have h2 := hX (j + 1) hj
    have h3 := hX j hj.le
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    linarith [hx j hj, mul_le_mul_of_nonneg_left h3 hu]
  refine (norm_residual_gap_le hu' (fun _ => hw) hx hr).trans ?_
  gcongr
  rw [← nsmul_eq_mul, ← card_range k, card_range k]
  refine (sum_le_card_nsmul (range k) _ (‖A‖ * u * X + u' * D + (‖A‖ * v + w) *
    ((2 + u) / (1 - v) * X)) fun j hj => ?_).trans_eq (by rw [card_range])
  have h1 := mem_range.mp hj
  have h2 := mul_le_mul_of_nonneg_left (hX j h1.le) (mul_nonneg hA hu)
  have h3 := mul_le_mul_of_nonneg_left (hD j h1) hu'
  have h4 := mul_le_mul_of_nonneg_left (hs j h1) (add_nonneg (mul_nonneg hA hv) hw)
  linarith

/-! ### Matrices -/

/-- Rounding errors of `x + a p`, one product and one sum. -/
theorem abs_float_axpy_sub_le {x t ε δ u : ℝ} (hε : |ε| ≤ u) (hδ : |δ| ≤ u) :
    |(x + t * (1 + ε)) * (1 + δ) - (x + t)| ≤ u * |x| + ((1 + u) ^ 2 - 1) * |t| := by
  have hu : 0 ≤ u := (abs_nonneg _).trans hε
  have h1 : |ε + δ + ε * δ| ≤ u + u + u * u :=
    (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hε hδ))
      ((abs_mul _ _).trans_le (mul_le_mul hε hδ (abs_nonneg _) hu)))
  calc _ = |δ * x + (ε + δ + ε * δ) * t| := by congr 1; ring
    _ ≤ |δ| * |x| + |ε + δ + ε * δ| * |t| := by
        rw [← abs_mul, ← abs_mul]
        exact abs_add_le _ _
    _ ≤ u * |x| + (u + u + u * u) * |t| := by gcongr
    _ = _ := by ring

open scoped Matrix.Norms.Operator
open Matrix in
/-- **Recurrences with rounding errors**: the sums have the roundoff `u`, the products by `A` the
relative error `γ` by components, for instance `n v / (1 - n v)` with the roundoff `v`. The lowest
precision limits the accuracy. Maximum norms. -/
theorem norm_residual_gap_float_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {x p : ℕ → Fin n → ℝ} {r q : ℕ → Fin m → ℝ} {a : ℕ → ℝ} {k : ℕ} {u γ X D : ℝ} (hγ : 0 ≤ γ)
    (hu : 0 ≤ u) (hu1 : (1 + u) ^ 2 < 2)
    (hq : ∀ j < k, ∀ i, |q j i - (A *ᵥ p j) i| ≤ γ * ∑ l, |A i l| * |p j l|)
    (hx : ∀ j < k, ∀ i, ∃ ε δ, |ε| ≤ u ∧ |δ| ≤ u ∧
      x (j + 1) i = (x j i + a j * p j i * (1 + ε)) * (1 + δ))
    (hr : ∀ j < k, ∀ i, ∃ ε δ, |ε| ≤ u ∧ |δ| ≤ u ∧
      r (j + 1) i = (r j i + -(a j * q j i) * (1 + ε)) * (1 + δ))
    (hX : ∀ j ≤ k, ‖x j‖ ≤ X) (hD : ∀ j < k, ‖b - A *ᵥ x j‖ ≤ D) :
    ‖b - A *ᵥ x k - r k‖ ≤ (1 + u) ^ k * (‖b - A *ᵥ x 0 - r 0‖ + k * (u * (‖A‖ * X + D) +
      ((1 + u) ^ 2 * (2 + γ) - 2) * ((2 + u) / (2 - (1 + u) ^ 2)) * (‖A‖ * X))) := by
  let L : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ) :=
    ⟨A.mulVecLin, A.mulVecLin.continuous_of_finiteDimensional⟩
  have hL : ‖L‖ = ‖A‖ := (linfty_opNorm_eq_opNorm A).symm
  have h1 : 1 ≤ (1 + u) ^ 2 := one_le_pow₀ (by linarith)
  have h2 : ∀ (v : Fin n → ℝ) i, ∑ l, |A i l| * |v l| ≤ ‖A‖ * ‖v‖ := fun v i => by
    have h3 := (le_abs_self _).trans ((norm_le_pi_norm (A.map abs *ᵥ |v|) i).trans
      (linfty_opNorm_mulVec _ _))
    rwa [norm_abs_eq_norm, norm_map_abs] at h3
  have hw : 0 ≤ ((1 + u) ^ 2 * (1 + γ) - 1) * ‖A‖ :=
    mul_nonneg (by nlinarith) (norm_nonneg A)
  have h := norm_residual_gap_le_of_norm_le (A := L) (b := b) (x := x) (s := fun j => a j • p j)
    (r := r) (k := k) (u := u) (v := (1 + u) ^ 2 - 1) (u' := u)
    (w := ((1 + u) ^ 2 * (1 + γ) - 1) * ‖A‖) (X := X) (D := D) hu hu hw (by linarith)
    (by linarith) hX hD (fun j hj => ?_) fun j hj => ?_
  · refine h.trans_eq ?_
    rw [hL]
    change (1 + u) ^ k * (‖b - A *ᵥ x 0 - r 0‖ + _) = _
    rw [show (1 : ℝ) - ((1 + u) ^ 2 - 1) = 2 - (1 + u) ^ 2 by ring]
    ring
  · have h3 : 0 ≤ u * ‖x j‖ + ((1 + u) ^ 2 - 1) * ‖a j • p j‖ :=
      add_nonneg (by positivity) (mul_nonneg (by linarith) (norm_nonneg _))
    refine (pi_norm_le_iff_of_nonneg h3).mpr fun i => ?_
    obtain ⟨ε, δ, hε, hδ, h4⟩ := hx j hj i
    change |x (j + 1) i - (x j i + a j * p j i)| ≤ _
    rw [h4]
    refine (abs_float_axpy_sub_le hε hδ).trans (add_le_add (mul_le_mul_of_nonneg_left
      (norm_le_pi_norm (x j) i) hu) (mul_le_mul_of_nonneg_left ?_ (by linarith)))
    exact norm_le_pi_norm (a j • p j) i
  · have h3 : 0 ≤ u * ‖r j‖ + ((1 + u) ^ 2 * (1 + γ) - 1) * ‖A‖ * ‖a j • p j‖ :=
      add_nonneg (by positivity) (mul_nonneg hw (norm_nonneg _))
    refine (pi_norm_le_iff_of_nonneg h3).mpr fun i => ?_
    obtain ⟨ε, δ, hε, hδ, h4⟩ := hr j hj i
    have h5 := abs_float_axpy_sub_le (x := r j i) (t := -(a j * q j i)) hε hδ
    have h6 := mul_le_mul_of_nonneg_left (hq j hj i) (abs_nonneg (a j))
    have h7 := mul_le_mul_of_nonneg_left (h2 (p j) i) (abs_nonneg (a j))
    have h8 : |a j * q j i| ≤ (1 + γ) * (|a j| * ∑ l, |A i l| * |p j l|) := by
      have h9 : |(A *ᵥ p j) i| ≤ ∑ l, |A i l| * |p j l| := abs_mulVec_le A (p j) i
      have h10 := abs_sub_abs_le_abs_sub (q j i) ((A *ᵥ p j) i)
      rw [abs_mul]
      nlinarith [abs_nonneg (a j)]
    have h9 : (A *ᵥ (a j • p j)) i = a j * (A *ᵥ p j) i := by rw [mulVec_smul]; rfl
    have h10 : |r (j + 1) i - (r j i - a j * (A *ᵥ p j) i)| ≤
        |r (j + 1) i - (r j i + -(a j * q j i))| + |a j| * |q j i - (A *ᵥ p j) i| := by
      rw [← abs_mul, show r (j + 1) i - (r j i - a j * (A *ᵥ p j) i) =
        r (j + 1) i - (r j i + -(a j * q j i)) - a j * (q j i - (A *ᵥ p j) i) by ring]
      exact abs_sub _ _
    change |r (j + 1) i - (r j i - (A *ᵥ (a j • p j)) i)| ≤ _
    rw [h9, norm_smul, Real.norm_eq_abs]
    rw [h4] at h10 ⊢
    rw [abs_neg] at h5
    have h11 := mul_le_mul_of_nonneg_left h8 (by linarith : 0 ≤ (1 + u) ^ 2 - 1)
    have h12 := mul_le_mul_of_nonneg_left (norm_le_pi_norm (r j) i) hu
    have h13 := mul_le_mul_of_nonneg_left h7 (by nlinarith : 0 ≤ (1 + u) ^ 2 * (1 + γ) - 1)
    rw [Real.norm_eq_abs] at h12
    linarith

end NumericalAnalysis
