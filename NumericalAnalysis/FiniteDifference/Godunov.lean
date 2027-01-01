/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FiniteDifference.PositiveScheme
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Algebra.Order.Group.DenselyOrdered

/-!
# Godunov's barrier for linear schemes

A linear scheme replaces `u x` with `∑ i, w i • u (x + p i)`, see `positiveStep`. Comparison,
stability in the maximum norm with constant one and, on a line, preservation of monotone data are
all equivalent to `w i ≥ 0`. With such weights the order is one: the exact error for the datum
`‖x‖ ^ 2` is the variance of the stencil at every step, and it vanishes only for an exact shift.

## Main results

* `positiveStep_mono_iff`, `positiveStep_abs_le_iff`, `positiveStep_monotone_iff`: the equivalences.
* `positiveStep_iterate_norm_sq`: the error for the datum `‖x‖ ^ 2`, for any weights.
* `eq_single_of_isLittleO`: a positive scheme of order two is an exact shift, in any dimension.
* `godunov`: the same for a scheme on a line that preserves monotone data.
* `sum_fract_mul_le`: on a grid the variance is at least `∑ k, h k ^ 2 θ k (1 - θ k)`, with `θ k`
  the fractional parts of the displacement: on a line no positive scheme is better than upwind.
-/

@[expose] public section

open Finset Filter Topology Function
open scoped ContDiff RealInnerProductSpace

namespace NumericalAnalysis

variable {X ι κ : Type*} [Fintype ι] [Fintype κ]

section Weights

variable [AddCommGroup X] {p : ι → X}

/-- **Comparison** holds if and only if the weights are nonnegative. -/
theorem positiveStep_mono_iff (hp : Injective p) (w : ι → ℝ) :
    Monotone (positiveStep w p : (X → ℝ) → X → ℝ) ↔ ∀ i, 0 ≤ w i := by
  classical
  refine ⟨fun h i => ?_, fun h u v huv x => sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (huv _) (h i)⟩
  have h1 := h (show (0 : X → ℝ) ≤ Pi.single (p i) 1 from Pi.single_nonneg.mpr zero_le_one) 0
  simpa [positiveStep, Pi.single_apply, hp.eq_iff] using h1

/-- **Stability in the maximum norm** with constant one holds for a consistent scheme if and only if
the weights are nonnegative. -/
theorem positiveStep_abs_le_iff (hp : Injective p) {w : ι → ℝ} (hw1 : ∑ i, w i = 1) :
    (∀ u : X → ℝ, (∀ x, |u x| ≤ 1) → ∀ x, |positiveStep w p u x| ≤ 1) ↔ ∀ i, 0 ≤ w i := by
  refine ⟨fun h => ?_, fun h u hu x => by
    simpa using norm_positiveStep_le h hw1 p (u := u) (C := 1) (by simpa using hu) x⟩
  have h1 := h (extend p (fun i => (SignType.sign (w i) : ℝ)) 0) (fun x => ?_) 0
  · have h2 : positiveStep w p (extend p (fun i => (SignType.sign (w i) : ℝ)) 0) 0 = ∑ i, |w i| :=
      sum_congr rfl fun i _ => by rw [zero_add, hp.extend_apply, smul_eq_mul, self_mul_sign]
    have h3 : ∑ i, |w i| ≤ ∑ i, w i := by rw [hw1, ← h2]; exact (le_abs_self _).trans h1
    have h4 := (sum_eq_sum_iff_of_le fun i _ => le_abs_self (w i)).mp
      (le_antisymm (sum_le_sum fun i _ => le_abs_self (w i)) h3)
    exact fun i => by rw [h4 i (mem_univ i)]; exact abs_nonneg _
  · by_cases hx : ∃ i, p i = x
    · obtain ⟨i, rfl⟩ := hx
      rw [hp.extend_apply]
      rcases lt_trichotomy (w i) 0 with hi | hi | hi <;> simp [hi]
    · simp [extend_apply' _ _ _ hx]

/-- **Monotone data on a line stay monotone** if and only if the weights are nonnegative. The line
is any ordered group, such as a grid or the real numbers. -/
theorem positiveStep_monotone_iff [LinearOrder X] [IsOrderedAddMonoid X] [Nontrivial X]
    (hp : Injective p) (w : ι → ℝ) :
    (∀ u : X → ℝ, Monotone u → Monotone (positiveStep w p u)) ↔ ∀ i, 0 ≤ w i := by
  classical
  refine ⟨fun h i => ?_, fun h u hu x y hxy => sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (hu (by gcongr)) (h i)⟩
  obtain ⟨b, hb, hb'⟩ : ∃ b, p i < b ∧ ∀ j, p i < p j → b ≤ p j := by
    rcases (univ.filter fun j => p i < p j).eq_empty_or_nonempty with h1 | h1
    · obtain ⟨b, hb⟩ := exists_gt (p i)
      exact ⟨b, hb, fun j hj => absurd hj (filter_eq_empty_iff.mp h1 (mem_univ j))⟩
    · obtain ⟨j, hj, hj'⟩ := exists_min_image _ p h1
      exact ⟨p j, (mem_filter.mp hj).2, fun k hk => hj' k (mem_filter.mpr ⟨mem_univ k, hk⟩)⟩
  have h1 := h (fun x => if 0 ≤ x then 1 else 0) (fun x y hxy => by
    dsimp only
    split_ifs with hx hy
    exacts [le_rfl, absurd (hx.trans hxy) hy, zero_le_one, le_rfl]) (neg_le_neg hb.le)
  have h2 : ∀ j, (if b ≤ p j then (1 : ℝ) else 0) =
      (if p i ≤ p j then 1 else 0) - if j = i then 1 else 0 := fun j => by
    rcases lt_trichotomy (p j) (p i) with hj | hj | hj
    · have h3 : j ≠ i := by rintro rfl; exact hj.false
      simp [hj.not_ge, (hj.trans hb).not_ge, h3]
    · simp [hp hj, hb.not_ge]
    · have h3 : j ≠ i := by rintro rfl; exact hj.false
      simp [hj.le, hb' j hj, h3]
  simp only [positiveStep, le_neg_add_iff_add_le, add_zero, smul_eq_mul, h2, mul_sub,
    sum_sub_distrib] at h1
  simpa using h1

end Weights

section Order

variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] {w : ι → ℝ} {p : ι → X} {z : X}

/-- **The error for the datum `‖x‖ ^ 2`** is `n` times the variance of the stencil, whatever the
sign of the weights: the bound of `norm_positiveStep_iterate_sub_le` is attained. -/
theorem positiveStep_iterate_norm_sq (hw1 : ∑ i, w i = 1) (hz : ∑ i, w i • p i = z) (n : ℕ)
    (x : X) : (positiveStep w p)^[n] (fun y => ‖y‖ ^ 2) x =
      ‖x + n • z‖ ^ 2 + n * ∑ i, w i * ‖p i - z‖ ^ 2 := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have h1 := sum_mul_norm_sub_sq (p := fun i => x + n • z + p i) (z := x + n • z + z) hw1
      (by simp only [smul_add _ (x + n • z), sum_add_distrib, ← sum_smul, hw1, one_smul, hz])
    have h2 : ∀ i, x + p i + n • z = x + n • z + p i := fun i => by abel
    have h3 : x + (n + 1) • z = x + n • z + z := by rw [succ_nsmul]; abel
    simp only [add_sub_add_left_eq_sub] at h1
    rw [iterate_succ_apply', positiveStep]
    simp only [ih, h2, h3, smul_eq_mul, mul_add, sum_add_distrib, ← sum_mul, hw1]
    push_cast
    linarith

/-- A constant times `t ^ m` is not of order higher than two, if `m ≤ 2`. -/
private theorem eq_zero_of_isLittleO {c : ℝ} {m : ℕ} (hm : m ≤ 2)
    (h : (fun t : ℝ => t ^ m * c) =o[𝓝[>] 0] fun t => t ^ 2) : c = 0 := by
  refine abs_nonpos_iff.mp (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨t, ht, ht0, ht1⟩ := ((h.def hε).and (Ioo_mem_nhdsGT one_pos)).exists
  have h1 : 0 < t ^ m := pow_pos ht0 m
  rw [norm_mul, Real.norm_of_nonneg h1.le, Real.norm_of_nonneg (sq_nonneg t),
    Real.norm_eq_abs] at ht
  have h2 : ε * t ^ 2 ≤ ε * t ^ m :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht0.le ht1.le hm) hε.le
  rw [zero_add]
  exact le_of_mul_le_mul_left (by linarith) h1

/-- **Order two fixes the first moments of the stencil**: the weights have sum one, the barycentre
is the displacement and the variance is zero. -/
theorem moments_of_isLittleO (h : ∀ g : X → ℝ, ContDiff ℝ ω g →
      (fun t : ℝ => ∑ i, w i * g (t • p i) - g (t • z)) =o[𝓝[>] 0] fun t => t ^ 2) :
    ∑ i, w i = 1 ∧ ∑ i, w i • p i = z ∧ ∑ i, w i * ‖p i - z‖ ^ 2 = 0 := by
  have h1 : ∑ i, w i = 1 := sub_eq_zero.mp <| eq_zero_of_isLittleO (m := 0) (by norm_num) <| by
    simpa using h (fun _ => 1) contDiff_const
  have h2 : ∑ i, w i • p i = z := by
    have h3 := h (fun y => ⟪∑ i, w i • p i - z, y⟫) (contDiff_const.inner ℝ contDiff_id)
    refine sub_eq_zero.mp (inner_self_eq_zero (𝕜 := ℝ).mp
      (eq_zero_of_isLittleO (m := 1) (by norm_num) (h3.congr_left fun t => ?_)))
    conv_rhs => rw [pow_one, inner_sub_right, inner_sum]
    simp only [inner_smul_right, mul_sub, mul_sum]
    exact congrArg₂ _ (sum_congr rfl fun i _ => by ring) rfl
  refine ⟨h1, h2, ?_⟩
  rw [sum_mul_norm_sub_sq h1 h2]
  refine eq_zero_of_isLittleO (m := 2) le_rfl
    ((h (fun y => ‖y‖ ^ 2) (contDiff_norm_sq ℝ)).congr_left fun t => ?_)
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_sub, mul_sum]
  exact congrArg₂ _ (sum_congr rfl fun i _ => by ring) rfl

/-- **A positive scheme of order two is an exact shift**, in any dimension. -/
theorem eq_single_of_isLittleO [DecidableEq ι] (hp : Injective p) (hw : ∀ i, 0 ≤ w i)
    (h : ∀ g : X → ℝ, ContDiff ℝ ω g →
      (fun t : ℝ => ∑ i, w i * g (t • p i) - g (t • z)) =o[𝓝[>] 0] fun t => t ^ 2) :
    ∃ i, p i = z ∧ w = Pi.single i 1 := by
  obtain ⟨h1, -, h2⟩ := moments_of_isLittleO h
  have h3 := (sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)).mp h2
  obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero (h1.trans_ne one_ne_zero)
  have h4 : ∀ j, w j ≠ 0 → p j = z := fun j hj => by
    simpa [hj, sub_eq_zero] using h3 j (mem_univ j)
  have h5 : ∀ j, j ≠ i → w j = 0 := fun j hj => by
    by_contra hj'
    exact hj (hp ((h4 j hj').trans (h4 i hi).symm))
  refine ⟨i, h4 i hi, funext fun j => ?_⟩
  rcases eq_or_ne j i with rfl | hj
  · rw [Pi.single_eq_same, ← h1, sum_eq_single j (fun k _ hk => h5 k hk) (by simp)]
  · rw [Pi.single_eq_of_ne hj, h5 j hj]

end Order

/-- **Godunov's theorem**: a linear scheme on a uniform grid that preserves monotone data and has
order two is an exact shift, so that the Courant number is an integer. -/
theorem godunov [DecidableEq ι] {w : ι → ℝ} {p : ι → ℤ} (hp : Injective p) {z : ℝ}
    (hmono : ∀ u : ℤ → ℝ, Monotone u → Monotone (positiveStep w p u))
    (h : ∀ g : ℝ → ℝ, ContDiff ℝ ω g →
      (fun t : ℝ => ∑ i, w i * g (t * p i) - g (t * z)) =o[𝓝[>] 0] fun t => t ^ 2) :
    ∃ i, (p i : ℝ) = z ∧ w = Pi.single i 1 :=
  eq_single_of_isLittleO (Int.cast_injective.comp hp) ((positiveStep_monotone_iff hp w).mp hmono) h

/-- **The smallest variance on a grid** of any dimension with spacings `h`: `z` is the displacement
in units of the grid. -/
theorem sum_fract_mul_le {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (p : ι → κ → ℤ)
    {z : κ → ℝ} (hz : ∀ k, ∑ i, w i * p i k = z k) (h : κ → ℝ) :
    ∑ k, h k ^ 2 * (Int.fract (z k) * (1 - Int.fract (z k))) ≤
      ∑ i, w i * ∑ k, (h k * (p i k - z k)) ^ 2 := by
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun k _ => ?_
  have h1 : ∀ i, 0 ≤ w i * (((p i k : ℝ) - ⌊z k⌋) * (p i k - ⌊z k⌋ - 1)) := fun i => by
    refine mul_nonneg (hw i) ?_
    have h2 : 0 ≤ (p i k - ⌊z k⌋) * (p i k - ⌊z k⌋ - 1) := by
      rcases le_or_gt (p i k - ⌊z k⌋) 0 with h3 | h3
      · exact mul_nonneg_of_nonpos_of_nonpos h3 (by omega)
      · exact mul_nonneg h3.le (by omega)
    exact_mod_cast h2
  have h2 : ∑ i, w i * (h k * (p i k - z k)) ^ 2 - h k ^ 2 * (Int.fract (z k) *
      (1 - Int.fract (z k))) = h k ^ 2 * (∑ i, w i * (((p i k : ℝ) - ⌊z k⌋) * (p i k - ⌊z k⌋ - 1)) +
      (2 * ⌊z k⌋ + 1 - 2 * z k) * (∑ i, w i * p i k - z k) +
      (z k ^ 2 - ⌊z k⌋ * (⌊z k⌋ + 1)) * (∑ i, w i - 1)) := by
    have h3 : ∑ i, w i * (h k * (p i k - z k)) ^ 2 = h k ^ 2 *
        (∑ i, w i * (((p i k : ℝ) - ⌊z k⌋) * (p i k - ⌊z k⌋ - 1)) +
          (2 * ⌊z k⌋ + 1 - 2 * z k) * ∑ i, w i * p i k +
          (z k ^ 2 - ⌊z k⌋ * (⌊z k⌋ + 1)) * ∑ i, w i) := by
      simp only [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [h3, Int.fract]
    ring
  rw [hz, hw1, sub_self, mul_zero, sub_self, mul_zero, add_zero, add_zero] at h2
  have h3 := mul_nonneg (sq_nonneg (h k)) (sum_nonneg fun i (_ : i ∈ univ) => h1 i)
  linarith

/-- **No positive scheme on a uniform grid is better than upwind**: if the displacement has
fractional part `θ` in units of the grid, the error for the datum `x ^ 2` is at least
`n θ (1 - θ) h ^ 2`. -/
theorem le_positiveStep_iterate_sq {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (p : ι → ℤ) {z : ℝ} (hz : ∑ i, w i * p i = z) (h : ℝ) (n : ℕ) (x : ℝ) :
    n * (h ^ 2 * (Int.fract z * (1 - Int.fract z))) ≤
      (positiveStep w fun i => h * p i)^[n] (fun y => y ^ 2) x - (x + n * (h * z)) ^ 2 := by
  have h1 := positiveStep_iterate_norm_sq (p := fun i => h * (p i : ℝ)) (z := h * z) hw1
    (by rw [← hz, mul_sum]; exact sum_congr rfl fun i _ => by rw [smul_eq_mul]; ring) n x
  have h2 := sum_fract_mul_le hw hw1 (fun i (_ : Unit) => p i) (fun _ => hz) fun _ => h
  simp only [Real.norm_eq_abs, sq_abs, nsmul_eq_mul, ← mul_sub] at h1
  rw [h1, add_sub_cancel_left]
  simpa using mul_le_mul_of_nonneg_left h2 n.cast_nonneg

end NumericalAnalysis
