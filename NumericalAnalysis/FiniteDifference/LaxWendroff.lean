/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FiniteDifference.EnergyIdentity
public import NumericalAnalysis.Analysis.Taylor

/-!
# Convergence of the Lax-Wendroff scheme

Transport equation with constant velocity on a periodic grid of any dimension: `G` is a finite
commutative group, for instance `Fin d → ZMod N`, and `φ : G → X` are the coordinates of the nodes.
In several dimensions the scheme is applied in one direction after the other.

## Main results

* `norm_laxWendroff_local_error_le`: local error `M / 6 (|ν| + |ν|³)`.
* `gridNorm_split_iterate_sub_le`: error of order two of the split scheme in any dimension.
-/

@[expose] public section

open Finset

namespace NumericalAnalysis

variable {G X E κ : Type*} [NormedAddCommGroup E]

section Local

variable [NormedSpace ℝ E]

/-- Second order Taylor formula at the origin, on both sides. -/
theorem norm_taylor_two_le {γ γ₁ γ₂ : ℝ → E} {M : ℝ} (h0 : ∀ t, HasDerivAt γ (γ₁ t) t)
    (h1 : ∀ t, HasDerivAt γ₁ (γ₂ t) t) (hM : ∀ t, ‖γ₂ t - γ₂ 0‖ ≤ M * |t|) (r : ℝ) :
    ‖γ r - γ 0 - r • γ₁ 0 - (r ^ 2 / 2) • γ₂ 0‖ ≤ M / 6 * |r| ^ 3 := by
  -- on the right of the origin
  have key : ∀ {γ γ₁ γ₂ : ℝ → E}, (∀ t, HasDerivAt γ (γ₁ t) t) → (∀ t, HasDerivAt γ₁ (γ₂ t) t) →
      (∀ t, ‖γ₂ t - γ₂ 0‖ ≤ M * |t|) → ∀ r, 0 ≤ r →
      ‖γ r - γ 0 - r • γ₁ 0 - (r ^ 2 / 2) • γ₂ 0‖ ≤ M / 6 * r ^ 3 := by
    intro γ γ₁ γ₂ h0 h1 hM r hr
    have d : ∀ t, HasDerivAt (fun t => γ t - γ 0 - t • γ₁ 0 - (t ^ 2 / 2) • γ₂ 0)
        (γ₁ t - γ₁ 0 - (t - 0) • γ₂ 0) t := fun t => by
      refine ((((h0 t).sub_const (γ 0)).sub ((hasDerivAt_id t).smul_const (γ₁ 0))).sub
        (((hasDerivAt_pow 2 t).div_const 2).smul_const (γ₂ 0))).congr_deriv ?_
      push_cast
      module
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := r)
      (f := fun t => γ t - γ 0 - t • γ₁ 0 - (t ^ 2 / 2) • γ₂ 0) (B := fun t => M / 6 * t ^ 3)
      (B' := fun t => M / 2 * t ^ 2) (fun t _ => (d t).continuousAt.continuousWithinAt)
      (fun t _ => (d t).hasDerivWithinAt) (by simp)
      (fun t => ((hasDerivAt_pow 3 t).const_mul (M / 6)).congr_deriv (by push_cast; ring))
      (fun t ht => ?_) (Set.right_mem_Icc.mpr hr)
    have h2 := norm_sub_sub_smul_deriv_le (L := M) ht.1 (fun s _ => h1 s) fun s hs => by
      have := hM s
      rw [abs_of_nonneg hs.1] at this
      rwa [sub_zero]
    simpa using h2
  rcases le_total 0 r with hr | hr
  · rw [abs_of_nonneg hr]
    exact key h0 h1 hM r hr
  · have h2 := key (γ := fun t => γ (-t)) (γ₁ := fun t => -γ₁ (-t)) (γ₂ := fun t => γ₂ (-t))
      (fun t => by
        have h := (h0 (-t)).scomp t (hasDerivAt_neg t)
        rw [neg_one_smul] at h
        exact h)
      (fun t => by
        have h := ((h1 (-t)).scomp t (hasDerivAt_neg t)).neg
        rw [neg_one_smul, neg_neg] at h
        exact h)
      (fun t => by simpa using hM (-t)) (-r) (by linarith)
    rw [abs_of_nonpos hr]
    simpa using h2

/-- **Local error of the Lax-Wendroff scheme.** `γ` is the solution along the direction of the
transport, with the grid spacing as unit of length. -/
theorem norm_laxWendroff_local_error_le {γ γ₁ γ₂ : ℝ → E} {M ν : ℝ} (hν : |ν| ≤ 1)
    (h0 : ∀ t, HasDerivAt γ (γ₁ t) t) (h1 : ∀ t, HasDerivAt γ₁ (γ₂ t) t)
    (hM : ∀ t, ‖γ₂ t - γ₂ 0‖ ≤ M * |t|) :
    ‖((ν ^ 2 + ν) / 2) • γ (-1) + (1 - ν ^ 2) • γ 0 + ((ν ^ 2 - ν) / 2) • γ 1 - γ (-ν)‖ ≤
      M / 6 * (|ν| + |ν| ^ 3) := by
  let R : ℝ → E := fun r => γ r - γ 0 - r • γ₁ 0 - (r ^ 2 / 2) • γ₂ 0
  have hR : ∀ r, ‖R r‖ ≤ M / 6 * |r| ^ 3 := norm_taylor_two_le h0 h1 hM
  have h2 : ((ν ^ 2 + ν) / 2) • γ (-1) + (1 - ν ^ 2) • γ 0 + ((ν ^ 2 - ν) / 2) • γ 1 - γ (-ν) =
      ((ν ^ 2 + ν) / 2) • R (-1) + ((ν ^ 2 - ν) / 2) • R 1 - R (-ν) := by
    simp only [R]; module
  have h3 : |(ν ^ 2 + ν) / 2| + |(ν ^ 2 - ν) / 2| = |ν| := by
    obtain ⟨h4, h5⟩ := abs_le.mp hν
    rcases le_total 0 ν with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (by positivity), abs_of_nonpos (by nlinarith)]; ring
    · rw [abs_of_nonpos h, abs_of_nonpos (by nlinarith), abs_of_nonneg (by nlinarith)]; ring
  have hm := hR (-1)
  have hp := hR 1
  have hν' := hR (-ν)
  rw [abs_neg, abs_one, one_pow, mul_one] at hm
  rw [abs_one, one_pow, mul_one] at hp
  rw [abs_neg] at hν'
  rw [h2]
  calc _ ≤ |(ν ^ 2 + ν) / 2| * (M / 6) + |(ν ^ 2 - ν) / 2| * (M / 6) + M / 6 * |ν| ^ 3 := by
        refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) hν')
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        gcongr
    _ = _ := by rw [← add_mul, h3]; ring

end Local

variable [Fintype G]

/-- The discrete `L²` norm, without the volume of the cells. -/
noncomputable def gridNorm (u : G → E) : ℝ := √(∑ j, ‖u j‖ ^ 2)

theorem gridNorm_eq (u : G → E) : gridNorm u = ‖WithLp.toLp 2 u‖ := by
  rw [gridNorm, ← PiLp.norm_sq_eq_of_L2 (fun _ => E), Real.sqrt_sq (norm_nonneg _)]

theorem gridNorm_add_le (u v : G → E) : gridNorm (u + v) ≤ gridNorm u + gridNorm v := by
  simp only [gridNorm_eq, WithLp.toLp_add]
  exact norm_add_le _ _

theorem gridNorm_le {u : G → E} {C : ℝ} (hu : ∀ j, ‖u j‖ ≤ C) (hC : 0 ≤ C) :
    gridNorm u ≤ √(Fintype.card G) * C := by
  rw [gridNorm, ← Real.sqrt_sq hC, ← Real.sqrt_mul (Nat.cast_nonneg _)]
  refine Real.sqrt_le_sqrt ((sum_le_sum fun j _ =>
    pow_le_pow_left₀ (norm_nonneg _) (hu j) 2).trans (le_of_eq ?_))
  simp

variable [AddCommGroup G] [InnerProductSpace ℝ E]

/-- The Lax-Wendroff scheme in the directions of the list, one after the other. -/
noncomputable def splitLaxWendroff (ν : κ → ℝ) (s : κ → G) : List κ → (G → E) → G → E
  | [], u => u
  | i :: l, u => laxWendroff (ν i) (s i) (splitLaxWendroff ν s l u)

omit [Fintype G] in
theorem laxWendroff_sub (ν : ℝ) (s : G) (u v : G → E) :
    laxWendroff ν s (u - v) = laxWendroff ν s u - laxWendroff ν s v := by
  ext j
  simp only [laxWendroff, threePoint, Pi.sub_apply]
  module

theorem gridNorm_laxWendroff_le {ν : ℝ} (hν : |ν| ≤ 1) (s : G) (u : G → E) :
    gridNorm (laxWendroff ν s u) ≤ gridNorm u :=
  Real.sqrt_le_sqrt (laxWendroff_energy_le hν s u)

omit [Fintype G] in
theorem splitLaxWendroff_sub (ν : κ → ℝ) (s : κ → G) (l : List κ) (u v : G → E) :
    splitLaxWendroff ν s l (u - v) = splitLaxWendroff ν s l u - splitLaxWendroff ν s l v := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [splitLaxWendroff, ih, laxWendroff_sub]

/-- **Stability in `L²`** of the split scheme, if every Courant number is at most one. -/
theorem gridNorm_splitLaxWendroff_le {ν : κ → ℝ} (hν : ∀ i, |ν i| ≤ 1) (s : κ → G) (l : List κ)
    (u : G → E) : gridNorm (splitLaxWendroff ν s l u) ≤ gridNorm u := by
  induction l with
  | nil => exact le_rfl
  | cons i l ih => exact (gridNorm_laxWendroff_le (hν i) _ _).trans ih

variable [AddCommGroup X] [Module ℝ X] {φ : G → X} {s : κ → G} {h : κ → X} {ν M : κ → ℝ}
  {g : X → E} {g₁ g₂ : κ → X → E}

/-- Error of one step of the split scheme, from the exact solution translated by `y`. -/
theorem gridNorm_splitLaxWendroff_sub_le (hν : ∀ i, |ν i| ≤ 1) (hM0 : ∀ i, 0 ≤ M i)
    (hper : ∀ i j y, g (φ (j + s i) + y) = g (φ j + h i + y))
    (h1 : ∀ i x (t : ℝ), HasDerivAt (fun t : ℝ => g (x + t • h i)) (g₁ i (x + t • h i)) t)
    (h2 : ∀ i x (t : ℝ), HasDerivAt (fun t : ℝ => g₁ i (x + t • h i)) (g₂ i (x + t • h i)) t)
    (hM : ∀ i x (t : ℝ), ‖g₂ i (x + t • h i) - g₂ i x‖ ≤ M i * |t|) (l : List κ) (y : X) :
    gridNorm (splitLaxWendroff ν s l (fun j => g (φ j + y)) -
      fun j => g (φ j + (y - (l.map fun i => ν i • h i).sum))) ≤
      √(Fintype.card G) * (l.map fun i => M i / 6 * (|ν i| + |ν i| ^ 3)).sum := by
  induction l with
  | nil => simp [splitLaxWendroff, gridNorm]
  | cons i l ih =>
    set z := y - (l.map fun i => ν i • h i).sum with hz
    have h3 : splitLaxWendroff ν s (i :: l) (fun j => g (φ j + y)) -
        (fun j => g (φ j + (y - ((i :: l).map fun i => ν i • h i).sum))) =
        laxWendroff (ν i) (s i) (splitLaxWendroff ν s l (fun j => g (φ j + y)) -
          fun j => g (φ j + z)) +
        (laxWendroff (ν i) (s i) (fun j => g (φ j + z)) - fun j => g (φ j + z + (-ν i) • h i)) := by
      have h4 : ∀ j, φ j + (y - ((i :: l).map fun i => ν i • h i).sum) =
          φ j + z + (-ν i) • h i := fun j => by
        rw [hz, List.map_cons, List.sum_cons]; module
      simp only [h4, laxWendroff_sub, splitLaxWendroff]
      abel
    have h5 : ∀ j, ‖(laxWendroff (ν i) (s i) (fun j => g (φ j + z)) -
        fun j => g (φ j + z + (-ν i) • h i)) j‖ ≤ M i / 6 * (|ν i| + |ν i| ^ 3) := fun j => by
      have h6 := norm_laxWendroff_local_error_le (γ := fun t => g (φ j + z + t • h i)) (hν i)
        (h1 i _) (h2 i _) (fun t => by simpa using hM i (φ j + z) t)
      have h7 : g (φ (j - s i) + z) = g (φ j + z + (-1 : ℝ) • h i) := by
        have := hper i (j - s i) (z - h i)
        rw [sub_add_cancel] at this
        rw [show φ (j - s i) + z = φ (j - s i) + h i + (z - h i) by abel, ← this]
        congr 1
        module
      have h8 : g (φ (j + s i) + z) = g (φ j + z + (1 : ℝ) • h i) := by
        rw [hper]
        congr 1
        module
      simpa only [Pi.sub_apply, laxWendroff, threePoint, h7, h8, zero_smul, add_zero] using h6
    rw [h3, List.map_cons, List.sum_cons, mul_add, add_comm (√_ * _)]
    exact (gridNorm_add_le _ _).trans (add_le_add ((gridNorm_laxWendroff_le (hν i) _ _).trans ih)
      (gridNorm_le h5 (by have := hM0 i; positivity)))

/-- **Convergence of the split Lax-Wendroff scheme in any dimension.** `h i` is the vector between
neighbours in the direction `i`, `g₁ i` and `g₂ i` are the derivatives of the initial datum along
`h i`, and `M i` bounds the third one, hence it is of the order of `‖h i‖³`. -/
theorem gridNorm_split_iterate_sub_le (hν : ∀ i, |ν i| ≤ 1) (hM0 : ∀ i, 0 ≤ M i)
    (hper : ∀ i j y, g (φ (j + s i) + y) = g (φ j + h i + y))
    (h1 : ∀ i x (t : ℝ), HasDerivAt (fun t : ℝ => g (x + t • h i)) (g₁ i (x + t • h i)) t)
    (h2 : ∀ i x (t : ℝ), HasDerivAt (fun t : ℝ => g₁ i (x + t • h i)) (g₂ i (x + t • h i)) t)
    (hM : ∀ i x (t : ℝ), ‖g₂ i (x + t • h i) - g₂ i x‖ ≤ M i * |t|) (l : List κ) (n : ℕ) :
    gridNorm ((splitLaxWendroff ν s l)^[n] (fun j => g (φ j)) -
      fun j => g (φ j - n • (l.map fun i => ν i • h i).sum)) ≤
      n * (√(Fintype.card G) * (l.map fun i => M i / 6 * (|ν i| + |ν i| ^ 3)).sum) := by
  set a := (l.map fun i => ν i • h i).sum
  induction n with
  | zero => simp [gridNorm]
  | succ n ih =>
    have h3 := gridNorm_splitLaxWendroff_sub_le hν hM0 hper h1 h2 hM l (-(n • a))
    have h4 := gridNorm_splitLaxWendroff_le hν s l
      ((splitLaxWendroff ν s l)^[n] (fun j => g (φ j)) - fun j => g (φ j + -(n • a)))
    rw [splitLaxWendroff_sub] at h4
    simp only [← sub_eq_add_neg] at h3 h4
    have h5 : ∀ j, φ j - (n + 1) • a = φ j + (-(n • a) - a) := fun j => by
      rw [succ_nsmul]; abel
    rw [Function.iterate_succ_apply']
    simp only [h5]
    have h6 := gridNorm_add_le
      (splitLaxWendroff ν s l ((splitLaxWendroff ν s l)^[n] fun j => g (φ j)) -
        splitLaxWendroff ν s l fun j => g (φ j - n • a))
      ((splitLaxWendroff ν s l fun j => g (φ j - n • a)) - fun j => g (φ j + (-(n • a) - a)))
    rw [sub_add_sub_cancel] at h6
    refine h6.trans ((add_le_add (h4.trans ih) h3).trans (le_of_eq ?_))
    push_cast
    ring

end NumericalAnalysis
