/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Analysis.Inequalities
public import NumericalAnalysis.Quadrature.MidpointTrapezoid

/-!
# The leapfrog scheme for wave problems

The system `E' = Cᵀ H - J`, `H' = -C E - K` in two inner product spaces, with the unknowns on
staggered time levels: `E n` at the time `n k` and `H n` at `(n + 1 / 2) k`. It contains Maxwell's
equations discretized in space, with `C` the curl and the products weighted by the material
coefficients, and the acoustic equations, with `C` the gradient.

## Main results

* `IsLeapfrog.energy_succ`: the balance of the discrete energy, that is conserved without sources.
* `IsLeapfrog.norm_le`: stability under the condition `k ‖C‖ < 2`, with explicit constants.
* `exists_leapfrog_unbounded`: the condition is sharp.
* `IsLeapfrog.inner_gauss`: the constraint on the divergence is preserved exactly.
* `hasDerivAt_wave_energy`: the balance of the energy before the discretization in time.
* `leapfrog_convergence`: convergence of order two in time.
-/

@[expose] public section

open Finset
open scoped RealInnerProductSpace

namespace NumericalAnalysis

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] {C : V →L[ℝ] W} {k γ : ℝ} {J E : ℕ → V} {K H : ℕ → W}

/-- The leapfrog scheme with sources `J` and `K`. -/
structure IsLeapfrog (C : V →L[ℝ] W) (k : ℝ) (J : ℕ → V) (K : ℕ → W) (E : ℕ → V) (H : ℕ → W) :
    Prop where
  ampere : ∀ n v, ⟪E (n + 1) - E n, v⟫ = k * (⟪H n, C v⟫ - ⟪J n, v⟫)
  faraday : ∀ n w, ⟪H (n + 1) - H n, w⟫ = -k * (⟪C (E (n + 1)), w⟫ + ⟪K n, w⟫)

/-- The discrete energy. The last term makes it exact: it is `‖E n‖² + ⟪H⁺, H⁻⟫`, with `H` before
and after the time `n k`. -/
noncomputable def leapfrogEnergy (C : V →L[ℝ] W) (k : ℝ) (e : V) (h : W) : ℝ :=
  ‖e‖ ^ 2 + ‖h‖ ^ 2 + k * ⟪h, C e⟫

/-- **Balance of the discrete energy.** -/
theorem IsLeapfrog.energy_succ (h : IsLeapfrog C k J K E H) (n : ℕ) :
    leapfrogEnergy C k (E (n + 1)) (H (n + 1)) = leapfrogEnergy C k (E n) (H n) -
      k * (⟪J n, E (n + 1) + E n⟫ + ⟪K n, H (n + 1) + H n⟫) := by
  have h1 := h.ampere n (E (n + 1) + E n)
  have h2 := h.faraday n (H (n + 1))
  have h3 := h.faraday n (H n)
  simp only [leapfrogEnergy]
  simp only [map_add, inner_add_right, inner_sub_left, real_inner_self_eq_norm_sq] at h1 h2 h3 ⊢
  linarith [real_inner_comm (E n) (E (n + 1)), real_inner_comm (H n) (H (n + 1)),
    congrArg (k * ·) (real_inner_comm (H (n + 1)) (C (E (n + 1)))),
    congrArg (k * ·) (real_inner_comm (H n) (C (E (n + 1))))]

/-- **The discrete energy is a norm** if `k γ < 2`, with `γ` a bound of `C`. -/
theorem leapfrogEnergy_bounds (hk : 0 ≤ k) (hγ : 0 ≤ γ) (hC : ∀ v, ‖C v‖ ≤ γ * ‖v‖) (e : V)
    (h : W) :
    (1 - k * γ / 2) * (‖e‖ ^ 2 + ‖h‖ ^ 2) ≤ leapfrogEnergy C k e h ∧
      leapfrogEnergy C k e h ≤ (1 + k * γ / 2) * (‖e‖ ^ 2 + ‖h‖ ^ 2) := by
  have h1 : |⟪h, C e⟫| ≤ γ * (‖h‖ * ‖e‖) :=
    (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (hC e) (norm_nonneg h)).trans
      (le_of_eq (by ring)))
  have h2 : γ * (‖h‖ * ‖e‖) ≤ γ * ((‖e‖ ^ 2 + ‖h‖ ^ 2) / 2) := by
    gcongr
    linarith [sq_nonneg (‖h‖ - ‖e‖)]
  have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) hk
  have h4 : |k * ⟪h, C e⟫| ≤ k * (γ * ((‖e‖ ^ 2 + ‖h‖ ^ 2) / 2)) := by
    rwa [abs_mul, abs_of_nonneg hk]
  rw [abs_le] at h4
  rw [leapfrogEnergy]
  constructor <;> linarith [h4.1, h4.2]

/-- **Stability of the leapfrog scheme** under the condition `k γ < 2`. -/
theorem IsLeapfrog.norm_le (h : IsLeapfrog C k J K E H) (hk : 0 ≤ k) (hγ : 0 ≤ γ)
    (hC : ∀ v, ‖C v‖ ≤ γ * ‖v‖) (hcfl : k * γ < 2) (n : ℕ) :
    √(‖E n‖ ^ 2 + ‖H n‖ ^ 2) ≤
      √((2 + k * γ) / (2 - k * γ)) * √(‖E 0‖ ^ 2 + ‖H 0‖ ^ 2) +
        2 / (2 - k * γ) * (k * ∑ j ∈ range n, √(‖J j‖ ^ 2 + ‖K j‖ ^ 2)) := by
  set s := 1 - k * γ / 2 with hs
  have hs0 : 0 < s := by linarith
  set N : ℕ → ℝ := fun n => √(‖E n‖ ^ 2 + ‖H n‖ ^ 2) with hN
  set e : ℕ → ℝ := fun n => √(leapfrogEnergy C k (E n) (H n)) with he
  set ρ : ℕ → ℝ := fun n => √(‖J n‖ ^ 2 + ‖K n‖ ^ 2) with hρ
  have hE0 : ∀ n, 0 ≤ leapfrogEnergy C k (E n) (H n) := fun n =>
    le_trans (by positivity) (leapfrogEnergy_bounds hk hγ hC (E n) (H n)).1
  have he2 : ∀ n, e n ^ 2 = leapfrogEnergy C k (E n) (H n) := fun n => Real.sq_sqrt (hE0 n)
  have hN2 : ∀ n, N n ^ 2 = ‖E n‖ ^ 2 + ‖H n‖ ^ 2 := fun n => Real.sq_sqrt (by positivity)
  have hNe : ∀ n, √s * N n ≤ e n := fun n => by
    rw [hN, he, ← Real.sqrt_mul hs0.le]
    exact Real.sqrt_le_sqrt (leapfrogEnergy_bounds hk hγ hC (E n) (H n)).1
  have hss : 0 < √s := Real.sqrt_pos.2 hs0
  -- one step
  have hstep : ∀ n, √s * e (n + 1) ≤ √s * e n + k * ρ n := fun n => by
    have h1 := h.energy_succ n
    have h2 : |⟪J n, E (n + 1) + E n⟫ + ⟪K n, H (n + 1) + H n⟫| ≤ ρ n * (N (n + 1) + N n) := by
      have h3 : ∀ m, |⟪J n, E m⟫ + ⟪K n, H m⟫| ≤ ρ n * N m := fun m => by
        refine (abs_add_le _ _).trans ((add_le_add (abs_real_inner_le_norm _ _)
          (abs_real_inner_le_norm _ _)).trans ?_)
        refine le_of_sq_le_sq ?_ (by positivity)
        rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        linarith [sq_nonneg (‖J n‖ * ‖H m‖ - ‖K n‖ * ‖E m‖)]
      rw [inner_add_right, inner_add_right, mul_add]
      calc _ = |(⟪J n, E (n + 1)⟫ + ⟪K n, H (n + 1)⟫) + (⟪J n, E n⟫ + ⟪K n, H n⟫)| := by
            congr 1; ring
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add (h3 _) (h3 _))
    have h4 : e (n + 1) ^ 2 ≤ e n ^ 2 + k * (ρ n * (N (n + 1) + N n)) := by
      rw [he2, he2, h1]
      linarith [mul_le_mul_of_nonneg_left (neg_le_of_abs_le h2) hk]
    have hρ0 : 0 ≤ k * ρ n := mul_nonneg hk (Real.sqrt_nonneg _)
    by_contra hcon
    push Not at hcon
    have h5 : e n < e (n + 1) := lt_of_mul_lt_mul_left (by linarith) hss.le
    have h6 : 0 < e (n + 1) + e n := by linarith [Real.sqrt_nonneg (leapfrogEnergy C k (E n) (H n))]
    have h7 := mul_lt_mul_of_pos_right hcon h6
    have h8 := mul_le_mul_of_nonneg_left (add_le_add (hNe (n + 1)) (hNe n)) hρ0
    have h9 := mul_le_mul_of_nonneg_left h4 hss.le
    linarith
  have hsum : ∀ n, √s * e n ≤ √s * e 0 + k * ∑ j ∈ range n, ρ j := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, mul_add]; linarith [hstep n]
  have h1 : e 0 ≤ √(1 + k * γ / 2) * N 0 := by
    rw [hN, he, ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (leapfrogEnergy_bounds hk hγ hC (E 0) (H 0)).2
  have h2 : s * N n ≤ √s * √(1 + k * γ / 2) * N 0 + k * ∑ j ∈ range n, ρ j := by
    have h3 := mul_le_mul_of_nonneg_left (hNe n) hss.le
    rw [← mul_assoc, Real.mul_self_sqrt hs0.le] at h3
    linarith [hsum n, mul_le_mul_of_nonneg_left h1 hss.le]
  have h3 : s * √((2 + k * γ) / (2 - k * γ)) = √s * √(1 + k * γ / 2) := by
    have h4 : (2 + k * γ) / (2 - k * γ) = (1 + k * γ / 2) / s := by
      rw [div_eq_div_iff (by linarith) hs0.ne', hs]
      ring
    rw [h4, Real.sqrt_div (by positivity), mul_div_assoc', div_eq_iff hss.ne', mul_right_comm,
      Real.mul_self_sqrt hs0.le]
  have h4 : s * (2 / (2 - k * γ)) = 1 := by
    rw [hs, mul_div_assoc', div_eq_one_iff_eq (by linarith)]
    ring
  refine le_of_mul_le_mul_left (h2.trans (le_of_eq ?_)) hs0
  rw [mul_add, ← mul_assoc s, ← mul_assoc s, h3, h4, one_mul]

/-- **The condition `k γ < 2` is sharp**: if `C` has a singular value `γ` with `2 < k γ`, the scheme
without sources has a solution that grows geometrically. -/
theorem exists_leapfrog_unbounded (hγ : 2 < k * γ) {φ : V} {ψ : W} (hφ : C φ = γ • ψ)
    (hψ : ∀ v, ⟪ψ, C v⟫ = γ * ⟪φ, v⟫) :
    ∃ E H, IsLeapfrog C k 0 0 E H ∧ ∃ q > 1, ∀ n, ‖E n‖ = q ^ n * ‖φ‖ := by
  set m := (k * γ) ^ 2 with hm
  have hm4 : 4 < m := by rw [hm]; nlinarith
  have h0 : k * γ ≠ 0 := by linarith
  have hr : √(m ^ 2 - 4 * m) ^ 2 = m ^ 2 - 4 * m := Real.sq_sqrt (by nlinarith)
  set q := (m - 2 + √(m ^ 2 - 4 * m)) / 2 with hq
  have hq1 : 1 < q := by linarith [Real.sqrt_nonneg (m ^ 2 - 4 * m)]
  -- the characteristic equation
  have hq2 : (q + 1) ^ 2 = m * q := by rw [hq]; linarith
  refine ⟨fun n => (-q) ^ n • φ, fun n => (-((q + 1) / (k * γ)) * (-q) ^ n) • ψ,
    ⟨fun n v => ?_, fun n w => ?_⟩, q, hq1, fun n => ?_⟩
  · simp only [Pi.zero_apply, inner_zero_left, ← sub_smul, inner_smul_left, hψ, RCLike.conj_to_real]
    have h1 := left_ne_zero_of_mul h0
    have h2 := right_ne_zero_of_mul h0
    field_simp
    ring
  · simp only [Pi.zero_apply, inner_zero_left, ← sub_smul, inner_smul_left, map_smul, hφ,
      RCLike.conj_to_real]
    have h1 : -((q + 1) / (k * γ)) * (-q) ^ (n + 1) - -((q + 1) / (k * γ)) * (-q) ^ n =
        k * γ * q * (-q) ^ n := by
      have h2 : (q + 1) ^ 2 / (k * γ) = k * γ * q := by
        rw [hq2, hm]
        field_simp
      calc _ = (q + 1) ^ 2 / (k * γ) * (-q) ^ n := by ring
        _ = _ := by rw [h2]
    rw [h1]
    ring
  · rw [norm_smul, norm_pow, norm_neg, Real.norm_of_nonneg (by linarith)]

/-- **Gauss' law**: the scheme changes the component along the kernel of `C`, the gradients for the
curl, only through the source. -/
theorem IsLeapfrog.inner_gauss (h : IsLeapfrog C k J K E H) {φ : V} (hφ : C φ = 0) (n : ℕ) :
    ⟪E n, φ⟫ = ⟪E 0, φ⟫ - k * ∑ j ∈ range n, ⟪J j, φ⟫ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := h.ampere n φ
    rw [hφ, inner_zero_right, inner_sub_left] at h1
    rw [sum_range_succ, mul_add]
    linarith

/-- The scheme is explicit: every initial datum gives a solution. -/
theorem exists_leapfrog [CompleteSpace V] [CompleteSpace W] (C : V →L[ℝ] W) (k : ℝ) (J : ℕ → V)
    (K : ℕ → W) (e₀ : V) (h₀ : W) :
    ∃ E H, IsLeapfrog C k J K E H ∧ E 0 = e₀ ∧ H 0 = h₀ := by
  let f : V × W → V := fun x => x.1
  let nextE : ℕ → V × W → V := fun n x => x.1 + k • (C.adjoint x.2 - J n)
  let u : ℕ → V × W := fun n => Nat.rec (e₀, h₀)
    (fun n x => (nextE n x, x.2 - k • (C (nextE n x) + K n))) n
  refine ⟨fun n => (u n).1, fun n => (u n).2, ⟨fun n v => ?_, fun n w => ?_⟩, rfl, rfl⟩
  · change ⟪(u n).1 + k • (C.adjoint (u n).2 - J n) - (u n).1, v⟫ = _
    rw [add_sub_cancel_left, inner_smul_left, inner_sub_left,
      ContinuousLinearMap.adjoint_inner_left]
    rfl
  · change ⟪(u n).2 - k • (C (u (n + 1)).1 + K n) - (u n).2, w⟫ = _
    rw [sub_sub_cancel_left, inner_neg_left, inner_smul_left, inner_add_left]
    simp

/-! ### Comparison with the continuous problem -/

variable {e e' : ℝ → V} {η η' : ℝ → W} {j : ℝ → V}

/-- **Balance of the energy** of the problem that is continuous in time. -/
theorem hasDerivAt_wave_energy {t : ℝ} (he : HasDerivAt e (e' t) t) (hη : HasDerivAt η (η' t) t)
    (h1 : ∀ v, ⟪e' t, v⟫ = ⟪η t, C v⟫ - ⟪j t, v⟫) (h2 : η' t = -C (e t)) :
    HasDerivAt (fun t => (‖e t‖ ^ 2 + ‖η t‖ ^ 2) / 2) (-⟪j t, e t⟫) t := by
  have h3 := (he.norm_sq.add hη.norm_sq).div_const 2
  refine h3.congr_deriv ?_
  rw [h2, inner_neg_right, real_inner_comm (e' t), h1]
  ring

/-- The central difference quotient, with constant `M / 24`. -/
theorem norm_sub_sub_smul_midpoint_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {g g' g'' : ℝ → F} {M : ℝ} (hk : 0 ≤ k) (hg : ∀ t, HasDerivAt g (g' t) t)
    (hg' : ∀ t, HasDerivAt g' (g'' t) t) (hM : ∀ t r, ‖g'' r - g'' t‖ ≤ M * |r - t|) (t : ℝ) :
    ‖g (t + k) - g t - k • g' (t + k / 2)‖ ≤ M / 24 * k ^ 3 := by
  have h1 := norm_integral_sub_midpoint_le (a := t) (b := t + k) (by linarith)
    (fun r _ => hg' r) fun r _ r' _ => hM r r'
  have hc : Continuous g' := continuous_iff_continuousAt.2 fun r => (hg' r).continuousAt
  rwa [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hg r)
    (hc.intervalIntegrable _ _), add_sub_cancel_left,
    show (t + (t + k)) / 2 = t + k / 2 by ring] at h1

/-- **Convergence of order two of the leapfrog scheme**, to the solution of the problem that is
continuous in time. `M` is a Lipschitz constant of the second derivatives. -/
theorem leapfrog_convergence [CompleteSpace V] [CompleteSpace W] {e'' : ℝ → V} {η'' : ℝ → W}
    {M : ℝ} (hk : 0 < k) (hγ : 0 ≤ γ) (hC : ∀ v, ‖C v‖ ≤ γ * ‖v‖) (hcfl : k * γ < 2)
    (he : ∀ t, HasDerivAt e (e' t) t) (he' : ∀ t, HasDerivAt e' (e'' t) t)
    (hη : ∀ t, HasDerivAt η (η' t) t) (hη' : ∀ t, HasDerivAt η' (η'' t) t)
    (heM : ∀ t r, ‖e'' r - e'' t‖ ≤ M * |r - t|) (hηM : ∀ t r, ‖η'' r - η'' t‖ ≤ M * |r - t|)
    (h1 : ∀ t v, ⟪e' t, v⟫ = ⟪η t, C v⟫ - ⟪j t, v⟫) (h2 : ∀ t, η' t = -C (e t))
    (h : IsLeapfrog C k (fun n => j ((n + 1 / 2) * k)) 0 E H) (n : ℕ) :
    √(‖E n - e (n * k)‖ ^ 2 + ‖H n - η ((n + 1 / 2) * k)‖ ^ 2) ≤
      √((2 + k * γ) / (2 - k * γ)) * √(‖E 0 - e 0‖ ^ 2 + ‖H 0 - η (k / 2)‖ ^ 2) +
        2 / (2 - k * γ) * (n * k * (M / 16 * k ^ 2)) := by
  have hM : 0 ≤ M := by simpa using (norm_nonneg _).trans (heM 0 1)
  -- the errors solve the scheme with the truncation errors as sources
  set r : ℕ → V := fun n => k⁻¹ • (e (n * k + k) - e (n * k) - k • e' (n * k + k / 2)) with hr
  set s : ℕ → W := fun n =>
    k⁻¹ • (η ((n + 1 / 2) * k + k) - η ((n + 1 / 2) * k) - k • η' ((n + 1 / 2) * k + k / 2)) with hs
  have hrn : ∀ n, ‖r n‖ ≤ M / 24 * k ^ 2 := fun n => by
    rw [hr, norm_smul, norm_inv, Real.norm_of_nonneg hk.le, inv_mul_le_iff₀ hk]
    exact (norm_sub_sub_smul_midpoint_le hk.le he he' heM _).trans (le_of_eq (by ring))
  have hsn : ∀ n, ‖s n‖ ≤ M / 24 * k ^ 2 := fun n => by
    rw [hs, norm_smul, norm_inv, Real.norm_of_nonneg hk.le, inv_mul_le_iff₀ hk]
    exact (norm_sub_sub_smul_midpoint_le hk.le hη hη' hηM _).trans (le_of_eq (by ring))
  have herr : IsLeapfrog C k r s (fun n => E n - e (n * k))
      (fun n => H n - η ((n + 1 / 2) * k)) := by
    refine ⟨fun n v => ?_, fun n w => ?_⟩
    · have h3 := h.ampere n v
      have h4 := h1 ((n + 1 / 2) * k) v
      simp only [hr]
      rw [show ((n + 1 : ℕ) : ℝ) * k = n * k + k by push_cast; ring,
        show (n : ℝ) * k + k / 2 = (n + 1 / 2) * k by ring]
      simp only [inner_sub_left, inner_smul_left, RCLike.conj_to_real] at h3 h4 ⊢
      rw [h4, mul_sub k (_ - _), ← mul_assoc k, mul_inv_cancel₀ hk.ne', one_mul]
      linarith
    · have h3 := h.faraday n w
      have h4 := h2 (n * k + k)
      simp only [hs]
      rw [show (((n + 1 : ℕ) : ℝ) + 1 / 2) * k = (n + 1 / 2) * k + k by push_cast; ring,
        show ((n + 1 : ℕ) : ℝ) * k = n * k + k by push_cast; ring,
        show ((n : ℝ) + 1 / 2) * k + k / 2 = n * k + k by ring, h4]
      simp only [inner_sub_left, inner_smul_left, RCLike.conj_to_real, inner_neg_left, map_sub,
        Pi.zero_apply, inner_zero_left, smul_neg] at h3 ⊢
      field_simp
      linarith
  have h3 := herr.norm_le hk.le hγ hC hcfl n
  have h4 : ∑ j ∈ range n, √(‖r j‖ ^ 2 + ‖s j‖ ^ 2) ≤ n * (M / 16 * k ^ 2) := by
    refine (sum_le_card_nsmul _ _ (M / 16 * k ^ 2) fun j _ => ?_).trans (by simp)
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h5 := pow_le_pow_left₀ (norm_nonneg _) (hrn j) 2
    have h6 := pow_le_pow_left₀ (norm_nonneg _) (hsn j) 2
    linarith [sq_nonneg (M * k ^ 2), mul_pow (M / 24) (k ^ 2) 2, mul_pow (M / 16) (k ^ 2) 2]
  simp only [Nat.cast_zero, zero_mul, zero_add, one_div_mul_eq_div] at h3
  refine h3.trans (add_le_add_right ?_ _)
  have h5 : 0 ≤ 2 / (2 - k * γ) := div_nonneg zero_le_two (by linarith)
  refine mul_le_mul_of_nonneg_left ?_ h5
  exact (mul_le_mul_of_nonneg_left h4 hk.le).trans (le_of_eq (by ring))

end NumericalAnalysis
