/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import Mathlib

/-!
# Zero-stability of multistep methods

A linear multistep method with first characteristic polynomial `p` is zero-stable if the solutions
of the homogeneous difference equation `∑ i, p.coeff i * u (n + i) = 0` are bounded.

## Main results

* `isZeroStable_iff_rootCondition`: zero-stability is equivalent to the root condition.
-/

@[expose] public section

open Finset Polynomial

namespace NumericalAnalysis

/-- The solutions of the homogeneous difference equation with coefficients `p` are bounded. -/
def IsZeroStable (p : ℂ[X]) : Prop :=
  ∀ u : ℕ → ℂ, (∀ n, ∑ i ∈ range (p.natDegree + 1), p.coeff i * u (n + i) = 0) →
    ∃ C, ∀ n, ‖u n‖ ≤ C

/-- The roots are in the closed unit disc and those on the unit circle are simple. -/
def RootCondition (p : ℂ[X]) : Prop :=
  ∀ r, p.IsRoot r → ‖r‖ ≤ 1 ∧ (‖r‖ = 1 → p.rootMultiplicity r = 1)

/-- The shift of sequences. -/
def shift : (ℕ → ℂ) →ₗ[ℂ] (ℕ → ℂ) := LinearMap.funLeft ℂ ℂ Nat.succ

@[simp]
theorem shift_apply (u : ℕ → ℂ) (n : ℕ) : shift u n = u (n + 1) := rfl

theorem shift_pow_apply (u : ℕ → ℂ) (k n : ℕ) : (shift ^ k) u n = u (n + k) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, shift_apply, ih]
    congr 1
    omega

/-- The difference equation is the kernel of a polynomial in the shift. -/
theorem aeval_shift_apply (p : ℂ[X]) (u : ℕ → ℂ) (n : ℕ) :
    aeval shift p u n = ∑ i ∈ range (p.natDegree + 1), p.coeff i * u (n + i) := by
  rw [aeval_eq_sum_range, LinearMap.sum_apply, Finset.sum_apply]
  exact sum_congr rfl fun i _ => by
    rw [LinearMap.smul_apply, Pi.smul_apply, shift_pow_apply, smul_eq_mul]

theorem isZeroStable_iff (p : ℂ[X]) :
    IsZeroStable p ↔ ∀ u, aeval shift p u = 0 → ∃ C, ∀ n, ‖u n‖ ≤ C := by
  simp only [IsZeroStable, funext_iff, aeval_shift_apply, Pi.zero_apply]

/-- A bounded right-hand side gives a bounded solution of `u (n + 1) = r u n + v n`, `‖r‖ < 1`. -/
theorem norm_le_of_norm_shift_sub_le {u : ℕ → ℂ} {r : ℂ} {C : ℝ} (hr : ‖r‖ < 1) (hC : 0 ≤ C)
    (h : ∀ n, ‖u (n + 1) - r * u n‖ ≤ C) (n : ℕ) : ‖u n‖ ≤ ‖u 0‖ + C / (1 - ‖r‖) := by
  have hd : 0 < 1 - ‖r‖ := sub_pos.mpr hr
  induction n with
  | zero => exact le_add_of_nonneg_right (by positivity)
  | succ n ih =>
    calc ‖u (n + 1)‖ ≤ ‖u (n + 1) - r * u n‖ + ‖r * u n‖ := by
          simpa using norm_add_le (u (n + 1) - r * u n) (r * u n)
      _ ≤ C + ‖r‖ * (‖u 0‖ + C / (1 - ‖r‖)) := by
          rw [norm_mul]
          exact add_le_add (h n) (mul_le_mul_of_nonneg_left ih (norm_nonneg _))
      _ = ‖r‖ * ‖u 0‖ + C / (1 - ‖r‖) := by field_simp; ring
      _ ≤ _ := by gcongr; exact mul_le_of_le_one_left (norm_nonneg _) hr.le

/-- One root in the open unit disc, with any multiplicity. -/
theorem isBounded_of_pow_of_norm_lt_one {r : ℂ} (hr : ‖r‖ < 1) (m : ℕ) :
    ∀ u, aeval shift ((X - C r) ^ m) u = 0 → ∃ B, ∀ n, ‖u n‖ ≤ B := by
  induction m with
  | zero => intro u hu; exact ⟨0, fun n => by simp_all⟩
  | succ m ih =>
    intro u hu
    rw [pow_succ, map_mul, mul_apply_eq_comp] at hu
    obtain ⟨B, hB⟩ := ih _ hu
    refine ⟨_, norm_le_of_norm_shift_sub_le hr ((norm_nonneg _).trans (hB 0)) fun n => ?_⟩
    have := hB n
    rwa [map_sub, aeval_X, aeval_C, LinearMap.sub_apply, Pi.sub_apply, shift_apply,
      Module.algebraMap_end_apply, Pi.smul_apply, smul_eq_mul] at this

/-- One simple root on the unit circle: the solutions are geometric sequences. -/
theorem norm_eq_of_simple {r : ℂ} (hr : ‖r‖ = 1) {u : ℕ → ℂ}
    (hu : aeval shift (X - C r) u = 0) (n : ℕ) : ‖u n‖ = ‖u 0‖ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := congrFun hu n
    rw [map_sub, aeval_X, aeval_C, LinearMap.sub_apply, Pi.sub_apply, shift_apply,
      Module.algebraMap_end_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_eq_zero] at h
    rw [h, norm_mul, hr, one_mul, ih]

/-- The root condition is sufficient. -/
theorem RootCondition.isZeroStable {p : ℂ[X]} (hp : p ≠ 0) (h : RootCondition p) :
    IsZeroStable p := by
  rw [isZeroStable_iff]
  induction hd : p.natDegree using Nat.strong_induction_on generalizing p with
  | _ d ih =>
    intro u hu
    rcases Nat.eq_zero_or_pos p.natDegree with h0 | h0
    · rw [eq_C_of_natDegree_eq_zero h0] at hu hp
      have hc : p.coeff 0 ≠ 0 := fun h => hp (by rw [h, C_0])
      rw [aeval_C, Module.algebraMap_end_apply, smul_eq_zero] at hu
      exact ⟨0, fun n => by simp [hu.resolve_left hc]⟩
    obtain ⟨r, hr⟩ := Complex.exists_root (natDegree_pos_iff_degree_pos.mp h0)
    obtain ⟨q, hq, hrq⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp r
    set m := p.rootMultiplicity r with hm
    have hm0 : 0 < m := (rootMultiplicity_pos hp).mpr hr
    have hq0 : q ≠ 0 := fun h => hrq (h ▸ dvd_zero _)
    have hcop : IsCoprime ((X - C r) ^ m) q :=
      ((irreducible_X_sub_C r).coprime_iff_not_dvd.mpr hrq).pow_left
    have hmem : u ∈ LinearMap.ker (aeval shift ((X - C r) ^ m)) ⊔
        LinearMap.ker (aeval shift q) := by
      rw [sup_ker_aeval_eq_ker_aeval_mul_of_coprime _ hcop, ← hq]
      exact hu
    obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.mp hmem
    have hbv : ∃ B, ∀ n, ‖v n‖ ≤ B := by
      rcases (h r hr).1.lt_or_eq with h1 | h1
      · exact isBounded_of_pow_of_norm_lt_one h1 m v hv
      · rw [hm, (h r hr).2 h1, pow_one] at hv
        exact ⟨_, fun n => (norm_eq_of_simple h1 hv n).le⟩
    have hdeg : q.natDegree < d := by
      have := congrArg natDegree hq
      rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero r)) hq0, natDegree_pow,
        natDegree_X_sub_C] at this
      omega
    have hqr : RootCondition q := fun z hz => by
      have hzp : p.IsRoot z := by rw [hq]; exact root_mul_left_of_isRoot _ hz
      refine ⟨(h z hzp).1, fun h1 => le_antisymm ?_ ((rootMultiplicity_pos hq0).mpr hz)⟩
      rw [← (h z hzp).2 h1]
      exact rootMultiplicity_le_rootMultiplicity_of_dvd hp ⟨_, by rw [mul_comm]; exact hq⟩ z
    obtain ⟨B, hB⟩ := hbv
    obtain ⟨B', hB'⟩ := ih _ hdeg hq0 hqr rfl w hw
    exact ⟨B + B', fun n => (norm_add_le _ _).trans (add_le_add (hB n) (hB' n))⟩

/-- The root condition is necessary. -/
theorem IsZeroStable.rootCondition {p : ℂ[X]} (h : IsZeroStable p) : RootCondition p := by
  rw [isZeroStable_iff] at h
  intro r hr
  have hgeom : aeval shift (X - C r) (fun n => r ^ n) = 0 := by
    ext n
    simp [pow_succ, mul_comm]
  constructor
  · obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hr
    obtain ⟨B, hB⟩ := h (fun n => r ^ n) (by
      rw [hq, mul_comm, map_mul, mul_apply_eq_comp, hgeom, map_zero])
    by_contra! h1
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt B h1
    exact absurd (hB n) (by rw [norm_pow]; exact not_le.mpr hn)
  · intro h1
    by_contra h2
    have hp : p ≠ 0 := fun h0 => by
      -- every sequence solves the trivial equation
      obtain ⟨B, hB⟩ := h (fun n => n) (by simp [h0])
      obtain ⟨n, hn⟩ := exists_nat_gt B
      exact absurd (hB n) (by simpa using hn)
    have h3 : 2 ≤ p.rootMultiplicity r := by
      have := (rootMultiplicity_pos hp).mpr hr
      omega
    obtain ⟨q, hq⟩ := (pow_dvd_pow _ h3).trans (pow_rootMultiplicity_dvd p r)
    have h4 : aeval shift (X - C r) (fun n => n * r ^ n) = r • fun n => r ^ n := by
      ext n
      simp [pow_succ]
      ring
    obtain ⟨B, hB⟩ := h (fun n => n * r ^ n) (by
      rw [hq, mul_comm, map_mul, mul_apply_eq_comp, pow_two, map_mul, mul_apply_eq_comp, h4,
        map_smul, hgeom, smul_zero, map_zero])
    obtain ⟨n, hn⟩ := exists_nat_gt B
    exact absurd (hB n) (by simpa [h1] using hn)

/-- **Zero-stability is equivalent to the root condition.** -/
theorem isZeroStable_iff_rootCondition {p : ℂ[X]} (hp : p ≠ 0) :
    IsZeroStable p ↔ RootCondition p :=
  ⟨IsZeroStable.rootCondition, RootCondition.isZeroStable hp⟩

end NumericalAnalysis
