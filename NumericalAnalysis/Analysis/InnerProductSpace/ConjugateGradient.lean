/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.LinearAlgebra.EnergyMethods

/-!
# Conjugate gradient method

`A` is a symmetric positive operator on a real inner product space, of any dimension. The energy of
`v` is `⟪A v, v⟫`. The space need not be complete: only finite dimensional Krylov spaces are used.

## Main definitions

* `CG.State`, `CG.step`, `CG.iter`: the algorithm, with iterate, residual and direction.
* `krylov A r n`: the span of `r, A r, …, A ^ (n - 1) r`.

## Main results

* `CG.inner_residual`, `CG.inner_direction`: residuals are orthogonal, directions are conjugate.
* `CG.energy_error_le_of_mem_krylov`: the iterate minimizes the energy of the error on the
  Krylov space.
* `CG.residual_eq_zero_of_finrank_le`: termination within the dimension of the space.
* `CG.energy_error_le`: with `m ‖v‖² ≤ ⟪A v, v⟫ ≤ M ‖v‖²` and
  `c = (√M - √m) / (√M + √m)`, the energy is reduced by `(2 cⁿ / (1 + c²ⁿ))²` after `n` steps.
-/

@[expose] public section

open Polynomial Finset
open scoped InnerProductSpace

namespace NumericalAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The Krylov space spanned by `r, A r, …, A ^ (n - 1) r`. -/
def krylov {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] (A : M →ₗ[R] M) (r : M)
    (n : ℕ) : Submodule R M :=
  Submodule.span R ((fun i => (A ^ i) r) '' Set.Iio n)

section Krylov

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] (A : M →ₗ[R] M) (r : M)

theorem pow_apply_mem_krylov {i n : ℕ} (h : i < n) : (A ^ i) r ∈ krylov A r n :=
  Submodule.subset_span ⟨i, h, rfl⟩

theorem krylov_mono {n k : ℕ} (h : n ≤ k) : krylov A r n ≤ krylov A r k :=
  Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio h))

theorem apply_mem_krylov {n : ℕ} {v : M} (hv : v ∈ krylov A r n) : A v ∈ krylov A r (n + 1) := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    have h := pow_apply_mem_krylov A r (Nat.succ_lt_succ (Set.mem_Iio.mp hi))
    rwa [pow_succ', mul_apply_eq_comp] at h
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx

end Krylov

/-- A polynomial of degree less than `n` in `A`, applied to `r`, lies in the Krylov space. -/
theorem aeval_apply_mem_krylov (A : H →ₗ[ℝ] H) (r : H) {q : ℝ[X]} {n : ℕ} (h : q.natDegree < n) :
    aeval A q r ∈ krylov A r n := by
  rw [aeval_eq_sum_range, LinearMap.sum_apply]
  exact sum_mem fun i hi => Submodule.smul_mem _ _
    (pow_apply_mem_krylov A r ((Nat.lt_succ_iff.mp (mem_range.mp hi)).trans_lt h))

namespace CG

/-- Iterate, residual and descent direction. -/
structure State (H : Type*) where
  /-- The iterate. -/
  x : H
  /-- The residual. -/
  r : H
  /-- The descent direction. -/
  p : H

/-- Exact line search parameter. -/
noncomputable def alpha (A : H →ₗ[ℝ] H) (s : State H) : ℝ := ⟪s.p, s.r⟫_ℝ / ⟪A s.p, s.p⟫_ℝ

/-- The residual after the line search. -/
noncomputable def nextR (A : H →ₗ[ℝ] H) (s : State H) : H := s.r - alpha A s • A s.p

/-- Parameter that makes the new direction conjugate to the previous one. -/
noncomputable def beta (A : H →ₗ[ℝ] H) (s : State H) : ℝ :=
  ⟪A s.p, nextR A s⟫_ℝ / ⟪A s.p, s.p⟫_ℝ

/-- One step of the conjugate gradient method. -/
noncomputable def step (A : H →ₗ[ℝ] H) (s : State H) : State H where
  x := s.x + alpha A s • s.p
  r := nextR A s
  p := nextR A s - beta A s • s.p

/-- The conjugate gradient method for `A x = b` from the initial guess `x₀`. -/
noncomputable def iter (A : H →ₗ[ℝ] H) (b x₀ : H) : ℕ → State H
  | 0 => ⟨x₀, b - A x₀, b - A x₀⟩
  | n + 1 => step A (iter A b x₀ n)

variable (A : H →ₗ[ℝ] H) (b x₀ : H)

theorem iter_succ_x (n : ℕ) : (iter A b x₀ (n + 1)).x =
    (iter A b x₀ n).x + alpha A (iter A b x₀ n) • (iter A b x₀ n).p := rfl

theorem iter_succ_r (n : ℕ) : (iter A b x₀ (n + 1)).r =
    (iter A b x₀ n).r - alpha A (iter A b x₀ n) • A (iter A b x₀ n).p := rfl

theorem iter_succ_p (n : ℕ) : (iter A b x₀ (n + 1)).p =
    (iter A b x₀ (n + 1)).r - beta A (iter A b x₀ n) • (iter A b x₀ n).p := rfl

/-- The recursive residual is the residual of the iterate. -/
theorem residual_eq (n : ℕ) : (iter A b x₀ n).r = b - A (iter A b x₀ n).x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iter_succ_r, iter_succ_x, map_add, map_smul, ih]; abel

variable {A}

/-- Once the residual vanishes it stays zero. -/
theorem residual_eq_zero_of_le {n k : ℕ} (h : (iter A b x₀ n).r = 0) (hk : n ≤ k) :
    (iter A b x₀ k).r = 0 := by
  induction k, hk using Nat.le_induction with
  | base => exact h
  | succ k _ ih => rw [iter_succ_r, alpha, ih, inner_zero_right, zero_div, zero_smul, sub_zero]

/-- The invariants of the method, proved together by induction. -/
theorem invariants (hA : A.IsSymmetric) (hpos : ∀ v ≠ 0, 0 < ⟪A v, v⟫_ℝ) (n : ℕ) :
    ⟪(iter A b x₀ n).p, (iter A b x₀ n).r⟫_ℝ = ‖(iter A b x₀ n).r‖ ^ 2 ∧
    ∀ i < n, ⟪(iter A b x₀ n).r, (iter A b x₀ i).p⟫_ℝ = 0 ∧
      ⟪(iter A b x₀ n).r, (iter A b x₀ i).r⟫_ℝ = 0 ∧
      ⟪A (iter A b x₀ i).p, (iter A b x₀ n).p⟫_ℝ = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases n with - | n
  · exact ⟨real_inner_self_eq_norm_sq _, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  set s := iter A b x₀ with hs
  obtain ⟨hpr, hn⟩ := ih n n.lt_succ_self
  -- where the energy of the direction vanishes, the residual is already zero
  have hzero : ∀ i ≤ n, ⟪A (s i).p, (s i).p⟫_ℝ = 0 → (s i).p = 0 ∧ (s i).r = 0 := fun i hi h => by
    have hp : (s i).p = 0 := by
      by_contra h0
      exact (hpos _ h0).ne' h
    have h1 := (ih i (Nat.lt_succ_of_le hi)).1
    rw [hp, inner_zero_left] at h1
    exact ⟨hp, by simpa using h1.symm⟩
  have hrp : ∀ i ≤ n, ⟪(s (n + 1)).r, (s i).p⟫_ℝ = 0 := fun i hi => by
    rw [hs, iter_succ_r, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
    rcases hi.eq_or_lt with rfl | hlt
    · by_cases h0 : ⟪A (s i).p, (s i).p⟫_ℝ = 0
      · rw [(hzero i le_rfl h0).1]; simp
      · rw [alpha, div_mul_cancel₀ _ h0, real_inner_comm, sub_self]
    · rw [(hn i hlt).1, hA, real_inner_comm, (hn i hlt).2.2, mul_zero, sub_zero]
  have hrr : ∀ i ≤ n, ⟪(s (n + 1)).r, (s i).r⟫_ℝ = 0 := fun i hi => by
    rcases i with - | i
    · exact hrp 0 hi
    · have h1 : (s (i + 1)).r = (s (i + 1)).p + beta A (s i) • (s i).p := by
        rw [hs, iter_succ_p]; abel
      rw [h1, inner_add_right, inner_smul_right, hrp _ hi, hrp i (by omega), mul_zero, add_zero]
  refine ⟨?_, fun i hi => ⟨hrp i (Nat.lt_succ_iff.mp hi), hrr i (Nat.lt_succ_iff.mp hi), ?_⟩⟩
  · rw [hs, iter_succ_p, inner_sub_left, inner_smul_left, ← hs, real_inner_comm _ (s n).p,
      hrp n le_rfl, mul_zero, sub_zero, real_inner_self_eq_norm_sq]
  · have hi' := Nat.lt_succ_iff.mp hi
    rw [hs, iter_succ_p, ← hs, inner_sub_right, inner_smul_right]
    rcases hi'.eq_or_lt with rfl | hlt
    · by_cases h0 : ⟪A (s i).p, (s i).p⟫_ℝ = 0
      · rw [(hzero i le_rfl h0).1]; simp
      · rw [beta, div_mul_cancel₀ _ h0]
        exact sub_self _
    · rw [(hn i hlt).2.2, mul_zero, sub_zero]
      by_cases h0 : (s i).r = 0
      · rw [residual_eq_zero_of_le b x₀ h0 (by omega : i ≤ n + 1), inner_zero_right]
      · -- `α A p` is a difference of residuals, orthogonal to the last one
        have hα : alpha A (s i) ≠ 0 := by
          have h1 : ⟪A (s i).p, (s i).p⟫_ℝ ≠ 0 := fun h => h0 (hzero i hi' h).2
          rw [alpha, (ih i hi).1]
          exact div_ne_zero (by simpa using h0) h1
        have h1 : alpha A (s i) • A (s i).p = (s i).r - (s (i + 1)).r := by
          rw [hs, iter_succ_r]; abel
        have h2 : alpha A (s i) * ⟪A (s i).p, (s (n + 1)).r⟫_ℝ = 0 := by
          rw [← RCLike.conj_to_real (x := alpha A (s i)), ← inner_smul_left, h1, inner_sub_left,
            real_inner_comm, hrr i hi', real_inner_comm, hrr (i + 1) hlt, sub_zero]
        exact (mul_eq_zero.mp h2).resolve_left hα

/-- Residuals are pairwise orthogonal. -/
theorem inner_residual (hA : A.IsSymmetric) (hpos : ∀ v ≠ 0, 0 < ⟪A v, v⟫_ℝ) {i j : ℕ}
    (hij : i ≠ j) : ⟪(iter A b x₀ i).r, (iter A b x₀ j).r⟫_ℝ = 0 := by
  rcases hij.lt_or_gt with h | h
  · rw [real_inner_comm]
    exact ((invariants b x₀ hA hpos j).2 i h).2.1
  · exact ((invariants b x₀ hA hpos i).2 j h).2.1

/-- Directions are pairwise conjugate. -/
theorem inner_direction (hA : A.IsSymmetric) (hpos : ∀ v ≠ 0, 0 < ⟪A v, v⟫_ℝ) {i j : ℕ}
    (hij : i ≠ j) : ⟪A (iter A b x₀ i).p, (iter A b x₀ j).p⟫_ℝ = 0 := by
  rcases hij.lt_or_gt with h | h
  · exact ((invariants b x₀ hA hpos j).2 i h).2.2
  · rw [hA, real_inner_comm]
    exact ((invariants b x₀ hA hpos i).2 j h).2.2

/-- Finite termination: in dimension `d` the residual vanishes after at most `d` steps. -/
theorem residual_eq_zero_of_finrank_le [FiniteDimensional ℝ H] (hA : A.IsSymmetric)
    (hpos : ∀ v ≠ 0, 0 < ⟪A v, v⟫_ℝ) {n : ℕ} (hn : Module.finrank ℝ H ≤ n) :
    (iter A b x₀ n).r = 0 := by
  by_contra h
  have h1 : LinearIndependent ℝ fun i : Fin (n + 1) => (iter A b x₀ i).r :=
    linearIndependent_of_ne_zero_of_inner_eq_zero
      (fun i h0 => h (residual_eq_zero_of_le b x₀ h0 (Nat.lt_succ_iff.mp i.isLt)))
      (fun i j hij => inner_residual b x₀ hA hpos (Fin.val_injective.ne hij))
  have h2 := h1.fintype_card_le_finrank
  rw [Fintype.card_fin] at h2
  omega

/-- Residuals and directions lie in the Krylov spaces, and so do the increments of the iterate. -/
theorem mem_krylov (n : ℕ) :
    (iter A b x₀ n).x - x₀ ∈ krylov A (b - A x₀) n ∧
    (iter A b x₀ n).r ∈ krylov A (b - A x₀) (n + 1) ∧
    (iter A b x₀ n).p ∈ krylov A (b - A x₀) (n + 1) := by
  induction n with
  | zero =>
    have h := pow_apply_mem_krylov A (b - A x₀) Nat.zero_lt_one
    exact ⟨by simp [iter], h, h⟩
  | succ n ih =>
    obtain ⟨hx, hr, hp⟩ := ih
    have hr' : (iter A b x₀ (n + 1)).r ∈ krylov A (b - A x₀) (n + 1 + 1) :=
      sub_mem (krylov_mono _ _ (Nat.le_succ _) hr)
        (Submodule.smul_mem _ _ (apply_mem_krylov _ _ hp))
    refine ⟨?_, hr', sub_mem hr' (Submodule.smul_mem _ _ (krylov_mono _ _ (Nat.le_succ _) hp))⟩
    rw [iter_succ_x, add_sub_right_comm]
    exact add_mem (krylov_mono _ _ (Nat.le_succ _) hx) (Submodule.smul_mem _ _ hp)

/-- The residual is orthogonal to the Krylov space. -/
theorem inner_residual_eq_zero_of_mem_krylov (hA : A.IsSymmetric)
    (hpos : ∀ v ≠ 0, 0 < ⟪A v, v⟫_ℝ) {n : ℕ} {y : H} (hy : y ∈ krylov A (b - A x₀) n) :
    ⟪(iter A b x₀ n).r, y⟫_ℝ = 0 := by
  by_cases h0 : (iter A b x₀ n).r = 0
  · rw [h0, inner_zero_left]
  set s := iter A b x₀ with hs
  -- before termination the directions span the Krylov spaces
  let P (k : ℕ) : Submodule ℝ H := Submodule.span ℝ ((fun i => (s i).p) '' Set.Iio k)
  have hPmono : ∀ {j k}, j ≤ k → P j ≤ P k := fun h =>
    Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio h))
  have hpP : ∀ {i k}, i < k → (s i).p ∈ P k := fun h => Submodule.subset_span ⟨_, h, rfl⟩
  have hrP : ∀ i, (s i).r ∈ P (i + 1) := fun i => by
    rcases i with - | i
    · exact hpP Nat.zero_lt_one
    · have h1 : (s (i + 1)).r = (s (i + 1)).p + beta A (s i) • (s i).p := by
        rw [hs, iter_succ_p]; abel
      rw [h1]
      exact add_mem (hpP (Nat.lt_succ_self _)) (Submodule.smul_mem _ _ (hpP (by omega)))
  have hAP : ∀ i ≤ n, ∀ v ∈ P i, A v ∈ P (i + 1) := fun i hi v hv => by
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, hj, rfl⟩ := hx
      have hj : j < i := hj
      have hrj : (s j).r ≠ 0 := fun h => h0 (residual_eq_zero_of_le b x₀ h (by omega))
      have hI := (invariants b x₀ hA hpos j).1
      have hα : alpha A (s j) ≠ 0 := by
        have hpj : (s j).p ≠ 0 := fun h => hrj (by simpa [← hs, h] using hI.symm)
        rw [alpha, hI]
        exact div_ne_zero (by simpa using hrj) (hpos _ hpj).ne'
      have h1 : A (s j).p = (alpha A (s j))⁻¹ • ((s j).r - (s (j + 1)).r) := by
        rw [hs, iter_succ_r, sub_sub_cancel, smul_smul, inv_mul_cancel₀ hα, one_smul]
      change A (s j).p ∈ _
      rw [h1]
      exact Submodule.smul_mem _ _ (sub_mem (hPmono (by omega) (hrP j))
        (hPmono (by omega) (hrP (j + 1))))
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx
  have hpow : ∀ i < n, (A ^ i) (b - A x₀) ∈ P (i + 1) := fun i => by
    induction i with
    | zero => exact fun _ => hpP Nat.zero_lt_one
    | succ i ih =>
      intro hi
      rw [pow_succ', mul_apply_eq_comp]
      exact hAP (i + 1) hi.le _ (ih (by omega))
  have hle : krylov A (b - A x₀) n ≤ P n := Submodule.span_le.mpr fun v ⟨i, hi, hv⟩ =>
    hv ▸ hPmono (Set.mem_Iio.mp hi) (hpow i hi)
  suffices h : ∀ v ∈ P n, ⟪(s n).r, v⟫_ℝ = 0 from h y (hle hy)
  intro v hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    exact ((invariants b x₀ hA hpos n).2 i hi).1
  | zero => exact inner_zero_right _
  | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
  | smul a x _ hx => rw [inner_smul_right, hx, mul_zero]

/-- **Optimality**: the iterate minimizes the energy of the error over `x₀` plus the Krylov
space. -/
theorem energy_error_le_of_mem_krylov (hA : A.IsSymmetric) (hpos : ∀ v ≠ 0, 0 < ⟪A v, v⟫_ℝ)
    {x : H} (hx : A x = b) {n : ℕ} {y : H} (hy : y ∈ krylov A (b - A x₀) n) :
    ⟪A (x - (iter A b x₀ n).x), x - (iter A b x₀ n).x⟫_ℝ ≤
      ⟪A (x - (x₀ + y)), x - (x₀ + y)⟫_ℝ := by
  set e := x - (iter A b x₀ n).x
  have hAe : A e = (iter A b x₀ n).r := by rw [residual_eq, map_sub, hx]
  let w := (iter A b x₀ n).x - x₀ - y
  have hw : w ∈ krylov A (b - A x₀) n := sub_mem (mem_krylov b x₀ n).1 hy
  have hew : x - (x₀ + y) = e + w := by simp only [e, w]; abel
  have h1 : ⟪A e, w⟫_ℝ = 0 := by
    rw [hAe]; exact inner_residual_eq_zero_of_mem_krylov b x₀ hA hpos hw
  have h2 : ⟪A w, e⟫_ℝ = 0 := by rw [hA, real_inner_comm, h1]
  have h3 : 0 ≤ ⟪A w, w⟫_ℝ := by
    rcases eq_or_ne w 0 with h | h
    · simp [h]
    · exact (hpos w h).le
  rw [hew, map_add, inner_add_left, inner_add_right, inner_add_right, h1, h2]
  linarith

/-- Optimality in terms of polynomials: `q` has degree at most `n` and `q 0 = 1`. -/
theorem energy_error_le_aeval (hA : A.IsSymmetric) (hpos : ∀ v ≠ 0, 0 < ⟪A v, v⟫_ℝ)
    {x : H} (hx : A x = b) {n : ℕ} {q : ℝ[X]} (hq : q.natDegree ≤ n) (hq0 : q.eval 0 = 1) :
    ⟪A (x - (iter A b x₀ n).x), x - (iter A b x₀ n).x⟫_ℝ ≤
      ⟪A (aeval A q (x - x₀)), aeval A q (x - x₀)⟫_ℝ := by
  -- `q = 1 + X q'`, and `A (x - x₀)` is the initial residual
  have hr : A (x - x₀) = b - A x₀ := by rw [map_sub, hx]
  have hdiv : q = q.divX * X + 1 := by
    conv_lhs => rw [← q.divX_mul_X_add, coeff_zero_eq_eval_zero, hq0, C_1]
  let y := -(aeval A q.divX (b - A x₀))
  have hy : y ∈ krylov A (b - A x₀) n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h0 : q.divX = 0 := by
        rw [divX_eq_zero_iff]; exact eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hq)
      simp [y, h0]
    · refine neg_mem (aeval_apply_mem_krylov A _ ?_)
      rw [natDegree_divX_eq_natDegree_tsub_one]
      omega
  have h1 : aeval A q (x - x₀) = x - (x₀ + y) := by
    rw [hdiv, map_add, map_mul, aeval_X, map_one, LinearMap.add_apply, mul_apply_eq_comp, hr]
    simp only [y, one_apply_eq_self]
    abel
  rw [h1]
  exact energy_error_le_of_mem_krylov b x₀ hA hpos hx hy

end CG

/-- A symmetric operator acts on an eigencomponent as a scalar, and so do its polynomials. -/
theorem inner_aeval_eq {T : H →ₗ[ℝ] H} (hT : T.IsSymmetric) {v : H} {μ : ℝ} (hv : T v = μ • v)
    (q : ℝ[X]) (e : H) : ⟪v, aeval T q e⟫_ℝ = q.eval μ * ⟪v, e⟫_ℝ := by
  have hpow : ∀ i : ℕ, ⟪v, (T ^ i) e⟫_ℝ = μ ^ i * ⟪v, e⟫_ℝ := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', mul_apply_eq_comp, ← hT, hv, inner_smul_left, ih, RCLike.conj_to_real]
      ring
  rw [aeval_eq_sum_range, LinearMap.sum_apply, inner_sum, eval_eq_sum_range, sum_mul]
  exact sum_congr rfl fun i _ => by
    rw [LinearMap.smul_apply, inner_smul_right, hpow, mul_assoc]

/-- If `|q| ≤ C` between the spectral bounds of `T`, then `q(T)` is bounded by `C` in the energy
norm. Finite dimensional case. -/
theorem energy_aeval_le_of_finiteDimensional [FiniteDimensional ℝ H] {T : H →ₗ[ℝ] H}
    (hT : T.IsSymmetric) {m M C : ℝ} (hm0 : 0 ≤ m) (hm : ∀ x, m * ‖x‖ ^ 2 ≤ ⟪T x, x⟫_ℝ)
    (hM : ∀ x, ⟪T x, x⟫_ℝ ≤ M * ‖x‖ ^ 2) {q : ℝ[X]} (hq : ∀ t ∈ Set.Icc m M, |q.eval t| ≤ C)
    (e : H) : ⟪T (aeval T q e), aeval T q e⟫_ℝ ≤ C ^ 2 * ⟪T e, e⟫_ℝ := by
  let v := hT.eigenvectorBasis rfl
  let μ := hT.eigenvalues rfl
  have hv : ∀ i, T (v i) = μ i • v i := hT.apply_eigenvectorBasis rfl
  have hμ : ∀ i, μ i ∈ Set.Icc m M := fun i => by
    have h1 := hm (v i)
    have h2 := hM (v i)
    rw [hv, inner_smul_left, real_inner_self_eq_norm_sq, v.norm_eq_one, RCLike.conj_to_real]
      at h1 h2
    exact ⟨by linarith, by linarith⟩
  have hsum : ∀ y, ⟪T y, y⟫_ℝ = ∑ i, μ i * ⟪v i, y⟫_ℝ ^ 2 := fun y => by
    rw [← v.sum_inner_mul_inner (T y) y]
    exact sum_congr rfl fun i _ => by
      rw [hT, hv, inner_smul_right, real_inner_comm]; ring
  rw [hsum, hsum, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [inner_aeval_eq hT (hv i), mul_pow]
  have h1 : q.eval (μ i) ^ 2 ≤ C ^ 2 := sq_le_sq' (abs_le.mp (hq _ (hμ i))).1
    (abs_le.mp (hq _ (hμ i))).2
  have h2 : 0 ≤ μ i := hm0.trans (hμ i).1
  calc μ i * (q.eval (μ i) ^ 2 * ⟪v i, e⟫_ℝ ^ 2) ≤ μ i * (C ^ 2 * ⟪v i, e⟫_ℝ ^ 2) := by gcongr
    _ = _ := by ring

/-- If `|q| ≤ C` between the spectral bounds of `A`, then `q(A)` is bounded by `C` in the energy
norm. Only a finite dimensional Krylov space is involved, so there is no assumption on `H`. -/
theorem energy_aeval_le {A : H →ₗ[ℝ] H} (hA : A.IsSymmetric) {m M C : ℝ} (hm0 : 0 ≤ m)
    (hm : ∀ x, m * ‖x‖ ^ 2 ≤ ⟪A x, x⟫_ℝ) (hM : ∀ x, ⟪A x, x⟫_ℝ ≤ M * ‖x‖ ^ 2) {q : ℝ[X]}
    (hq : ∀ t ∈ Set.Icc m M, |q.eval t| ≤ C) (e : H) :
    ⟪A (aeval A q e), aeval A q e⟫_ℝ ≤ C ^ 2 * ⟪A e, e⟫_ℝ := by
  let K := krylov A e (q.natDegree + 1)
  have : FiniteDimensional ℝ K :=
    FiniteDimensional.span_of_finite ℝ ((Set.finite_Iio _).image _)
  -- the compression of `A` to the Krylov space
  let T : K →ₗ[ℝ] K := K.orthogonalProjectionOnto.toLinearMap ∘ₗ A ∘ₗ K.subtype
  have hTin : ∀ v w : K, ⟪T v, w⟫_ℝ = ⟪A v, (w : H)⟫_ℝ := fun v w =>
    K.inner_orthogonalProjectionOnto_eq_of_mem_right w (A v)
  have hT : T.IsSymmetric := fun v w => by
    rw [hTin, hA, real_inner_comm, ← hTin, real_inner_comm]
  let e' : K := ⟨e, by simpa using pow_apply_mem_krylov A e (Nat.succ_pos q.natDegree)⟩
  have hpow : ∀ i ≤ q.natDegree, (((T ^ i) e' : K) : H) = (A ^ i) e := fun i => by
    induction i with
    | zero => exact fun _ => rfl
    | succ i ih =>
      intro hi
      have h1 : (A ^ (i + 1)) e ∈ K := pow_apply_mem_krylov A e (Nat.lt_succ_of_le hi)
      rw [pow_succ', mul_apply_eq_comp] at h1 ⊢
      rw [pow_succ', mul_apply_eq_comp]
      change ((K.orthogonalProjectionOnto (A ((T ^ i) e' : K)) : K) : H) = _
      rw [ih (by omega)]
      exact congrArg Subtype.val (K.orthogonalProjectionOnto_mem_subspace_eq_self ⟨_, h1⟩)
  have hqe : ((aeval T q e' : K) : H) = aeval A q e := by
    rw [aeval_eq_sum_range, aeval_eq_sum_range, LinearMap.sum_apply, LinearMap.sum_apply,
      AddSubmonoidClass.coe_finsetSum]
    exact sum_congr rfl fun i hi => by
      rw [LinearMap.smul_apply, LinearMap.smul_apply, Submodule.coe_smul,
        hpow i (Nat.lt_succ_iff.mp (mem_range.mp hi))]
  have h := energy_aeval_le_of_finiteDimensional hT hm0 (fun x => by rw [hTin]; exact hm x)
    (fun x => by rw [hTin]; exact hM x) hq e'
  rwa [hTin, hTin, hqe] at h

/-- For `0 < m ≤ M` and `c = (√M - √m) / (√M + √m)`, a polynomial of degree at most `n` with value
`1` at `0` is bounded by `2 cⁿ / (1 + c²ⁿ)` on `[m, M]`: a shifted Chebyshev polynomial. -/
theorem exists_polynomial_abs_eval_le {m M : ℝ} (hm : 0 < m) (hmM : m ≤ M) (n : ℕ) :
    ∃ q : ℝ[X], q.natDegree ≤ n ∧ q.eval 0 = 1 ∧ ∀ t ∈ Set.Icc m M, |q.eval t| ≤
      2 * ((√M - √m) / (√M + √m)) ^ n / (1 + ((√M - √m) / (√M + √m)) ^ (2 * n)) := by
  have hM := hm.trans_le hmM
  have hsm := Real.sqrt_pos.mpr hm
  have hsM := Real.sqrt_pos.mpr hM
  have hm2 := Real.sq_sqrt hm.le
  have hM2 := Real.sq_sqrt hM.le
  rcases hmM.eq_or_lt with rfl | hlt
  · refine ⟨(1 - C m⁻¹ * X) ^ n, ?_, by simp, fun t ht => ?_⟩
    · refine natDegree_pow_le.trans ?_
      have h1 : (1 - C m⁻¹ * X : ℝ[X]).natDegree ≤ 1 := by compute_degree
      simpa using Nat.mul_le_mul_left n h1
    · have : t = m := le_antisymm ht.2 ht.1
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · norm_num
      · simp [this, hm.ne', hn.ne']
  have hsub : 0 < √M - √m := sub_pos.mpr (Real.sqrt_lt_sqrt hm.le hlt)
  have hd : 0 < M - m := sub_pos.mpr hlt
  set c := (√M - √m) / (√M + √m) with hc
  have hc0 : 0 < c := by positivity
  let T := Chebyshev.T ℝ n
  let z := (M + m) / (M - m)
  have hz : z = Real.cosh (Real.log c) := by
    rw [Real.cosh_log hc0, hc]
    simp only [z]
    have h3 : (√M - √m) * (√M + √m) = M - m := by linear_combination hM2 - hm2
    rw [inv_div, div_add_div _ _ (by positivity) hsub.ne', mul_comm (√M + √m) (√M - √m), h3,
      div_div, div_eq_div_iff hd.ne' (by positivity)]
    linear_combination (-2 * (M - m)) * hM2 + (-2 * (M - m)) * hm2
  have hTz : T.eval z = (c ^ n + (c ^ n)⁻¹) / 2 := by
    simp only [T]
    rw [hz, Chebyshev.T_real_cosh, ← Real.cosh_log (pow_pos hc0 n), Real.log_pow]
    norm_cast
  have hTpos : 0 < T.eval z := by rw [hTz]; positivity
  let ℓ : ℝ[X] := C z - C (2 / (M - m)) * X
  refine ⟨C (T.eval z)⁻¹ * T.comp ℓ, ?_, ?_, fun t ht => ?_⟩
  · refine (natDegree_C_mul_le _ _).trans (natDegree_comp_le.trans ?_)
    have h1 : ℓ.natDegree ≤ 1 := by simp only [ℓ]; compute_degree
    have h2 : T.natDegree ≤ n := by simp [T, Chebyshev.natDegree_T]
    simpa using Nat.mul_le_mul h2 h1
  · simp [ℓ, eval_comp, hTpos.ne']
  · have h1 : |ℓ.eval t| ≤ 1 := by
      have : ℓ.eval t = (M + m - 2 * t) / (M - m) := by simp [ℓ, z]; ring
      rw [this, abs_le, le_div_iff₀ hd, div_le_iff₀ hd]
      constructor <;> linarith [ht.1, ht.2]
    rw [eval_mul, eval_C, eval_comp, abs_mul, abs_of_pos (inv_pos.mpr hTpos)]
    refine (mul_le_of_le_one_right (inv_pos.mpr hTpos).le
      (Chebyshev.abs_eval_T_real_le_one n h1)).trans (le_of_eq ?_)
    rw [hTz, pow_mul']
    field_simp
    ring

/-- **Convergence of the conjugate gradient method**. With `m ‖v‖² ≤ ⟪A v, v⟫ ≤ M ‖v‖²` and
`c = (√M - √m) / (√M + √m)`, the energy norm of the error after `n` steps is reduced by
`2 cⁿ / (1 + c²ⁿ)`. -/
theorem CG.energy_error_le {A : H →ₗ[ℝ] H} (hA : A.IsSymmetric) {m M : ℝ} (hm0 : 0 < m)
    (hmM : m ≤ M) (hm : ∀ x, m * ‖x‖ ^ 2 ≤ ⟪A x, x⟫_ℝ) (hM : ∀ x, ⟪A x, x⟫_ℝ ≤ M * ‖x‖ ^ 2)
    {b x : H} (hx : A x = b) (x₀ : H) (n : ℕ) :
    ⟪A (x - (iter A b x₀ n).x), x - (iter A b x₀ n).x⟫_ℝ ≤
      (2 * ((√M - √m) / (√M + √m)) ^ n / (1 + ((√M - √m) / (√M + √m)) ^ (2 * n))) ^ 2 *
        ⟪A (x - x₀), x - x₀⟫_ℝ := by
  obtain ⟨q, hdeg, hq0, hq⟩ := exists_polynomial_abs_eval_le hm0 hmM n
  exact (CG.energy_error_le_aeval b x₀ hA
    (fun v hv => lt_of_lt_of_le (by positivity) (hm v)) hx hdeg hq0).trans
    (energy_aeval_le hA hm0.le hm hM hq _)

end NumericalAnalysis
