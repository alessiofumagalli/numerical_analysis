/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FloatingPoint.Rounding
public import NumericalAnalysis.LinearAlgebra.Matrix.LU

/-!
# Rounding errors in the solution of linear systems

Every operation has a relative error at most `u`. The computed results are exact for data with a
perturbation which is small by components, with `γ n = n u / (1 - n u)`.

## Main results

* `IsForwardSubstitution.exists_eq`, `IsBackwardSubstitution.exists_eq`: triangular systems, with a
  perturbation at most `γ n * |L|`.
* `exists_solve_of_abs_sub_le`: the solution computed with two triangular factors, from the error of
  their product. It is used for the factorizations LU and of Cholesky.
* `IsFloatLU.abs_sub_le`: the computed factors satisfy `|L U - A| ≤ γ n * |L| |U|`.
* `IsFloatLU.exists_solve`: the computed solution satisfies `(A + E) x = b`, with
  `|E| ≤ γ (3 n) * |L| |U|`. The size of `U` is the one studied in `GrowthFactor`.
-/

@[expose] public section

open Matrix Finset

namespace NumericalAnalysis

variable {n : ℕ} {u : ℝ}

/-- `z` is the computed value of `(c - ∑ k < m, x k * y k) / d`, with relative errors at most `u` in
each operation; the sum goes from left to right. -/
def IsRoundedQuotient (u c : ℝ) (x y : Fin n → ℝ) (d : ℝ) (m : Fin n) (z : ℝ) : Prop :=
  ∃ (ε δ : ℕ → ℝ) (η : ℝ), (∀ k, |ε k| ≤ u) ∧ (∀ k, |δ k| ≤ u) ∧ |η| ≤ u ∧
    z = floatDot c (Function.extend Fin.val (-x) 0) (Function.extend Fin.val y 0) ε δ m / d *
      (1 + η)

theorem sum_range_extend (x y : Fin n → ℝ) (f : ℕ → ℝ) (m : Fin n) :
    ∑ i ∈ range m, Function.extend Fin.val x 0 i * Function.extend Fin.val y 0 i * f i =
      ∑ k with k < m, x k * y k * f k := by
  symm
  refine sum_bij (fun k _ => k.val) (fun k hk => ?_) (fun _ _ _ _ h => Fin.ext h)
    (fun i hi => ?_) fun k _ => ?_
  · simpa using hk
  · exact ⟨⟨i, (mem_range.mp hi).trans m.isLt⟩,
      mem_filter.mpr ⟨mem_univ _, Fin.lt_def.mpr (mem_range.mp hi)⟩, rfl⟩
  · rw [Fin.val_injective.extend_apply, Fin.val_injective.extend_apply]

/-- The exact quotient is one of the computed values. -/
theorem isRoundedQuotient_exact (hu : 0 ≤ u) (c : ℝ) (x y : Fin n → ℝ) (d : ℝ) (m : Fin n) :
    IsRoundedQuotient u c x y d m ((c - ∑ k with k < m, x k * y k) / d) := by
  refine ⟨0, 0, 0, fun _ => by simpa using hu, fun _ => by simpa using hu, by simpa using hu, ?_⟩
  have h := sum_range_extend (-x) y 1 m
  simp only [Pi.one_apply, mul_one, Pi.neg_apply, neg_mul, sum_neg_distrib] at h
  simp [floatDot_eq_sum, h, sub_eq_add_neg]

/-- The computed quotient is exact for data with relative perturbations at most
`n u / (1 - n u)`. -/
theorem IsRoundedQuotient.exists_eq {c d z : ℝ} {x y : Fin n → ℝ} {m : Fin n}
    (h : IsRoundedQuotient u c x y d m z) (hu : 0 ≤ u) (hn : n * u < 1) (hd : d ≠ 0) :
    ∃ θ : Fin n → ℝ, (∀ k, |θ k| ≤ n * u / (1 - n * u)) ∧
      ∑ k with k < m, x k * (1 + θ k) * y k + d * (1 + θ m) * z = c := by
  obtain ⟨ε, δ, η, hε, hδ, hη, rfl⟩ := h
  obtain ⟨θ, hθ, h⟩ := exists_floatDot_mul_eq c (Function.extend Fin.val (-x) 0)
    (Function.extend Fin.val y 0) hu hn m.isLt hε hδ hη
  refine ⟨fun k => θ k, fun k => hθ k, ?_⟩
  have h1 : ∑ k with k < m, (-x) k * y k * (1 + θ k) =
      -∑ k with k < m, x k * (1 + θ k) * y k := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun k _ => by rw [Pi.neg_apply]; ring
  rw [sum_range_extend (-x) y (fun i => 1 + θ i), h1] at h
  have h2 : ∀ s : ℝ, d * (1 + θ m) * (s / d * (1 + η)) = s * (1 + η) * (1 + θ m) := fun s => by
    field_simp
  rw [h2, h]
  ring

/-- `y` is the vector computed by forward substitution for `L y = b`. -/
def IsForwardSubstitution (u : ℝ) (L : Matrix (Fin n) (Fin n) ℝ) (b y : Fin n → ℝ) : Prop :=
  ∀ i, IsRoundedQuotient u (b i) (L i) y (L i i) i (y i)

/-- **Forward substitution is backward stable by components.** -/
theorem IsForwardSubstitution.exists_eq {L : Matrix (Fin n) (Fin n) ℝ} {b y : Fin n → ℝ}
    (h : IsForwardSubstitution u L b y) (hL : L.IsLowerTriangular) (hL0 : ∀ i, L i i ≠ 0)
    (hu : 0 ≤ u) (hn : n * u < 1) : ∃ E : Matrix (Fin n) (Fin n) ℝ,
      (∀ i j, |E i j| ≤ n * u / (1 - n * u) * |L i j|) ∧ (L + E) *ᵥ y = b := by
  choose θ hθ h using fun i => (h i).exists_eq hu hn (hL0 i)
  refine ⟨of fun i j => L i j * θ i j, fun i j => ?_, ?_⟩
  · rw [of_apply, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hθ i j) (abs_nonneg _)
  · ext i
    rw [← h i]
    have h1 : univ.filter (fun k : Fin n => k ≤ i) = insert i (univ.filter fun k => k < i) := by
      ext k
      simp [le_iff_eq_or_lt]
    have h2 : ∑ k with k < i, L i k * (1 + θ i k) * y k + L i i * (1 + θ i i) * y i =
        ∑ k with k ≤ i, L i k * (1 + θ i k) * y k := by
      rw [h1, sum_insert (by simp), add_comm]
    rw [h2, sum_filter]
    change ∑ k, (L + of fun i j => L i j * θ i j) i k * y k = _
    refine sum_congr rfl fun k _ => ?_
    split_ifs with hk
    · simp only [Matrix.add_apply, of_apply]
      ring
    · rw [Matrix.add_apply, of_apply, hL (not_le.mp hk), zero_mul, add_zero, zero_mul]

/-- `x` is the vector computed by backward substitution for `U x = y`: forward substitution with the
unknowns in the opposite order. -/
def IsBackwardSubstitution (u : ℝ) (U : Matrix (Fin n) (Fin n) ℝ) (y x : Fin n → ℝ) : Prop :=
  IsForwardSubstitution u (U.submatrix Fin.rev Fin.rev) (y ∘ Fin.rev) (x ∘ Fin.rev)

theorem IsBackwardSubstitution.exists_eq {U : Matrix (Fin n) (Fin n) ℝ} {x y : Fin n → ℝ}
    (h : IsBackwardSubstitution u U y x) (hU : U.IsUpperTriangular) (hU0 : ∀ i, U i i ≠ 0)
    (hu : 0 ≤ u) (hn : n * u < 1) : ∃ E : Matrix (Fin n) (Fin n) ℝ,
      (∀ i j, |E i j| ≤ n * u / (1 - n * u) * |U i j|) ∧ (U + E) *ᵥ x = y := by
  obtain ⟨E, hE, h1⟩ := IsForwardSubstitution.exists_eq h
    (fun i j (hij : i < j) => hU (Fin.rev_lt_rev.mpr hij)) (fun i => hU0 _) hu hn
  refine ⟨E.submatrix Fin.rev Fin.rev, fun i j => by simpa using hE i.rev j.rev, ?_⟩
  ext i
  have h2 := congrFun h1 i.rev
  rw [Function.comp_apply, Fin.rev_rev] at h2
  rw [← h2]
  exact Fintype.sum_equiv Fin.revPerm _ _ fun j => by simp

/-- An entry of the product of two triangular factors, where the sum stops at `m`: the distance from
the number for which the computed entries are exact. -/
theorem abs_mul_apply_sub_le {L U : Matrix (Fin n) (Fin n) ℝ} {a γ : ℝ} {i j m : Fin n}
    {θ : Fin n → ℝ} (hm : ∀ k, m < k → L i k * U k j = 0) (hθ : ∀ k, |θ k| ≤ γ)
    (h : ∑ k with k < m, L i k * (1 + θ k) * U k j + L i m * U m j * (1 + θ m) = a) :
    |(L * U) i j - a| ≤ γ * ∑ k, |L i k| * |U k j| := by
  have h2 : a = ∑ k, L i k * U k j * (1 + θ k) := by
    rw [← h, ← sum_filter_add_sum_filter_not univ (fun k => k < m)]
    congr 1
    · exact sum_congr rfl fun k _ => by ring
    · symm
      refine sum_eq_single m (fun k hk hkm => ?_) (by simp)
      have h3 : m < k := lt_of_le_of_ne (by simpa using hk) hkm.symm
      rw [hm k h3, zero_mul]
  rw [h2, Matrix.mul_apply, ← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  rw [show L i k * U k j - L i k * U k j * (1 + θ k) = -(θ k * (L i k * U k j)) by ring, abs_neg,
    abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (hθ k) (by positivity)

/-- **Backward error of a solution computed with two triangular factors**, from the ones of the
factors and of the two triangular systems. -/
theorem exists_solve_of_abs_sub_le {A L U : Matrix (Fin n) (Fin n) ℝ} {b x y : Fin n → ℝ} {s : ℝ}
    (hL : L.IsLowerTriangular) (hL0 : ∀ i, L i i ≠ 0) (hU : U.IsUpperTriangular)
    (hU0 : ∀ i, U i i ≠ 0) (hs : 0 ≤ s)
    (h : ∀ i j, |(L * U) i j - A i j| ≤ s / (1 - s) * ∑ k, |L i k| * |U k j|)
    (hy : IsForwardSubstitution u L b y) (hx : IsBackwardSubstitution u U y x) (hu : 0 ≤ u)
    (hn : s + 2 * (n * u) < 1) : ∃ E : Matrix (Fin n) (Fin n) ℝ,
      (∀ i j, |E i j| ≤
        (s + 2 * (n * u)) / (1 - (s + 2 * (n * u))) * ∑ k, |L i k| * |U k j|) ∧
        (A + E) *ᵥ x = b := by
  have ht : 0 ≤ n * u := by positivity
  have hn' : n * u < 1 := by linarith
  obtain ⟨F, hF, h1⟩ := hy.exists_eq hL hL0 hu hn'
  obtain ⟨G, hG, h2⟩ := hx.exists_eq hU hU0 hu hn'
  set γ := n * u / (1 - n * u) with hγ
  have hγ0 : 0 ≤ γ := div_nonneg ht (by linarith)
  have hsum : s / (1 - s) + (2 * γ + γ ^ 2) ≤
      (s + 2 * (n * u)) / (1 - (s + 2 * (n * u))) := by
    generalize n * u = t at *
    have h3 : 0 < 1 - t := by linarith
    have h4 : 0 < 1 - (s + 2 * t) := by linarith
    have h5 : 0 < 1 - s := by linarith
    have h6 : 2 * γ + γ ^ 2 ≤ 2 * t / (1 - (s + 2 * t)) := by
      rw [hγ, le_div_iff₀ h4]
      field_simp
      nlinarith [mul_nonneg ht ht, mul_nonneg hs ht, mul_nonneg hs (mul_nonneg ht ht)]
    have h7 : s / (1 - s) ≤ s / (1 - (s + 2 * t)) := by gcongr; linarith
    rw [add_div]
    exact add_le_add h7 h6
  refine ⟨(L + F) * (U + G) - A, fun i j => ?_, ?_⟩
  · have h3 : ((L + F) * (U + G) - A) i j = ((L * U) i j - A i j) +
        ∑ k, (L i k * G k j + F i k * U k j + F i k * G k j) := by
      have h4 : ((L + F) * (U + G)) i j =
          (L * U) i j + ∑ k, (L i k * G k j + F i k * U k j + F i k * G k j) := by
        rw [Matrix.mul_apply, Matrix.mul_apply, ← sum_add_distrib]
        exact sum_congr rfl fun k _ => by simp only [Matrix.add_apply]; ring
      rw [Matrix.sub_apply, h4]
      ring
    rw [h3]
    calc _ ≤ s / (1 - s) * ∑ k, |L i k| * |U k j| +
          ∑ k, (2 * γ + γ ^ 2) * (|L i k| * |U k j|) := by
          refine (abs_add_le _ _).trans (add_le_add (h i j) ?_)
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
          calc _ ≤ |L i k| * |G k j| + |F i k| * |U k j| + |F i k| * |G k j| := by
                simp only [← abs_mul]
                exact (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
            _ ≤ |L i k| * (γ * |U k j|) + γ * |L i k| * |U k j| +
                γ * |L i k| * (γ * |U k j|) := by
                gcongr <;> first | exact hF i k | exact hG k j
            _ = _ := by ring
      _ = (s / (1 - s) + (2 * γ + γ ^ 2)) * ∑ k, |L i k| * |U k j| := by rw [← mul_sum]; ring
      _ ≤ _ := by gcongr
  · rw [add_sub_cancel, ← mulVec_mulVec, h2, h1]

/-- `L` and `U` are the factors computed by the method of Doolittle. -/
structure IsFloatLU (u : ℝ) (A L U : Matrix (Fin n) (Fin n) ℝ) : Prop where
  lower : L.IsLowerTriangular
  lower_diag (i : Fin n) : L i i = 1
  upper : U.IsUpperTriangular
  upper_eq (i j : Fin n) : i ≤ j → IsRoundedQuotient u (A i j) (L i) (U · j) 1 i (U i j)
  lower_eq (i j : Fin n) : j < i →
    U j j ≠ 0 ∧ IsRoundedQuotient u (A i j) (L i) (U · j) (U j j) j (L i j)

/-- **Backward error of the computed factors**: `|L U - A| ≤ γ |L| |U|`. -/
theorem IsFloatLU.abs_sub_le {A L U : Matrix (Fin n) (Fin n) ℝ} (h : IsFloatLU u A L U)
    (hu : 0 ≤ u) (hn : n * u < 1) (i j : Fin n) :
    |(L * U) i j - A i j| ≤ n * u / (1 - n * u) * ∑ k, |L i k| * |U k j| := by
  -- the sum stops at the smallest of `i` and `j`
  rcases le_or_gt i j with hij | hij
  · obtain ⟨θ, hθ, h1⟩ := (h.upper_eq i j hij).exists_eq hu hn one_ne_zero
    exact abs_mul_apply_sub_le (m := i) (fun k hk => by rw [h.lower hk, zero_mul]) hθ
      (by rw [← h1, h.lower_diag]; ring)
  · obtain ⟨h0, h1⟩ := h.lower_eq i j hij
    obtain ⟨θ, hθ, h1⟩ := h1.exists_eq hu hn h0
    exact abs_mul_apply_sub_le (m := j) (fun k hk => by rw [h.upper hk, mul_zero]) hθ
      (by rw [← h1]; ring)

/-- **Backward error of the computed solution**: `(A + E) x = b` with `|E| ≤ γ |L| |U|`, where
`γ = 3 n u / (1 - 3 n u)`. -/
theorem IsFloatLU.exists_solve {A L U : Matrix (Fin n) (Fin n) ℝ} {b x y : Fin n → ℝ}
    (h : IsFloatLU u A L U) (hU0 : ∀ i, U i i ≠ 0) (hy : IsForwardSubstitution u L b y)
    (hx : IsBackwardSubstitution u U y x) (hu : 0 ≤ u) (hn : 3 * (n * u) < 1) :
    ∃ E : Matrix (Fin n) (Fin n) ℝ,
      (∀ i j, |E i j| ≤ 3 * (n * u) / (1 - 3 * (n * u)) * ∑ k, |L i k| * |U k j|) ∧
        (A + E) *ᵥ x = b := by
  have ht : 0 ≤ n * u := by positivity
  rw [show 3 * (n * u) = n * u + 2 * (n * u) by ring] at hn ⊢
  exact exists_solve_of_abs_sub_le h.lower (fun i => by simp [h.lower_diag]) h.upper hU0 ht
    (h.abs_sub_le hu (by linarith)) hy hx hu hn

end NumericalAnalysis
