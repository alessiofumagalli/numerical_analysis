/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Approximation.HermiteInterpolation

/-!
# Divided differences of a product

## Main results

* `divDiff_mulData`: Leibniz's formula, `(f g)[x₀, …, xₙ] = ∑ f[x₀, …, xᵢ] g[xᵢ, …, xₙ]`, also with
  repeated nodes; `divDiff_mulData_X_sub_C` is the case of a linear factor.
-/

@[expose] public section

open Finset Polynomial

namespace NumericalAnalysis

variable {K : Type*} [Field K] [DecidableEq K]

/-- The data of a product, with Leibniz's rule. -/
def mulData (c d : K → ℕ → K) (y : K) (j : ℕ) : K :=
  ∑ i ∈ range (j + 1), j.choose i * (c y (j - i) * d y i)

variable [CharZero K]

/-- Newton's form from the last node: the divided differences have the last nodes. -/
theorem hermiteInterpolant_range_last (x : ℕ → K) (c : K → ℕ → K) (n : ℕ) :
    hermiteInterpolant ((Multiset.range (n + 1)).map x) c = ∑ k ∈ range (n + 1),
      C (divDiff ((Multiset.range (n + 1 - k)).map fun j => x (k + j)) c) *
        ∏ j ∈ range (n - k), (X - C (x (k + 1 + j))) := by
  induction n generalizing x with
  | zero =>
    rw [hermiteInterpolant_range]
    simp
  | succ n ih =>
    have h1 : Multiset.range (n + 1 + 1) = 0 ::ₘ (Multiset.range (n + 1)).map Nat.succ :=
      congrArg _ (List.range_succ_eq_map (n := n + 1))
    have h2 : (Multiset.range (n + 1 + 1)).map x =
        x 0 ::ₘ (Multiset.range (n + 1)).map fun j => x (j + 1) := by
      rw [h1, Multiset.map_cons, Multiset.map_map]
      rfl
    have h3 : ∀ k j, x (k + 1 + j) = x (k + j + 1) := fun k j => by rw [Nat.add_right_comm]
    rw [h2, hermiteInterpolant_cons, ih fun j => x (j + 1), sum_range_succ' _ (n + 1)]
    simp only [h3, Nat.add_sub_add_right, Nat.sub_zero, Nat.zero_add, Multiset.map_map]
    congr 2
    rw [h2]

/-- **Leibniz's formula** for the divided differences of a product, with the nodes
`x 0, …, x n`, also repeated. -/
theorem divDiff_mulData (x : ℕ → K) (c d : K → ℕ → K) (n : ℕ) :
    divDiff ((Multiset.range (n + 1)).map x) (mulData c d) =
      ∑ i ∈ range (n + 1), divDiff ((Multiset.range (i + 1)).map x) c *
        divDiff ((Multiset.range (n + 1 - i)).map fun j => x (i + j)) d := by
  set z := (Multiset.range (n + 1)).map x
  set α : ℕ → K := fun i => divDiff ((Multiset.range (i + 1)).map x) c
  set β : ℕ → K := fun i => divDiff ((Multiset.range (n + 1 - i)).map fun j => x (i + j)) d
  let A : ℕ → K[X] := fun i => ∏ j ∈ range i, (X - C (x j))
  let B : ℕ → K[X] := fun k => ∏ j ∈ range (n - k), (X - C (x (k + 1 + j)))
  have hP : hermiteInterpolant z c = ∑ i ∈ range (n + 1), C (α i) * A i :=
    hermiteInterpolant_range x c (n + 1)
  have hQ : hermiteInterpolant z d = ∑ k ∈ range (n + 1), C (β k) * B k :=
    hermiteInterpolant_range_last x d n
  have hA : ∀ i, (A i).Monic := fun i => monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _
  have hB : ∀ i, (B i).Monic := fun i => monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _
  have hdeg : ∀ i k, (A i * B k).natDegree = i + (n - k) := fun i k => by
    rw [(hA i).natDegree_mul (hB k), natDegree_prod_of_monic _ _ fun j _ => monic_X_sub_C _,
      natDegree_prod_of_monic _ _ fun j _ => monic_X_sub_C _]
    simp
  -- the terms with `k < i` are multiples of the nodal polynomial
  have hdvd : ∀ i ∈ range (n + 1), ∀ k, k < i → (z.map fun a => X - C a).prod ∣ A i * B k := by
    intro i hi k hk
    have hi' := mem_range.mp hi
    have h1 : (z.map fun a => X - C a).prod =
        A i * ∏ j ∈ range (n + 1 - i), (X - C (x (i + j))) := by
      have h2 : (z.map fun a => X - C a).prod = ∏ j ∈ range (n + 1), (X - C (x j)) := by
        simp only [z, Multiset.map_map]
        rfl
      rw [h2, show n + 1 = i + (n + 1 - i) by omega, prod_range_add, Nat.add_sub_cancel_left]
    have h3 : B k = (∏ j ∈ range (i - k - 1), (X - C (x (k + 1 + j)))) *
        ∏ j ∈ range (n + 1 - i), (X - C (x (i + j))) := by
      simp only [B]
      rw [show n - k = i - k - 1 + (n + 1 - i) by omega, prod_range_add]
      congr 1
      exact prod_congr rfl fun j _ => by rw [show k + 1 + (i - k - 1 + j) = i + j by omega]
    rw [h1, h3]
    exact mul_dvd_mul_left _ (dvd_mul_left _ _)
  let S : K[X] := ∑ i ∈ range (n + 1), ∑ k ∈ range (n + 1),
    if i ≤ k then C (α i * β k) * (A i * B k) else 0
  have hS : (z.map fun a => X - C a).prod ∣
      hermiteInterpolant z c * hermiteInterpolant z d - S := by
    rw [hP, hQ, sum_mul_sum, ← sum_sub_distrib]
    refine dvd_sum fun i hi => ?_
    rw [← sum_sub_distrib]
    refine dvd_sum fun k _ => ?_
    split_ifs with h
    · rw [show C (α i) * A i * (C (β k) * B k) - C (α i * β k) * (A i * B k) = 0 by
        rw [C_mul]; ring]
      exact dvd_zero _
    · rw [sub_zero, show C (α i) * A i * (C (β k) * B k) = C (α i * β k) * (A i * B k) by
        rw [C_mul]; ring]
      exact (hdvd i hi k (not_le.mp h)).mul_left _
  have hz : Multiset.card z = n + 1 := by rw [Multiset.card_map, Multiset.card_range]
  have hc := isHermiteInterpolant_hermiteInterpolant z c
  have hd := isHermiteInterpolant_hermiteInterpolant z d
  have hSH : IsHermiteInterpolant z (mulData c d) S := by
    refine ⟨?_, fun y j hj => ?_⟩
    · rw [hz]
      refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr
        fun i _ => (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr
        fun k hk => ?_))
      split_ifs with h
      · have := mem_range.mp hk
        have h1 : (C (α i * β k) * (A i * B k)).natDegree < n + 1 :=
          (natDegree_C_mul_le _ _).trans_lt (by rw [hdeg]; omega)
        exact degree_le_natDegree.trans_lt (by exact_mod_cast h1)
      · rw [degree_zero]
        exact WithBot.bot_lt_coe _
    · have h1 := eval_iterate_derivative_eq_zero_of_dvd hS hj
      rw [iterate_derivative_sub, eval_sub, sub_eq_zero] at h1
      rw [← h1, iterate_derivative_mul, eval_finsetSum]
      refine sum_congr rfl fun i hi => ?_
      have hi' := mem_range.mp hi
      rw [nsmul_eq_mul, eval_mul, eval_mul, eval_natCast, hc.eval_eq y _ (by omega),
        hd.eval_eq y _ (by omega)]
  rw [divDiff, (isHermiteInterpolant_hermiteInterpolant z _).unique hSH, hz, Nat.add_sub_cancel,
    finsetSum_coeff]
  refine sum_congr rfl fun i hi => ?_
  rw [finsetSum_coeff, sum_eq_single i]
  · rw [ite_eq_left le_rfl, coeff_C_mul]
    have h1 := ((hA i).mul (hB i)).coeff_natDegree
    have := mem_range.mp hi
    rw [hdeg, show i + (n - i) = n by omega] at h1
    rw [h1, mul_one]
  · intro k hk hki
    split_ifs with h
    · have := mem_range.mp hk
      rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; omega), mul_zero]
    · exact coeff_zero _
  · exact fun h => absurd hi h

/-- Leibniz's formula with a linear factor. -/
theorem divDiff_mulData_X_sub_C (x : ℕ → K) (b : K) (d : K → ℕ → K) (n : ℕ) :
    divDiff ((Multiset.range (n + 2)).map x)
        (mulData (fun y j => (derivative^[j] (X - C b)).eval y) d) =
      (x 0 - b) * divDiff ((Multiset.range (n + 2)).map x) d +
        divDiff ((Multiset.range (n + 1)).map fun j => x (1 + j)) d := by
  have h1 : ∀ i, divDiff ((Multiset.range (i + 1 + 1)).map x)
      (fun y j => (derivative^[j] (X - C b)).eval y) = (X - C b).coeff (i + 1) := fun i => by
    have h2 : Multiset.card ((Multiset.range (i + 1 + 1)).map x) = i + 1 + 1 := by simp
    rw [divDiff, hermiteInterpolant_eval (by
      rw [h2, degree_X_sub_C]
      exact_mod_cast (by omega : 1 < i + 1 + 1)), h2, Nat.add_sub_cancel]
  have h3 : divDiff ((Multiset.range (0 + 1)).map x)
      (fun y j => (derivative^[j] (X - C b)).eval y) = x 0 - b := by
    simp [divDiff_singleton]
  have h4 : (X - C b).coeff (0 + 1) = 1 := by simp
  rw [divDiff_mulData, sum_range_succ', h3, sum_range_succ', h1, h4, sum_eq_zero fun i _ => by
    rw [h1, coeff_eq_zero_of_natDegree_lt (by rw [natDegree_X_sub_C]; omega), zero_mul]]
  simp only [zero_add, one_mul, Nat.sub_zero, Nat.add_sub_cancel]
  exact add_comm _ _

end NumericalAnalysis
