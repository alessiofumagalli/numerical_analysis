/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Approximation.BSpline
public import NumericalAnalysis.Approximation.DividedDifferences
public import NumericalAnalysis.Approximation.Spline

/-!
# B-splines as a basis of the splines

## Main results

* `exists_sum_bspline_eq_eval`, `IsSpline.exists_eq_sum_bspline`: polynomials and splines are
  combinations of B-splines.
* `bspline_basis`, `IsSpline.existsUnique_sum_bspline`: with distinct interior knots the B-splines
  are a basis.
* `bspline_eq_divDiff`: a B-spline is a divided difference of a truncated power.
* `isSpline_bspline`: with distinct knots the B-spline of degree `k + 1` is of class `C ^ k`.
* `hasDerivWithinAt_bspline`, `hasDerivAt_bspline`: derivative, as a difference of two B-splines of
  degree one less.
-/

@[expose] public section

open Finset Polynomial

namespace NumericalAnalysis

variable {t : ℕ → ℝ} {k i n : ℕ} {x : ℝ}

/-! ### The basis -/

/-- **Every polynomial of degree at most `k` is a combination of B-splines**, with coefficients that
do not depend on the point. -/
theorem exists_sum_bspline_eq_eval (ht : Monotone t) {p : ℝ[X]} (hp : p.natDegree ≤ k) :
    ∃ c : ℕ → ℝ, ∀ n x, t k ≤ x → x < t n →
      ∑ i ∈ range n, bspline t k i x * c i = p.eval x := by
  -- the coefficients of Marsden's identity, a polynomial in `y`
  let a : ℕ → ℕ → ℝ := fun i m => (∏ j ∈ range k, (X - C (t (i + j + 1)))).coeff m
  have ha : ∀ n x, t k ≤ x → x < t n → ∀ m,
      ∑ i ∈ range n, bspline t k i x * a i m = (-x) ^ (k - m) * k.choose m := fun n x h1 h2 m => by
    have h3 : ∑ i ∈ range n, C (bspline t k i x) * ∏ j ∈ range k, (X - C (t (i + j + 1))) =
        (X + C (-x)) ^ k := Polynomial.funext fun y => by
      have h4 := sum_bspline_mul_prod ht h1 h2 y
      simpa [eval_finsetSum, eval_prod, ← sub_eq_add_neg] using h4
    have h4 := congrArg (fun q => q.coeff m) h3
    simpa only [finsetSum_coeff, coeff_C_mul, coeff_X_add_C_pow] using h4
  refine ⟨fun i => ∑ r ∈ range (k + 1), p.coeff r * ((-1) ^ r * a i (k - r) / k.choose r),
    fun n x h1 h2 => ?_⟩
  have h0 : p.eval x = ∑ r ∈ range (k + 1), p.coeff r * x ^ r := by
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp)]
    simp [eval_finsetSum]
  simp only [mul_sum]
  rw [sum_comm, h0]
  refine sum_congr rfl fun r hr => ?_
  have hr' : r ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hr)
  have h3 := ha n x h1 h2 (k - r)
  have h4 : (k.choose r : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hr').ne'
  rw [Nat.sub_sub_self hr', Nat.choose_symm hr'] at h3
  calc ∑ i ∈ range n, bspline t k i x * (p.coeff r * ((-1) ^ r * a i (k - r) / k.choose r)) =
        p.coeff r * (-1) ^ r / k.choose r * ∑ i ∈ range n, bspline t k i x * a i (k - r) := by
          rw [mul_sum]
          exact sum_congr rfl fun i _ => by ring
    _ = p.coeff r * x ^ r := by
          rw [h3, neg_pow x r]
          have h5 : ((-1 : ℝ) ^ r) * (-1) ^ r = 1 := by rw [← mul_pow]; norm_num
          field_simp
          linear_combination p.coeff r * x ^ r * h5

/-- **The truncated power at a knot is a combination of B-splines**: the last terms of Marsden's
identity. -/
theorem sum_bspline_mul_eq_truncPow (ht : Monotone t) (m : ℕ) (h1 : t (k + 1) ≤ x) (h2 : x < t n) :
    ∑ i ∈ range n, bspline t (k + 1) i x *
      (if m ≤ i then ∏ j ∈ range (k + 1), (t (i + j + 1) - t m) else 0) =
        truncPow (k + 1) (t m) x := by
  rcases lt_or_ge x (t m) with h3 | h3
  · rw [truncPow_of_le h3.le]
    refine sum_eq_zero fun i _ => ?_
    split_ifs with h4
    · rw [bspline_of_lt ht (h3.trans_le (ht h4)), zero_mul]
    · rw [mul_zero]
  have h4 : ∏ j ∈ range (k + 1), (-1 : ℝ) = (-1) ^ (k + 1) := by rw [prod_const, card_range]
  have h5 := sum_bspline_mul_prod ht h1 h2 (t m)
  have h6 : x - t m = -1 * (t m - x) := by ring
  rw [truncPow_of_ge _ h3, h6, mul_pow, ← h5, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have h7 : ∏ j ∈ range (k + 1), (t (i + j + 1) - t m) =
      (-1) ^ (k + 1) * ∏ j ∈ range (k + 1), (t m - t (i + j + 1)) := by
    rw [← h4, ← prod_mul_distrib]
    exact prod_congr rfl fun j _ => by ring
  split_ifs with h8
  · rw [h7]
    ring
  -- the other terms are zero: the knot is one of the factors or it is after the support
  rcases lt_or_ge (i + k + 1) m with h9 | h9
  · rw [bspline_of_ge ht ((ht (by omega)).trans h3), zero_mul, zero_mul, mul_zero]
  · rw [prod_eq_zero (i := m - i - 1) (mem_range.mpr (by omega))
      (by rw [show i + (m - i - 1) + 1 = m by omega, sub_self]), mul_zero, mul_zero]

/-- **Every spline is a combination of B-splines**. -/
theorem IsSpline.exists_eq_sum_bspline (ht : Monotone t) {T : Finset ℝ}
    (hT : ∀ a ∈ T, ∃ m, t m = a) {s : ℝ → ℝ} (hs : IsSpline k T s) :
    ∃ c : ℕ → ℝ, ∀ n x, t (k + 1) ≤ x → x < t n →
      ∑ i ∈ range n, bspline t (k + 1) i x * c i = s x := by
  obtain ⟨p, hp, d, hd⟩ := isSpline_iff.mp hs
  obtain ⟨c, hc⟩ := exists_sum_bspline_eq_eval ht hp
  choose! m hm using hT
  refine ⟨fun i => c i + ∑ a ∈ T, d a *
    (if m a ≤ i then ∏ j ∈ range (k + 1), (t (i + j + 1) - t (m a)) else 0), fun n x h1 h2 => ?_⟩
  simp only [mul_add, sum_add_distrib, mul_sum]
  rw [hc n x h1 h2, sum_comm, hd x]
  congr 1
  refine sum_congr rfl fun a ha => ?_
  have h3 := sum_bspline_mul_eq_truncPow ht (m a) h1 h2
  rw [hm a ha] at h3
  rw [← h3, mul_sum]
  exact sum_congr rfl fun i _ => by rw [hm a ha]; ring

/-- **The B-splines are a basis** of the splines on `[t (k + 1), t n)`, if the knots in this
interval are distinct: they are linearly independent, and each combination of them is a spline. The
knots before and after can be repeated. -/
theorem bspline_basis (ht : Monotone t) (hT : StrictMonoOn t (Set.Icc (k + 1) n))
    (hn : k + 1 < n) :
    (∀ c : ℕ → ℝ,
      (∀ x ∈ Set.Ico (t (k + 1)) (t n), ∑ i ∈ range n, bspline t (k + 1) i x * c i = 0) →
        ∀ i < n, c i = 0) ∧
    ∀ c : ℕ → ℝ, ∃ s, IsSpline k ((Ico (k + 2) n).image t) s ∧
      ∀ x ∈ Set.Ico (t (k + 1)) (t n), ∑ i ∈ range n, bspline t (k + 1) i x * c i = s x := by
  set T := (Ico (k + 2) n).image t
  set I := Set.Ico (t (k + 1)) (t n)
  have hab : t (k + 1) < t n := hT ⟨le_rfl, hn.le⟩ ⟨hn.le, le_rfl⟩ hn
  have hTI : ∀ a ∈ T, a ∈ Set.Ioo (t (k + 1)) (t n) := fun a ha => by
    obtain ⟨m, hm, rfl⟩ := mem_image.mp ha
    obtain ⟨h1, h2⟩ := mem_Ico.mp hm
    exact ⟨hT ⟨le_rfl, hn.le⟩ ⟨by omega, h2.le⟩ (by omega),
      hT ⟨by omega, h2.le⟩ ⟨hn.le, le_rfl⟩ h2⟩
  have hcard : #T = n - (k + 2) := by
    rw [card_image_of_injOn (hT.injOn.mono fun m hm => ?_), Nat.card_Ico]
    obtain ⟨h1, h2⟩ := mem_Ico.mp hm
    exact ⟨by omega, h2.le⟩
  -- the combinations and the splines as functions on `I`
  let Φ : (Fin n → ℝ) →ₗ[ℝ] I → ℝ :=
    { toFun := fun c x => ∑ i : Fin n, bspline t (k + 1) i x * c i
      map_add' := fun c d => by
        ext x
        simp [mul_add, sum_add_distrib]
      map_smul' := fun r c => by
        ext x
        simp only [Pi.smul_apply, smul_eq_mul, mul_sum, RingHom.id_apply]
        exact sum_congr rfl fun i _ => by ring }
  let R : splineSpace k T →ₗ[ℝ] I → ℝ :=
    (LinearMap.funLeft ℝ ℝ (Subtype.val : I → ℝ)).comp (splineSpace k T).subtype
  have hΦ : ∀ (c : ℕ → ℝ) (x : I), Φ (fun i => c i) x =
      ∑ i ∈ range n, bspline t (k + 1) i x * c i := fun c x =>
    Fin.sum_univ_eq_sum_range (fun i : ℕ => bspline t (k + 1) i x * c i) n
  have hR : Function.Injective R := (injective_iff_map_eq_zero R).mpr fun s hs => by
    obtain ⟨p, hp, c, hc⟩ := isSpline_iff.mp s.property
    obtain ⟨h1, h2⟩ := eq_zero_of_add_sum_truncPow hab hTI fun x hx => by
      rw [← hc x]
      exact congrFun hs ⟨x, hx⟩
    refine Subtype.ext (funext fun x => ?_)
    rw [hc x, h1, sum_eq_zero fun a ha => by rw [h2 a ha, zero_mul]]
    simp
  have hle : LinearMap.range R ≤ LinearMap.range Φ := by
    rintro _ ⟨s, rfl⟩
    obtain ⟨c, hc⟩ := IsSpline.exists_eq_sum_bspline ht (fun a ha => by
      obtain ⟨m, -, hm⟩ := mem_image.mp ha
      exact ⟨m, hm⟩) s.property
    exact ⟨fun i => c i, funext fun x => (hΦ c x).trans (hc n x x.property.1 x.property.2)⟩
  have h1 : Module.finrank ℝ (LinearMap.range R) = n := by
    rw [LinearMap.finrank_range_of_inj hR, finrank_splineSpace, hcard]
    omega
  have h2 := Φ.finrank_range_add_finrank_ker
  rw [Module.finrank_fin_fun] at h2
  have h3 := Submodule.finrank_mono hle
  have h4 : LinearMap.range R = LinearMap.range Φ := Submodule.eq_of_le_of_finrank_eq hle (by omega)
  have h5 : LinearMap.ker Φ = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  refine ⟨fun c hc i hi => ?_, fun c => ?_⟩
  · have h6 : Φ (fun i => c i) = 0 := funext fun x => (hΦ c x).trans (hc x x.property)
    exact congrFun (LinearMap.ker_eq_bot'.mp h5 _ h6) ⟨i, hi⟩
  · obtain ⟨s, hs⟩ : Φ (fun i => c i) ∈ LinearMap.range R := h4 ▸ LinearMap.mem_range_self Φ _
    exact ⟨s, s.property, fun x hx => (hΦ c ⟨x, hx⟩).symm.trans (congrFun hs ⟨x, hx⟩).symm⟩

/-- **The coefficients of a spline are unique**. -/
theorem IsSpline.existsUnique_sum_bspline (ht : Monotone t)
    (hT : StrictMonoOn t (Set.Icc (k + 1) n)) (hn : k + 1 < n) {s : ℝ → ℝ}
    (hs : IsSpline k ((Ico (k + 2) n).image t) s) :
    ∃! c : Fin n → ℝ, ∀ x ∈ Set.Ico (t (k + 1)) (t n),
      ∑ i : Fin n, bspline t (k + 1) i x * c i = s x := by
  obtain ⟨c, hc⟩ := hs.exists_eq_sum_bspline ht fun a ha => by
    obtain ⟨m, -, hm⟩ := mem_image.mp ha
    exact ⟨m, hm⟩
  refine ⟨fun i => c i, fun x hx => ?_, fun d hd => funext fun i => ?_⟩
  · rw [← hc n x hx.1 hx.2]
    exact Fin.sum_univ_eq_sum_range (fun i : ℕ => bspline t (k + 1) i x * c i) n
  · let e : ℕ → ℝ := fun i => if h : i < n then d ⟨i, h⟩ - c i else 0
    have h1 := (bspline_basis ht hT hn).1 e (fun x hx => by
      have h2 := hd x hx
      rw [← hc n x hx.1 hx.2,
        ← Fin.sum_univ_eq_sum_range (fun i : ℕ => bspline t (k + 1) i x * c i) n, ← sub_eq_zero,
        ← sum_sub_distrib] at h2
      rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ => bspline t (k + 1) i x * e i) n, ← h2]
      exact sum_congr rfl fun i _ => by simp [e, mul_sub]) i i.isLt
    simpa [e, sub_eq_zero] using h1

/-! ### Divided differences -/

/-- The derivatives of `(y - x) ^ k` for `x < y`, and zero for `y ≤ x`. -/
noncomputable def truncData (k : ℕ) (x y : ℝ) (j : ℕ) : ℝ :=
  if x < y then (derivative^[j] ((X - C x) ^ k)).eval y else 0

/-- On one side of `x` the divided differences with more than `k + 1` nodes are zero. -/
theorem divDiff_truncData_eq_zero {z : Multiset ℝ} (hz : k + 1 < Multiset.card z)
    (h : (∀ y ∈ z, x < y) ∨ ∀ y ∈ z, y ≤ x) : divDiff z (truncData k x) = 0 := by
  have hmem : ∀ {y j}, j < z.count y → y ∈ z := fun hj =>
    Multiset.count_pos.mp (Nat.zero_lt_of_lt hj)
  have hdeg : ((X - C x) ^ k : ℝ[X]).natDegree = k := by simp
  rcases h with h | h
  · rw [divDiff, hermiteInterpolant_congr (d := fun y j => (derivative^[j] ((X - C x) ^ k)).eval y)
      fun y j hj => by rw [truncData, ite_eq_left (h y (hmem hj))], hermiteInterpolant_eval]
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
    · exact degree_le_natDegree.trans_lt (by rw [hdeg]; exact_mod_cast (by omega))
  · rw [divDiff, hermiteInterpolant_congr (d := fun y j => (derivative^[j] (0 : ℝ[X])).eval y)
      fun y j hj => by rw [truncData, ite_eq_right (h y (hmem hj)).not_gt]; simp,
      hermiteInterpolant_eval (by rw [degree_zero]; exact WithBot.bot_lt_coe _), coeff_zero]

/-- The power of degree `k + 1` is the one of degree `k` times a linear function. -/
theorem truncData_succ (k : ℕ) (x : ℝ) : truncData (k + 1) x =
    mulData (fun y j => (derivative^[j] (X - C x)).eval y) (truncData k x) := by
  ext y j
  simp only [truncData, mulData]
  split_ifs with h
  · rw [pow_succ', iterate_derivative_mul, eval_finsetSum]
    exact sum_congr rfl fun i _ => by rw [nsmul_eq_mul, eval_mul, eval_mul, eval_natCast]
  · simp

/-- **A B-spline is a divided difference** of a truncated power, as a function of the knots. -/
theorem bspline_eq_divDiff (ht : Monotone t) (k i : ℕ) (x : ℝ) :
    bspline t k i x = (t (i + k + 1) - t i) *
      divDiff ((Multiset.range (k + 2)).map fun j => t (i + j)) (truncData k x) := by
  induction k generalizing i with
  | zero =>
    have h1 := sub_mul_divDiff_cons_cons (t (i + 1)) (t i) 0 (truncData 0 x)
    have h2 : (Multiset.range (0 + 2)).map (fun j => t (i + j)) = t (i + 1) ::ₘ t i ::ₘ 0 := by
      simp [Multiset.range_succ]
    rw [h2, Nat.add_zero, h1, Multiset.cons_zero, Multiset.cons_zero, divDiff_singleton,
      divDiff_singleton, bspline]
    have h3 := ht i.le_succ
    simp only [truncData, pow_zero, Function.iterate_zero, id, eval_one]
    rcases lt_or_ge x (t i) with h4 | h4
    · simp [h4, h4.not_ge, h4.trans_le h3]
    · simp [h4, h4.not_gt]
  | succ k ih =>
    -- the first knot `a`, the last knot `e` and the other ones `z`
    set z : Multiset ℝ := (Multiset.range (k + 1)).map fun j => t (i + 1 + j)
    set D := fun z => divDiff z (truncData k x)
    have hz1 : (Multiset.range (k + 2)).map (fun j => t (i + j)) = t i ::ₘ z := by
      have h1 : Multiset.range (k + 1 + 1) = 0 ::ₘ (Multiset.range (k + 1)).map Nat.succ :=
        congrArg _ (List.range_succ_eq_map (n := k + 1))
      rw [h1, Multiset.map_cons, Multiset.map_map]
      exact congrArg₂ _ rfl (Multiset.map_congr rfl fun j _ => congrArg t (by simp; omega))
    have hz2 : (Multiset.range (k + 2)).map (fun j => t (i + 1 + j)) = t (i + 1 + k + 1) ::ₘ z := by
      rw [Multiset.range_succ, Multiset.map_cons]
      rfl
    have hz3 : (Multiset.range (k + 1 + 2)).map (fun j => t (i + j)) =
        t (i + 1 + k + 1) ::ₘ t i ::ₘ z := by
      rw [Multiset.range_succ, Multiset.map_cons, ← hz1,
        show i + (k + 1 + 1) = i + 1 + k + 1 by omega]
    have hL := divDiff_mulData_X_sub_C (fun j => t (i + j)) x (truncData k x) (k + 1)
    simp only [← Nat.add_assoc i 1] at hL
    rw [← truncData_succ, hz2, hz3] at hL
    have hR := sub_mul_divDiff_cons_cons (t (i + 1 + k + 1)) (t i) z (truncData k x)
    -- with equal knots the divided differences are zero
    have hdiv : ∀ (m : ℕ) (u : ℝ), u / (t (m + k + 1) - t m) * ((t (m + k + 1) - t m) *
        D ((Multiset.range (k + 2)).map fun j => t (m + j))) =
          u * D ((Multiset.range (k + 2)).map fun j => t (m + j)) := fun m u => by
      rcases eq_or_ne (t (m + k + 1) - t m) 0 with h | h
      · have h1 : ∀ y ∈ (Multiset.range (k + 2)).map fun j => t (m + j), y = t m := fun y hy => by
          obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp hy
          have hj' := Multiset.mem_range.mp hj
          exact le_antisymm ((ht (by omega)).trans_eq (sub_eq_zero.mp h)) (ht (by omega))
        have h2 : D ((Multiset.range (k + 2)).map fun j => t (m + j)) = 0 :=
          divDiff_truncData_eq_zero (by simp) ((lt_or_ge x (t m)).imp
            (fun h3 y hy => h3.trans_eq (h1 y hy).symm) fun h3 y hy => (h1 y hy).trans_le h3)
        rw [h2, mul_zero, mul_zero, mul_zero]
      · field_simp
    rw [bspline, ih i, ih (i + 1), hdiv i, hdiv (i + 1), hz1, hz2, hz3, hL,
      show i + (k + 1) + 1 = i + 1 + k + 1 by omega]
    simp only [D, Nat.add_zero]
    linear_combination (x - t i) * hR

/-! ### Regularity and derivative -/

/-- **Regularity**: with distinct knots the B-spline of degree `k + 1` is a spline, and then of
class `C ^ k`. -/
theorem isSpline_bspline (ht : Monotone t) (hT : StrictMonoOn t (Set.Icc i (i + k + 2))) :
    IsSpline k ((range (k + 3)).image fun j => t (i + j)) (bspline t (k + 1) i) := by
  set T := (range (k + 3)).image fun j => t (i + j)
  have hval : T.val = (Multiset.range (k + 3)).map fun j => t (i + j) :=
    image_val_of_injOn fun a ha b hb hab => by
      have h1 := mem_range.mp ha
      have h2 := mem_range.mp hb
      have h3 := hT.injOn ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hab
      omega
  have h1 : bspline t (k + 1) i =
      ∑ y ∈ T, ((t (i + (k + 1) + 1) - t i) / ∏ a ∈ T.erase y, (y - a)) •
        ((fun x => ((C y - X) ^ (k + 1)).eval x) + (-1 : ℝ) ^ k • truncPow (k + 1) y) := by
    ext x
    rw [bspline_eq_divDiff ht, ← hval, divDiff_finset, mul_sum, Finset.sum_apply]
    refine sum_congr rfl fun y _ => ?_
    have h2 : truncData (k + 1) x y 0 = (y - x) ^ (k + 1) + (-1) ^ k * truncPow (k + 1) y x := by
      rw [truncData]
      split_ifs with h
      · rw [truncPow_of_le h.le]
        simp
      · rw [truncPow_of_ge _ (not_lt.mp h), show y - x = -1 * (x - y) by ring, mul_pow]
        ring
    simp only [h2, Pi.smul_apply, Pi.add_apply, smul_eq_mul, eval_pow, eval_sub, eval_C, eval_X]
    ring
  rw [h1]
  refine mem_splineSpace.mp (Submodule.sum_mem _ fun y hy => Submodule.smul_mem _ _
    (Submodule.add_mem _ (mem_splineSpace.mpr (isSpline_eval T ?_)) (Submodule.smul_mem _ _
      (mem_splineSpace.mpr (isSpline_truncPow k hy)))))
  exact natDegree_pow_le.trans (by
    have h2 : (C y - X : ℝ[X]).natDegree ≤ 1 := by compute_degree
    nlinarith)

theorem hasDerivWithinAt_bspline_zero (t : ℕ → ℝ) (i : ℕ) (x : ℝ) :
    HasDerivWithinAt (bspline t 0 i) 0 (Set.Ici x) x := by
  refine (hasDerivWithinAt_const x _ (bspline t 0 i x)).congr_of_eventuallyEq ?_ rfl
  rcases lt_or_ge x (t i) with h | h
  · filter_upwards [Ico_mem_nhdsGE h] with y hy
    simp [bspline, hy.2.not_ge, h.not_ge]
  rcases lt_or_ge x (t (i + 1)) with h1 | h1
  · filter_upwards [Ico_mem_nhdsGE h1] with y hy
    simp [bspline, hy.2, h1, h, h.trans hy.1]
  · filter_upwards [self_mem_nhdsWithin] with y hy
    simp [bspline, h1.not_gt, (h1.trans hy).not_gt]

/-- **Derivative of a B-spline**, from the right: a difference of two B-splines of degree one less.
The knots can be repeated. -/
theorem hasDerivWithinAt_bspline (ht : Monotone t) (k i : ℕ) (x : ℝ) :
    HasDerivWithinAt (bspline t (k + 1) i) ((k + 1) * (bspline t k i x / (t (i + k + 1) - t i) -
      bspline t k (i + 1) x / (t (i + 1 + k + 1) - t (i + 1)))) (Set.Ici x) x := by
  -- the rule of the product in the recursion
  have hmul : ∀ {k i : ℕ} {d e : ℝ}, HasDerivWithinAt (bspline t k i) d (Set.Ici x) x →
      HasDerivWithinAt (bspline t k (i + 1)) e (Set.Ici x) x →
      HasDerivWithinAt (bspline t (k + 1) i) (1 / (t (i + k + 1) - t i) * bspline t k i x +
        (x - t i) / (t (i + k + 1) - t i) * d + (-1 / (t (i + 1 + k + 1) - t (i + 1)) *
          bspline t k (i + 1) x + (t (i + 1 + k + 1) - x) / (t (i + 1 + k + 1) - t (i + 1)) * e))
        (Set.Ici x) x := fun {k i d e} hd he =>
    ((((hasDerivAt_id x).sub_const (t i)).div_const _).hasDerivWithinAt.mul hd).add
      ((((hasDerivAt_id x).const_sub (t (i + 1 + k + 1))).div_const _).hasDerivWithinAt.mul he)
  induction k generalizing i with
  | zero =>
    refine (hmul (hasDerivWithinAt_bspline_zero t i x)
      (hasDerivWithinAt_bspline_zero t (i + 1) x)).congr_deriv ?_
    simp only [Nat.cast_zero]
    ring
  | succ k ih =>
    refine (hmul (ih i) (ih (i + 1))).congr_deriv ?_
    have h1 : bspline t k (i + 1) x / (t (i + 1 + k + 1) - t (i + 1)) *
        ((t (i + 1 + 1 + k + 1) - t (i + 1)) / (t (i + 1 + 1 + k + 1) - t (i + 1)) -
          (t (i + 1 + k + 1) - t i) / (t (i + 1 + k + 1) - t i)) = 0 := by
      rcases eq_or_ne (t (i + 1 + k + 1) - t (i + 1)) 0 with h | h
      · rw [h, div_zero, zero_mul]
      · have h2 : 0 < t (i + 1 + k + 1) - t (i + 1) :=
          lt_of_le_of_ne (sub_nonneg.mpr (ht (by omega))) h.symm
        have h3 : t i ≤ t (i + 1) := ht i.le_succ
        have h4 : t (i + 1 + k + 1) ≤ t (i + 1 + 1 + k + 1) := ht (by omega)
        rw [div_self (by linarith), div_self (by linarith), sub_self, mul_zero]
    rw [show i + (k + 1) + 1 = i + 1 + k + 1 by omega,
      show i + 1 + (k + 1) + 1 = i + 1 + 1 + k + 1 by omega]
    simp only [bspline]
    push_cast
    linear_combination (k + 1 : ℝ) * h1

/-- With distinct knots and degree at least two the formula gives the derivative. -/
theorem hasDerivAt_bspline (ht : Monotone t) (hT : StrictMonoOn t (Set.Icc i (i + k + 3))) (x : ℝ) :
    HasDerivAt (bspline t (k + 2) i) ((k + 2) * (bspline t (k + 1) i x / (t (i + k + 2) - t i) -
      bspline t (k + 1) (i + 1) x / (t (i + k + 3) - t (i + 1)))) x := by
  have h1 := (isSpline_bspline (k := k + 1) ht hT).contDiff.differentiable (by simp) x
  have h2 := hasDerivWithinAt_bspline ht (k + 1) i x
  have h3 := (uniqueDiffWithinAt_Ici x).eq_deriv _ h1.hasDerivAt.hasDerivWithinAt h2
  refine h1.hasDerivAt.congr_deriv (h3.trans ?_)
  rw [show i + 1 + (k + 1) + 1 = i + k + 3 by omega, show i + (k + 1) + 1 = i + k + 2 by omega]
  push_cast
  ring

/-- **Derivative of a spline curve**, from the right: the new coefficients are differences of the
old ones over differences of the knots. -/
theorem hasDerivWithinAt_sum_bspline {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ht : Monotone t) (c : ℕ → E) (h1 : t (k + 1) ≤ x) (h2 : x < t n) :
    HasDerivWithinAt (fun y => ∑ i ∈ range n, bspline t (k + 1) i y • c i)
      (∑ i ∈ range n, bspline t k i x • ((k + 1) / (t (i + k + 1) - t i)) • (c i - c (i - 1)))
      (Set.Ici x) x := by
  refine (HasDerivWithinAt.fun_sum fun i _ =>
    (hasDerivWithinAt_bspline ht k i x).smul_const (c i)).congr_deriv ?_
  let q : ℕ → E := fun i => ((k + 1) * (bspline t k i x / (t (i + k + 1) - t i))) • c (i - 1)
  have h3 : ∑ i ∈ range n, q (i + 1) = ∑ i ∈ range n, q i := by
    have h4 := sum_range_succ' q n
    rw [sum_range_succ, show q n = 0 by simp [q, bspline_of_lt ht h2],
      show q 0 = 0 by
        simp only [q]
        rw [bspline_of_ge ht (by rwa [Nat.zero_add]), zero_div, mul_zero, zero_smul],
      add_zero, add_zero] at h4
    exact h4.symm
  have h5 : ∀ i, ((k + 1) * (bspline t k i x / (t (i + k + 1) - t i) -
      bspline t k (i + 1) x / (t (i + 1 + k + 1) - t (i + 1)))) • c i =
        ((k + 1) * (bspline t k i x / (t (i + k + 1) - t i))) • c i - q (i + 1) := fun i => by
    simp only [q, Nat.add_sub_cancel]
    module
  simp only [h5, sum_sub_distrib, h3]
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by
    simp only [q]
    module

end NumericalAnalysis
