/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Analysis.Taylor
public import NumericalAnalysis.LinearAlgebra.AffineBasis

/-!
# The Lagrange element of any degree

The element of degree `k` on a simplex of any dimension, with the values in the points of
barycentric coordinates `α / k` as degrees of freedom, where `α` is a multi-index of sum `k`. The
polynomials of degree at most `k` are the homogeneous polynomials of degree `k` in the barycentric
coordinates.

## Main results

* `existsUnique_lagrange`: unisolvence, with the explicit basis `lagrangeBasis`.
* `lagrange_trace_eq`: continuity between two simplices with a common face.
* `finrank_polySimplex`: the dimension is `(d + k).choose k`.
* `sum_abs_lagrangeBasis_le`: the Lebesgue constant is at most `(2 k - 1).choose k`.
* `abs_lagrangeInterp_sub_le`: interpolation error of order `k + 1`.
* `mem_polySimplex_iff`: the space is that of the polynomials of total degree at most `k`.
-/

@[expose] public section

open Finset Nat

namespace NumericalAnalysis

variable {ι X : Type*} [Fintype ι] [NormedAddCommGroup X] [NormedSpace ℝ X] {j k : ℕ}

/-- The multi-indices of sum `k`. -/
abbrev MultiIndex (ι : Type*) [Fintype ι] (k : ℕ) := {α : ι → ℕ // ∑ i, α i = k}

noncomputable instance : Fintype (MultiIndex ι k) := by
  classical exact Fintype.subtype (univ.piAntidiag k) (by simp)

/-- The monomials in the barycentric coordinates. -/
noncomputable def baryMonomial (b : AffineBasis ι ℝ X) (α : ι → ℕ) (x : X) : ℝ :=
  ∏ i, b.coord i x ^ α i

/-- **The polynomials of degree at most `k`**, as homogeneous polynomials of degree `k` in the
barycentric coordinates. -/
noncomputable def polySimplex (b : AffineBasis ι ℝ X) (k : ℕ) : Submodule ℝ (X → ℝ) :=
  Submodule.span ℝ (Set.range fun α : MultiIndex ι k => baryMonomial b α.val)

variable {b : AffineBasis ι ℝ X}

theorem mul_mem_polySimplex {f g : X → ℝ} (hf : f ∈ polySimplex b j) (hg : g ∈ polySimplex b k) :
    f * g ∈ polySimplex b (j + k) := by
  have h1 := Submodule.mul_mem_mul hf hg
  rw [polySimplex, polySimplex, Submodule.span_mul_span] at h1
  refine Submodule.span_mono ?_ h1
  rintro _ ⟨_, ⟨α, rfl⟩, _, ⟨β, rfl⟩, rfl⟩
  refine ⟨⟨α.val + β.val, by simp [sum_add_distrib, α.property, β.property]⟩, ?_⟩
  ext x
  simp only [baryMonomial, Pi.add_apply, Pi.mul_apply, pow_add, prod_mul_distrib]

theorem one_mem_polySimplex_zero : (1 : X → ℝ) ∈ polySimplex b 0 :=
  Submodule.subset_span ⟨⟨0, by simp⟩, by ext x; simp [baryMonomial]⟩

theorem prod_mem_polySimplex {κ : Type*} (s : Finset κ) {f : κ → X → ℝ} {m : κ → ℕ}
    (h : ∀ i ∈ s, f i ∈ polySimplex b (m i)) : ∏ i ∈ s, f i ∈ polySimplex b (∑ i ∈ s, m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_polySimplex_zero
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha]
    exact mul_mem_polySimplex (h a (mem_insert_self a s))
      (ih fun i hi => h i (mem_insert_of_mem hi))

/-- The combinations of the barycentric coordinates have degree one. -/
theorem sum_coord_mem_polySimplex (c : ι → ℝ) :
    (fun x => ∑ i, c i * b.coord i x) ∈ polySimplex b 1 := by
  classical
  have h1 : (fun x => ∑ i, c i * b.coord i x) = ∑ i, c i • fun x => b.coord i x := by
    ext x; simp
  rw [h1]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨⟨Pi.single i 1, by simp⟩, ?_⟩)
  ext x
  simp only [baryMonomial]
  rw [prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  simp

/-- The affine functions have degree one. -/
theorem affineMap_mem_polySimplex (g : X →ᵃ[ℝ] ℝ) : (g : X → ℝ) ∈ polySimplex b 1 := by
  refine (congrArg (· ∈ polySimplex b 1) (funext fun x => ?_)).mpr
    (sum_coord_mem_polySimplex fun i => g (b i))
  rw [affine_apply_eq_sum b g]
  exact sum_congr rfl fun i _ => mul_comm _ _

/-- The functions of degree one are affine. -/
theorem exists_affineMap_eq {f : X → ℝ} (hf : f ∈ polySimplex b 1) :
    ∃ g : X →ᵃ[ℝ] ℝ, (g : X → ℝ) = f := by
  classical
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨α, rfl⟩ := hf
    obtain ⟨i, h1⟩ : ∃ i, α.val i ≠ 0 := by
      by_contra! h
      exact one_ne_zero (α.property.symm.trans (sum_eq_zero fun i _ => h i))
    have h3 := add_sum_erase univ α.val (mem_univ i)
    have h2 : ∀ j ∈ univ, j ≠ i → α.val j = 0 := fun j hj hij =>
      (sum_eq_zero_iff.1 (by have := α.property; omega)) j (mem_erase.2 ⟨hij, hj⟩)
    have h1 : α.val i = 1 :=
      (sum_eq_single i h2 fun h => (h (mem_univ i)).elim).symm.trans α.property
    refine ⟨b.coord i, funext fun x => ?_⟩
    change _ = baryMonomial b α.val x
    rw [baryMonomial, prod_eq_single i (fun j hj hij => by rw [h2 j hj hij, pow_zero])
      (fun h => (h (mem_univ i)).elim), h1, pow_one]
  | zero => exact ⟨0, rfl⟩
  | add f g _ _ hf hg =>
    obtain ⟨f', rfl⟩ := hf
    obtain ⟨g', rfl⟩ := hg
    exact ⟨f' + g', rfl⟩
  | smul r f _ hf =>
    obtain ⟨f', rfl⟩ := hf
    exact ⟨r • f', rfl⟩

/-- A product of `m` barycentric coordinates has degree `m`. -/
theorem prod_coord_mem_polySimplex {m : ℕ} (s : Fin m → ι) :
    (fun x => ∏ j, b.coord (s j) x) ∈ polySimplex b m := by
  have h := prod_mem_polySimplex (b := b) univ (m := fun _ => 1) fun j _ =>
    affineMap_mem_polySimplex (b.coord (s j))
  rw [sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h
  exact (congrArg (· ∈ polySimplex b m) (funext fun x => (Finset.prod_apply _ _ _).symm)).mpr h

theorem one_mem_polySimplex_one : (1 : X → ℝ) ∈ polySimplex b 1 := by
  have h1 := sum_coord_mem_polySimplex (b := b) fun _ => 1
  simp only [one_mul, b.sum_coord_apply_eq_one] at h1
  exact h1

/-- The spaces are nested. -/
theorem polySimplex_mono (h : j ≤ k) : polySimplex b j ≤ polySimplex b k := fun f hf => by
  have h1 := prod_mem_polySimplex (b := b) (range (k - j)) (f := fun _ => 1) (m := fun _ => 1)
    fun _ _ => one_mem_polySimplex_one
  have h2 := mul_mem_polySimplex hf h1
  simpa [Nat.add_sub_cancel' h] using h2

theorem const_mem_polySimplex (c : ℝ) (k : ℕ) : (fun _ => c) ∈ polySimplex b k := by
  have h := (polySimplex b 0).smul_mem c one_mem_polySimplex_zero
  refine polySimplex_mono k.zero_le ((congrArg (· ∈ polySimplex b 0) (funext fun x => ?_)).mpr h)
  exact (mul_one c).symm

/-- The polynomials do not depend on the simplex. -/
theorem polySimplex_le {ι' : Type*} [Fintype ι'] (b : AffineBasis ι ℝ X)
    (b' : AffineBasis ι' ℝ X) (k : ℕ) : polySimplex b k ≤ polySimplex b' k := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨α, rfl⟩
  have h1 := prod_mem_polySimplex (b := b') univ (f := fun i => (b.coord i : X → ℝ) ^ α.val i)
    (m := α.val) fun i _ => by
      have h2 := prod_mem_polySimplex (b := b') (range (α.val i)) (m := fun _ => 1) fun _ _ =>
        affineMap_mem_polySimplex (b.coord i)
      rwa [prod_const, card_range, sum_const, card_range, smul_eq_mul, mul_one] at h2
  rw [α.property] at h1
  refine (congrArg (· ∈ polySimplex b' k) (funext fun x => ?_)).mpr h1
  simp only [baryMonomial, Finset.prod_apply, Pi.pow_apply]

instance finiteDimensional_polySimplex (b : AffineBasis ι ℝ X) (k : ℕ) :
    FiniteDimensional ℝ (polySimplex b k) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

theorem contDiff_of_mem_polySimplex [FiniteDimensional ℝ X] {m : WithTop ℕ∞} {f : X → ℝ}
    (hf : f ∈ polySimplex b k) : ContDiff ℝ m f := by
  refine Submodule.span_induction ?_ contDiff_const (fun _ _ _ _ h h' => h.add h')
    (fun r _ _ h => contDiff_const.smul h) hf
  rintro _ ⟨α, rfl⟩
  exact contDiff_prod fun i _ => (contDiff_affineMap (b.coord i)).pow _

/-- **The derivatives lower the degree by one**. -/
theorem fderiv_mem_polySimplex [FiniteDimensional ℝ X] {f : X → ℝ} (hf : f ∈ polySimplex b k)
    (w : X) : (fun x => fderiv ℝ f x w) ∈ polySimplex b (k - 1) := by
  have hd : ∀ {k : ℕ} {f : X → ℝ}, f ∈ polySimplex b k → Differentiable ℝ f := fun h =>
    (contDiff_of_mem_polySimplex (m := 1) h).differentiable one_ne_zero
  -- it is enough to check the monomials
  have key : ∀ k, (∀ α : MultiIndex ι k,
      (fun x => fderiv ℝ (baryMonomial b α.val) x w) ∈ polySimplex b (k - 1)) →
      ∀ f ∈ polySimplex b k, (fun x => fderiv ℝ f x w) ∈ polySimplex b (k - 1) := by
    intro k h f hf
    induction hf using Submodule.span_induction with
    | mem f hf => obtain ⟨α, rfl⟩ := hf; exact h α
    | zero =>
      refine (congrArg (· ∈ polySimplex b (k - 1)) (funext fun x => ?_)).mpr (Submodule.zero_mem _)
      rw [fderiv_zero]
      rfl
    | add f g hf hg h1 h2 =>
      refine (congrArg (· ∈ polySimplex b (k - 1)) (funext fun x => ?_)).mpr
        ((polySimplex b (k - 1)).add_mem h1 h2)
      rw [fderiv_add (hd hf x) (hd hg x)]
      rfl
    | smul r f hf h1 =>
      refine (congrArg (· ∈ polySimplex b (k - 1)) (funext fun x => ?_)).mpr
        ((polySimplex b (k - 1)).smul_mem r h1)
      rw [fderiv_const_smul (hd hf x)]
      rfl
  have h0 : ∀ α : MultiIndex ι 0, (fun x => fderiv ℝ (baryMonomial b α.val) x w) = 0 := fun α => by
    have h1 : baryMonomial b α.val = fun _ => 1 := funext fun x =>
      prod_eq_one fun i _ => by rw [(sum_eq_zero_iff.1 α.property) i (mem_univ i), pow_zero]
    rw [h1]
    simp only [fderiv_fun_const]
    rfl
  refine key k ?_ f hf
  clear hf f
  induction k with
  | zero => exact fun α => (h0 α).symm ▸ Submodule.zero_mem _
  | succ k ih =>
    classical
    intro α
    obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero (α.property.trans_ne k.succ_ne_zero)
    -- one factor is taken out of the monomial
    let β : MultiIndex ι k := ⟨Function.update α.val i (α.val i - 1), by
      have h1 := add_sum_erase univ α.val (mem_univ i)
      have h2 : ∑ j ∈ univ.erase i, Function.update α.val i (α.val i - 1) j =
        ∑ j ∈ univ.erase i, α.val j := sum_congr rfl fun j hj =>
          Function.update_of_ne (ne_of_mem_erase hj) _ _
      rw [← add_sum_erase univ _ (mem_univ i), h2, Function.update_self]
      have h3 := α.property
      omega⟩
    have h1 : baryMonomial b α.val = fun x => b.coord i x * baryMonomial b β.val x := by
      funext x
      rw [baryMonomial, baryMonomial, ← mul_prod_erase univ _ (mem_univ i),
        ← mul_prod_erase univ (fun j => b.coord j x ^ β.val j) (mem_univ i), ← mul_assoc,
        ← _root_.pow_succ']
      refine congrArg₂ (· * ·) (congrArg _ ?_) (prod_congr rfl fun j hj => congrArg _ ?_)
      · change _ = Function.update α.val i (α.val i - 1) i + 1
        rw [Function.update_self, Nat.sub_add_cancel (Nat.pos_of_ne_zero hi)]
      · exact (Function.update_of_ne (ne_of_mem_erase hj) _ _).symm
    have hβ : baryMonomial b β.val ∈ polySimplex b k := Submodule.subset_span ⟨β, rfl⟩
    have hc : (b.coord i : X → ℝ) ∈ polySimplex b 1 := affineMap_mem_polySimplex _
    have h2 : (fun x => fderiv ℝ (baryMonomial b α.val) x w) =
        ((b.coord i).linear w) • baryMonomial b β.val +
          (b.coord i : X → ℝ) * fun x => fderiv ℝ (baryMonomial b β.val) x w := by
      funext x
      rw [h1, fderiv_fun_mul (hd hc x) (hd hβ x), ← fderiv_affineMap _ x w, add_comm]
      simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, _root_.add_apply, _root_.smul_apply,
        smul_eq_mul, mul_comm]
    rw [h2]
    refine (polySimplex b k).add_mem (Submodule.smul_mem _ _ hβ) ?_
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [h0 β, mul_zero]
      exact Submodule.zero_mem _
    · have h3 := mul_mem_polySimplex hc (ih β)
      rwa [Nat.add_sub_cancel' hk] at h3

/-! ### Unisolvence -/

/-- The point with barycentric coordinates `α / k`. -/
noncomputable def lagrangeNode (b : AffineBasis ι ℝ X) (α : MultiIndex ι k) : X :=
  ∑ i, ((α.val i : ℝ) / k) • b i

/-- The basis of the Lagrange element. -/
noncomputable def lagrangeBasis (b : AffineBasis ι ℝ X) (α : MultiIndex ι k) (x : X) : ℝ :=
  ∏ i, ∏ m ∈ range (α.val i), (k * b.coord i x - m) / (m + 1)

theorem coord_lagrangeNode (hk : k ≠ 0) (α : MultiIndex ι k) (i : ι) :
    b.coord i (lagrangeNode b α) = α.val i / k := by
  classical
  have h1 : ∑ i, (α.val i : ℝ) / k = 1 := by
    rw [← sum_div, ← Nat.cast_sum, α.property, div_self (Nat.cast_ne_zero.2 hk)]
  rw [lagrangeNode, affine_sum_smul _ h1]
  simp [b.coord_apply]

theorem lagrangeNode_mem (hk : k ≠ 0) (α : MultiIndex ι k) :
    lagrangeNode b α ∈ convexHull ℝ (Set.range b) := by
  rw [b.convexHull_eq_nonneg_coord]
  intro i
  rw [coord_lagrangeNode hk]
  positivity

/-- The binomial coefficients of a real number, as a product. -/
theorem prod_sub_div_eq_choose (t : ℝ) (a : ℕ) :
    ∏ m ∈ range a, (t - m) / (m + 1) = Ring.choose t a := by
  have h1 : (descPochhammer ℤ a).smeval t = ∏ m ∈ range a, (t - m) := by
    rw [← Polynomial.aeval_eq_smeval, Polynomial.aeval_def, ← Polynomial.eval_map,
      descPochhammer_map, descPochhammer_eval_eq_prod_range]
  rw [Ring.choose_eq_smul, h1, prod_div_distrib, ← prod_range_add_one_eq_factorial]
  push_cast
  rw [smul_eq_mul, div_eq_inv_mul]

/-- **The basis is dual to the values in the nodes.** -/
theorem lagrangeBasis_node [DecidableEq (MultiIndex ι k)] (hk : k ≠ 0) (α β : MultiIndex ι k) :
    lagrangeBasis b α (lagrangeNode b β) = if α = β then 1 else 0 := by
  have h1 : lagrangeBasis b α (lagrangeNode b β) = ∏ i, ((β.val i).choose (α.val i) : ℝ) := by
    refine prod_congr rfl fun i _ => ?_
    rw [prod_sub_div_eq_choose, coord_lagrangeNode hk, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hk),
      Ring.choose_natCast]
  rw [h1]
  split_ifs with h
  · subst h
    simp
  · obtain ⟨i, hi⟩ : ∃ i, β.val i < α.val i := by
      by_contra! hle
      refine h (Subtype.ext (funext fun i => ?_))
      exact (sum_eq_sum_iff_of_le fun i _ => hle i).1 (α.property.trans β.property.symm) i
        (mem_univ i)
    exact prod_eq_zero (mem_univ i) (by rw [Nat.choose_eq_zero_of_lt hi, Nat.cast_zero])

theorem lagrangeBasis_mem (α : MultiIndex ι k) : lagrangeBasis b α ∈ polySimplex b k := by
  classical
  have h1 : lagrangeBasis b α =
      ∏ i, ∏ m ∈ range (α.val i), fun x => (k * b.coord i x - m) / (m + 1) := by
    ext x; simp [lagrangeBasis]
  have h2 : ∀ (i : ι) (m : ℕ),
      (fun x => (k * b.coord i x - m) / (m + 1 : ℝ)) ∈ polySimplex b 1 := fun i m => by
    have h3 := sum_coord_mem_polySimplex (b := b)
      fun j => ((if j = i then (k : ℝ) else 0) - m) / (m + 1)
    convert h3 using 2 with x
    simp only [sub_div, sub_mul, sum_sub_distrib, ← mul_sum, b.sum_coord_apply_eq_one]
    simp [ite_div, ite_mul]
    ring
  have h4 := prod_mem_polySimplex (b := b) univ (m := α.val) (f := fun i => ∏ m ∈ range (α.val i),
    fun x => (k * b.coord i x - m) / (m + 1)) fun i _ => by
      simpa using prod_mem_polySimplex (b := b) (range (α.val i)) (m := fun _ => 1)
        fun m _ => h2 i m
  rw [h1]
  rwa [α.property] at h4

theorem linearIndependent_lagrangeBasis (hk : k ≠ 0) :
    LinearIndependent ℝ (lagrangeBasis b : MultiIndex ι k → X → ℝ) := by
  classical
  refine Fintype.linearIndependent_iff.2 fun c hc β => ?_
  have h1 := congrFun hc (lagrangeNode b β)
  simpa [Finset.sum_apply, lagrangeBasis_node hk] using h1

theorem span_lagrangeBasis (hk : k ≠ 0) :
    Submodule.span ℝ (Set.range (lagrangeBasis b : MultiIndex ι k → X → ℝ)) = polySimplex b k := by
  have : FiniteDimensional ℝ (polySimplex b k) := FiniteDimensional.span_of_finite ℝ
    (Set.finite_range _)
  refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨α, rfl⟩
    exact lagrangeBasis_mem α
  · rw [finrank_span_eq_card (linearIndependent_lagrangeBasis hk)]
    exact finrank_range_le_card _

/-- A polynomial is recovered from the values in the nodes. -/
theorem eq_sum_lagrangeBasis (hk : k ≠ 0) {p : X → ℝ} (hp : p ∈ polySimplex b k) :
    p = ∑ α : MultiIndex ι k, p (lagrangeNode b α) • lagrangeBasis b α := by
  classical
  rw [← span_lagrangeBasis hk] at hp
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hp
  refine sum_congr rfl fun β _ => ?_
  congr 1
  simp [Finset.sum_apply, lagrangeBasis_node hk]

/-- **A polynomial that is zero on the simplex is zero**. -/
theorem eq_zero_of_mem_polySimplex {p : X → ℝ} (hp : p ∈ polySimplex b k)
    (h : ∀ x ∈ convexHull ℝ (Set.range b), p x = 0) : p = 0 := by
  rw [eq_sum_lagrangeBasis k.succ_ne_zero (polySimplex_mono k.le_succ hp)]
  exact sum_eq_zero fun α _ => by rw [h _ (lagrangeNode_mem k.succ_ne_zero α), zero_smul]

/-- **Unisolvence of the Lagrange element** of degree `k`, in any dimension. -/
theorem existsUnique_lagrange (b : AffineBasis ι ℝ X) (hk : k ≠ 0) (c : MultiIndex ι k → ℝ) :
    ∃! p, p ∈ polySimplex b k ∧ ∀ α, p (lagrangeNode b α) = c α := by
  classical
  refine ⟨∑ α, c α • lagrangeBasis b α, ⟨Submodule.sum_mem _ fun α _ =>
    Submodule.smul_mem _ _ (lagrangeBasis_mem α), fun β => ?_⟩, fun p hp => ?_⟩
  · simp [Finset.sum_apply, lagrangeBasis_node hk]
  · rw [eq_sum_lagrangeBasis hk hp.1]
    simp only [hp.2]

/-- **Conformity**: two simplices with a common face, opposite to the vertex `l`. If the values in
the nodes of the face are the same, the two polynomials are the same on the face. -/
theorem lagrange_trace_eq {b' : AffineBasis ι ℝ X} {l : ι} (hb : ∀ i, i ≠ l → b' i = b i)
    (hk : k ≠ 0) {p p' : X → ℝ} (hp : p ∈ polySimplex b k) (hp' : p' ∈ polySimplex b' k)
    (h : ∀ α : MultiIndex ι k, α.val l = 0 → p' (lagrangeNode b α) = p (lagrangeNode b α)) {y : X}
    (hy : b.coord l y = 0) : p' y = p y := by
  rw [eq_sum_lagrangeBasis hk hp, eq_sum_lagrangeBasis hk hp', Finset.sum_apply, Finset.sum_apply]
  refine sum_congr rfl fun α _ => ?_
  have h1 : lagrangeBasis b' α y = lagrangeBasis b α y := by
    simp only [lagrangeBasis, coord_eq_of_common_face hb hy]
  rw [Pi.smul_apply, Pi.smul_apply, h1]
  rcases Nat.eq_zero_or_pos (α.val l) with h0 | h0
  · -- the nodes of the face are the same
    have h2 : lagrangeNode b' α = lagrangeNode b α := by
      refine sum_congr rfl fun i _ => ?_
      rcases eq_or_ne i l with rfl | hi
      · simp [h0]
      · rw [hb i hi]
    rw [h2, h α h0]
  · -- the other functions of the basis vanish on the face
    have h2 : lagrangeBasis b α y = 0 :=
      prod_eq_zero (mem_univ l) (prod_eq_zero (mem_range.2 h0) (by simp [hy]))
    rw [h2, smul_zero, smul_zero]

/-- **The dimension of the space.** -/
theorem finrank_polySimplex (b : AffineBasis ι ℝ X) (hk : k ≠ 0) {d : ℕ}
    (hd : Fintype.card ι = d + 1) : Module.finrank ℝ (polySimplex b k) = (d + k).choose k := by
  classical
  rw [← span_lagrangeBasis hk, finrank_span_eq_card (linearIndependent_lagrangeBasis hk)]
  have h1 : Fintype.card (MultiIndex ι k) = (univ.piAntidiag k : Finset (ι → ℕ)).card :=
    Fintype.card_of_subtype _ (by simp)
  rw [h1, ← map_sym_eq_piAntidiag, card_map, sym_univ, Finset.card_univ, Sym.card_sym_eq_choose, hd]
  congr 1
  omega

/-! ### Interpolation -/

/-- The interpolant in the nodes. -/
noncomputable def lagrangeInterp (b : AffineBasis ι ℝ X) (k : ℕ) (f : X → ℝ) (x : X) : ℝ :=
  ∑ α : MultiIndex ι k, f (lagrangeNode b α) * lagrangeBasis b α x

theorem lagrangeInterp_node (hk : k ≠ 0) (f : X → ℝ) (α : MultiIndex ι k) :
    lagrangeInterp b k f (lagrangeNode b α) = f (lagrangeNode b α) := by
  classical
  simp [lagrangeInterp, lagrangeBasis_node hk]

/-- The polynomials of degree `k` are preserved. -/
theorem lagrangeInterp_eq_self (hk : k ≠ 0) {p : X → ℝ} (hp : p ∈ polySimplex b k) :
    lagrangeInterp b k p = p := by
  conv_rhs => rw [eq_sum_lagrangeBasis hk hp]
  ext x
  simp [lagrangeInterp, Finset.sum_apply]

/-- **Vandermonde's identity** for the products of binomial coefficients of any number of terms. -/
theorem sum_prod_choose (t : ι → ℝ) :
    ∑ α : MultiIndex ι k, ∏ i, Ring.choose (t i) (α.val i) = Ring.choose (∑ i, t i) k := by
  classical
  have h1 : ∀ s : Finset ι,
      ∏ i ∈ s, PowerSeries.binomialSeries ℝ (t i) =
        PowerSeries.binomialSeries ℝ (∑ i ∈ s, t i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [prod_insert ha, sum_insert ha, PowerSeries.binomialSeries_add, ih]
  have h2 := congrArg (PowerSeries.coeff k) (h1 univ)
  rw [PowerSeries.coeff_prod] at h2
  simp only [PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one] at h2
  rw [← h2]
  refine sum_bij' (fun α _ => Finsupp.equivFunOnFinite.symm α.val)
    (fun l hl => ⟨l, by simpa using hl⟩) ?_ ?_ ?_ ?_ ?_
  · intro α _
    simpa using α.property
  all_goals simp

/-- **Bound of the Lebesgue constant** on the simplex, independent of the dimension. -/
theorem sum_abs_lagrangeBasis_le {x : X} (hx : x ∈ convexHull ℝ (Set.range b)) :
    ∑ α : MultiIndex ι k, |lagrangeBasis b α x| ≤ (2 * k - 1).choose k := by
  classical
  have h0 : ∀ i, 0 ≤ k * b.coord i x := fun i => by
    rw [AffineBasis.convexHull_eq_nonneg_coord] at hx
    exact mul_nonneg (Nat.cast_nonneg k) (hx i)
  -- the rising products are the binomial coefficients of the opposite number
  have hr : ∀ (t : ℝ) (a : ℕ),
      ∏ m ∈ range a, (t + m) / (m + 1) = (-1) ^ a * Ring.choose (-t) a := fun t a => by
    rw [← prod_sub_div_eq_choose, ← card_range a, ← prod_const, card_range, ← prod_mul_distrib]
    exact prod_congr rfl fun m _ => by ring
  have h1 : ∀ α : MultiIndex ι k, |lagrangeBasis b α x| ≤
      ∏ i, ∏ m ∈ range (α.val i), (k * b.coord i x + m) / (m + 1) := fun α => by
    rw [lagrangeBasis, abs_prod]
    refine prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => ?_
    rw [abs_prod]
    refine prod_le_prod₀ (fun m _ => abs_nonneg _) fun m _ => ?_
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < m + 1)]
    gcongr
    have h2 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    exact abs_le.2 ⟨by linarith [h0 i], by linarith⟩
  refine (sum_le_sum fun α _ => h1 α).trans (le_of_eq ?_)
  have h2 : ∀ α : MultiIndex ι k, ∏ i, ∏ m ∈ range (α.val i), (k * b.coord i x + m) / (m + 1) =
      (-1) ^ k * ∏ i, Ring.choose (-(k * b.coord i x)) (α.val i) := fun α => by
    simp only [hr]
    rw [prod_mul_distrib, prod_pow_eq_pow_sum, α.property]
  simp only [h2]
  rw [← mul_sum, sum_prod_choose, sum_neg_distrib, ← mul_sum, b.sum_coord_apply_eq_one, mul_one,
    ← hr, prod_div_distrib, div_eq_iff (prod_ne_zero_iff.2 fun m _ => by positivity)]
  have h3 := ascFactorial_eq_factorial_mul_choose' k k
  rw [ascFactorial_eq_prod_range, ← prod_range_add_one_eq_factorial, ← two_mul, mul_comm] at h3
  exact_mod_cast h3

/-- The homogeneous polynomials centred in any point. -/
theorem multilinear_mem_polySimplex (m : ContinuousMultilinearMap ℝ (fun _ : Fin j => X) ℝ)
    (a : X) : (fun x => m fun _ => x - a) ∈ polySimplex b j := by
  classical
  have h1 : (fun x => m fun _ => x - a) = ∑ r : Fin j → ι,
      (m fun l => b (r l) - a) • ∏ l, fun x => b.coord (r l) x := by
    ext x
    have h2 : x - a = ∑ i, b.coord i x • (b i - a) := by
      simp only [smul_sub, sum_sub_distrib, ← sum_smul, b.sum_coord_apply_eq_one, one_smul,
        b.linear_combination_coord_eq_self]
    rw [h2, m.map_sum]
    simp only [m.map_smul_univ, Finset.sum_apply, Pi.smul_apply, Finset.prod_apply, smul_eq_mul,
      mul_comm]
  rw [h1]
  refine Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ ?_
  exact (congrArg (· ∈ polySimplex b j) (funext fun x => Finset.prod_apply _ _ _)).mpr
    (prod_coord_mem_polySimplex r)

theorem taylorPoly_mem_polySimplex (f : X → ℝ) (k : ℕ) (a : X) :
    taylorPoly f k a ∈ polySimplex b k := by
  have h1 : taylorPoly f k a = ∑ j ∈ range (k + 1),
      (j ! : ℝ)⁻¹ • fun y => iteratedFDeriv ℝ j f a fun _ => y - a := by
    ext y; simp [taylorPoly, Finset.sum_apply]
  rw [h1]
  exact Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _
    (polySimplex_mono (mem_range_succ_iff.1 hj) (multilinear_mem_polySimplex _ a))

/-- **Interpolation error of degree `k`**: `M` bounds the derivative of order `k + 1` on the
simplex, `h` bounds the edges. -/
theorem abs_lagrangeInterp_sub_le (hk : k ≠ 0) {f : X → ℝ} {M h : ℝ}
    (hf : ∀ y ∈ convexHull ℝ (Set.range b), ContDiffAt ℝ (k + 1 : ℕ) f y)
    (hM : ∀ y ∈ convexHull ℝ (Set.range b), ‖iteratedFDeriv ℝ (k + 1) f y‖ ≤ M)
    (hh : ∀ i j, ‖b i - b j‖ ≤ h) {x : X} (hx : x ∈ convexHull ℝ (Set.range b)) :
    |lagrangeInterp b k f x - f x| ≤ (2 * k - 1).choose k * (M * h ^ (k + 1) / (k + 1)!) := by
  -- the Taylor polynomial in the point `x`
  let T : X → ℝ := taylorPoly f k x
  have hT : T ∈ polySimplex b k := taylorPoly_mem_polySimplex f k x
  have hTx : T x = f x := taylorPoly_self f k x
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x hx)
  have hh0 : 0 ≤ h := by
    obtain ⟨i⟩ := b.nonempty
    exact (norm_nonneg _).trans (hh i i)
  have h1 : lagrangeInterp b k f x - f x = ∑ α : MultiIndex ι k,
      (f (lagrangeNode b α) - T (lagrangeNode b α)) * lagrangeBasis b α x := by
    simp only [sub_mul, sum_sub_distrib]
    congr 1
    rw [← hTx]
    exact (congrFun (lagrangeInterp_eq_self hk hT) x).symm
  have h2 : ∀ α : MultiIndex ι k, |f (lagrangeNode b α) - T (lagrangeNode b α)| ≤
      M * h ^ (k + 1) / (k + 1)! := fun α => by
    have hs := (convex_convexHull ℝ (Set.range b)).segment_subset hx (lagrangeNode_mem hk α)
    refine (abs_sub_taylorPoly_le (fun y hy => hf y (hs hy)) fun y hy => hM y (hs hy)).trans ?_
    gcongr
    exact norm_sub_le_of_mem_convexHull hh (lagrangeNode_mem hk α) hx
  rw [h1, mul_comm]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_abs_lagrangeBasis_le (k := k) hx)
    (by positivity))
  rw [mul_sum]
  exact sum_le_sum fun α _ => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (h2 α) (abs_nonneg _)

/-! ### Comparison with the polynomials -/

/-- **The space is that of the polynomials of total degree at most `k`.** Hence it does not depend
on the simplex. -/
theorem mem_polySimplex_iff {d : ℕ} (b : AffineBasis ι ℝ (Fin d → ℝ)) {f : (Fin d → ℝ) → ℝ} :
    f ∈ polySimplex b k ↔
      ∃ p : MvPolynomial (Fin d) ℝ, p.totalDegree ≤ k ∧ ∀ x, f x = MvPolynomial.eval x p := by
  constructor
  · intro hf
    induction hf using Submodule.span_induction with
    | mem f h =>
      obtain ⟨α, rfl⟩ := h
      let l : ι → MvPolynomial (Fin d) ℝ := fun i => MvPolynomial.C (b.coord i 0) +
        ∑ j, MvPolynomial.C ((b.coord i).linear (Pi.single j 1)) * MvPolynomial.X j
      have hl : ∀ i, (l i).totalDegree ≤ 1 := fun i => by
        refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
        refine MvPolynomial.totalDegree_finsetSum_le fun j _ => ?_
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        simp
      refine ⟨∏ i, l i ^ α.val i, ?_, fun x => ?_⟩
      · refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
        conv_rhs => rw [← α.property]
        refine sum_le_sum fun i _ => (MvPolynomial.totalDegree_pow _ _).trans ?_
        simpa using Nat.mul_le_mul_left (α.val i) (hl i)
      · rw [map_prod]
        refine prod_congr rfl fun i _ => ?_
        rw [map_pow]
        congr 1
        have h1 : b.coord i x = (b.coord i).linear x + b.coord i 0 := congrFun (b.coord i).decomp x
        have h2 := (b.coord i).linear.pi_apply_eq_sum_univ x
        rw [h1, h2]
        have h3 : ∀ j : Fin d, (fun m => if j = m then (1 : ℝ) else 0) = Pi.single j 1 :=
            fun j => by
          ext m
          simp [Pi.single_apply, eq_comm]
        simp only [h3, l, map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
          smul_eq_mul]
        rw [add_comm]
        simp only [mul_comm]
    | zero => exact ⟨0, by simp, by simp⟩
    | add f g _ _ hf hg =>
      obtain ⟨p, hp, hp'⟩ := hf
      obtain ⟨q, hq, hq'⟩ := hg
      exact ⟨p + q, (MvPolynomial.totalDegree_add _ _).trans (max_le hp hq), fun x => by
        simp [hp', hq']⟩
    | smul c f _ hf =>
      obtain ⟨p, hp, hp'⟩ := hf
      exact ⟨c • p, (MvPolynomial.totalDegree_smul_le _ _).trans hp, fun x => by simp [hp']⟩
  · rintro ⟨p, hp, h⟩
    have hx : ∀ j, (fun x : Fin d → ℝ => x j) ∈ polySimplex b 1 := fun j => by
      exact affineMap_mem_polySimplex (LinearMap.proj j : (Fin d → ℝ) →ₗ[ℝ] ℝ).toAffineMap
    have h1 : f = ∑ m ∈ p.support, p.coeff m •
        ∏ j, ∏ _i ∈ range (m j), fun x : Fin d → ℝ => x j := by
      ext x
      rw [h, MvPolynomial.eval_eq']
      simp [Finset.sum_apply]
    rw [h1]
    refine Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ ?_
    have h2 := prod_mem_polySimplex (b := b) univ (m := m) (f := fun j => ∏ _i ∈ range (m j),
      fun x : Fin d → ℝ => x j) fun j _ => by
        simpa using prod_mem_polySimplex (b := b) (range (m j)) (m := fun _ => 1) fun _ _ => hx j
    refine polySimplex_mono (le_trans ?_ hp) h2
    have h3 := MvPolynomial.le_totalDegree hm
    rwa [Finsupp.sum_fintype _ _ (by simp)] at h3

end NumericalAnalysis
