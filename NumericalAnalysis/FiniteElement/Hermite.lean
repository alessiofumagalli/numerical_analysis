/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Analysis.SymmetricDerivative
public import NumericalAnalysis.Approximation.Hermite
public import NumericalAnalysis.FiniteElement.Lagrange

/-!
# The cubic Hermite element

Polynomials of degree three on a simplex of any dimension. The degrees of freedom are the values and
the derivatives along the edges in the vertices, that is the gradients, and the values in the
barycentres of the faces with three vertices.

## Main results

* `existsUnique_hermite`: unisolvence, with the explicit formula `hermiteSimplex`.
* `hermiteSimplex_edge`: on an edge the element is the cubic Hermite interpolant.
* `hermite_trace_eq`: continuity between two simplices with a common face.
* `abs_hermiteInterp_sub_le`: interpolation error `M / 2 h⁴`.
-/

@[expose] public section

open Finset
open scoped Nat

namespace NumericalAnalysis

variable {ι X : Type*} [Fintype ι] [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The cubic with values `F` in the vertices, derivatives `G i j` in the vertex `i` along the edge
towards the vertex `j`, values `H` in the barycentres of the faces with three vertices. -/
noncomputable def hermiteSimplex (b : AffineBasis ι ℝ X) (F : ι → ℝ) (G : ι → ι → ℝ)
    (H : Finset ι → ℝ) (x : X) : ℝ :=
  ∑ i, F i * (b.coord i x ^ 2 * (3 - 2 * b.coord i x)) +
    ∑ i, ∑ j, G i j * (b.coord i x ^ 2 * b.coord j x) +
    ∑ s ∈ powersetCard 3 univ, (27 * H s - 7 * ∑ i ∈ s, F i - ∑ i ∈ s, ∑ j ∈ s, G i j) *
      ∏ i ∈ s, b.coord i x

variable {b : AffineBasis ι ℝ X} {F : ι → ℝ} {G : ι → ι → ℝ} {H : Finset ι → ℝ}

theorem hermiteSimplex_mem : hermiteSimplex b F G H ∈ polySimplex b 3 := by
  classical
  have hc : ∀ i, (fun x => b.coord i x) ∈ polySimplex b 1 := fun i => by
    simpa [Pi.single_apply] using sum_coord_mem_polySimplex (b := b) (Pi.single i 1)
  have h1 : ∀ i, (fun x => b.coord i x ^ 2 * (3 - 2 * b.coord i x)) ∈ polySimplex b 3 := fun i => by
    have h2 : (fun x => 3 - 2 * b.coord i x) ∈ polySimplex b 1 :=
      Submodule.sub_mem _ (by
        convert Submodule.smul_mem _ (3 : ℝ) (one_mem_polySimplex_one (b := b)) using 1
        ext x
        simp)
        (Submodule.smul_mem _ (2 : ℝ) (hc i))
    convert mul_mem_polySimplex (mul_mem_polySimplex (hc i) (hc i)) h2 using 1
    ext x
    simp [sq]
  have h2 : ∀ i j, (fun x => b.coord i x ^ 2 * b.coord j x) ∈ polySimplex b 3 := fun i j => by
    convert mul_mem_polySimplex (mul_mem_polySimplex (hc i) (hc i)) (hc j) using 1
    ext x
    simp [sq]
  have h3 : ∀ s ∈ powersetCard 3 (univ : Finset ι),
      (fun x => ∏ i ∈ s, b.coord i x) ∈ polySimplex b 3 := fun s hs => by
    have h4 := prod_mem_polySimplex (b := b) s (m := fun _ => 1) fun i _ => hc i
    rw [sum_const, (mem_powersetCard.1 hs).2] at h4
    convert h4 using 1
    ext x
    simp
  have h4 : hermiteSimplex b F G H = ∑ i, F i • (fun x => b.coord i x ^ 2 * (3 - 2 * b.coord i x)) +
      ∑ i, ∑ j, G i j • (fun x => b.coord i x ^ 2 * b.coord j x) +
      ∑ s ∈ powersetCard 3 univ, (27 * H s - 7 * ∑ i ∈ s, F i - ∑ i ∈ s, ∑ j ∈ s, G i j) •
        fun x => ∏ i ∈ s, b.coord i x := by
    ext x
    simp [hermiteSimplex, Finset.sum_apply]
  rw [h4]
  exact Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h1 i))
    (Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (h2 i j)))
    (Submodule.sum_mem _ fun s hs => Submodule.smul_mem _ _ (h3 s hs))

/-- **On an edge** the cubic is the Hermite interpolant in one variable. -/
theorem hermiteSimplex_edge (hG : ∀ i, G i i = 0) {i j : ι} (hij : i ≠ j) (t : ℝ) :
    hermiteSimplex b F G H (b i + t • (b j - b i)) =
      F i * ((1 - t) ^ 2 * (1 + 2 * t)) + F j * (t ^ 2 * (3 - 2 * t)) +
        G i j * ((1 - t) ^ 2 * t) + G j i * (t ^ 2 * (1 - t)) := by
  classical
  have hc : ∀ m, b.coord m (b i + t • (b j - b i)) =
      if m = i then 1 - t else if m = j then t else 0 := fun m => by
    have h1 := coord_linear_sub b m (b i + t • (b j - b i)) (b i)
    rw [add_sub_cancel_left, map_smul, coord_linear_sub, smul_eq_mul] at h1
    rw [sub_eq_iff_eq_add.1 h1.symm, b.coord_apply, b.coord_apply]
    rcases eq_or_ne m i with rfl | h2
    · simp only [ite_true, hij, ite_false]
      ring
    · rcases eq_or_ne m j with rfl | h3 <;> simp [*]
  have h3 : ∀ s ∈ powersetCard 3 (univ : Finset ι),
      ∏ m ∈ s, b.coord m (b i + t • (b j - b i)) = 0 := fun s hs => by
    obtain ⟨m, hm, hm'⟩ := exists_mem_notMem_of_card_lt_card (s := {i, j}) (t := s) (by
      rw [(mem_powersetCard.1 hs).2]
      exact lt_of_le_of_lt card_le_two (by norm_num))
    simp only [mem_insert, mem_singleton, not_or] at hm'
    exact prod_eq_zero hm (by rw [hc, ite_eq_right hm'.1, ite_eq_right hm'.2])
  have h4 : ∀ f : ι → ℝ, (∀ m, m ≠ i → m ≠ j → f m = 0) → ∑ m, f m = f i + f j := fun f hf => by
    rw [← sum_pair hij]
    exact (sum_subset (subset_univ _) fun m _ hm => by
      simp only [mem_insert, mem_singleton, not_or] at hm
      exact hf m hm.1 hm.2).symm
  have hi := hc i
  have hj := hc j
  rw [ite_eq_left rfl] at hi
  rw [ite_eq_right hij.symm, ite_eq_left rfl] at hj
  have h0 : ∀ m, m ≠ i → m ≠ j → b.coord m (b i + t • (b j - b i)) = 0 := fun m h h' => by
    rw [hc, ite_eq_right h, ite_eq_right h']
  rw [hermiteSimplex, sum_eq_zero (s := powersetCard 3 univ) fun s hs => by rw [h3 s hs, mul_zero],
    h4 _ fun m h h' => by rw [h0 m h h']; ring, h4 _ fun m h h' => by simp [h0 m h h'],
    h4 _ fun m h h' => by simp [h0 m h h'], h4 _ fun m h h' => by simp [h0 m h h'], hi, hj,
    hG, hG]
  ring

/-- The trace on an edge is `hermiteCubic`, the interpolant on the interval. -/
theorem hermiteSimplex_edge_eq_eval (hG : ∀ i, G i i = 0) {i j : ι} (hij : i ≠ j) (t : ℝ) :
    hermiteSimplex b F G H (b i + t • (b j - b i)) =
      (hermiteCubic 0 1 (F i) (F j) (G i j) (-G j i)).eval t := by
  rw [hermiteSimplex_edge hG hij]
  simp only [hermiteCubic, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_pow]
  ring

theorem hermiteSimplex_vertex (hG : ∀ i, G i i = 0) (i : ι) :
    hermiteSimplex b F G H (b i) = F i := by
  classical
  have h3 : ∀ s ∈ powersetCard 3 (univ : Finset ι), ∏ m ∈ s, b.coord m (b i) = 0 := fun s hs => by
    obtain ⟨m, hm, hm'⟩ := exists_mem_notMem_of_card_lt_card (s := {i}) (t := s) (by
      rw [(mem_powersetCard.1 hs).2, card_singleton]
      norm_num)
    exact prod_eq_zero hm (b.coord_apply_ne (by simpa using hm'))
  rw [hermiteSimplex, sum_eq_zero (s := powersetCard 3 univ) fun s hs => by rw [h3 s hs, mul_zero]]
  simp [b.coord_apply, hG]
  norm_num

/-- The derivatives along the edges. -/
theorem lineDeriv_hermiteSimplex (hG : ∀ i, G i i = 0) (i j : ι) :
    lineDeriv ℝ (hermiteSimplex b F G H) (b i) (b j - b i) = G i j := by
  rcases eq_or_ne i j with rfl | hij
  · rw [sub_self, lineDeriv_zero, hG]
  rw [lineDeriv, funext (hermiteSimplex_edge hG hij)]
  have h1 : HasDerivAt (fun t : ℝ =>
      F i * ((1 - t) ^ 2 * (1 + 2 * t)) + F j * (t ^ 2 * (3 - 2 * t)) +
      G i j * ((1 - t) ^ 2 * t) + G j i * (t ^ 2 * (1 - t))) (G i j) 0 := by
    have hid := hasDerivAt_id (0 : ℝ)
    have h2 := hid.const_sub 1
    have h3 := (((h2.pow 2).mul ((hid.const_mul 2).const_add 1)).const_mul (F i)).add
      (((hid.pow 2).mul ((hid.const_mul 2).const_sub 3)).const_mul (F j))
    have h4 := (h3.add (((h2.pow 2).mul hid).const_mul (G i j))).add
      (((hid.pow 2).mul h2).const_mul (G j i))
    refine h4.congr_deriv ?_
    simp
  exact h1.deriv

/-- The barycentre of the vertices in `s`. -/
noncomputable def faceBarycentre (b : AffineBasis ι ℝ X) (s : Finset ι) : X :=
  ∑ i ∈ s, (1 / 3 : ℝ) • b i

theorem hermiteSimplex_barycentre {s : Finset ι} (hs : s.card = 3) :
    hermiteSimplex b F G H (faceBarycentre b s) = H s := by
  classical
  have hc : ∀ m, b.coord m (faceBarycentre b s) = if m ∈ s then 1 / 3 else 0 := fun m => by
    rw [faceBarycentre, affine_sum_smul _ (by rw [sum_const, hs]; norm_num)]
    simp [b.coord_apply]
  have h1 : ∑ r ∈ powersetCard 3 univ, (27 * H r - 7 * ∑ i ∈ r, F i - ∑ i ∈ r, ∑ j ∈ r, G i j) *
      ∏ i ∈ r, b.coord i (faceBarycentre b s) =
        (27 * H s - 7 * ∑ i ∈ s, F i - ∑ i ∈ s, ∑ j ∈ s, G i j) * (1 / 27) := by
    rw [sum_eq_single_of_mem s (mem_powersetCard.2 ⟨subset_univ _, hs⟩) fun r hr hrs => ?_]
    · rw [prod_congr rfl fun i hi => by rw [hc, ite_eq_left hi], prod_const, hs]
      norm_num
    · obtain ⟨m, hm, hm'⟩ : ∃ m ∈ r, m ∉ s := by
        by_contra! h
        exact hrs (eq_of_subset_of_card_le h (by rw [hs, (mem_powersetCard.1 hr).2]))
      rw [prod_eq_zero hm (by rw [hc, ite_eq_right hm']), mul_zero]
  have h2 : ∀ f : ι → ℝ, (∀ m ∉ s, f m = 0) → ∑ m, f m = ∑ m ∈ s, f m := fun f hf =>
    (sum_subset (subset_univ s) fun m _ hm => hf m hm).symm
  have h3 : ∑ i, F i * (b.coord i (faceBarycentre b s) ^ 2 *
      (3 - 2 * b.coord i (faceBarycentre b s))) = (∑ i ∈ s, F i) * (7 / 27) := by
    rw [h2 _ fun m hm => by simp [hc, hm], sum_mul]
    exact sum_congr rfl fun i hi => by rw [hc, ite_eq_left hi]; ring
  have h4 : ∑ i, ∑ j, G i j * (b.coord i (faceBarycentre b s) ^ 2 *
      b.coord j (faceBarycentre b s)) = (∑ i ∈ s, ∑ j ∈ s, G i j) * (1 / 27) := by
    rw [h2 _ fun m hm => by simp [hc, hm], sum_mul]
    refine sum_congr rfl fun i hi => ?_
    rw [h2 _ fun m hm => by simp [hc, hm], sum_mul]
    exact sum_congr rfl fun j hj => by rw [hc, hc, ite_eq_left hi, ite_eq_left hj]; ring
  rw [hermiteSimplex, h1, h3, h4]
  ring

/-! ### Unisolvence -/

/-- The degrees of freedom as independent parameters. -/
abbrev HermiteData (ι : Type*) := (ι → ℝ) × ({p : ι × ι // p.1 ≠ p.2} → ℝ) ×
  ({s : Finset ι // s.card = 3} → ℝ)

theorem hermiteSimplex_add (F F' : ι → ℝ) (G G' : ι → ι → ℝ) (H H' : Finset ι → ℝ) (x : X) :
    hermiteSimplex b (F + F') (G + G') (H + H') x =
      hermiteSimplex b F G H x + hermiteSimplex b F' G' H' x := by
  simp only [hermiteSimplex, Pi.add_apply, add_mul, sub_mul, mul_add, sum_add_distrib,
    sum_sub_distrib]
  ring

theorem hermiteSimplex_sub (F F' : ι → ℝ) (G G' : ι → ι → ℝ) (H H' : Finset ι → ℝ) (x : X) :
    hermiteSimplex b (F - F') (G - G') (H - H') x =
      hermiteSimplex b F G H x - hermiteSimplex b F' G' H' x := by
  simp only [hermiteSimplex, Pi.sub_apply, sub_mul, mul_sub, sum_sub_distrib]
  ring

theorem hermiteSimplex_smul (c : ℝ) (F : ι → ℝ) (G : ι → ι → ℝ) (H : Finset ι → ℝ) (x : X) :
    hermiteSimplex b (c • F) (c • G) (c • H) x = c * hermiteSimplex b F G H x := by
  simp only [hermiteSimplex, Pi.smul_apply, smul_eq_mul, mul_add, mul_sum (a := c)]
  congr 1
  · congr 1
    · exact sum_congr rfl fun i _ => by ring
    · exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  · exact sum_congr rfl fun s _ => by simp only [← mul_sum]; ring

/-- `hermiteSimplex` as a linear map on the independent parameters. -/
noncomputable def hermiteMap (b : AffineBasis ι ℝ X) : HermiteData ι →ₗ[ℝ] polySimplex b 3 where
  toFun D := ⟨hermiteSimplex b D.1 (fun i j => Function.extend Subtype.val D.2.1 0 (i, j))
    (Function.extend Subtype.val D.2.2 0), hermiteSimplex_mem⟩
  map_add' D E := by
    ext x
    have h1 : (fun i j => Function.extend Subtype.val (D + E).2.1 0 (i, j)) =
        (fun i j => Function.extend Subtype.val D.2.1 0 (i, j) : ι → ι → ℝ) +
          fun i j => Function.extend Subtype.val E.2.1 0 (i, j) := by
      ext i j
      have h := congrFun (Function.extend_add Subtype.val D.2.1 E.2.1 0 0) (i, j)
      rwa [add_zero] at h
    have h2 := Function.extend_add Subtype.val D.2.2 E.2.2 0 0
    rw [add_zero] at h2
    change hermiteSimplex b (D.1 + E.1)
      (fun i j => Function.extend Subtype.val (D + E).2.1 0 (i, j))
      (Function.extend Subtype.val (D.2.2 + E.2.2) 0) x = hermiteSimplex b _ _ _ x +
        hermiteSimplex b _ _ _ x
    rw [h1, h2, hermiteSimplex_add]
  map_smul' c D := by
    ext x
    have h1 : (fun i j => Function.extend Subtype.val (c • D).2.1 0 (i, j)) =
        c • (fun i j => Function.extend Subtype.val D.2.1 0 (i, j) : ι → ι → ℝ) := by
      ext i j
      have h := congrFun (Function.extend_smul c Subtype.val D.2.1 0) (i, j)
      rwa [smul_zero] at h
    have h2 := Function.extend_smul c Subtype.val D.2.2 0
    rw [smul_zero] at h2
    change hermiteSimplex b (c • D.1) (fun i j => Function.extend Subtype.val (c • D).2.1 0 (i, j))
      (Function.extend Subtype.val (c • D.2.2) 0) x = c * hermiteSimplex b _ _ _ x
    rw [h1, h2, hermiteSimplex_smul]

/-- Every polynomial of degree three is of this form, by comparison of the dimensions. -/
theorem exists_eq_hermiteSimplex {p : X → ℝ} (hp : p ∈ polySimplex b 3) :
    ∃ F G H, (∀ i, G i i = 0) ∧ p = hermiteSimplex b F G H := by
  classical
  have : Nonempty ι := b.nonempty
  obtain ⟨d, hd⟩ : ∃ d, Fintype.card ι = d + 1 := Nat.exists_eq_add_one.2 Fintype.card_pos
  have hinj : Function.Injective (hermiteMap b) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro D hD
    set G : ι → ι → ℝ := fun i j => Function.extend Subtype.val D.2.1 0 (i, j) with hGdef
    set H : Finset ι → ℝ := Function.extend Subtype.val D.2.2 0 with hHdef
    have hG : ∀ i, G i i = 0 := fun i => Function.extend_apply' _ _ _ (by
      rintro ⟨q, hq⟩
      exact q.property (by rw [hq]))
    have h2 : hermiteSimplex b D.1 G H = 0 := congrArg Subtype.val hD
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun q => ?_) (funext fun s => ?_))
    · rw [← hermiteSimplex_vertex (b := b) (F := D.1) (H := H) hG i, h2]
      rfl
    · have h3 := lineDeriv_hermiteSimplex (b := b) (F := D.1) (H := H) hG q.val.1 q.val.2
      rw [h2, hGdef] at h3
      simp only [lineDeriv, Prod.mk.eta, Subtype.val_injective.extend_apply] at h3
      rw [← h3]
      simp
    · have h3 := hermiteSimplex_barycentre (b := b) (F := D.1) (G := G) (H := H) s.property
      rw [h2, hHdef, Subtype.val_injective.extend_apply] at h3
      exact h3.symm
  have hdim : Module.finrank ℝ (HermiteData ι) = Module.finrank ℝ (polySimplex b 3) := by
    have h1 : Fintype.card {p : ι × ι // p.1 ≠ p.2} = (d + 1) * d := by
      rw [Fintype.card_subtype, show ({p : ι × ι | p.1 ≠ p.2} : Finset (ι × ι)) = offDiag univ by
        ext; simp, offDiag_card, Finset.card_univ, hd, ← Nat.mul_sub_one, Nat.add_sub_cancel]
    rw [finrank_polySimplex b three_ne_zero hd, Module.finrank_prod, Module.finrank_prod,
      Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card, Fintype.card_finset_len, hd, h1]
    have h2 : (d + 3).choose 3 = (d + 2).choose 2 + ((d + 1).choose 2 + (d + 1).choose 3) := by
      rw [Nat.choose_succ_succ' (d + 2) 2, Nat.choose_succ_succ' (d + 1) 2]
    have h3 : (d + 2).choose 2 = (d + 1) + (d + 1).choose 2 := by
      rw [Nat.choose_succ_succ' (d + 1) 1, Nat.choose_one_right]
    have h4 : (d + 1).choose 2 * 2 = (d + 1) * d := by
      have h5 := Nat.choose_succ_right_eq (d + 1) 1
      simpa using h5
    omega
  have : FiniteDimensional ℝ (polySimplex b 3) := FiniteDimensional.span_of_finite ℝ
    (Set.finite_range _)
  obtain ⟨D, hD⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hinj ⟨p, hp⟩
  refine ⟨_, _, _, fun i => Function.extend_apply' _ _ _ ?_, (congrArg Subtype.val hD).symm⟩
  rintro ⟨q, hq⟩
  exact q.property (by rw [hq])

/-- A cubic polynomial is recovered from its degrees of freedom. -/
theorem eq_hermiteSimplex {p : X → ℝ} (hp : p ∈ polySimplex b 3) :
    p = hermiteSimplex b (fun i => p (b i)) (fun i j => lineDeriv ℝ p (b i) (b j - b i))
      fun s => p (faceBarycentre b s) := by
  obtain ⟨F, G, H, hG, rfl⟩ := exists_eq_hermiteSimplex hp
  ext x
  simp only [hermiteSimplex_vertex hG, lineDeriv_hermiteSimplex hG]
  simp only [hermiteSimplex]
  congr 1
  refine sum_congr rfl fun s hs => ?_
  have h1 := hermiteSimplex_barycentre (b := b) (F := F) (G := G) (H := H) (mem_powersetCard.1 hs).2
  rw [hermiteSimplex] at h1
  rw [h1]

/-- **Unisolvence of the cubic Hermite element**, in any dimension. -/
theorem existsUnique_hermite (b : AffineBasis ι ℝ X) (F : ι → ℝ) (hG : ∀ i, G i i = 0)
    (H : Finset ι → ℝ) :
    ∃! p, p ∈ polySimplex b 3 ∧ (∀ i, p (b i) = F i) ∧
      (∀ i j, lineDeriv ℝ p (b i) (b j - b i) = G i j) ∧
      ∀ s : Finset ι, s.card = 3 → p (faceBarycentre b s) = H s := by
  refine ⟨hermiteSimplex b F G H, ⟨hermiteSimplex_mem, hermiteSimplex_vertex hG,
    lineDeriv_hermiteSimplex hG, fun s hs => hermiteSimplex_barycentre hs⟩, fun p hp => ?_⟩
  rw [eq_hermiteSimplex hp.1]
  ext x
  simp only [hermiteSimplex, hp.2.1, hp.2.2.1]
  congr 1
  exact sum_congr rfl fun s hs => by rw [hp.2.2.2 s (mem_powersetCard.1 hs).2]

/-- **Conformity**: two simplices with a common face, opposite to the vertex `l`. The same degrees
of freedom on the face give the same trace. -/
theorem hermite_trace_eq {b' : AffineBasis ι ℝ X} {l : ι} (hb : ∀ i, i ≠ l → b' i = b i)
    {p p' : X → ℝ} (hp : p ∈ polySimplex b 3) (hp' : p' ∈ polySimplex b' 3)
    (hF : ∀ i, i ≠ l → p' (b i) = p (b i))
    (hG : ∀ i j, i ≠ l → j ≠ l →
      lineDeriv ℝ p' (b i) (b j - b i) = lineDeriv ℝ p (b i) (b j - b i))
    (hH : ∀ s : Finset ι, s.card = 3 → l ∉ s → p' (faceBarycentre b s) = p (faceBarycentre b s))
    {y : X} (hy : b.coord l y = 0) : p' y = p y := by
  have hy' : ∀ i, b'.coord i y = b.coord i y := coord_eq_of_common_face hb hy
  have hF' : ∀ i, i ≠ l → p' (b' i) = p (b i) := fun i hi => by rw [hb i hi, hF i hi]
  have hG' : ∀ i j, i ≠ l → j ≠ l → lineDeriv ℝ p' (b' i) (b' j - b' i) =
      lineDeriv ℝ p (b i) (b j - b i) := fun i j hi hj => by rw [hb i hi, hb j hj, hG i j hi hj]
  rw [eq_hermiteSimplex hp, eq_hermiteSimplex hp']
  simp only [hermiteSimplex, hy']
  congr 1
  · congr 1
    · refine sum_congr rfl fun i _ => ?_
      rcases eq_or_ne i l with rfl | hi
      · simp [hy]
      · rw [hF' i hi]
    · refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rcases eq_or_ne i l with rfl | hi
      · simp [hy]
      rcases eq_or_ne j l with rfl | hj
      · simp [hy]
      rw [hG' i j hi hj]
  · refine sum_congr rfl fun s hs => ?_
    by_cases hl : l ∈ s
    · rw [prod_eq_zero hl hy, mul_zero, mul_zero]
    have hs' : ∀ i ∈ s, i ≠ l := fun i hi h => hl (h ▸ hi)
    have h1 : faceBarycentre b' s = faceBarycentre b s :=
      sum_congr rfl fun i hi => by rw [hb i (hs' i hi)]
    rw [h1, hH s (mem_powersetCard.1 hs).2 hl, sum_congr rfl fun i hi => hF' i (hs' i hi),
      sum_congr rfl fun i hi => sum_congr rfl fun j hj => hG' i j (hs' i hi) (hs' j hj)]

/-! ### Interpolation -/

/-- The interpolant with the degrees of freedom of `u`. -/
noncomputable def hermiteInterp (b : AffineBasis ι ℝ X) (u : X → ℝ) : X → ℝ :=
  hermiteSimplex b (fun i => u (b i)) (fun i j => lineDeriv ℝ u (b i) (b j - b i))
    fun s => u (faceBarycentre b s)

/-- The cubic of the barycentric coordinates is at most `1 / 6` on the simplex, and it completes the
functions of the vertices to one. -/
theorem sum_hermite_eq_one (x : X) :
    ∑ i, b.coord i x ^ 2 * (3 - 2 * b.coord i x) +
      6 * ∑ s ∈ powersetCard 3 univ, ∏ i ∈ s, b.coord i x = 1 := by
  have h1 : (1 : X → ℝ) ∈ polySimplex b 3 :=
    polySimplex_mono (by norm_num) one_mem_polySimplex_one
  have h2 := congrFun (eq_hermiteSimplex h1) x
  have h3 : ∀ y v : X, lineDeriv ℝ (1 : X → ℝ) y v = 0 := fun y v => by simp [lineDeriv]
  simp only [hermiteSimplex, h3, Pi.one_apply, zero_mul, sum_const_zero, add_zero, sub_zero,
    one_mul, mul_one] at h2
  rw [h2, mul_sum]
  congr 1
  refine sum_congr rfl fun s hs => ?_
  rw [sum_const, (mem_powersetCard.1 hs).2]
  norm_num

/-- **Stability** with respect to the degrees of freedom. -/
theorem abs_hermiteSimplex_le {A B C : ℝ} (hG : ∀ i, G i i = 0) (hF : ∀ i, |F i| ≤ A)
    (hB : ∀ i j, |G i j| ≤ B) (hC0 : 0 ≤ C) (hH : ∀ s : Finset ι, s.card = 3 → |H s| ≤ C) {x : X}
    (hx : x ∈ convexHull ℝ (Set.range b)) :
    |hermiteSimplex b F G H x| ≤ 7 / 2 * A + B + 9 / 2 * C := by
  classical
  have h0 : ∀ i, 0 ≤ b.coord i x := by
    rw [AffineBasis.convexHull_eq_nonneg_coord] at hx
    exact hx
  have h1 : ∀ i, b.coord i x ≤ 1 := fun i => by
    rw [← b.sum_coord_apply_eq_one x]
    exact single_le_sum (fun i _ => h0 i) (mem_univ i)
  obtain ⟨i₀⟩ := b.nonempty
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hF i₀)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB i₀ i₀)
  set P := ∑ i, b.coord i x ^ 2 * (3 - 2 * b.coord i x)
  set e := ∑ s ∈ powersetCard 3 (univ : Finset ι), ∏ i ∈ s, b.coord i x
  have hPe : P + 6 * e = 1 := sum_hermite_eq_one x
  have hP0 : 0 ≤ P := sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (by linarith [h1 i])
  have he0 : 0 ≤ e := sum_nonneg fun s _ => prod_nonneg fun i _ => h0 i
  have h2 : |∑ i, F i * (b.coord i x ^ 2 * (3 - 2 * b.coord i x))| ≤ A * P := by
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    have h3 : 0 ≤ b.coord i x ^ 2 * (3 - 2 * b.coord i x) :=
      mul_nonneg (sq_nonneg _) (by linarith [h1 i])
    rw [abs_mul, abs_of_nonneg h3]
    exact mul_le_mul_of_nonneg_right (hF i) h3
  have h3 : |∑ i, ∑ j, G i j * (b.coord i x ^ 2 * b.coord j x)| ≤ B * P := by
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [← sum_erase univ (a := i) (by rw [hG, zero_mul])]
    have h4 : ∑ j ∈ univ.erase i, b.coord j x = 1 - b.coord i x := by
      rw [← b.sum_coord_apply_eq_one x, ← add_sum_erase _ _ (mem_univ i), add_sub_cancel_left]
    calc _ ≤ ∑ j ∈ univ.erase i, B * (b.coord i x ^ 2 * b.coord j x) :=
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => by
            have h5 : 0 ≤ b.coord i x ^ 2 * b.coord j x := mul_nonneg (sq_nonneg _) (h0 j)
            rw [abs_mul, abs_of_nonneg h5]
            exact mul_le_mul_of_nonneg_right (hB i j) h5)
      _ = B * (b.coord i x ^ 2 * (1 - b.coord i x)) := by rw [← mul_sum, ← mul_sum, h4]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (by linarith [h1 i]) (sq_nonneg _)) hB0
  have h4 : |∑ s ∈ powersetCard 3 univ, (27 * H s - 7 * ∑ i ∈ s, F i -
      ∑ i ∈ s, ∑ j ∈ s, G i j) * ∏ i ∈ s, b.coord i x| ≤ (27 * C + 21 * A + 6 * B) * e := by
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s hs => ?_)
    have hs' := (mem_powersetCard.1 hs).2
    rw [abs_mul, abs_of_nonneg (prod_nonneg fun i _ => h0 i)]
    refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun i _ => h0 i)
    have h5 : |∑ i ∈ s, F i| ≤ 3 * A := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ A fun i _ => hF i).trans ?_)
      rw [hs', nsmul_eq_mul]
      norm_num
    have h6 : |∑ i ∈ s, ∑ j ∈ s, G i j| ≤ 6 * B := by
      refine (abs_sum_le_sum_abs _ _).trans
        ((sum_le_card_nsmul _ _ (2 * B) fun i hi => ?_).trans ?_)
      · rw [← sum_erase s (a := i) (hG i)]
        refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ B fun j _ => hB i j).trans ?_)
        rw [card_erase_of_mem hi, hs', nsmul_eq_mul]
        norm_num
      · rw [hs', nsmul_eq_mul]
        push_cast
        linarith
    have h7 := abs_le.1 (hH s hs')
    have h8 := abs_le.1 h5
    have h9 := abs_le.1 h6
    exact abs_le.2 ⟨by linarith [h7.1, h8.2, h9.2], by linarith [h7.2, h8.1, h9.1]⟩
  rw [hermiteSimplex]
  refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  have he : e ≤ 1 / 6 := by linarith
  have h5 : A * P + B * P + (27 * C + 21 * A + 6 * B) * e =
      A + B + 15 * (A * e) + 27 * (C * e) := by
    rw [show P = 1 - 6 * e by linarith]
    ring
  have h6 := mul_le_mul_of_nonneg_left he hA0
  have h7 := mul_le_mul_of_nonneg_left he hC0
  linarith

omit [Fintype ι] in
/-- The barycentres of the faces are in the simplex. -/
theorem faceBarycentre_mem {s : Finset ι} (hs : s.card = 3) :
    faceBarycentre b s ∈ convexHull ℝ (Set.range b) :=
  (convex_convexHull ℝ _).sum_mem (fun _ _ => by norm_num) (by rw [sum_const, hs]; norm_num)
    fun i _ => subset_convexHull ℝ _ (Set.mem_range_self i)

/-- **Interpolation error of the cubic Hermite element**: `M` bounds the derivative of order four on
the simplex, `h` bounds the edges. -/
theorem abs_hermiteInterp_sub_le {u : X → ℝ} {M h : ℝ}
    (hu : ∀ y ∈ convexHull ℝ (Set.range b), ContDiffAt ℝ (4 : ℕ) u y)
    (hM : ∀ y ∈ convexHull ℝ (Set.range b), ‖iteratedFDeriv ℝ 4 u y‖ ≤ M)
    (hh : ∀ i j, ‖b i - b j‖ ≤ h) {x : X} (hx : x ∈ convexHull ℝ (Set.range b)) :
    |hermiteInterp b u x - u x| ≤ M / 2 * h ^ 4 := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x hx)
  have hh0 : 0 ≤ h := by
    obtain ⟨i⟩ := b.nonempty
    exact (norm_nonneg _).trans (hh i i)
  have hv : ∀ i, b i ∈ convexHull ℝ (Set.range b) := fun i =>
    subset_convexHull ℝ _ (Set.mem_range_self i)
  have hseg : ∀ {y}, y ∈ convexHull ℝ (Set.range b) →
      segment ℝ x y ⊆ convexHull ℝ (Set.range b) := fun hy =>
    (convex_convexHull ℝ (Set.range b)).segment_subset hx hy
  -- the Taylor polynomial in the point `x`
  set T := taylorPoly u 3 x
  have h1 : ∀ y ∈ convexHull ℝ (Set.range b), |u y - T y| ≤ M * h ^ 4 / 24 := fun y hy => by
    refine (abs_sub_taylorPoly_le (n := 3) (fun z hz => hu z (hseg hy hz))
      fun z hz => hM z (hseg hy hz)).trans ?_
    rw [show ((3 + 1)! : ℝ) = 24 by norm_num [Nat.factorial]]
    gcongr
    exact norm_sub_le_of_mem_convexHull hh hy hx
  have h2 : ∀ i j, |lineDeriv ℝ u (b i) (b j - b i) - lineDeriv ℝ T (b i) (b j - b i)| ≤
      M * h ^ 4 / 6 := fun i j => by
    have h3 := abs_fderiv_sub_taylorPoly_le (n := 2) (fun z hz => hu z (hseg (hv i) hz))
      (fun z hz => hM z (hseg (hv i) hz)) (b j - b i)
    rw [((hu _ (hv i)).differentiableAt (by norm_num)).lineDeriv_eq_fderiv]
    refine h3.trans ?_
    rw [show ((2 + 1)! : ℝ) = 6 by norm_num [Nat.factorial]]
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    calc M * ‖b j - b i‖ * ‖b i - x‖ ^ (2 + 1) ≤ M * h * h ^ (2 + 1) := by
          gcongr
          · exact hh j i
          · exact norm_sub_le_of_mem_convexHull hh (hv i) hx
      _ = _ := by ring
  have h3 : hermiteInterp b u x - u x = hermiteSimplex b ((fun i => u (b i)) - fun i => T (b i))
      ((fun i j => lineDeriv ℝ u (b i) (b j - b i)) - fun i j => lineDeriv ℝ T (b i) (b j - b i))
      ((fun s => u (faceBarycentre b s)) - fun s => T (faceBarycentre b s)) x := by
    have hT : T x = u x := taylorPoly_self u 3 x
    have hT3 : T x = _ := congrFun (eq_hermiteSimplex (taylorPoly_mem_polySimplex (b := b) u 3 x)) x
    rw [← hT, hT3, hermiteSimplex_sub]
    rfl
  rw [h3]
  exact (abs_hermiteSimplex_le (by simp [lineDeriv_zero]) (fun i => h1 _ (hv i)) h2
    (C := M * h ^ 4 / 24) (by positivity) (fun s hs => h1 _ (faceBarycentre_mem hs)) hx).trans
      (le_of_eq (by ring))

end NumericalAnalysis
