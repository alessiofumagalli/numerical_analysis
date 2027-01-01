/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FiniteElement.MeshIntegration

/-!
# The split of a mesh with the barycentres

Each simplex is divided in `d + 1` simplices that join the barycentre to the faces: the split of
Clough and Tocher in the plane, of Alfeld in any dimension.

## Main results

* `splitBasis`, `coord_splitBasis_self`, `coord_splitBasis_of_ne`: the simplices of the split and
  their barycentric coordinates.
* `iUnion_convexHull_splitBasis`, `simplexAverage_eq_sum_split`: they cover the simplex, and the
  average is the mean of their averages.
* `IsConformingMesh.split`: the split of a conforming mesh is conforming.
-/

@[expose] public section

open Finset MeasureTheory

namespace NumericalAnalysis

variable {n : ℕ} {𝒯 V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable (b : AffineBasis (Fin (n + 2)) ℝ V)

theorem coord_centroid (i : Fin (n + 2)) : b.coord i (univ.centroid ℝ b) = ((n : ℝ) + 2)⁻¹ := by
  rw [b.coord_apply_centroid (mem_univ i), card_univ, Fintype.card_fin]
  push_cast
  rfl

/-- **A simplex of the split**: the vertex `i` is replaced by the barycentre. -/
noncomputable def splitBasis (i : Fin (n + 2)) : AffineBasis (Fin (n + 2)) ℝ V :=
  have h1 : AffineIndependent ℝ (Function.update b i (univ.centroid ℝ b)) := by
    refine b.ind.affineIndependent_update_of_notMem_affineSpan fun h => ?_
    have h2 : affineSpan ℝ (b '' {x | x ≠ i}) ≤ (affineSpan ℝ {(0 : ℝ)}).comap (b.coord i) := by
      rw [affineSpan_le]
      rintro _ ⟨j, hj, rfl⟩
      exact (AffineSubspace.mem_affineSpan_singleton ℝ ℝ).2 (b.coord_apply_ne (Ne.symm hj))
    have h3 : b.coord i (univ.centroid ℝ b) = 0 :=
      (AffineSubspace.mem_affineSpan_singleton ℝ ℝ).1 (h2 h)
    rw [coord_centroid] at h3
    exact (by positivity : ((n : ℝ) + 2)⁻¹ ≠ 0) h3
  ⟨_, h1, have := b.finiteDimensional
    h1.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 b.card_eq_finrank_add_one⟩

theorem splitBasis_self (i : Fin (n + 2)) : splitBasis b i i = univ.centroid ℝ b :=
  Function.update_self i _ b

theorem splitBasis_of_ne {i j : Fin (n + 2)} (h : j ≠ i) : splitBasis b i j = b j :=
  Function.update_of_ne h _ b

theorem coord_splitBasis_self (i : Fin (n + 2)) (x : V) :
    (splitBasis b i).coord i x = (n + 2) * b.coord i x := by
  refine congrFun (congrArg DFunLike.coe (affine_ext (splitBasis b i)
    (f := (splitBasis b i).coord i) (g := ((n : ℝ) + 2) • b.coord i) fun j => ?_)) x
  change _ = ((n : ℝ) + 2) * b.coord i _
  rcases eq_or_ne j i with rfl | h
  · rw [AffineBasis.coord_apply_eq, splitBasis_self, coord_centroid]
    exact (mul_inv_cancel₀ (by positivity)).symm
  · rw [AffineBasis.coord_apply_ne _ h.symm, splitBasis_of_ne b h, b.coord_apply_ne h.symm,
      mul_zero]

theorem coord_splitBasis_of_ne {i j : Fin (n + 2)} (h : j ≠ i) (x : V) :
    (splitBasis b i).coord j x = b.coord j x - b.coord i x := by
  refine congrFun (congrArg DFunLike.coe (affine_ext (splitBasis b i)
    (f := (splitBasis b i).coord j) (g := b.coord j - b.coord i) fun k => ?_)) x
  change _ = b.coord j _ - b.coord i _
  rcases eq_or_ne k i with rfl | hk
  · rw [AffineBasis.coord_apply_ne _ h, splitBasis_self, coord_centroid, coord_centroid, sub_self]
  · have h1 := (splitBasis b i).coord_apply j k
    rw [splitBasis_of_ne b hk] at h1
    rw [splitBasis_of_ne b hk, b.coord_apply_ne hk.symm, sub_zero, h1, b.coord_apply]

theorem mem_convexHull_splitBasis {i : Fin (n + 2)} {x : V} :
    x ∈ convexHull ℝ (Set.range (splitBasis b i)) ↔
      0 ≤ b.coord i x ∧ ∀ j, b.coord i x ≤ b.coord j x := by
  rw [AffineBasis.convexHull_eq_nonneg_coord, Set.mem_ofPred_eq]
  have h0 : (0 : ℝ) < n + 2 := by positivity
  refine ⟨fun h => ⟨?_, fun j => ?_⟩, fun h j => ?_⟩
  · have h1 := h i
    rw [coord_splitBasis_self] at h1
    exact nonneg_of_mul_nonneg_right h1 h0
  · rcases eq_or_ne j i with rfl | hj
    · rfl
    · have h1 := h j
      rwa [coord_splitBasis_of_ne b hj, sub_nonneg] at h1
  · rcases eq_or_ne j i with rfl | hj
    · rw [coord_splitBasis_self]
      exact mul_nonneg h0.le h.1
    · rw [coord_splitBasis_of_ne b hj, sub_nonneg]
      exact h.2 j

theorem iUnion_convexHull_splitBasis :
    ⋃ i, convexHull ℝ (Set.range (splitBasis b i)) = convexHull ℝ (Set.range b) := by
  ext x
  rw [Set.mem_iUnion, b.convexHull_eq_nonneg_coord, Set.mem_ofPred_eq]
  simp only [mem_convexHull_splitBasis]
  refine ⟨fun ⟨i, h1, h2⟩ j => h1.trans (h2 j), fun h => ?_⟩
  obtain ⟨i, hi⟩ := Finite.exists_min fun i => b.coord i x
  exact ⟨i, h i, hi⟩

theorem convexHull_splitBasis_subset (i : Fin (n + 2)) :
    convexHull ℝ (Set.range (splitBasis b i)) ⊆ convexHull ℝ (Set.range b) :=
  (Set.subset_iUnion _ i).trans_eq (iUnion_convexHull_splitBasis b)

/-- The vertices of the split are in the simplex. -/
theorem splitBasis_mem_convexHull (i j : Fin (n + 2)) :
    splitBasis b i j ∈ convexHull ℝ (Set.range b) :=
  convexHull_splitBasis_subset b i (subset_convexHull ℝ _ ⟨j, rfl⟩)

/-- The shape of the split, from the one of the simplex. -/
theorem sum_coord_splitBasis_sq_le (i : Fin (n + 2)) (w : V) :
    ∑ j, ((splitBasis b i).coord j).linear w ^ 2 ≤
      ((n : ℝ) + 3) ^ 2 * ∑ j, (b.coord j).linear w ^ 2 := by
  have h1 : ((splitBasis b i).coord i).linear w = ((n : ℝ) + 2) * (b.coord i).linear w := by
    have h := coord_splitBasis_self b i
    have h2 := AffineMap.linear_apply_vsub ((splitBasis b i).coord i) w 0
    have h3 := AffineMap.linear_apply_vsub (b.coord i) w 0
    rw [vsub_eq_sub, sub_zero] at h2 h3
    rw [h2, h3, h, h]
    simp only [vsub_eq_sub]
    ring
  have h2 : ∀ j ≠ i, ((splitBasis b i).coord j).linear w =
      (b.coord j).linear w - (b.coord i).linear w := fun j hj => by
    have h := coord_splitBasis_of_ne b hj
    have h2 := AffineMap.linear_apply_vsub ((splitBasis b i).coord j) w 0
    have h3 := AffineMap.linear_apply_vsub (b.coord i) w 0
    have h4 := AffineMap.linear_apply_vsub (b.coord j) w 0
    rw [vsub_eq_sub, sub_zero] at h2 h3 h4
    rw [h2, h3, h4, h, h]
    simp only [vsub_eq_sub]
    ring
  set a : Fin (n + 2) → ℝ := fun j => (b.coord j).linear w
  have h3 : ∑ j ∈ univ.erase i, (a j - a i) ^ 2 ≤
      ∑ j ∈ univ.erase i, (2 * a j ^ 2 + 2 * a i ^ 2) := sum_le_sum fun j _ => by
    nlinarith [sq_nonneg (a j + a i)]
  have h4 : ∑ j ∈ univ.erase i, a j ^ 2 = ∑ j, a j ^ 2 - a i ^ 2 := by
    rw [← add_sum_erase _ _ (mem_univ i)]
    ring
  rw [sum_add_distrib, ← mul_sum, sum_const, card_erase_of_mem (mem_univ i), card_univ,
    Fintype.card_fin, nsmul_eq_mul, h4] at h3
  have h5 : a i ^ 2 ≤ ∑ j, a j ^ 2 :=
    single_le_sum (f := fun j => a j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
  rw [← add_sum_erase _ _ (mem_univ i), h1, sum_congr rfl fun j hj => by
    rw [h2 j (ne_of_mem_erase hj)]]
  change (((n : ℝ) + 2) * a i) ^ 2 + ∑ j ∈ univ.erase i, (a j - a i) ^ 2 ≤ _
  push_cast at h3
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith [mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ (n + 2) ^ 2 + 2 * n)]

/-- The face opposite to the barycentre is the one of the simplex. -/
theorem range_splitBasis_self (i : Fin (n + 2)) :
    Set.range (splitBasis b i ∘ i.succAbove) = Set.range (b ∘ i.succAbove) :=
  congrArg Set.range (funext fun l => splitBasis_of_ne b (Fin.succAbove_ne i l))

section Measure

variable [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]

theorem measureReal_splitBasis (i : Fin (n + 2)) :
    μ.real (convexHull ℝ (Set.range (splitBasis b i))) =
      ((n : ℝ) + 2)⁻¹ * μ.real (convexHull ℝ (Set.range b)) := by
  have h1 := measureReal_convexHull_eq_of_face_eq (b := ![b, splitBasis b i]) μ (K := 0) (L := 1)
    (i := i) (j := i) (range_splitBasis_self b i).symm
  have h2 : b.coord i (splitBasis b i i) = ((n : ℝ) + 2)⁻¹ := by
    rw [splitBasis_self, coord_centroid]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h2] at h1
  rw [h1, abs_of_pos (by positivity)]

theorem aedisjoint_splitBasis : Pairwise (Function.onFun (AEDisjoint μ) fun i =>
    convexHull ℝ (Set.range (splitBasis b i))) := by
  have := b.finiteDimensional
  intro i j hij
  have h1 : (affineSpan ℝ {(0 : ℝ)}).comap (b.coord i - b.coord j) ≠ ⊤ := fun h => by
    have h2 : b i ∈ (affineSpan ℝ {(0 : ℝ)}).comap (b.coord i - b.coord j) := h ▸ trivial
    have h3 : b.coord i (b i) - b.coord j (b i) = 0 :=
      (AffineSubspace.mem_affineSpan_singleton ℝ ℝ).1 h2
    rw [b.coord_apply_eq, b.coord_apply_ne hij.symm, sub_zero] at h3
    exact one_ne_zero h3
  refine measure_mono_null (fun x hx => ?_) (Measure.addHaar_affineSubspace μ _ h1)
  refine (AffineSubspace.mem_affineSpan_singleton ℝ ℝ).2 (sub_eq_zero.2 (le_antisymm ?_ ?_))
  · exact ((mem_convexHull_splitBasis b).1 hx.1).2 j
  · exact ((mem_convexHull_splitBasis b).1 hx.2).2 i

end Measure

/-- **The average on a simplex** is the mean of the averages on the simplices of the split. -/
theorem simplexAverage_eq_sum_split {f : V → E}
    (hf : ContinuousOn f (convexHull ℝ (Set.range b))) :
    simplexAverage b f = ((n : ℝ) + 2)⁻¹ • ∑ i, simplexAverage (splitBasis b i) f := by
  have := b.finiteDimensional
  let _ : MeasurableSpace V := borel V
  have : BorelSpace V := ⟨rfl⟩
  have hc := fun b : AffineBasis (Fin (n + 2)) ℝ V =>
    (Set.finite_range b).isCompact_convexHull (𝕜 := ℝ)
  have h1 := integral_iUnion_ae (μ := Measure.addHaar) (f := f)
    (fun i => (hc (splitBasis b i)).isClosed.measurableSet.nullMeasurableSet)
    (aedisjoint_splitBasis b _) (by
      rw [iUnion_convexHull_splitBasis]
      exact hf.integrableOn_compact (hc b))
  rw [iUnion_convexHull_splitBasis, tsum_fintype, setIntegral_convexHull_eq] at h1
  simp only [setIntegral_convexHull_eq, measureReal_splitBasis, mul_comm _ (Measure.real _ _),
    mul_smul, ← smul_sum] at h1
  exact smul_right_injective E (measureReal_convexHull_pos _ b).ne' h1

/-! ### Meshes -/

/-- **The split of a mesh.** -/
noncomputable def splitMesh (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) (p : 𝒯 × Fin (n + 2)) :
    AffineBasis (Fin (n + 2)) ℝ V :=
  splitBasis (b p.1) p.2

variable {b} in
theorem centroid_notMem_range : univ.centroid ℝ b ∉ Set.range b := by
  rintro ⟨k, hk⟩
  obtain ⟨i, hi⟩ := exists_ne k
  have h1 := coord_centroid b i
  rw [← hk, b.coord_apply_ne hi] at h1
  exact (by positivity : ((n : ℝ) + 2)⁻¹ ≠ 0) h1.symm

variable {b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V} {K L : 𝒯} {i j l m : Fin (n + 2)}

theorem meshFace_splitMesh_self (K : 𝒯) (i : Fin (n + 2)) :
    meshFace (splitMesh b) (K, i) i = meshFace b K i :=
  range_splitBasis_self (b K) i

/-- The faces inside a simplex contain the barycentre. -/
theorem meshFace_splitMesh_of_ne (h : j ≠ i) :
    meshFace (splitMesh b) (K, i) j = insert (univ.centroid ℝ (b K)) (b K '' {i, j}ᶜ) := by
  ext x
  constructor
  · rintro ⟨k, rfl⟩
    rcases eq_or_ne (j.succAbove k) i with hk | hk
    · exact Or.inl ((congrArg _ hk).trans (splitBasis_self (b K) i))
    · exact Or.inr ⟨_, by simp [hk, Fin.succAbove_ne], (splitBasis_of_ne (b K) hk).symm⟩
  · rintro (rfl | ⟨k, hk, rfl⟩)
    · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq h.symm
      exact ⟨k, (congrArg _ hk).trans (splitBasis_self (b K) i)⟩
    · simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hk
      obtain ⟨k', hk'⟩ := Fin.exists_succAbove_eq hk.2
      exact ⟨k', (congrArg _ hk').trans (splitBasis_of_ne (b K) hk.1)⟩

/-- **The common faces** of two simplices of the split: a face of the mesh, or a face inside one
simplex of the mesh. -/
theorem meshFace_splitMesh_eq
    (hz : ∀ K L, K ≠ L → univ.centroid ℝ (b K) ∉ convexHull ℝ (Set.range (b L)))
    (hne : ((K, i), j) ≠ ((L, l), m))
    (h : meshFace (splitMesh b) (K, i) j = meshFace (splitMesh b) (L, l) m) :
    (j = i ∧ m = l ∧ meshFace b K i = meshFace b L l ∧ (K, i) ≠ (L, l)) ∨
      (j ≠ i ∧ L = K ∧ l = j ∧ m = i) := by
  have hz' : ∀ K L, univ.centroid ℝ (b K) ∉ Set.range (b L) := fun K L h => by
    rcases eq_or_ne K L with rfl | hKL
    · exact centroid_notMem_range h
    · exact hz K L hKL (subset_convexHull ℝ _ h)
  have hf : ∀ K i, meshFace b K i ⊆ Set.range (b K) := fun K i => Set.range_comp_subset_range _ _
  rcases eq_or_ne j i with rfl | hj <;> rcases eq_or_ne m l with rfl | hm
  · refine Or.inl ⟨rfl, rfl, ?_, fun h' => hne ?_⟩
    · rwa [meshFace_splitMesh_self, meshFace_splitMesh_self] at h
    · rw [Prod.ext_iff] at h'
      obtain ⟨rfl, rfl⟩ := h'
      rfl
  · rw [meshFace_splitMesh_self, meshFace_splitMesh_of_ne hm] at h
    exact (hz' L K (hf K j (h ▸ Set.mem_insert _ _))).elim
  · rw [meshFace_splitMesh_self, meshFace_splitMesh_of_ne hj] at h
    exact (hz' K L (hf L m (h ▸ Set.mem_insert _ _))).elim
  · rw [meshFace_splitMesh_of_ne hj, meshFace_splitMesh_of_ne hm] at h
    have h1 : L = K := by
      by_contra hLK
      rcases h ▸ Set.mem_insert (univ.centroid ℝ (b L)) (b L '' {l, m}ᶜ) with h2 | ⟨k, -, h2⟩
      · refine hz L K hLK ?_
        rw [h2]
        exact interior_subset (b K).centroid_mem_interior_convexHull
      · exact hz' L K ⟨k, h2⟩
    subst h1
    have h2 : ∀ s : Set (Fin (n + 2)), univ.centroid ℝ (b L) ∉ b L '' s := fun s h' =>
      centroid_notMem_range (Set.image_subset_range _ _ h')
    have h3 : b L '' {i, j}ᶜ = b L '' {l, m}ᶜ := by
      rw [← Set.insert_sdiff_self_of_notMem (h2 {i, j}ᶜ), h, Set.insert_sdiff_self_of_notMem (h2 _)]
    have h4 := compl_injective ((b L).ind.injective.image_injective h3)
    rcases Set.pair_eq_pair_iff.1 h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (hne rfl).elim
    · exact Or.inr ⟨hj, rfl, rfl, rfl⟩

/-- **The split of a conforming mesh is conforming**, with the same boundary. The barycentre of a
simplex is not in other simplices. -/
theorem IsConformingMesh.split {𝓑 : Set (Set V)} (hb : IsConformingMesh b 𝓑)
    (hz : ∀ K L, K ≠ L → univ.centroid ℝ (b K) ∉ convexHull ℝ (Set.range (b L))) :
    IsConformingMesh (splitMesh b) 𝓑 where
  existsUnique := by
    rintro ⟨K, i⟩ j hj
    rcases eq_or_ne j i with rfl | hji
    · rw [meshFace_splitMesh_self] at hj
      obtain ⟨⟨L, l⟩, ⟨hne, hf⟩, hu⟩ := hb.existsUnique K j hj
      refine ⟨((L, l), l), ⟨fun h => hne (congrArg Prod.fst h), ?_⟩, ?_⟩
      · rw [meshFace_splitMesh_self, meshFace_splitMesh_self, hf]
      · rintro ⟨⟨M, m⟩, m'⟩ ⟨hne', hf'⟩
        rcases meshFace_splitMesh_eq hz hne'.symm hf'.symm with ⟨-, rfl, h1, h2⟩ | ⟨h1, -⟩
        · exact congrArg (fun q => (q, q.2)) (hu (M, m') ⟨h2.symm, h1.symm⟩)
        · exact (h1 rfl).elim
    · refine ⟨((K, j), i), ⟨fun h => hji (congrArg (fun p => p.1.2) h), ?_⟩, ?_⟩
      · rw [meshFace_splitMesh_of_ne hji, meshFace_splitMesh_of_ne hji.symm, Set.pair_comm]
      · rintro ⟨⟨M, m⟩, m'⟩ ⟨hne', hf'⟩
        rcases meshFace_splitMesh_eq hz hne'.symm hf'.symm with ⟨h1, -⟩ | ⟨-, rfl, rfl, rfl⟩
        · exact (hji h1).elim
        · rfl
  opposite := by
    rintro ⟨K, i⟩ ⟨L, l⟩ j m hne h
    rcases meshFace_splitMesh_eq hz hne h with ⟨rfl, rfl, h1, h2⟩ | ⟨h1, rfl, rfl, rfl⟩
    · have h3 := hb.opposite K L j m h2 h1
      change (splitBasis (b K) j).coord j (splitBasis (b L) m m) < 0
      rw [coord_splitBasis_self, splitBasis_self, affine_apply_eq_sum (b L),
        sum_eq_single m (fun k _ hk => ?_) (by simp), coord_centroid]
      · exact mul_neg_of_pos_of_neg (by positivity) (mul_neg_of_pos_of_neg (by positivity) h3)
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hk
        have h4 : b L (m.succAbove k) ∈ meshFace b K j := h1 ▸ ⟨k, rfl⟩
        rw [coord_eq_zero_of_mem_meshFace (K := K) (subset_convexHull ℝ _ h4), smul_zero]
    · change (splitBasis (b L) m).coord l (splitBasis (b L) l m) < 0
      rw [coord_splitBasis_of_ne _ h1, splitBasis_of_ne _ h1.symm, (b L).coord_apply_ne h1,
        (b L).coord_apply_eq]
      norm_num

end NumericalAnalysis
