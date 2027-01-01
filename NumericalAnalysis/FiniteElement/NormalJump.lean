/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FiniteElement.StressError

/-!
# The jumps of the normal component of a displacement

The displacements with continuous tangential components have jumps of the normal component. The norm
`jumpNorm` contains the strains and these jumps. The work of a stress with continuous normal-normal
component depends on a displacement only through its strain and its jumps, so it is bounded by this
norm, and it is its square for the stress that has the strain as mean value and the jumps, with a
weight, as normal-normal components.

## Main results

* `sum_mul_normalTrace`: a sum on the faces of the simplices with the jumps instead of the traces.
* `IsNormalNormal.abs_normalWork_le`: **continuity** of the work.
* `IsNormalNormal.normalWork_eq_jumpNorm_sq`: **the work of the stress of the jumps**.
* `eq_zero_of_jumpNorm_eq_zero`: **the norm is definite** for the affine displacements that are zero
  on some face. This does not need Korn's inequality.
-/

@[expose] public section

open Finset MeasureTheory
open scoped InnerProductSpace

namespace NumericalAnalysis

variable {n : ℕ} {𝒯 κ V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

/-! ### The sides of a face -/

section Sides

variable {b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V} {p q : 𝒯 × Fin (n + 2)}

/-- The gradient of the coordinate of a face: a normal vector, that points to the inside. -/
noncomputable def faceGrad (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) (p : 𝒯 × Fin (n + 2)) : V :=
  affineGrad ((b p.1).coord p.2)

theorem norm_faceGrad_pos (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) (p : 𝒯 × Fin (n + 2)) :
    0 < ‖faceGrad b p‖ := norm_pos_iff.2 (affineGrad_coord_ne_zero _ _)

variable [Fintype 𝒯]

open scoped Classical in
/-- The simplices that have a given face, with the index of the face. -/
noncomputable def faceSides (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) (p : 𝒯 × Fin (n + 2)) :
    Finset (𝒯 × Fin (n + 2)) :=
  {q | meshFace b q.1 q.2 = meshFace b p.1 p.2}

omit [FiniteDimensional ℝ V] in
theorem mem_faceSides : q ∈ faceSides b p ↔ meshFace b q.1 q.2 = meshFace b p.1 p.2 := by
  simp [faceSides]

omit [FiniteDimensional ℝ V] in
theorem self_mem_faceSides (p : 𝒯 × Fin (n + 2)) : p ∈ faceSides b p := mem_faceSides.2 rfl

omit [FiniteDimensional ℝ V] in
theorem faceSides_eq_of_mem (h : q ∈ faceSides b p) : faceSides b q = faceSides b p := by
  ext r
  rw [mem_faceSides, mem_faceSides, mem_faceSides.1 h]

omit [FiniteDimensional ℝ V] in
theorem sum_faceSides_comm (F : 𝒯 × Fin (n + 2) → 𝒯 × Fin (n + 2) → ℝ) :
    ∑ p, ∑ q ∈ faceSides b p, F p q = ∑ p, ∑ q ∈ faceSides b p, F q p :=
  sum_comm' fun p q => by simp only [mem_univ, true_and, and_true, mem_faceSides, eq_comm]

omit [FiniteDimensional ℝ V] in
/-- A face of the boundary has one side. -/
theorem faceSides_eq_singleton {𝓑 : Set (Set V)}
    (hbd : ∀ K L i j, (K, i) ≠ (L, j) → meshFace b K i = meshFace b L j → meshFace b K i ∉ 𝓑)
    (hp : meshFace b p.1 p.2 ∈ 𝓑) : faceSides b p = {p} := by
  refine eq_singleton_iff_unique_mem.2 ⟨self_mem_faceSides p, fun q hq => ?_⟩
  by_contra h
  exact hbd p.1 q.1 p.2 q.2 (Ne.symm h) (mem_faceSides.1 hq).symm hp

omit [FiniteDimensional ℝ V] in
open scoped Classical in
/-- The other faces have two sides. -/
theorem IsConformingMesh.exists_faceSides_eq {𝓑 : Set (Set V)} (hb : IsConformingMesh b 𝓑)
    (hp : meshFace b p.1 p.2 ∉ 𝓑) :
    ∃ q, q ≠ p ∧ meshFace b q.1 q.2 = meshFace b p.1 p.2 ∧ faceSides b p = {p, q} := by
  obtain ⟨q, ⟨h1, h2⟩, h3⟩ := hb.existsUnique p.1 p.2 hp
  refine ⟨q, h1, h2, ?_⟩
  ext r
  rw [mem_faceSides, mem_insert, mem_singleton]
  constructor
  · intro h
    exact or_iff_not_imp_left.2 fun hr => h3 r ⟨hr, h⟩
  · rintro (rfl | rfl)
    · rfl
    · exact h2

/-- The gradients of the coordinate on the two sides of a face are proportional. -/
theorem exists_faceGrad_eq_smul (h : q ∈ faceSides b p) :
    ∃ c : ℝ, c ≠ 0 ∧ faceGrad b q = c • faceGrad b p := by
  have h1 := affineGrad_coord_eq_of_face_eq (mem_faceSides.1 h).symm
  refine ⟨_, fun h0 => ?_, h1⟩
  exact affineGrad_coord_ne_zero _ _ (h1.trans (by rw [h0, zero_smul]))

/-- The total weight of a face. -/
noncomputable def faceWeight (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) (p : 𝒯 × Fin (n + 2)) : ℝ :=
  ∑ q ∈ faceSides b p, ‖faceGrad b q‖

theorem norm_faceGrad_le_faceWeight (p : 𝒯 × Fin (n + 2)) : ‖faceGrad b p‖ ≤ faceWeight b p :=
  single_le_sum (f := fun q => ‖faceGrad b q‖) (fun _ _ => norm_nonneg _) (self_mem_faceSides p)

theorem faceWeight_pos (p : 𝒯 × Fin (n + 2)) : 0 < faceWeight b p :=
  (norm_faceGrad_pos b p).trans_le (norm_faceGrad_le_faceWeight p)

theorem faceWeight_eq_of_mem (h : q ∈ faceSides b p) : faceWeight b q = faceWeight b p := by
  rw [faceWeight, faceSides_eq_of_mem h, faceWeight]

/-- **The area of a face** is the same from its two sides. -/
theorem volume_mul_norm_faceGrad [MeasurableSpace V] [BorelSpace V] (μ : Measure V)
    [μ.IsAddHaarMeasure] (h : q ∈ faceSides b p) :
    μ.real (convexHull ℝ (Set.range (b q.1))) * ‖faceGrad b q‖ =
      μ.real (convexHull ℝ (Set.range (b p.1))) * ‖faceGrad b p‖ := by
  have h0 := (mem_faceSides.1 h).symm
  have h1 : ‖faceGrad b q‖ = |(b q.1).coord q.2 (b p.1 p.2)| * ‖faceGrad b p‖ := by
    rw [faceGrad, affineGrad_coord_eq_of_face_eq h0, norm_smul, Real.norm_eq_abs, faceGrad]
  have h2 := congrArg abs (coord_mul_coord_of_face_eq h0)
  rw [abs_mul, abs_one] at h2
  rw [measureReal_convexHull_eq_of_face_eq μ h0, h1]
  linear_combination (μ.real (convexHull ℝ (Set.range (b p.1))) * ‖faceGrad b p‖) * h2

/-! ### The jumps -/

/-- The component of `v` along the inner normal of a face. -/
noncomputable def normalTrace (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) (v : 𝒯 → V → V)
    (p : 𝒯 × Fin (n + 2)) (x : V) : ℝ :=
  ‖faceGrad b p‖⁻¹ * ⟪faceGrad b p, v p.1 x⟫_ℝ

open scoped Classical in
/-- **The jump of the normal component**: the sum of the components along the inner normals on the
sides of a face, one on the boundary. It is zero on the faces in `𝓝`, where the displacement is
free. -/
noncomputable def normalJump (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) (𝓝 : Set (Set V))
    (v : 𝒯 → V → V) (p : 𝒯 × Fin (n + 2)) (x : V) : ℝ :=
  if meshFace b p.1 p.2 ∈ 𝓝 then 0 else ∑ q ∈ faceSides b p, normalTrace b v q x

variable {𝓝 : Set (Set V)} {v : 𝒯 → V → V}

theorem normalJump_of_mem (h : meshFace b p.1 p.2 ∈ 𝓝) (x : V) : normalJump b 𝓝 v p x = 0 := by
  classical exact ite_eq_left h

theorem normalJump_of_notMem (h : meshFace b p.1 p.2 ∉ 𝓝) (x : V) :
    normalJump b 𝓝 v p x = ∑ q ∈ faceSides b p, normalTrace b v q x := by
  classical exact ite_eq_right h

theorem normalJump_eq_of_mem (h : q ∈ faceSides b p) (x : V) :
    normalJump b 𝓝 v q x = normalJump b 𝓝 v p x := by
  by_cases hp : meshFace b p.1 p.2 ∈ 𝓝
  · rw [normalJump_of_mem hp, normalJump_of_mem (by rwa [mem_faceSides.1 h])]
  · rw [normalJump_of_notMem hp, normalJump_of_notMem (by rwa [mem_faceSides.1 h]),
      faceSides_eq_of_mem h]

theorem continuousOn_normalTrace (hv : ∀ K, ContinuousOn (v K) (convexHull ℝ (Set.range (b K))))
    (h : q ∈ faceSides b p) :
    ContinuousOn (normalTrace b v q) (convexHull ℝ (meshFace b p.1 p.2)) := by
  rw [← mem_faceSides.1 h]
  exact continuousOn_const.mul (continuousOn_const.inner (𝕜 := ℝ)
    ((hv q.1).mono (convexHull_mono (Set.range_comp_subset_range _ _))))

theorem continuousOn_normalJump (hv : ∀ K, ContinuousOn (v K) (convexHull ℝ (Set.range (b K))))
    (p : 𝒯 × Fin (n + 2)) :
    ContinuousOn (normalJump b 𝓝 v p) (convexHull ℝ (meshFace b p.1 p.2)) := by
  by_cases hp : meshFace b p.1 p.2 ∈ 𝓝
  · exact continuousOn_const.congr fun x _ => normalJump_of_mem hp x
  · exact (continuousOn_finsetSum _ fun q hq => continuousOn_normalTrace hv hq).congr
      fun x _ => normalJump_of_notMem hp x

omit [Fintype 𝒯] in
/-- On the other side of a face the inner normal is the opposite vector. -/
theorem IsConformingMesh.normalTrace_eq_neg {𝓑 : Set (Set V)} (hb : IsConformingMesh b 𝓑)
    (hne : q ≠ p) (hf : meshFace b q.1 q.2 = meshFace b p.1 p.2) (x : V) :
    normalTrace b v q x = -(‖faceGrad b p‖⁻¹ * ⟪faceGrad b p, v q.1 x⟫_ℝ) := by
  have h1 : faceGrad b q = (b q.1).coord q.2 (b p.1 p.2) • faceGrad b p :=
    affineGrad_coord_eq_of_face_eq hf.symm
  have h2 : (b q.1).coord q.2 (b p.1 p.2) < 0 := hb.opposite q.1 p.1 q.2 p.2 hne hf
  have h3 := (norm_faceGrad_pos b p).ne'
  have h4 := h2.ne
  rw [normalTrace, h1, norm_smul, real_inner_smul_left, Real.norm_eq_abs, abs_of_neg h2]
  field_simp

/-- **A continuous displacement has no jumps**, if it is zero on the other faces. -/
theorem IsDisplacement.normalJump_eq_zero {𝓓 : Set (Set V)} {v' : 𝒯 → V → V →L[ℝ] V}
    (hv : IsDisplacement b 𝓓 v v') (hb : IsConformingMesh b (𝓓 ∪ 𝓝)) {x : V}
    (hx : x ∈ convexHull ℝ (meshFace b p.1 p.2)) : normalJump b 𝓝 v p x = 0 := by
  classical
  by_cases hN : meshFace b p.1 p.2 ∈ 𝓝
  · exact normalJump_of_mem hN x
  rw [normalJump_of_notMem hN]
  by_cases hD : meshFace b p.1 p.2 ∈ 𝓓
  · refine sum_eq_zero fun q hq => ?_
    have h1 := mem_faceSides.1 hq
    rw [normalTrace, hv.trace_eq_zero q.1 q.2 (h1 ▸ hD) x (h1 ▸ hx), inner_zero_right, mul_zero]
  · obtain ⟨q, hq, hf, hs⟩ := hb.exists_faceSides_eq (p := p) fun h => h.elim hD hN
    rw [hs, sum_pair hq.symm, hb.normalTrace_eq_neg hq hf, normalTrace,
      hv.trace_eq p.1 q.1 p.2 q.2 hf.symm x hx, add_neg_cancel]

theorem normalJump_sub (v w : 𝒯 → V → V) (p : 𝒯 × Fin (n + 2)) (x : V) :
    normalJump b 𝓝 (v - w) p x = normalJump b 𝓝 v p x - normalJump b 𝓝 w p x := by
  by_cases hN : meshFace b p.1 p.2 ∈ 𝓝
  · rw [normalJump_of_mem hN, normalJump_of_mem hN, normalJump_of_mem hN, sub_zero]
  · rw [normalJump_of_notMem hN, normalJump_of_notMem hN, normalJump_of_notMem hN,
      ← sum_sub_distrib]
    refine sum_congr rfl fun q _ => ?_
    rw [normalTrace, normalTrace, normalTrace, ← mul_sub, ← inner_sub_right]
    rfl

/-- **The jumps instead of the traces**: in a sum on all the faces of all the simplices, with a
factor `s` that is the same on the two sides and zero on the faces in `𝓝`, each trace can be
replaced by a part of the jump. -/
theorem sum_mul_normalTrace [MeasurableSpace V] [BorelSpace V] (μ : Measure V)
    [μ.IsAddHaarMeasure] {s : 𝒯 × Fin (n + 2) → V → ℝ}
    (hv : ∀ K, ContinuousOn (v K) (convexHull ℝ (Set.range (b K))))
    (hs : ∀ p, ContinuousOn (s p) (convexHull ℝ (meshFace b p.1 p.2)))
    (hsym : ∀ p, ∀ q ∈ faceSides b p, ∀ x ∈ convexHull ℝ (meshFace b p.1 p.2), s q x = s p x)
    (h0 : ∀ p, meshFace b p.1 p.2 ∈ 𝓝 → ∀ x ∈ convexHull ℝ (meshFace b p.1 p.2), s p x = 0) :
    ∑ p, μ.real (convexHull ℝ (Set.range (b p.1))) * ‖faceGrad b p‖ *
        simplexAverage (b p.1 ∘ p.2.succAbove) (fun x => s p x * normalTrace b v p x) =
      ∑ p, μ.real (convexHull ℝ (Set.range (b p.1))) * ‖faceGrad b p‖ *
        (‖faceGrad b p‖ / faceWeight b p * simplexAverage (b p.1 ∘ p.2.succAbove)
          fun x => s p x * normalJump b 𝓝 v p x) := by
  set W : 𝒯 × Fin (n + 2) → ℝ := fun p =>
    μ.real (convexHull ℝ (Set.range (b p.1))) * ‖faceGrad b p‖
  have h1 : ∀ p, simplexAverage (b p.1 ∘ p.2.succAbove) (fun x => s p x * normalJump b 𝓝 v p x) =
      ∑ q ∈ faceSides b p,
        simplexAverage (b p.1 ∘ p.2.succAbove) fun x => s p x * normalTrace b v q x := fun p => by
    refine Eq.trans (simplexAverage_congr fun x hx => ?_) (simplexAverage_sum _
      (f := fun q x => s p x * normalTrace b v q x)
      fun q hq => (hs p).mul (continuousOn_normalTrace hv hq))
    rw [← mul_sum]
    by_cases hp : meshFace b p.1 p.2 ∈ 𝓝
    · rw [h0 p hp x hx, zero_mul, zero_mul]
    · rw [normalJump_of_notMem hp]
  have h2 : ∀ p, ∀ q ∈ faceSides b p, W q * (‖faceGrad b q‖ / faceWeight b q *
      simplexAverage (b q.1 ∘ q.2.succAbove) fun x => s q x * normalTrace b v p x) =
      W p * simplexAverage (b p.1 ∘ p.2.succAbove) (fun x => s p x * normalTrace b v p x) *
        (‖faceGrad b q‖ / faceWeight b p) := fun p q hq => by
    have h3 := mem_faceSides.1 hq
    rw [show W q = W p from volume_mul_norm_faceGrad μ hq, faceWeight_eq_of_mem hq,
      simplexAverage_eq_of_range_eq ((b q.1).ind.injective.comp Fin.succAbove_right_injective)
        ((b p.1).ind.injective.comp Fin.succAbove_right_injective) h3,
      simplexAverage_congr fun x hx => by rw [hsym p q hq x hx]]
    ring
  simp only [h1, mul_sum]
  rw [sum_faceSides_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_congr rfl (h2 p), ← mul_sum, ← sum_div]
  exact (mul_one _).symm.trans (congrArg _ (div_self (faceWeight_pos p).ne').symm)

end Sides

/-! ### The work of a stress on a displacement with jumps -/

section Work

variable [Fintype κ] [Fintype 𝒯] {b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V}
  {o : OrthonormalBasis κ ℝ V} {𝓓 𝓝 : Set (Set V)} {S : 𝒯 → V → V →L[ℝ] V} {v : 𝒯 → V → V}
  {v' : 𝒯 → V → V →L[ℝ] V} {p q : 𝒯 × Fin (n + 2)} {x : V}

/-- The normal-normal component of a stress on a face, for the unit normal. -/
noncomputable def normalNormal (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) (S : 𝒯 → V → V →L[ℝ] V)
    (p : 𝒯 × Fin (n + 2)) (x : V) : ℝ :=
  (‖faceGrad b p‖ ^ 2)⁻¹ * ⟪faceGrad b p, S p.1 x (faceGrad b p)⟫_ℝ

omit [Fintype κ] in
theorem IsNormalNormal.normalNormal_eq (hS : IsNormalNormal b 𝓝 S) (hq : q ∈ faceSides b p)
    (hx : x ∈ convexHull ℝ (meshFace b p.1 p.2)) :
    normalNormal b S q x = normalNormal b S p x := by
  obtain ⟨c, hc, h1⟩ := exists_faceGrad_eq_smul hq
  have h2 : ⟪faceGrad b p, S p.1 x (faceGrad b p)⟫_ℝ = ⟪faceGrad b p, S q.1 x (faceGrad b p)⟫_ℝ :=
    hS.normal p.1 q.1 p.2 q.2 (mem_faceSides.1 hq).symm x hx
  have h3 := (norm_faceGrad_pos b p).ne'
  rw [normalNormal, normalNormal, h1, h2, map_smul, real_inner_smul_left, real_inner_smul_right,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  field_simp

omit [Fintype κ] [Fintype 𝒯] in
theorem IsNormalNormal.normalNormal_eq_zero (hS : IsNormalNormal b 𝓝 S)
    (hp : meshFace b p.1 p.2 ∈ 𝓝) (hx : x ∈ convexHull ℝ (meshFace b p.1 p.2)) :
    normalNormal b S p x = 0 :=
  mul_eq_zero_of_right _ (hS.normal_eq_zero p.1 p.2 hp x hx)

omit [Fintype κ] [Fintype 𝒯] in
theorem continuousOn_normalNormal
    (hS : ∀ K, ContinuousOn (S K) (convexHull ℝ (Set.range (b K)))) (p : 𝒯 × Fin (n + 2)) :
    ContinuousOn (normalNormal b S p) (convexHull ℝ (meshFace b p.1 p.2)) :=
  continuousOn_const.mul (continuousOn_const.inner (𝕜 := ℝ) (((hS p.1).mono
    (convexHull_mono (Set.range_comp_subset_range _ _))).clm_apply continuousOn_const))

variable [MeasurableSpace V] (μ : Measure V)

/-- The norm of a function on the faces of the simplices, with the volumes as weights. -/
noncomputable def faceNorm (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V)
    (f : 𝒯 × Fin (n + 2) → V → ℝ) : ℝ :=
  √(∑ p, μ.real (convexHull ℝ (Set.range (b p.1))) * ((n + 1) *
    simplexAverage (b p.1 ∘ p.2.succAbove) fun x => f p x ^ 2))

/-- **The norm of the displacements with jumps**: the strains, and the jumps with the weight `‖g‖`,
that is one over the height of the simplex on the face. -/
noncomputable def jumpNorm (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) (o : OrthonormalBasis κ ℝ V)
    (𝓝 : Set (Set V)) (v : 𝒯 → V → V) (v' : 𝒯 → V → V →L[ℝ] V) : ℝ :=
  √(strainNorm μ b o v' ^ 2 +
    faceNorm μ b (fun p x => ‖faceGrad b p‖ * normalJump b 𝓝 v p x) ^ 2)

/-- The norm of the stresses for which the work is continuous. -/
noncomputable def normalStressNorm (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V)
    (o : OrthonormalBasis κ ℝ V) (S : 𝒯 → V → V →L[ℝ] V) : ℝ :=
  √(gradNorm μ b o S ^ 2 + faceNorm μ b (normalNormal b S) ^ 2)

variable {μ}

omit [Fintype κ] [FiniteDimensional ℝ V] in
theorem faceNorm_sq (f : 𝒯 × Fin (n + 2) → V → ℝ) :
    faceNorm μ b f ^ 2 = ∑ p, μ.real (convexHull ℝ (Set.range (b p.1))) * ((n + 1) *
      simplexAverage (b p.1 ∘ p.2.succAbove) fun x => f p x ^ 2) :=
  Real.sq_sqrt (sum_nonneg fun p _ => mul_nonneg measureReal_nonneg (mul_nonneg (by positivity)
    (smul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _))))

theorem jumpNorm_sq (v : 𝒯 → V → V) (v' : 𝒯 → V → V →L[ℝ] V) :
    jumpNorm μ b o 𝓝 v v' ^ 2 = strainNorm μ b o v' ^ 2 +
      faceNorm μ b (fun p x => ‖faceGrad b p‖ * normalJump b 𝓝 v p x) ^ 2 :=
  Real.sq_sqrt (by positivity)

omit [Fintype κ] [FiniteDimensional ℝ V] in
/-- The inequality of Cauchy and Schwarz on the faces. -/
theorem sum_abs_simplexAverage_mul_le {f g : 𝒯 × Fin (n + 2) → V → ℝ}
    (hf : ∀ p, ContinuousOn (f p) (convexHull ℝ (meshFace b p.1 p.2)))
    (hg : ∀ p, ContinuousOn (g p) (convexHull ℝ (meshFace b p.1 p.2))) :
    ∑ p, μ.real (convexHull ℝ (Set.range (b p.1))) * ((n + 1) *
      |simplexAverage (b p.1 ∘ p.2.succAbove) fun x => f p x * g p x|) ≤
        faceNorm μ b f * faceNorm μ b g := by
  have h0 : ∀ (f : 𝒯 × Fin (n + 2) → V → ℝ) p, 0 ≤ μ.real (convexHull ℝ (Set.range (b p.1))) *
      ((n + 1) * simplexAverage (b p.1 ∘ p.2.succAbove) fun x => f p x ^ 2) := fun f p =>
    mul_nonneg measureReal_nonneg (mul_nonneg (by positivity)
      (smul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)))
  have h1 := Real.sum_mul_le_sqrt_mul_sqrt univ
    (fun p => √(μ.real (convexHull ℝ (Set.range (b p.1))) * ((n + 1) *
      simplexAverage (b p.1 ∘ p.2.succAbove) fun x => f p x ^ 2)))
    fun p => √(μ.real (convexHull ℝ (Set.range (b p.1))) * ((n + 1) *
      simplexAverage (b p.1 ∘ p.2.succAbove) fun x => g p x ^ 2))
  simp only [Real.sq_sqrt (h0 _ _)] at h1
  refine le_trans (sum_le_sum fun p _ => ?_) h1
  rw [← Real.sqrt_mul (h0 f p)]
  refine Real.le_sqrt_of_sq_le ?_
  have h2 := simplexAverage_mul_sq_le (hf p) (hg p)
  have h3 : 0 ≤ (μ.real (convexHull ℝ (Set.range (b p.1))) * ((n : ℝ) + 1)) ^ 2 := sq_nonneg _
  rw [← mul_assoc, mul_pow, sq_abs]
  exact (mul_le_mul_of_nonneg_left h2 h3).trans_eq (by ring)

variable [BorelSpace V] [μ.IsAddHaarMeasure]

/-- **The work with the jumps** of the displacement. -/
theorem IsNormalNormal.normalWork_eq_jumps (hS : IsNormalNormal b 𝓝 S)
    (hSc : ∀ K, ContinuousOn (S K) (convexHull ℝ (Set.range (b K))))
    (hv : ∀ K, ContinuousOn (v K) (convexHull ℝ (Set.range (b K)))) :
    normalWork μ b o S v v' =
      ∑ K, μ.real (convexHull ℝ (Set.range (b K))) * simplexAverage (b K)
        (fun x => frob o (S K x) (v' K x)) +
      ∑ p, μ.real (convexHull ℝ (Set.range (b p.1))) * ((n + 1) *
        (‖faceGrad b p‖ / faceWeight b p * simplexAverage (b p.1 ∘ p.2.succAbove)
          fun x => normalNormal b S p x * (‖faceGrad b p‖ * normalJump b 𝓝 v p x))) := by
  have h1 := sum_mul_normalTrace μ hv (continuousOn_normalNormal hSc)
    (fun p q hq x hx => hS.normalNormal_eq hq hx) fun p hp x hx => hS.normalNormal_eq_zero hp hx
  have h2 := congrArg (((n : ℝ) + 1) * ·) h1
  simp only [mul_sum] at h2
  simp only [normalWork, mul_add, sum_add_distrib]
  refine congrArg (_ + ·) (Eq.trans ?_ (h2.trans (sum_congr rfl fun p _ => ?_)))
  · rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun K _ => ?_
    rw [mul_left_comm, mul_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_assoc (μ.real _), ← smul_eq_mul ‖_‖, ← simplexAverage_smul]
    refine congrArg _ (congrArg _ (simplexAverage_congr fun x _ => ?_))
    have h3 := (norm_faceGrad_pos b (K, i)).ne'
    simp only [normalNormal, normalTrace, smul_eq_mul]
    change (‖faceGrad b (K, i)‖ ^ 2)⁻¹ * (⟪faceGrad b (K, i), S K x (faceGrad b (K, i))⟫_ℝ *
      ⟪faceGrad b (K, i), v K x⟫_ℝ) = _
    field_simp
  · have h3 : simplexAverage (b p.1 ∘ p.2.succAbove) (fun x => normalNormal b S p x *
        (‖faceGrad b p‖ * normalJump b 𝓝 v p x)) = ‖faceGrad b p‖ *
          simplexAverage (b p.1 ∘ p.2.succAbove) fun x =>
            normalNormal b S p x * normalJump b 𝓝 v p x := by
      rw [← smul_eq_mul, ← simplexAverage_smul]
      exact simplexAverage_congr fun x _ => by rw [smul_eq_mul]; ring
    rw [h3]
    ring

/-- **The work is continuous**, for the symmetric stresses. -/
theorem IsNormalNormal.abs_normalWork_le (hS : IsNormalNormal b 𝓝 S)
    (hSs : ∀ K, ∀ x ∈ convexHull ℝ (Set.range (b K)),
      ContinuousLinearMap.adjoint (S K x) = S K x)
    (hSc : ∀ K, ContinuousOn (S K) (convexHull ℝ (Set.range (b K))))
    (hv : ∀ K, ContinuousOn (v K) (convexHull ℝ (Set.range (b K))))
    (hv' : ∀ K, ContinuousOn (v' K) (convexHull ℝ (Set.range (b K)))) :
    |normalWork μ b o S v v'| ≤ normalStressNorm μ b o S * jumpNorm μ b o 𝓝 v v' := by
  have h1 : |∑ K, μ.real (convexHull ℝ (Set.range (b K))) * simplexAverage (b K)
      (fun x => frob o (S K x) (v' K x))| ≤ gradNorm μ b o S * strainNorm μ b o v' := by
    have h2 := abs_real_inner_le_norm (gradOp μ b o 1 ⟨S, hSc⟩) (gradOp μ b o 1
      ⟨fun K x => symPart (v' K x), fun K => (symPartL V).continuous.comp_continuousOn (hv' K)⟩)
    rw [norm_gradOp zero_le_one, norm_gradOp zero_le_one, Real.sqrt_one, one_mul, one_mul,
      BrokenL2.inner_def] at h2
    refine (congrArg abs (sum_congr rfl fun K _ => congrArg _
      (simplexAverage_congr fun x hx => ?_))).trans_le h2
    refine Eq.trans ?_ (inner_gradL_one (o := o) (S K x) (symPart (v' K x))).symm
    exact frob_of_symm o _ _ (hSs K x hx)
  have hJ := fun p => (continuousOn_const (c := ‖faceGrad b p‖)).mul
    (continuousOn_normalJump (𝓝 := 𝓝) hv p)
  have h2 := sum_abs_simplexAverage_mul_le (μ := μ) (continuousOn_normalNormal hSc) hJ
  rw [hS.normalWork_eq_jumps hSc hv]
  refine (abs_add_le _ _).trans ((add_le_add h1 (((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun p _ => ?_)).trans h2)).trans (mul_add_mul_le_sqrt_mul_sqrt _ _ _ _))
  rw [abs_mul, abs_of_nonneg measureReal_nonneg, abs_mul, abs_of_nonneg (by positivity : 0 ≤
    (n : ℝ) + 1), abs_mul, abs_of_nonneg (div_nonneg (norm_nonneg _) (faceWeight_pos p).le)]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
    measureReal_nonneg
  exact mul_le_of_le_one_left (abs_nonneg _) ((div_le_one (faceWeight_pos p)).2
    (norm_faceGrad_le_faceWeight p))

/-- **The stress of the jumps**: if the normal-normal components are the jumps, with the weight of
the face, and the mean values are the strains, the work is the square of the norm. -/
theorem IsNormalNormal.normalWork_eq_jumpNorm_sq (hS : IsNormalNormal b 𝓝 S)
    (hSc : ∀ K, ContinuousOn (S K) (convexHull ℝ (Set.range (b K))))
    (hv : ∀ K, ContinuousOn (v K) (convexHull ℝ (Set.range (b K))))
    (hj : ∀ p, ∀ x ∈ convexHull ℝ (meshFace b p.1 p.2),
      normalNormal b S p x = faceWeight b p * normalJump b 𝓝 v p x)
    (hm : ∀ K, simplexAverage (b K) (fun x => frob o (S K x) (v' K x)) =
      simplexAverage (b K) fun x => frob o (symPart (v' K x)) (symPart (v' K x))) :
    normalWork μ b o S v v' = jumpNorm μ b o 𝓝 v v' ^ 2 := by
  rw [hS.normalWork_eq_jumps hSc hv, jumpNorm_sq, strainNorm, gradNorm_sq, faceNorm_sq]
  refine congrArg₂ (· + ·) (sum_congr rfl fun K _ => ?_) (sum_congr rfl fun p _ => ?_)
  · rw [hm K]
    simp only [frob_self]
  · refine congrArg _ (congrArg _ ?_)
    rw [← smul_eq_mul, ← simplexAverage_smul]
    refine simplexAverage_congr fun x hx => ?_
    have h1 := (faceWeight_pos (b := b) p).ne'
    rw [hj p x hx, smul_eq_mul]
    field_simp

/-! ### The norm is definite -/

omit [Fintype κ] [Fintype 𝒯] [MeasurableSpace V] [BorelSpace V] in
/-- An affine map with skew-symmetric linear part is zero if it is zero on a face. -/
theorem affine_eq_zero_of_skew (b : AffineBasis (Fin (n + 2)) ℝ V) {i : Fin (n + 2)}
    {f : V →ᵃ[ℝ] V} (hf : ∀ w, ⟪f.linear w, w⟫_ℝ = 0) (h0 : ∀ a ≠ i, f (b a) = 0) : f = 0 := by
  set g := affineGrad (b.coord i)
  set c := f (b i)
  have h1 : ∀ w, ⟪g, w⟫_ℝ * ⟪c, w⟫_ℝ = 0 := fun w => by
    rw [inner_affineGrad, ← real_inner_smul_left, ← linear_eq_of_eq_zero_on_face b h0, hf]
  have hg : ⟪g, g⟫_ℝ ≠ 0 := inner_self_ne_zero.2 (affineGrad_coord_ne_zero b i)
  have h2 : ⟪c, g⟫_ℝ = 0 := (mul_eq_zero.1 (h1 g)).resolve_left hg
  have h3 := h1 (g + c)
  rw [inner_add_right, inner_add_right, h2, real_inner_comm c g, h2, add_zero, zero_add] at h3
  have hc : c = 0 := inner_self_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left hg)
  refine affine_ext b fun a => ?_
  rcases eq_or_ne a i with rfl | h
  · exact hc
  · exact h0 a h

omit [BorelSpace V] in
/-- **The norm is definite**: an affine displacement with continuous tangential components is zero
if its strain and its jumps are zero, and from each simplex one can go to a face of `𝓓` through the
common faces. -/
theorem eq_zero_of_jumpNorm_eq_zero {v : 𝒯 → V →ᵃ[ℝ] V} (hb : IsConformingMesh b (𝓓 ∪ 𝓝))
    (hbd : ∀ K L i j, (K, i) ≠ (L, j) → meshFace b K i = meshFace b L j →
      meshFace b K i ∉ 𝓓 ∪ 𝓝)
    (h𝓓 : ∀ K, ∃ L i, meshFace b L i ∈ 𝓓 \ 𝓝 ∧ (faceGraph b).Reachable K L)
    (hv : IsTangential b 𝓓 (fun K => v K) fun K _ => (v K).linear.toContinuousLinearMap)
    (h : jumpNorm μ b o 𝓝 (fun K => v K) (fun K _ => (v K).linear.toContinuousLinearMap) = 0) :
    v = 0 := by
  classical
  have hvc : ∀ K, ContinuousOn (v K) (convexHull ℝ (Set.range (b K))) := fun K =>
    (v K).continuous_of_finiteDimensional.continuousOn
  have h1 := jumpNorm_sq (μ := μ) (o := o) (b := b) (𝓝 := 𝓝) (fun K => v K)
    fun K _ => (v K).linear.toContinuousLinearMap
  rw [h, zero_pow two_ne_zero, eq_comm,
    add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)] at h1
  -- the linear parts are skew-symmetric
  have hskew : ∀ K w, ⟪(v K).linear w, w⟫_ℝ = 0 := fun K w => by
    have h2 := norm_gradOp (μ := μ) (b := b) (o := o) zero_le_one
      ⟨fun K _ => symPart (v K).linear.toContinuousLinearMap, fun _ => continuousOn_const⟩
    have h3 : gradNorm μ b o (fun K _ => symPart (v K).linear.toContinuousLinearMap) = 0 :=
      pow_eq_zero_iff two_ne_zero |>.1 h1.1
    rw [h3, mul_zero] at h2
    have h4 := eq_zero_of_gradL_eq_zero (o := o) (BrokenL2.eq_zero_of_norm_eq_zero
      (fun K => measureReal_convexHull_pos μ (b K)) h2 K (subset_convexHull ℝ _ ⟨0, rfl⟩))
    have h5 := congrArg (fun A : V →L[ℝ] V => ⟪A w, w⟫_ℝ) h4
    simp only [symPart, _root_.smul_apply, _root_.add_apply, _root_.zero_apply, inner_zero_left,
      real_inner_smul_left, inner_add_left, ContinuousLinearMap.adjoint_inner_left] at h5
    rw [real_inner_comm _ w] at h5
    have h6 : ⟪(v K).linear.toContinuousLinearMap w, w⟫_ℝ = 0 := by linarith
    exact h6
  -- there are no jumps
  have hJ : ∀ p, ∀ x ∈ convexHull ℝ (meshFace b p.1 p.2),
      normalJump b 𝓝 (fun K => v K) p x = 0 := fun p x hx => by
    have h2 := (faceNorm_sq _).symm.trans h1.2
    have h3 := (sum_eq_zero_iff_of_nonneg fun p _ => mul_nonneg measureReal_nonneg
      (mul_nonneg (by positivity) (smul_nonneg (by positivity)
        (integral_nonneg fun _ => sq_nonneg _)))).1 h2 p (mem_univ p)
    have h4 := ((mul_eq_zero.1 h3).resolve_left (measureReal_convexHull_pos μ (b p.1)).ne')
    have h5 := (mul_eq_zero.1 h4).resolve_left (by positivity)
    have h6 := eq_zero_of_simplexAverage_eq_zero ((continuousOn_const.mul
      (continuousOn_normalJump hvc p)).pow 2) (fun _ _ => sq_nonneg _) h5 hx
    exact (mul_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h6)).resolve_left
      (norm_faceGrad_pos b p).ne'
  have hvert : ∀ K (i a : Fin (n + 2)), a ≠ i → b K a ∈ convexHull ℝ (meshFace b K i) :=
    fun K i a ha => by
      obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq ha
      exact subset_convexHull ℝ _ ⟨l, rfl⟩
  -- the neighbours have the same displacement
  have hadj : ∀ K L, (faceGraph b).Adj K L → v K = v L := fun K L ⟨hKL, i, j, hf⟩ => by
    have hne : (K, i) ≠ (L, j) := fun h => hKL (Prod.mk.inj h).1
    have hp := hbd K L i j hne hf
    obtain ⟨q, hq, -, hs⟩ := hb.exists_faceSides_eq (p := (K, i)) hp
    have hqL : q = (L, j) := by
      have h2 : (L, j) ∈ faceSides b (K, i) := mem_faceSides.2 hf.symm
      rw [hs, mem_insert, mem_singleton] at h2
      exact (h2.resolve_left hne.symm).symm
    subst hqL
    refine sub_eq_zero.1 (affine_eq_zero_of_skew (b K) (i := i) (fun w => ?_) fun a ha => ?_)
    · rw [AffineMap.sub_linear, LinearMap.sub_apply, inner_sub_left, hskew, hskew, sub_zero]
    · have hx := hvert K i a ha
      have h2 := hJ (K, i) _ hx
      rw [normalJump_of_notMem fun h => hp (Or.inr h), hs, sum_pair hne] at h2
      rw [hb.normalTrace_eq_neg hne.symm hf.symm, normalTrace, ← sub_eq_add_neg, ← mul_sub,
        ← inner_sub_right] at h2
      have h4 : ⟪faceGrad b (K, i), v K (b K a) - v L (b K a)⟫_ℝ = 0 :=
        (mul_eq_zero.1 h2).resolve_left (inv_ne_zero (norm_faceGrad_pos b (K, i)).ne')
      have h5 := hv.trace_eq K L i j hf _ hx (v K (b K a) - v L (b K a))
        ((inner_affineGrad _ _).symm.trans h4)
      exact inner_self_eq_zero.1 ((inner_sub_left _ _ _).trans (sub_eq_zero.2 h5))
  have hreach : ∀ K L, (faceGraph b).Reachable K L → v K = v L := fun K L h => by
    obtain ⟨w⟩ := h
    induction w with
    | nil => rfl
    | cons h _ ih => exact (hadj _ _ h).trans ih
  refine funext fun K => ?_
  obtain ⟨L, i, ⟨hi, hi'⟩, hKL⟩ := h𝓓 K
  rw [hreach K L hKL]
  refine affine_eq_zero_of_skew (b L) (i := i) (hskew L) fun a ha => ?_
  have hx := hvert L i a ha
  have h2 := hJ (L, i) _ hx
  rw [normalJump_of_notMem hi', faceSides_eq_singleton hbd (Or.inl hi), sum_singleton] at h2
  have h3 : ⟪faceGrad b (L, i), v L (b L a)⟫_ℝ = 0 :=
    (mul_eq_zero.1 h2).resolve_left (inv_ne_zero (norm_faceGrad_pos b (L, i)).ne')
  exact inner_self_eq_zero.1 (hv.trace_eq_zero L i hi _ hx _
    ((inner_affineGrad _ _).symm.trans h3))

end Work

end NumericalAnalysis
