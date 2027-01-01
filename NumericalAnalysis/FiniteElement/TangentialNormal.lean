/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FiniteElement.NormalJump
public import NumericalAnalysis.FiniteElement.NormalNormal

/-!
# Stability of the elements with continuous normal-normal stresses

The stresses are symmetric and affine on each simplex, with continuous normal-normal component. For
every piecewise affine displacement there is a stress with the strain as mean value and the jumps
as normal-normal components: its work is the square of the norm of the displacement, and its norm is
bounded with a constant that depends only on the shape of the simplices. This is the inf-sup
condition of the element of Pechstein and Schöberl.

## Main results

* `faceWeight_le`: the weight of a face against the height of one of its two simplices.
* `exists_stress_of_local`: a stress on the mesh from the ones on the simplices.
* `exists_normalStress_of_jumps`: **the inf-sup condition**, with explicit constant.
-/

@[expose] public section

open Finset MeasureTheory
open scoped InnerProductSpace

namespace NumericalAnalysis

variable {n : ℕ} {𝒯 κ V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Fintype κ] {o : OrthonormalBasis κ ℝ V} {𝓑 𝓝 : Set (Set V)}

/-! ### The spaces -/

/-- **The stresses**: symmetric, affine on each simplex, with continuous normal-normal component,
zero on the faces in `𝓝`. -/
def normalStressSpace (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) (𝓝 : Set (Set V)) :
    Submodule ℝ (𝒯 → V →ᵃ[ℝ] V →L[ℝ] V) where
  carrier := {S | (∀ K x, ContinuousLinearMap.adjoint (S K x) = S K x) ∧
    IsNormalNormal b 𝓝 fun K => S K}
  add_mem' {S T} hS hT := by
    have h : ∀ K x, (S + T) K x = S K x + T K x := fun _ _ => rfl
    refine ⟨fun K x => by rw [h, map_add, hS.1, hT.1], ⟨fun K L i j hf x hx => ?_,
      fun K i hf x hx => ?_⟩⟩
    · simp only [h, _root_.add_apply, inner_add_right, hS.2.normal K L i j hf x hx,
        hT.2.normal K L i j hf x hx]
    · simp only [h, _root_.add_apply, inner_add_right, hS.2.normal_eq_zero K i hf x hx,
        hT.2.normal_eq_zero K i hf x hx, add_zero]
  zero_mem' := by
    have h : ∀ K x, (0 : 𝒯 → V →ᵃ[ℝ] V →L[ℝ] V) K x = 0 := fun _ _ => rfl
    exact ⟨fun K x => by rw [h, map_zero], ⟨fun K L i j _ x _ => by simp only [h],
      fun K i _ x _ => by simp only [h, _root_.zero_apply, inner_zero_right]⟩⟩
  smul_mem' c S hS := by
    have h : ∀ K x, (c • S) K x = c • S K x := fun _ _ => rfl
    refine ⟨fun K x => by rw [h, map_smulₛₗ, hS.1]; rfl, ⟨fun K L i j hf x hx => ?_,
      fun K i hf x hx => ?_⟩⟩
    · simp only [h, _root_.smul_apply, real_inner_smul_right, hS.2.normal K L i j hf x hx]
    · simp only [h, _root_.smul_apply, real_inner_smul_right, hS.2.normal_eq_zero K i hf x hx,
        mul_zero]

/-- The gradient of a piecewise affine displacement. -/
noncomputable def affineGradient (v : 𝒯 → V →ᵃ[ℝ] V) (K : 𝒯) (_ : V) : V →L[ℝ] V :=
  (v K).linear.toContinuousLinearMap

/-! ### The weight of the faces -/

theorem sum_sq_norm_affineGrad (o : OrthonormalBasis κ ℝ V) (b : AffineBasis (Fin (n + 2)) ℝ V) :
    ∑ i, ‖affineGrad (b.coord i)‖ ^ 2 = ∑ k, ∑ i, (b.coord i).linear (o k) ^ 2 := by
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← o.sum_sq_inner_left]
  simp only [inner_affineGrad]

variable [Fintype 𝒯]

section Weight

variable {b : 𝒯 → AffineBasis (Fin (n + 3)) ℝ V} {h : 𝒯 → ℝ} {γ : ℝ}

/-- **The weight of a face** against the height of one of its simplices, on a mesh of simplices of
regular shape, in dimension at least two. -/
theorem faceWeight_le (hb : IsConformingMesh b 𝓑)
    (hbd : ∀ K L i j, (K, i) ≠ (L, j) → meshFace b K i = meshFace b L j → meshFace b K i ∉ 𝓑)
    (hh : ∀ K i j, ‖b K i - b K j‖ ≤ h K)
    (hγ : ∀ K, (∑ k, ∑ i, ((b K).coord i).linear (o k) ^ 2) * h K ^ 2 ≤ γ)
    (p : 𝒯 × Fin (n + 3)) : faceWeight b p ≤ (1 + γ) * ‖faceGrad b p‖ := by
  classical
  have hh0 : ∀ K, 0 ≤ h K := fun K => (norm_nonneg _).trans (hh K 0 0)
  have h1 : ∀ q : 𝒯 × Fin (n + 3), ‖faceGrad b q‖ * h q.1 ≤ √γ := fun q => by
    refine Real.le_sqrt_of_sq_le (le_trans ?_ (hγ q.1))
    rw [mul_pow, ← sum_sq_norm_affineGrad]
    exact mul_le_mul_of_nonneg_right (single_le_sum (f := fun i =>
      ‖affineGrad ((b q.1).coord i)‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ q.2)) (sq_nonneg _)
  -- an edge is not shorter than the heights
  have h2 : ∀ K (i j : Fin (n + 3)), i ≠ j → 1 ≤ ‖faceGrad b (K, i)‖ * ‖b K i - b K j‖ :=
    fun K i j hij => by
      have h3 := real_inner_le_norm (faceGrad b (K, i)) (b K i - b K j)
      rwa [faceGrad, inner_affineGrad, coord_linear_sub, (b K).coord_apply_eq,
        (b K).coord_apply_ne hij, sub_zero] at h3
  have hγ0 : 0 ≤ γ := (mul_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    (sq_nonneg _)).trans (hγ p.1)
  by_cases hp : meshFace b p.1 p.2 ∈ 𝓑
  · rw [faceWeight, faceSides_eq_singleton hbd hp, sum_singleton, add_mul, one_mul]
    exact le_add_of_nonneg_right (mul_nonneg hγ0 (norm_nonneg _))
  obtain ⟨q, hq, hf, hs⟩ := hb.exists_faceSides_eq hp
  rw [faceWeight, hs, sum_pair hq.symm, add_mul, one_mul]
  refine add_le_add_right ?_ _
  -- an edge of the common face
  set a := b p.1 (p.2.succAbove 0)
  set a' := b p.1 (p.2.succAbove 1)
  have h3 : ∀ l, b p.1 (p.2.succAbove l) ∈ Set.range (b q.1) := fun l =>
    Set.range_comp_subset_range _ _ (hf ▸ ⟨l, rfl⟩ : _ ∈ meshFace b q.1 q.2)
  have h4 : ‖a - a'‖ ≤ h q.1 := by
    obtain ⟨i, hi⟩ := h3 0
    obtain ⟨j, hj⟩ := h3 1
    simp only [a, a', ← hi, ← hj]
    exact hh q.1 i j
  have h5 := h2 p.1 (p.2.succAbove 0) (p.2.succAbove 1)
    (fun h => by simpa using Fin.succAbove_right_injective h)
  have h6 := (h2 p.1 p.2 (p.2.succAbove 0) (Fin.succAbove_ne _ _).symm).trans
    (mul_le_mul_of_nonneg_left (hh p.1 _ _) (norm_nonneg _))
  have h7 := h1 q
  have h8 := h1 (p.1, p.2.succAbove 0)
  calc ‖faceGrad b q‖ ≤ ‖faceGrad b q‖ * (‖faceGrad b (p.1, p.2.succAbove 0)‖ * h q.1) :=
        le_mul_of_one_le_right (norm_nonneg _)
          (h5.trans (mul_le_mul_of_nonneg_left h4 (norm_nonneg _)))
    _ = ‖faceGrad b q‖ * h q.1 * ‖faceGrad b (p.1, p.2.succAbove 0)‖ := by ring
    _ ≤ √γ * ‖faceGrad b (p.1, p.2.succAbove 0)‖ :=
        mul_le_mul_of_nonneg_right h7 (norm_nonneg _)
    _ ≤ √γ * (‖faceGrad b (p.1, p.2.succAbove 0)‖ * (‖faceGrad b p‖ * h p.1)) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (norm_nonneg _) h6) (Real.sqrt_nonneg _)
    _ = √γ * (‖faceGrad b (p.1, p.2.succAbove 0)‖ * h p.1) * ‖faceGrad b p‖ := by ring
    _ ≤ √γ * √γ * ‖faceGrad b p‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h8 (Real.sqrt_nonneg _)) (norm_nonneg _)
    _ = γ * ‖faceGrad b p‖ := by rw [Real.mul_self_sqrt hγ0]

end Weight

/-! ### A stress on the mesh from the ones on the simplices -/

section Assembly

variable {b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V} [MeasurableSpace V] [BorelSpace V] {μ : Measure V}
  [μ.IsAddHaarMeasure]

omit [Fintype κ] [MeasurableSpace V] [BorelSpace V] in
/-- The jumps of a piecewise affine displacement are affine. -/
theorem exists_affine_normalJump (v : 𝒯 → V →ᵃ[ℝ] V) (p : 𝒯 × Fin (n + 2)) :
    ∃ g : V →ᵃ[ℝ] ℝ, ∀ x, g x = normalJump b 𝓝 (fun K => v K) p x := by
  by_cases hp : meshFace b p.1 p.2 ∈ 𝓝
  · exact ⟨0, fun x => (normalJump_of_mem hp x).symm⟩
  have h : ∀ s : Finset (𝒯 × Fin (n + 2)), ∃ g : V →ᵃ[ℝ] ℝ, ∀ x,
      g x = ∑ q ∈ s, normalTrace b (fun K => v K) q x := fun s => by
    classical
    induction s using Finset.induction_on with
    | empty => exact ⟨0, fun x => rfl⟩
    | insert q s hq ih =>
      obtain ⟨g, hg⟩ := ih
      refine ⟨(‖faceGrad b q‖⁻¹ • innerₗ V (faceGrad b q)).toAffineMap.comp (v q.1) + g,
        fun x => ?_⟩
      rw [sum_insert hq, ← hg]
      rfl
  obtain ⟨g, hg⟩ := h (faceSides b p)
  exact ⟨g, fun x => (hg x).trans (normalJump_of_notMem hp x).symm⟩

/-- **From the simplices to the mesh**: if on each simplex there is an affine stress with the
jumps as normal-normal components and the strain as mean value, bounded by the strain and the jumps
on the simplex, then there is a stress on the mesh whose work is the square of the norm. -/
theorem exists_stress_of_local {v : 𝒯 → V →ᵃ[ℝ] V} {C : ℝ} (hC : 0 ≤ C)
    (hloc : ∀ K, ∃ S : V →ᵃ[ℝ] V →L[ℝ] V, (∀ x, ContinuousLinearMap.adjoint (S x) = S x) ∧
      (∀ a k, k ≠ a → ⟪faceGrad b (K, k), S (b K a) (faceGrad b (K, k))⟫_ℝ =
        ‖faceGrad b (K, k)‖ ^ 2 *
          (faceWeight b (K, k) * normalJump b 𝓝 (fun K => v K) (K, k) (b K a))) ∧
      simplexAverage (b K) (fun x => frob o (S x) (affineGradient v K x)) =
        frob o (symPart (affineGradient v K 0)) (symPart (affineGradient v K 0)) ∧
      ∀ x ∈ convexHull ℝ (Set.range (b K)), ‖gradL o 1 (S x)‖ ^ 2 ≤ C ^ 2 *
        (frob o (symPart (affineGradient v K 0)) (symPart (affineGradient v K 0)) + (n + 1) *
          ∑ i, simplexAverage (b K ∘ i.succAbove) fun x =>
            (‖faceGrad b (K, i)‖ * normalJump b 𝓝 (fun K => v K) (K, i) x) ^ 2)) :
    ∃ S ∈ normalStressSpace b 𝓝,
      normalWork μ b o (fun K => S K) (fun K => v K) (affineGradient v) =
        jumpNorm μ b o 𝓝 (fun K => v K) (affineGradient v) ^ 2 ∧
      gradNorm μ b o (fun K => S K) ≤ C * jumpNorm μ b o 𝓝 (fun K => v K) (affineGradient v) := by
  choose S hS hn hm hle using hloc
  have hSc : ∀ K, ContinuousOn (S K) (convexHull ℝ (Set.range (b K))) := fun K =>
    (S K).continuous_of_finiteDimensional.continuousOn
  have hvc : ∀ K, ContinuousOn (v K) (convexHull ℝ (Set.range (b K))) := fun K =>
    (v K).continuous_of_finiteDimensional.continuousOn
  -- the normal-normal components on the whole faces
  have h1 : ∀ p, ∀ x ∈ convexHull ℝ (meshFace b p.1 p.2),
      ⟪faceGrad b p, S p.1 x (faceGrad b p)⟫_ℝ = ‖faceGrad b p‖ ^ 2 *
        (faceWeight b p * normalJump b 𝓝 (fun K => v K) p x) := fun p x hx => by
    obtain ⟨g, hg⟩ := exists_affine_normalJump (b := b) (𝓝 := 𝓝) v p
    let φ : (V →L[ℝ] V) →ₗ[ℝ] ℝ := (innerₗ V (faceGrad b p)).comp
      (ContinuousLinearMap.apply ℝ V (faceGrad b p)).toLinearMap
    have h2 := affine_eqOn_convexHull (f := φ.toAffineMap.comp (S p.1))
      (g := (‖faceGrad b p‖ ^ 2 * faceWeight b p) • g) (s := meshFace b p.1 p.2) ?_ hx
    · refine Eq.trans h2 ?_
      rw [← hg, ← mul_assoc]
      rfl
    · rintro _ ⟨l, rfl⟩
      refine (hn p.1 (p.2.succAbove l) p.2 (Fin.succAbove_ne _ _).symm).trans ?_
      rw [← hg, ← mul_assoc]
      rfl
  have h2 : ∀ p, ∀ x ∈ convexHull ℝ (meshFace b p.1 p.2), normalNormal b (fun K => S K) p x =
      faceWeight b p * normalJump b 𝓝 (fun K => v K) p x := fun p x hx => by
    rw [normalNormal, h1 p x hx, inv_mul_cancel_left₀ (pow_pos (norm_faceGrad_pos b p) 2).ne']
  have hN : IsNormalNormal b 𝓝 fun K => S K := by
    refine ⟨fun K L i j hf x hx => ?_, fun K i hf x hx => ?_⟩
    · have hq : (L, j) ∈ faceSides b (K, i) := mem_faceSides.2 hf.symm
      obtain ⟨c, hc, h3⟩ := exists_faceGrad_eq_smul hq
      have h4 := h1 (L, j) x (hf ▸ hx)
      rw [faceWeight_eq_of_mem hq, normalJump_eq_of_mem hq, h3, map_smul, real_inner_smul_left,
        real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h4
      refine (h1 (K, i) x hx).trans ?_
      have h5 : c ^ 2 * (⟪faceGrad b (K, i), S L x (faceGrad b (K, i))⟫_ℝ -
          ‖faceGrad b (K, i)‖ ^ 2 * (faceWeight b (K, i) *
            normalJump b 𝓝 (fun K => v K) (K, i) x)) = 0 := by linear_combination h4
      exact (sub_eq_zero.1 ((mul_eq_zero.1 h5).resolve_left (pow_ne_zero 2 hc))).symm
    · refine (h1 (K, i) x hx).trans ?_
      rw [normalJump_of_mem hf, mul_zero, mul_zero]
  refine ⟨S, ⟨hS, hN⟩, hN.normalWork_eq_jumpNorm_sq hSc hvc h2 fun K => ?_, ?_⟩
  · rw [hm K]
    exact (simplexAverage_const (b K) _).symm
  · refine le_of_sq_le_sq ?_ (mul_nonneg hC (Real.sqrt_nonneg _))
    rw [mul_pow, jumpNorm_sq, strainNorm, gradNorm_sq, gradNorm_sq, faceNorm_sq,
      Fintype.sum_prod_type, ← sum_add_distrib, mul_sum]
    refine sum_le_sum fun K _ => ?_
    have h3 : simplexAverage (b K) (fun x => ∑ k, ‖S K x (o k)‖ ^ 2) ≤ C ^ 2 *
        (frob o (symPart (affineGradient v K 0)) (symPart (affineGradient v K 0)) + (n + 1) *
          ∑ i, simplexAverage (b K ∘ i.succAbove) fun x =>
            (‖faceGrad b (K, i)‖ * normalJump b 𝓝 (fun K => v K) (K, i) x) ^ 2) := by
      refine (simplexAverage_mono (continuousOn_finsetSum _ fun k _ =>
        (((hSc K).clm_apply continuousOn_const).norm.pow 2)) continuousOn_const
          fun x hx => ?_).trans_eq (simplexAverage_const (b K) _)
      refine le_trans ?_ (hle K x hx)
      rw [← real_inner_self_eq_norm_sq (gradL o 1 (S K x)), inner_gradL_one, frob_self]
      exact le_rfl
    refine (mul_le_mul_of_nonneg_left h3 measureReal_nonneg).trans_eq ?_
    have h4 : simplexAverage (b K) (fun x => ∑ k, ‖symPart (affineGradient v K x) (o k)‖ ^ 2) =
        frob o (symPart (affineGradient v K 0)) (symPart (affineGradient v K 0)) := by
      rw [frob_self]
      exact simplexAverage_const (b K) (∑ k, ‖symPart (affineGradient v K 0) (o k)‖ ^ 2)
    rw [h4]
    simp only [← mul_sum]
    ring

end Assembly

/-! ### The inf-sup condition -/

section InfSup

variable {b : 𝒯 → AffineBasis (Fin (n + 3)) ℝ V} {h : 𝒯 → ℝ} {γ : ℝ}

/-- The constant of the inf-sup condition, in dimension `d = n + 2`. -/
noncomputable def normalStressStability (n : ℕ) (γ : ℝ) : ℝ :=
  γ * (n + 3) / (n + 1) * √((n + 3) ^ 4 + 9 * (n + 2) * (n + 3) * (1 + γ) ^ 2)

omit [Fintype κ] in
/-- The values of the jumps in the vertices of a face against their mean square. -/
theorem sum_abs_normalJump_le (v : 𝒯 → V →ᵃ[ℝ] V) (p : 𝒯 × Fin (n + 3)) :
    ∑ l, |‖faceGrad b p‖ * normalJump b 𝓝 (fun K => v K) p (b p.1 (p.2.succAbove l))| ≤
      √((n + 2) * ((n + 2) * (n + 3)) * simplexAverage (b p.1 ∘ p.2.succAbove) fun x =>
        (‖faceGrad b p‖ * normalJump b 𝓝 (fun K => v K) p x) ^ 2) := by
  obtain ⟨g, hg⟩ := exists_affine_normalJump (b := b) (𝓝 := 𝓝) v p
  have h1 := simplexAverage_affine_sq (b p.1 ∘ p.2.succAbove) (‖faceGrad b p‖ • g)
  have h2 : ∀ x, (‖faceGrad b p‖ • g) x =
      ‖faceGrad b p‖ * normalJump b 𝓝 (fun K => v K) p x := fun x => by rw [← hg]; rfl
  simp only [h2, Function.comp_apply] at h1
  refine Real.le_sqrt_of_sq_le ?_
  have h3 := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun l =>
    |‖faceGrad b p‖ * normalJump b 𝓝 (fun K => v K) p (b p.1 (p.2.succAbove l))|)
  simp only [sq_abs, card_univ, Fintype.card_fin] at h3
  refine h3.trans ?_
  rw [h1]
  push_cast
  set a := ∑ l, (‖faceGrad b p‖ * normalJump b 𝓝 (fun K => v K) p (b p.1 (p.2.succAbove l))) ^ 2
  have h4 : ((n : ℝ) + 2) * ((n + 2) * (n + 3)) * (((n + 1 + 1) * (n + 1 + 2) : ℝ)⁻¹ *
      ((∑ l, ‖faceGrad b p‖ * normalJump b 𝓝 (fun K => v K) p (b p.1 (p.2.succAbove l))) ^ 2 +
        a)) = (n + 2) * ((∑ l, ‖faceGrad b p‖ *
          normalJump b 𝓝 (fun K => v K) p (b p.1 (p.2.succAbove l))) ^ 2 + a) := by
    field_simp
    ring
  rw [h4]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (by positivity)

variable [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]

/-- **The inf-sup condition** of the element of Pechstein and Schöberl: for every piecewise affine
displacement there is a stress with work equal to the square of the norm. -/
theorem exists_normalStress_of_jumps (hb : IsConformingMesh b 𝓑)
    (hbd : ∀ K L i j, (K, i) ≠ (L, j) → meshFace b K i = meshFace b L j → meshFace b K i ∉ 𝓑)
    (hh : ∀ K i j, ‖b K i - b K j‖ ≤ h K)
    (hγ : ∀ K, (∑ k, ∑ i, ((b K).coord i).linear (o k) ^ 2) * h K ^ 2 ≤ γ) (hγ0 : 0 ≤ γ)
    (v : 𝒯 → V →ᵃ[ℝ] V) : ∃ S ∈ normalStressSpace b 𝓝,
      normalWork μ b o (fun K => S K) (fun K => v K) (affineGradient v) =
        jumpNorm μ b o 𝓝 (fun K => v K) (affineGradient v) ^ 2 ∧
      gradNorm μ b o (fun K => S K) ≤ normalStressStability n γ *
        jumpNorm μ b o 𝓝 (fun K => v K) (affineGradient v) := by
  have hC : 0 ≤ normalStressStability n γ := mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  refine exists_stress_of_local hC fun K => ?_
  set g := fun i => faceGrad b (K, i)
  set J := fun i => normalJump b 𝓝 (fun K => v K) (K, i)
  set M := symPart (affineGradient v K 0)
  set m : Fin (n + 3) → Fin (n + 3) → ℝ := fun a k =>
    if k = a then 0 else ‖g k‖ ^ 2 * (faceWeight b (K, k) * J k (b K a))
  obtain ⟨S, h1, h2, h3, h4⟩ := exists_normalStress (o := o) (b K) (hh K)
    (adjoint_symPart (affineGradient v K 0)) m
  refine ⟨S, h1, fun a k hk => (h2 a k hk).trans (ite_eq_right hk), ?_, fun x hx => ?_⟩
  · refine Eq.trans (simplexAverage_congr fun x _ => ?_) (h3 M (adjoint_symPart _))
    exact frob_of_symm o _ _ (h1 x)
  -- the jumps on the simplex
  set A := fun i => simplexAverage (b K ∘ i.succAbove) fun x => (‖g i‖ * J i x) ^ 2
  have hA : ∀ i, 0 ≤ A i := fun i =>
    smul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)
  set B := (((n + 1 : ℕ) : ℝ) + 1) * ∑ i, A i
  have hX := (congrArg (· * h K ^ 2) (sum_sq_norm_affineGrad o (b K))).trans_le (hγ K)
  have h5 : ∀ k, ∑ a, |m a k| ≤ ‖g k‖ ^ 2 * ((1 + γ) * √((n + 2) * (n + 3) * B)) := fun k => by
    rw [Fin.sum_univ_succAbove _ k]
    have h6 : m k k = 0 := ite_eq_left rfl
    have h7 : ∀ l, |m (k.succAbove l) k| = ‖g k‖ ^ 2 *
        (faceWeight b (K, k) * |J k (b K (k.succAbove l))|) := fun l => by
      simp only [m, ite_eq_right (Fin.succAbove_ne k l).symm]
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖g k‖), abs_of_pos (faceWeight_pos (K, k))]
    rw [h6, abs_zero, zero_add, sum_congr rfl fun l _ => h7 l, ← mul_sum, ← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    refine (mul_le_mul_of_nonneg_right (faceWeight_le hb hbd hh hγ (K, k))
      (sum_nonneg fun _ _ => abs_nonneg _)).trans ?_
    rw [mul_assoc, mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h8 := sum_abs_normalJump_le (b := b) (𝓝 := 𝓝) v (K, k)
    simp only [abs_mul, abs_norm] at h8
    refine h8.trans (Real.sqrt_le_sqrt ?_)
    have h9 : ((n : ℝ) + 2) * A k ≤ B := by
      simp only [B]
      push_cast
      rw [add_assoc, one_add_one_eq_two]
      exact mul_le_mul_of_nonneg_left (single_le_sum (fun i _ => hA i) (mem_univ k))
        (by positivity)
    calc ((n : ℝ) + 2) * ((n + 2) * (n + 3)) * A k = (n + 2) * (n + 3) * ((n + 2) * A k) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h9 (by positivity)
  have h6 : h K ^ 2 * ∑ a, ∑ k, |m a k| ≤ γ * ((1 + γ) * √((n + 2) * (n + 3) * B)) := by
    rw [sum_comm]
    refine (mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => h5 k) (sq_nonneg _)).trans ?_
    rw [← sum_mul, ← mul_assoc, mul_comm (h K ^ 2)]
    exact mul_le_mul_of_nonneg_right hX (by positivity)
  have hB : 0 ≤ B := mul_nonneg (by positivity) (sum_nonneg fun i _ => hA i)
  have h7 : ‖gradL o 1 (S x)‖ ≤ normalStressStability n γ * √(frob o M M + B) := by
    have h8 : ‖gradL o 1 M‖ ^ 2 = frob o M M := by
      rw [← real_inner_self_eq_norm_sq, inner_gradL_one]
    have h9 := mul_add_mul_le_sqrt_mul_sqrt (((n : ℝ) + 3) ^ 2)
      (3 * (1 + γ) * √((n + 2) * (n + 3))) ‖gradL o 1 M‖ √B
    rw [h8, Real.sq_sqrt hB, mul_pow, Real.sq_sqrt (by positivity)] at h9
    have h10 : h K ^ 2 * ((n + 3) ^ 2 * (∑ k, ‖affineGrad ((b K).coord k)‖ ^ 2) * ‖gradL o 1 M‖ +
        3 * ∑ a, ∑ k, |m a k|) ≤ γ * ((n + 3) ^ 2 * ‖gradL o 1 M‖ +
          3 * (1 + γ) * √((n + 2) * (n + 3)) * √B) := by
      have h11 := mul_le_mul_of_nonneg_left hX
        (by positivity : 0 ≤ ((n : ℝ) + 3) ^ 2 * ‖gradL o 1 M‖)
      rw [Real.sqrt_mul (by positivity)] at h6
      linarith
    refine (h4 x hx).trans ?_
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left (h10.trans (mul_le_mul_of_nonneg_left h9 hγ0))
      (by positivity)).trans_eq ?_
    rw [normalStressStability]
    have h12 : ((n : ℝ) + 3) ^ 4 + 9 * (n + 2) * (n + 3) * (1 + γ) ^ 2 =
        ((n + 3) ^ 2) ^ 2 + (3 * (1 + γ)) ^ 2 * ((n + 2) * (n + 3)) := by ring
    rw [h12]
    ring
  refine (pow_le_pow_left₀ (norm_nonneg _) h7 2).trans_eq ?_
  rw [mul_pow, Real.sq_sqrt (add_nonneg (by rw [frob_self]; positivity) hB)]

end InfSup

end NumericalAnalysis
