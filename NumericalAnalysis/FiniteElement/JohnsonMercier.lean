/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FiniteElement.ArnoldFalkWinther
public import NumericalAnalysis.FiniteElement.StrongSymmetry

/-!
# The element of Johnson, Křížek and Mercier in any dimension

On the split of every simplex with its barycentre, the stresses with linear rows can have any
discontinuous linear skew-symmetric part, without divergence: the means on the simplices of the mesh
come from stresses of the mesh, as the ones of Arnold, Falk and Winther, and the rest from
velocities that are zero on the faces of the mesh. With all the discontinuous linear rotations the
weak symmetry is the exact one.

## Main results

* `toSplit_mem_polyStress`: the stresses of the mesh are stresses of the split.
* `exists_polyStress_split`: **any discontinuous linear skew-symmetric part**, with no divergence.
* `isStableStress_split`: stability with weak symmetry on the split.
* `johnsonMercier_stable`: **stability of the element with exact symmetry**, in any dimension.
-/

@[expose] public section

open Finset MeasureTheory
open scoped InnerProductSpace

namespace NumericalAnalysis

variable {n : ℕ} {𝒯 κ V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Fintype κ] [Fintype 𝒯] [MeasurableSpace V] {μ : Measure V}
  {b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V} {o : OrthonormalBasis κ ℝ V} {𝓑 : Set (Set V)}

variable (b) in
/-- The functions of the mesh as functions on the split. -/
def toSplit (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    brokenContinuous b E →ₗ[ℝ] brokenContinuous (splitMesh b) E where
  toFun f := ⟨fun p => f.val p.1, fun p =>
    (f.property p.1).mono (convexHull_splitBasis_subset (b p.1) p.2)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [BorelSpace V] [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ V] in
theorem inner_gradOp_toSplit (S T : brokenContinuous b (V →L[ℝ] V)) :
    ⟪gradOp μ (splitMesh b) o 1 (toSplit b _ S), gradOp μ (splitMesh b) o 1 (toSplit b _ T)⟫_ℝ =
      ⟪gradOp μ b o 1 S, gradOp μ b o 1 T⟫_ℝ :=
  sum_splitMesh (f := fun K x => ⟪gradL o 1 (S.val K x), gradL o 1 (T.val K x)⟫_ℝ) fun K =>
    ((gradL o 1).continuous.comp_continuousOn (S.property K)).inner
      ((gradL o 1).continuous.comp_continuousOn (T.property K))

omit [FiniteDimensional ℝ V] in
theorem norm_gradOp_toSplit (S : brokenContinuous b (V →L[ℝ] V)) :
    ‖gradOp μ (splitMesh b) o 1 (toSplit b _ S)‖ = ‖gradOp μ b o 1 S‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, inner_gradOp_toSplit]

/-- **The stresses of the mesh are stresses of the split.** -/
theorem toSplit_mem_polyStress {k : ℕ}
    (hz : ∀ K L, K ≠ L → univ.centroid ℝ (b K) ∉ convexHull ℝ (Set.range (b L)))
    {τ : brokenContinuous b (V →L[ℝ] V) × brokenContinuous b V} (hτ : τ ∈ polyStress μ b o k) :
    (toSplit b _ τ.1, toSplit b _ τ.2) ∈ polyStress μ (splitMesh b) o k := by
  refine ⟨fun p i j => polySimplex_le _ _ k (hτ.mem p.1 i j), ?_, fun i p x => hτ.div_eq i p.1 x,
    fun p x => hτ.div_const p.1 x, ?_⟩
  · rintro e ⟨K, i⟩ ⟨L, l⟩ j m hf x hx
    by_cases hne : ((K, i), j) = ((L, l), m)
    · simp only [Prod.mk.injEq] at hne
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hne
      rfl
    · rcases meshFace_splitMesh_eq hz hne hf with ⟨rfl, rfl, h1, -⟩ | ⟨-, rfl, -⟩
      · rw [meshFace_splitMesh_self] at hx
        have h2 := linear_eq_of_eq_zero_on_face (b K) (i := j)
          (g := (splitMesh b (K, j)).coord j) fun a ha => by
            rw [← splitBasis_of_ne (b K) ha]
            exact (splitBasis (b K) j).coord_apply_ne ha.symm
        rw [h2, h2]
        exact congrArg (· • _) (hτ.normal e K L j m h1 x hx)
      · rfl
  · exact (sum_splitMesh (f := fun K x => LinearMap.trace ℝ V (τ.1.val K x)) fun K =>
      (traceL V).continuous.comp_continuousOn (τ.1.property K)).trans hτ.mean_trace

omit [Fintype κ] [BorelSpace V] in
/-- Every piecewise constant skew-symmetric field is a rotation. -/
theorem mem_skewFamily_p0Pressure {A : 𝒯 → V →L[ℝ] V}
    (hA : ∀ K, ContinuousLinearMap.adjoint (A K) = -A K) :
    (fun K => AffineMap.const ℝ V (A K)) ∈ skewFamily (p0Pressure μ b) := by
  refine ⟨fun K _ => hA K, fun v w => ?_⟩
  obtain ⟨c, hc⟩ := exists_sum_sub_const_eq_zero (μ := μ) (b := b)
    fun K => AffineMap.const ℝ V ⟪v, A K w⟫_ℝ
  exact ⟨c, _, ⟨LinearMap.mem_ker.2 hc, fun K => ⟨⟪v, A K w⟫_ℝ - c, AffineMap.ext fun _ => rfl⟩⟩,
    fun K x => (sub_add_cancel _ c).symm⟩

/-- The constant of the skew-symmetric parts on the split in dimension `d`, from the constant `B` of
the piecewise constant ones on the mesh. -/
noncomputable def splitRotationStability (n : ℕ) (d γ B : ℝ) : ℝ :=
  B + d * (d + 2) / 2 * √(splitStability n γ) * (1 + B)

/-- **The means on the simplices of the mesh**: a stress of the mesh without divergence, whose
product with every rotation has on each simplex of the mesh the same mean as the one of `A`. -/
theorem exists_polyStress_average {B : ℝ} (hB : 0 ≤ B)
    (hrot : ∀ A ∈ skewFamily (p0Pressure μ b), ∃ S : brokenContinuous b (V →L[ℝ] V),
      (S, 0) ∈ polyStress μ b o 1 ∧ ‖gradOp μ b o 1 (affineFamily b _ A)‖ ^ 2 ≤
        ⟪gradOp μ b o 1 (affineFamily b _ A), gradOp μ b o 1 S⟫_ℝ ∧
      ‖gradOp μ b o 1 S‖ ≤ B * ‖gradOp μ b o 1 (affineFamily b _ A)‖)
    (A : brokenContinuous (splitMesh b) (V →L[ℝ] V)) :
    ∃ S : brokenContinuous b (V →L[ℝ] V), (S, 0) ∈ polyStress μ b o 1 ∧
      (∀ K, ∀ R : V →L[ℝ] V, ContinuousLinearMap.adjoint R = -R →
        ∑ i, simplexAverage (splitMesh b (K, i)) (fun x => frob o R (S.val K x)) =
          ∑ i, simplexAverage (splitMesh b (K, i)) fun x => frob o R (A.val (K, i) x)) ∧
      ‖gradOp μ b o 1 S‖ ≤ B * ‖gradOp μ (splitMesh b) o 1 A‖ := by
  classical
  let 𝓦 := (polyStress μ b o 1).comap (LinearMap.inl ℝ (brokenContinuous b (V →L[ℝ] V))
    (brokenContinuous b V))
  have : FiniteDimensional ℝ 𝓦 := FiniteDimensional.of_injective
    ((LinearMap.inl ℝ (brokenContinuous b (V →L[ℝ] V)) (brokenContinuous b V)).restrict
      (p := 𝓦) (q := polyStress μ b o 1) fun _ h => h) fun S T h =>
        Subtype.ext (congrArg (fun z => z.val.1) h)
  obtain ⟨⟨S, hS⟩, h1, h2⟩ := exists_forall_inner_eq
    (G := gradOp μ (splitMesh b) o 1 ∘ₗ toSplit b _ ∘ₗ 𝓦.subtype)
    (D := gradOp μ (splitMesh b) o 1 ∘ₗ toSplit b _ ∘ₗ 𝓦.subtype)
    (P := gradOp μ (splitMesh b) o 1 ∘ₗ toSplit b _ ∘ₗ affineFamily b _ ∘ₗ
      (skewFamily (p0Pressure μ b)).subtype) hB (fun _ h => h) (fun ⟨A, hA⟩ => by
        obtain ⟨S, hS, h1, h2⟩ := hrot A hA
        refine ⟨⟨S, hS⟩, ?_, ?_⟩
        · exact ((congrArg (· ^ 2) (norm_gradOp_toSplit _)).trans_le h1).trans_eq
            (inner_gradOp_toSplit _ _).symm
        · exact ((norm_gradOp_toSplit _).trans_le h2).trans_eq
            (congrArg (B * ·) (norm_gradOp_toSplit _).symm)) (gradOp μ (splitMesh b) o 1 A)
  refine ⟨S, hS, fun K R hR => ?_, (norm_gradOp_toSplit S).symm.trans_le h2⟩
  have hR' : ∀ L, ContinuousLinearMap.adjoint (Pi.single (M := fun _ : 𝒯 => V →L[ℝ] V) K R L) =
      -Pi.single (M := fun _ : 𝒯 => V →L[ℝ] V) K R L := fun L => by
    rcases eq_or_ne L K with rfl | h
    · rw [Pi.single_eq_same, hR]
    · rw [Pi.single_eq_of_ne h, map_zero, neg_zero]
  have h3 := h1 ⟨_, mem_skewFamily_p0Pressure hR'⟩
  have h4 : ∀ T : brokenContinuous (splitMesh b) (V →L[ℝ] V),
      ⟪gradOp μ (splitMesh b) o 1 (toSplit b _ (affineFamily b _ fun L => AffineMap.const ℝ V
        (Pi.single (M := fun _ : 𝒯 => V →L[ℝ] V) K R L))), gradOp μ (splitMesh b) o 1 T⟫_ℝ =
      ((n : ℝ) + 2)⁻¹ * μ.real (convexHull ℝ (Set.range (b K))) *
        ∑ i, simplexAverage (splitMesh b (K, i)) fun x => frob o R (T.val (K, i) x) := fun T => by
    rw [BrokenL2.inner_def, Fintype.sum_prod_type, sum_eq_single K (fun L _ hL => ?_) (by simp),
      mul_sum]
    · refine sum_congr rfl fun i _ => congrArg₂ _ (measureReal_splitBasis (b K) μ i)
        (simplexAverage_congr fun x _ => ?_)
      refine (inner_gradL_one (o := o) (Pi.single (M := fun _ : 𝒯 => V →L[ℝ] V) K R K)
        (T.val (K, i) x)).trans ?_
      rw [Pi.single_eq_same]
    · refine sum_eq_zero fun i _ => mul_eq_zero_of_right _ ((simplexAverage_congr
        fun x _ => ?_).trans (simplexAverage_const (splitMesh b (L, i)) (0 : ℝ)))
      refine (inner_gradL_one (o := o) (Pi.single (M := fun _ : 𝒯 => V →L[ℝ] V) K R L)
        (T.val (L, i) x)).trans ?_
      rw [Pi.single_eq_of_ne hL]
      exact sum_eq_zero fun k _ => inner_zero_left _
  have h5 := (h4 (toSplit b _ S)).symm.trans (h3.trans (h4 A))
  have h6 : ((n : ℝ) + 2)⁻¹ * μ.real (convexHull ℝ (Set.range (b K))) ≠ 0 :=
    mul_ne_zero (by positivity) (measureReal_convexHull_pos μ (b K)).ne'
  exact mul_left_cancel₀ h6 h5

/-- **The local corrections**: on the split of a mesh, an affine field whose products with the
rotations have mean zero on every simplex of the mesh has the skew-symmetric part of a stress
without divergence. -/
theorem exists_polyStress_local [Nonempty κ] {h : 𝒯 → ℝ} {γ : ℝ} (hb : IsConformingMesh b 𝓑)
    (hz : ∀ K L, K ≠ L → univ.centroid ℝ (b K) ∉ convexHull ℝ (Set.range (b L)))
    (h𝓑 : ∀ F ∈ 𝓑, ∃ K i, F = meshFace b K i) (hh : ∀ K i j, ‖b K i - b K j‖ ≤ h K)
    (hγ : ∀ K, (∑ k, ∑ i, ((b K).coord i).linear (o k) ^ 2) * h K ^ 2 ≤ γ)
    {D : 𝒯 × Fin (n + 2) → V →ᵃ[ℝ] V →L[ℝ] V}
    (hD : ∀ K, ∀ R : V →L[ℝ] V, ContinuousLinearMap.adjoint R = -R →
      ∑ i, simplexAverage (splitMesh b (K, i)) (fun x => frob o R (D (K, i) x)) = 0) :
    ∃ S : brokenContinuous (splitMesh b) (V →L[ℝ] V), (S, 0) ∈ polyStress μ (splitMesh b) o 1 ∧
      (∀ p x, ∀ R : V →L[ℝ] V, ContinuousLinearMap.adjoint R = -R →
        frob o (S.val p x) R = frob o (D p x) R) ∧
      ‖gradOp μ (splitMesh b) o 1 S‖ ≤ Fintype.card κ * (Fintype.card κ + 2) / 2 *
        √(splitStability n γ) * ‖gradOp μ (splitMesh b) o 1 (affineFamily (splitMesh b) _ D)‖ := by
  let Ω : κ × κ → V →L[ℝ] V := fun q => wedge (o q.1) (o q.2)
  have hΩ : ∀ q, ContinuousLinearMap.adjoint (Ω q) = -Ω q := fun q => adjoint_wedge _ _
  let ℓ : κ × κ → (V →L[ℝ] V) →ₗ[ℝ] ℝ := fun q =>
    { toFun M := frob o (Ω q) M
      map_add' _ _ := frob_add_right _ _ _ _
      map_smul' _ _ := frob_smul_right _ _ _ _ }
  let Q : κ × κ → 𝒯 × Fin (n + 2) → V →ᵃ[ℝ] ℝ := fun q p => (ℓ q).toAffineMap.comp (D p)
  have hQ : ∀ q p x, Q q p x = frob o (Ω q) (D p x) := fun _ _ _ => rfl
  choose ψ hψ hψd hψn using fun q => exists_splitVelocity (μ := μ) (o := o) (Q := Q q) hz h𝓑 hh hγ
    fun K => hD K (Ω q) (hΩ q)
  have hψc : ∀ q p, Continuous (fderiv ℝ (ψ q p)) := fun q p =>
    ((isVelocity_of_mem_lagrange (hψ q)).contDiff p).continuous_fderiv one_ne_zero
  let G : κ × κ → brokenContinuous (splitMesh b) (V →L[ℝ] V) := fun q =>
    ⟨fun p => fderiv ℝ (ψ q p), fun p => (hψc q p).continuousOn⟩
  let T : κ × κ → brokenContinuous (splitMesh b) (V →L[ℝ] V) := fun q =>
    ⟨fun p x => velocityStress (Ω q) (fderiv ℝ (ψ q p) x), fun p =>
      ((velocityStress (Ω q)).continuous_of_finiteDimensional.comp (hψc q p)).continuousOn⟩
  have hT : ∀ q, T q ∈ (polyStress μ (splitMesh b) o 1).comap (LinearMap.inl ℝ _ _) := fun q =>
    (isStressSpace_polyStress (𝓥 := lagrangeVelocity (splitMesh b) 𝓑 2) le_rfl (hb.split hz)
      le_rfl).velocity_mem _ (hψ q) _ (hΩ q) _ fun _ _ => rfl
  refine ⟨(1 / 4 : ℝ) • ∑ q, T q, Submodule.smul_mem _ _ (Submodule.sum_mem _ fun q _ => hT q),
    fun p x R hR => ?_, ?_⟩
  · have h1 : ((1 / 4 : ℝ) • ∑ q, T q).val p x =
        (1 / 4 : ℝ) • ∑ q, velocityStress (Ω q) (fderiv ℝ (ψ q p) x) := by
      rw [Submodule.coe_smul, Submodule.coe_sum, Pi.smul_apply, Pi.smul_apply, Finset.sum_apply,
        Finset.sum_apply]
    have h2 : frob o (∑ q, velocityStress (Ω q) (fderiv ℝ (ψ q p) x)) R =
        ∑ q, frob o (velocityStress (Ω q) (fderiv ℝ (ψ q p) x)) R := by
      simp only [frob, _root_.sum_apply, sum_inner]
      exact sum_comm
    have h3 : ∀ q, frob o (velocityStress (Ω q) (fderiv ℝ (ψ q p) x)) R =
        frob o (Ω q) (D p x) * frob o (Ω q) R := fun q => by
      rw [frob_velocityStress (hΩ q) hR, hψd, hQ]
    rw [h1, frob_smul_left, h2, sum_congr rfl fun q _ => h3 q, sum_frob_wedge_mul _ hR]
    ring
  · set d := (Fintype.card κ : ℝ)
    set r := gradOp μ (splitMesh b) o 1 (affineFamily (splitMesh b) _ D)
    have h1 : ∀ q, ‖gradOp μ (splitMesh b) o 1 (T q)‖ ≤
        (d + 2) * (√(splitStability n γ) * meshNorm μ (splitMesh b) fun p => Q q p) := fun q => by
      refine (norm_gradOp_velocityStress_le (G := G q) (hΩ q) (norm_wedge_le_one _ _)
        fun _ _ => rfl).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [norm_gradOp zero_le_one, Real.sqrt_one, one_mul]
      exact hψn q
    have h2 : ∑ q, meshNorm μ (splitMesh b) (fun p => Q q p) ^ 2 ≤ 4 * ‖r‖ ^ 2 := by
      simp only [meshNorm_sq, BrokenL2.norm_sq_eq]
      rw [sum_comm, mul_sum]
      refine sum_le_sum fun p _ => ?_
      have hc : ∀ q, ContinuousOn (fun x => Q q p x ^ 2)
          (convexHull ℝ (Set.range (splitMesh b p))) := fun q =>
        ((Q q p).continuous_of_finiteDimensional.pow 2).continuousOn
      rw [← mul_sum, ← simplexAverage_sum univ fun q _ => hc q, mul_left_comm,
        ← smul_eq_mul (4 : ℝ), ← simplexAverage_smul]
      refine mul_le_mul_of_nonneg_left (simplexAverage_mono (continuousOn_finsetSum _
        fun q _ => hc q) ((r.property p).norm.fun_pow 2 |>.fun_const_smul (4 : ℝ))
          fun x _ => ?_) measureReal_nonneg
      refine (sum_frob_wedge_sq_le (o := o) (D p x)).trans_eq ?_
      rw [← inner_gradL_one, real_inner_self_eq_norm_sq]
      rfl
    have h3 : ∑ q, meshNorm μ (splitMesh b) (fun p => Q q p) ≤ d * (2 * ‖r‖) := by
      refine le_of_sq_le_sq ?_ (by positivity)
      refine (sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_left h2
        (Nat.cast_nonneg _))).trans_eq ?_
      rw [card_univ, Fintype.card_prod, Nat.cast_mul]
      ring
    have h4 := (norm_sum_le univ fun q => gradOp μ (splitMesh b) o 1 (T q)).trans
      (sum_le_sum fun q _ => h1 q)
    rw [← mul_sum, ← mul_sum] at h4
    have h5 := mul_le_mul_of_nonneg_left h3
      (by positivity : 0 ≤ (d + 2) * √(splitStability n γ))
    rw [map_smul, map_sum, norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith

/-- **Every discontinuous linear skew-symmetric part** is the one of a stress without divergence on
the split of a mesh, if on the mesh the piecewise constant rotations are tested by stresses without
divergence, with constant `B`. -/
theorem exists_polyStress_split [Nonempty κ] {h : 𝒯 → ℝ} {γ B : ℝ} (hB : 0 ≤ B)
    (hb : IsConformingMesh b 𝓑)
    (hz : ∀ K L, K ≠ L → univ.centroid ℝ (b K) ∉ convexHull ℝ (Set.range (b L)))
    (h𝓑 : ∀ F ∈ 𝓑, ∃ K i, F = meshFace b K i) (hh : ∀ K i j, ‖b K i - b K j‖ ≤ h K)
    (hγ : ∀ K, (∑ k, ∑ i, ((b K).coord i).linear (o k) ^ 2) * h K ^ 2 ≤ γ)
    (hrot : ∀ A ∈ skewFamily (p0Pressure μ b), ∃ S : brokenContinuous b (V →L[ℝ] V),
      (S, 0) ∈ polyStress μ b o 1 ∧ ‖gradOp μ b o 1 (affineFamily b _ A)‖ ^ 2 ≤
        ⟪gradOp μ b o 1 (affineFamily b _ A), gradOp μ b o 1 S⟫_ℝ ∧
      ‖gradOp μ b o 1 S‖ ≤ B * ‖gradOp μ b o 1 (affineFamily b _ A)‖)
    (A : 𝒯 × Fin (n + 2) → V →ᵃ[ℝ] V →L[ℝ] V) :
    ∃ S : brokenContinuous (splitMesh b) (V →L[ℝ] V), (S, 0) ∈ polyStress μ (splitMesh b) o 1 ∧
      (∀ p x, ∀ R : V →L[ℝ] V, ContinuousLinearMap.adjoint R = -R →
        frob o (S.val p x) R = frob o (A p x) R) ∧
      ‖gradOp μ (splitMesh b) o 1 S‖ ≤ splitRotationStability n (Fintype.card κ) γ B *
        ‖gradOp μ (splitMesh b) o 1 (affineFamily (splitMesh b) _ A)‖ := by
  obtain ⟨S₀, hS₀, h1, h2⟩ := exists_polyStress_average hB hrot (affineFamily (splitMesh b) _ A)
  choose T hT using IsPolyStress.exists_affine hS₀
  obtain ⟨S₁, hS₁, h3, h4⟩ := exists_polyStress_local (μ := μ) (D := fun p => A p - T p.1) hb hz h𝓑
    hh hγ fun K R hR => by
      have h5 : ∀ i, simplexAverage (splitMesh b (K, i)) (fun x => frob o R ((A (K, i) - T K) x)) =
          simplexAverage (splitMesh b (K, i)) (fun x => frob o R (A (K, i) x)) -
            simplexAverage (splitMesh b (K, i)) fun x => frob o R (S₀.val K x) := fun i => by
        have hc : ∀ g : V →ᵃ[ℝ] V →L[ℝ] V, Continuous fun x => frob o R (g x) := fun g =>
          continuous_finsetSum _ fun k _ => continuous_const.inner
            (g.continuous_of_finiteDimensional.clm_apply continuous_const)
        rw [show (fun x => frob o R (S₀.val K x)) = fun x => frob o R (T K x) from
          funext fun x => congrArg _ (hT K x).symm,
          ← simplexAverage_sub (hc _).continuousOn (hc _).continuousOn]
        refine simplexAverage_congr fun x _ => ?_
        rw [eq_sub_iff_add_eq, ← frob_add_right]
        exact congrArg (frob o R) (sub_add_cancel (A (K, i) x) (T K x))
      rw [sum_congr rfl fun i _ => h5 i, sum_sub_distrib, h1 K R hR, sub_eq_zero]
      rfl
  have h5 := toSplit_mem_polyStress hz hS₀
  have h6 := Submodule.add_mem _ h5 hS₁
  refine ⟨toSplit b _ S₀ + S₁, ?_, fun p x R hR => ?_, ?_⟩
  · rw [Prod.mk_add_mk, add_zero] at h6
    exact h6
  · refine (frob_add_left o (S₀.val p.1 x) (S₁.val p x) R).trans ?_
    rw [h3 p x R hR, ← hT, ← frob_add_left]
    exact congrArg (frob o · R) (add_sub_cancel (T p.1 x) (A p x))
  · set a := ‖gradOp μ (splitMesh b) o 1 (affineFamily (splitMesh b) _ A)‖
    have h7 : ‖gradOp μ (splitMesh b) o 1 (affineFamily (splitMesh b) _ fun p => A p - T p.1)‖ ≤
        (1 + B) * a := by
      have h8 : affineFamily (splitMesh b) _ (fun p => A p - T p.1) =
          affineFamily (splitMesh b) _ A - toSplit b _ S₀ := Subtype.ext (funext fun p =>
        funext fun x => congrArg (A p x - ·) (hT p.1 x))
      rw [h8, map_sub]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_gradOp_toSplit]
      linarith
    have h8 := h4.trans (mul_le_mul_of_nonneg_left h7 (by positivity))
    rw [map_add, splitRotationStability]
    refine (norm_add_le _ _).trans ?_
    rw [norm_gradOp_toSplit]
    linarith

/-- **Linear stresses with weak symmetry on the split of a mesh**, with all the discontinuous linear
rotations, are stable if on the mesh the piecewise constant rotations are tested by stresses without
divergence. -/
theorem isStableStress_split [Nonempty κ] {h : 𝒯 → ℝ} {β γ B R : ℝ} {x₀ : V} (hB : 0 ≤ B)
    (hb : IsConformingMesh b 𝓑)
    (hz : ∀ K L, K ≠ L → univ.centroid ℝ (b K) ∉ convexHull ℝ (Set.range (b L)))
    (h𝓑 : ∀ F ∈ 𝓑, ∃ K i, F = meshFace b K i) (hR : ∀ K i, ‖b K i - x₀‖ ≤ R)
    (hh : ∀ K i j, ‖b K i - b K j‖ ≤ h K)
    (hγ : ∀ K, (∑ k, ∑ i, ((b K).coord i).linear (o k) ^ 2) * h K ^ 2 ≤ γ) (hβ : 0 < β)
    (hl : HasInfSup μ (splitMesh b) 𝓑 (brokenPoly (splitMesh b) 1) β)
    (hrot : ∀ A ∈ skewFamily (p0Pressure μ b), ∃ S : brokenContinuous b (V →L[ℝ] V),
      (S, 0) ∈ polyStress μ b o 1 ∧ ‖gradOp μ b o 1 (affineFamily b _ A)‖ ^ 2 ≤
        ⟪gradOp μ b o 1 (affineFamily b _ A), gradOp μ b o 1 S⟫_ℝ ∧
      ‖gradOp μ b o 1 S‖ ≤ B * ‖gradOp μ b o 1 (affineFamily b _ A)‖) :
    IsStableStress (devOp μ (splitMesh b) o) (traceOp μ (splitMesh b)) (stressDivOp μ (splitMesh b))
      (Fintype.card κ) (polyStress μ (splitMesh b) o 1)
      (LinearMap.range (constantOp μ (splitMesh b)))
      (LinearMap.range (rotationOp μ (splitMesh b) o (brokenP1Pressure μ (splitMesh b))))
      (Fintype.card κ * √(Fintype.card κ) / β)
      (√(rt0Stability n ((n + 3) ^ 2 * γ) R / β ^ 2 + (R / (n + 1)) ^ 2) *
        (1 + splitRotationStability n (Fintype.card κ) γ B))
      (splitRotationStability n (Fintype.card κ) γ B) := by
  refine isStableStress_of_rotations (h := fun p => h p.1) (x₀ := x₀)
    (𝓥 := lagrangeVelocity (splitMesh b) 𝓑 2) (by unfold splitRotationStability; positivity)
    (isStressSpace_polyStress le_rfl (hb.split hz) le_rfl) (hb.split hz)
    (fun p j => ?_) (fun p j m => norm_sub_le_of_mem_convexHull (hh p.1)
      (splitBasis_mem_convexHull _ _ _) (splitBasis_mem_convexHull _ _ _)) (fun p => ?_) hβ hl
    (brokenPoly_mono zero_le_one) (fun _ hτ => hτ.trace_mem) fun A hA => ?_
  · have h2 := convexHull_min (s := Set.range (b p.1)) (t := Metric.closedBall x₀ R) (by
      rintro _ ⟨i, rfl⟩
      exact mem_closedBall_iff_norm.2 (hR p.1 i)) (convex_closedBall _ _)
    exact mem_closedBall_iff_norm.1 (h2 (splitBasis_mem_convexHull (b p.1) p.2 j))
  · refine (mul_le_mul_of_nonneg_right (sum_le_sum fun k _ =>
      sum_coord_splitBasis_sq_le (b p.1) p.2 (o k)) (sq_nonneg _)).trans ?_
    rw [← mul_sum, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hγ p.1) (by positivity)
  · obtain ⟨S, hS, h1, h2⟩ := exists_polyStress_split hB hb hz h𝓑 hh hγ hrot A
    refine ⟨S, hS, le_of_eq ?_, h2⟩
    rw [← real_inner_self_eq_norm_sq, BrokenL2.inner_def, BrokenL2.inner_def]
    refine sum_congr rfl fun p _ => congrArg _ (simplexAverage_congr fun x _ => ?_)
    refine (inner_gradL_one (A p x) (A p x)).trans (Eq.trans ?_
      (inner_gradL_one (o := o) (A p x) (S.val p x)).symm)
    rw [frob_comm o (A p x) (S.val p x), h1 p x _ (hA.1 p x)]

/-- **The element of Johnson, Křížek and Mercier**, in any dimension: on the split of every simplex
with its barycentre, symmetric stresses with linear rows and continuous normal component, and
piecewise constant displacements. -/
theorem johnsonMercier_stable [Nonempty κ] {h : 𝒯 → ℝ} {N : ℕ} {ρ γ β β' R : ℝ} {x₀ : V}
    (hb : IsConformingMesh b 𝓑)
    (hr : IsRegularMesh b o (fun K => μ.real (convexHull ℝ (Set.range (b K)))) h N ρ γ)
    (hc : ∀ K i, ((faceGraph b).induce {L | b K i ∈ Set.range (b L)}).Preconnected)
    (hz : ∀ K L, K ≠ L → univ.centroid ℝ (b K) ∉ convexHull ℝ (Set.range (b L)))
    (h𝓑 : ∀ F ∈ 𝓑, ∃ K i, F = meshFace b K i) (hR : ∀ K i, ‖b K i - x₀‖ ≤ R) (hβ : 0 < β)
    (hl : HasInfSup μ (splitMesh b) 𝓑 (brokenPoly (splitMesh b) 1) β) (hβ' : 0 < β')
    (hl' : HasInfSup μ b 𝓑 (brokenPoly b 0) β') :
    IsStableStress (devOp μ (splitMesh b) o) (traceOp μ (splitMesh b)) (stressDivOp μ (splitMesh b))
      (Fintype.card κ) (symmStress μ (splitMesh b) o 1)
      (LinearMap.range (constantOp μ (splitMesh b))) ⊥ (Fintype.card κ * √(Fintype.card κ) / β)
      (√(rt0Stability n ((n + 3) ^ 2 * γ) R / β ^ 2 + (R / (n + 1)) ^ 2) *
        (1 + splitRotationStability n (Fintype.card κ) γ (Fintype.card κ *
          (afwStability n (Fintype.card κ) N ρ γ / β' + √2) / 2))) 0 := by
  have h0 := afwStability_nonneg n (Fintype.card κ) N ρ γ
  exact isStableStress_symmStress (isStableStress_split (by positivity) hb hz h𝓑 hR
    (fun K => hr.edge_le K 0 K (mem_meshStar.2 ⟨0, rfl⟩)) hr.height_le hβ hl fun A hA =>
      afw_inf_sup hb hr hc h𝓑 hβ' (fun q hq => hl' (affineFamily b ℝ q)
        (affineFamily_mem_brokenPoly_zero hq) hq.1) hA)

end NumericalAnalysis
