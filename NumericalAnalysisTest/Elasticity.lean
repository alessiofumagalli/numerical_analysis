/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FiniteElement.ElasticityMixed
public import NumericalAnalysis.FiniteElement.Locking
public import NumericalAnalysisTest.Mesh

/-!
# The hypotheses on the exact solutions can be satisfied

Every displacement of class `C²` that is zero on the faces in `𝓓` is the exact solution of the
problem of linear elasticity, for the force that it determines. An example that is not zero, on the
mesh of two simplices, is a product of barycentric coordinates.
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace NumericalAnalysis.Test

variable {n : ℕ} {𝒯 κ V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Fintype κ]

/-- **Exact solutions of elasticity exist**: the force is minus the divergence of the stress. -/
theorem exists_isElasticSolution (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) {𝓓 : Set (Set V)}
    (o : OrthonormalBasis κ ℝ V) (G l : ℝ) {u : V → V} (hu : ContDiff ℝ 2 u)
    (h0 : ∀ F ∈ 𝓓, ∀ x ∈ convexHull ℝ F, u x = 0) :
    ∃ f s s', IsElasticSolution b 𝓓 ∅ o G l f u (fun _ => fderiv ℝ u) s s' := by
  classical
  have h1 : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  -- the row `i` of the stress, as a linear function of the gradient
  let H : (V →L[ℝ] V) →L[ℝ] V →L[ℝ] V := LinearMap.toContinuousLinearMap
    { toFun := hooke G l
      map_add' := fun A B => by
        simp only [hooke, symPart, map_add, ContinuousLinearMap.toLinearMap_add]
        module
      map_smul' := fun r A => by
        simp only [hooke, symPart, map_smulₛₗ, conj_trivial, ContinuousLinearMap.toLinearMap_smul,
          RingHom.id_apply, smul_eq_mul]
        module }
  let s : κ → 𝒯 → V → V := fun i _ x => H (fderiv ℝ u x) (o i)
  have h2 : ∀ i K, ContDiff ℝ 1 (s i K) := fun i K =>
    (H.contDiff.comp h1).clm_apply contDiff_const
  let f : 𝒯 → V → V := fun K x => ∑ i, (-LinearMap.trace ℝ V (fderiv ℝ (s i K) x)) • o i
  refine ⟨f, s, fun i K => fderiv ℝ (s i K), ⟨fun K x _ =>
    ((hu.differentiable two_ne_zero) x).hasFDerivAt.hasFDerivWithinAt,
    fun K => h1.continuous.continuousOn⟩, h0, ?_⟩
  exact {
    row := fun i K x _ w => by
      change ⟪hooke G l (fderiv ℝ u x) (o i), w⟫_ℝ = ⟪o i, hooke G l (fderiv ℝ u x) w⟫_ℝ
      conv_lhs => rw [← adjoint_hooke, ContinuousLinearMap.adjoint_inner_left]
    hasFDerivWithinAt := fun i K x _ =>
      (((h2 i K).differentiable one_ne_zero) x).hasFDerivAt.hasFDerivWithinAt
    continuousOn := fun i K => ((h2 i K).continuous_fderiv one_ne_zero).continuousOn
    normal := fun _ _ _ _ _ _ _ _ => rfl
    normal_eq_zero := fun _ _ _ h => h.elim
    eq := fun i K x _ => by
      simp only [f, inner_sum, real_inner_smul_right, o.inner_eq_ite]
      simp }

/-! ### A solution that is not zero, on the mesh of two simplices -/

omit [FiniteDimensional ℝ V] in
theorem coord_mirror (b : AffineBasis (Fin (n + 2)) ℝ V) (i : Fin (n + 2)) (x : V) :
    (mirror b).coord i (fold b x) = b.coord i x := by
  have h := affine_apply_eq_sum b (((mirror b).coord i).comp (fold b)) x
  rw [AffineMap.comp_apply] at h
  rw [h, Finset.sum_eq_single i]
  · rw [AffineMap.comp_apply, ← mirror_apply, AffineBasis.coord_apply_eq, smul_eq_mul, mul_one]
  · intro j _ hj
    rw [AffineMap.comp_apply, ← mirror_apply, AffineBasis.coord_apply_ne _ hj.symm, smul_zero]
  · exact fun h => absurd (Finset.mem_univ i) h

/-- The product of the coordinates that vanish on the boundary. -/
noncomputable def bubble (b : AffineBasis (Fin (n + 2)) ℝ V) (e x : V) : V :=
  (∏ i ∈ Finset.univ.erase 0, b.coord i x * (mirror b).coord i x) • e

theorem contDiff_bubble (b : AffineBasis (Fin (n + 2)) ℝ V) (e : V) {k : ℕ∞} :
    ContDiff ℝ k (bubble b e) :=
  (contDiff_prod fun i _ =>
    (contDiff_affineMap (b.coord i)).mul (contDiff_affineMap ((mirror b).coord i))).smul
      contDiff_const

omit [FiniteDimensional ℝ V] in
theorem bubble_eq_zero (b : AffineBasis (Fin (n + 2)) ℝ V) (e : V) :
    ∀ F ∈ twoBoundary b, ∀ x ∈ convexHull ℝ F, bubble b e x = 0 := by
  rintro _ ⟨K, i, hi, rfl⟩ x hx
  have h := coord_eq_zero_of_mem_meshFace hx
  rw [bubble, Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩), zero_smul]
  cases K
  · rw [show b.coord i x = 0 from h, zero_mul]
  · rw [show (mirror b).coord i x = 0 from h, mul_zero]

omit [FiniteDimensional ℝ V] in
theorem exists_bubble_ne_zero (b : AffineBasis (Fin (n + 2)) ℝ V) {e : V} (he : e ≠ 0) :
    ∃ x, bubble b e x ≠ 0 := by
  set s : Finset (Fin (n + 2)) := Finset.univ.erase 0
  have hs : s.Nonempty := ⟨1, by simp [s]⟩
  have hs' : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  have h0 : b.coord 0 (s.centroid ℝ b) = 0 := by
    rw [Finset.centroid_def]
    exact b.coord_apply_combination_of_notMem (by simp [s])
      (s.sum_centroidWeights_eq_one_of_nonempty ℝ hs)
  have h1 : fold b (s.centroid ℝ b) = s.centroid ℝ b := by
    rw [fold_apply, h0, zero_smul, add_zero]
  refine ⟨s.centroid ℝ b, smul_ne_zero (Finset.prod_ne_zero_iff.2 fun i hi => ?_) he⟩
  have h2 := coord_mirror b i (s.centroid ℝ b)
  rw [h1] at h2
  rw [h2, b.coord_apply_centroid hi]
  exact mul_ne_zero (inv_ne_zero hs') (inv_ne_zero hs')

/-- **A problem of linear elasticity with a solution that is not zero**, in any dimension, on a
conforming mesh, with `u = 0` on the whole boundary. -/
theorem exists_isElasticSolution_ne_zero [Nontrivial V] (b : AffineBasis (Fin (n + 2)) ℝ V)
    (o : OrthonormalBasis κ ℝ V) (G l : ℝ) :
    ∃ u f s s', IsConformingMesh (twoMesh b) (twoBoundary b) ∧ (∃ x, u x ≠ 0) ∧
      IsElasticSolution (twoMesh b) (twoBoundary b) ∅ o G l f u (fun _ => fderiv ℝ u) s s' := by
  obtain ⟨e, he⟩ := exists_ne (0 : V)
  obtain ⟨f, s, s', h⟩ := exists_isElasticSolution (twoMesh b) o G l
    (contDiff_bubble b e (k := 2)) (bubble_eq_zero b e)
  exact ⟨bubble b e, f, s, s', isConformingMesh_twoMesh b, exists_bubble_ne_zero b he, h⟩

end NumericalAnalysis.Test
