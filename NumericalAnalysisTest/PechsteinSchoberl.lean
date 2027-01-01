/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FiniteElement.PechsteinSchoberl
public import NumericalAnalysisTest.Elasticity

/-!
# The hypotheses on the element of Pechstein and Schöberl can be satisfied

On the mesh of two simplices, in any dimension `d ≥ 2`, the element is stable, and for a problem
with an exact solution that is not zero the discrete problem has one solution.
-/

@[expose] public section

open Finset MeasureTheory
open scoped InnerProductSpace

namespace NumericalAnalysis.Test

variable {n : ℕ} {κ V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Fintype κ] [MeasurableSpace V]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] in
/-- The common face is not on the boundary. -/
theorem notMem_twoBoundary (b : AffineBasis (Fin (n + 2)) ℝ V) (K L : Bool) (i j : Fin (n + 2))
    (hne : (K, i) ≠ (L, j)) (h : meshFace (twoMesh b) K i = meshFace (twoMesh b) L j) :
    meshFace (twoMesh b) K i ∉ twoBoundary b := by
  have h0 : ∀ {K L : Bool} {i j : Fin (n + 2)}, (K, i) ≠ (L, j) →
      meshFace (twoMesh b) K i = meshFace (twoMesh b) L j → i = 0 := fun {K L i j} hne h => by
    rcases eq_or_ne K L with rfl | hKL
    · exact absurd (congrArg (Prod.mk K) (eq_of_meshFace_eq b h)) hne
    · exact eq_zero_of_meshFace_eq b hKL h
  rintro ⟨M, k, hk, h1⟩
  rcases eq_or_ne (K, i) (M, k) with h2 | h2
  · exact hk ((congrArg Prod.snd h2).symm.trans (h0 hne h))
  · exact hk (h0 h2.symm h1.symm)

omit [MeasurableSpace V] in
/-- The force of an exact solution is continuous on each simplex. -/
theorem continuousOn_force {𝒯 : Type*} {b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V} {𝓝 : Set (Set V)}
    {o : OrthonormalBasis κ ℝ V} {f : 𝒯 → V → V} {S : 𝒯 → V → V →L[ℝ] V} {s : κ → 𝒯 → V → V}
    {s' : κ → 𝒯 → V → V →L[ℝ] V} (h : IsEquilibrated b 𝓝 o f S s s') (K : 𝒯) :
    ContinuousOn (f K) (convexHull ℝ (Set.range (b K))) := by
  refine ContinuousOn.congr (f := fun x => ∑ i, (-LinearMap.trace ℝ V (s' i K x)) • o i)
    (continuousOn_finsetSum _ fun i _ => ((((LinearMap.trace ℝ V) ∘ₗ
      ContinuousLinearMap.coeLM ℝ).continuous_of_finiteDimensional.comp_continuousOn
        (h.continuousOn i K)).neg).smul continuousOn_const) fun x hx => ?_
  simp only [h.eq _ K x hx]
  exact (o.sum_repr' (f K x)).symm

/-- **The element is stable and the discrete problem has one solution**, for a problem with an exact
solution that is not zero. -/
theorem exists_normalStressSolution [Nontrivial V] [BorelSpace V] (μ : Measure V)
    [μ.IsAddHaarMeasure] (b : AffineBasis (Fin (n + 3)) ℝ V) (o : OrthonormalBasis κ ℝ V) {G l : ℝ}
    (hG : 0 < G) (hl : 0 ≤ l) :
    ∃ u f s s' C, (∃ x, u x ≠ 0) ∧ 0 ≤ C ∧ IsNormalStressStable μ (twoMesh b) o ∅ C ∧
      IsElasticSolution (twoMesh b) (twoBoundary b) ∅ o G l f u (fun _ => fderiv ℝ u) s s' ∧
      ∃! z : (Bool → V →ᵃ[ℝ] V →L[ℝ] V) × (Bool → V →ᵃ[ℝ] V),
        IsNormalStressSolution μ (twoMesh b) (twoBoundary b) ∅ o G l f z.1 z.2 := by
  obtain ⟨u, f, s, s', hb, hne, hu⟩ := exists_isElasticSolution_ne_zero b o G l
  have : Nonempty κ := o.toBasis.index_nonempty
  let h : Bool → ℝ := fun K => ∑ i, ∑ j, ‖twoMesh b K i - twoMesh b K j‖
  let c : Bool → ℝ := fun K => (∑ k, ∑ i, ((twoMesh b K).coord i).linear (o k) ^ 2) * h K ^ 2
  have hc : ∀ K, 0 ≤ c K := fun K => by positivity
  have hst : IsNormalStressStable μ (twoMesh b) o ∅ (normalStressStability n (∑ K, c K)) :=
    isNormalStressStable hb (notMem_twoBoundary b) (h := h)
      (fun K i j => (single_le_sum (f := fun j => ‖twoMesh b K i - twoMesh b K j‖)
        (fun _ _ => norm_nonneg _) (mem_univ j)).trans (single_le_sum
          (f := fun i => ∑ j, ‖twoMesh b K i - twoMesh b K j‖)
            (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) (mem_univ i)))
      (fun K => single_le_sum (f := c) (fun K _ => hc K) (mem_univ K)) (sum_nonneg fun K _ => hc K)
  refine ⟨u, f, s, s', _, hne, ?_, hst, hu, existsUnique_normalStressSolution hst hG hl
    (by rwa [Set.union_empty]) (by rw [Set.union_empty]; exact notMem_twoBoundary b)
      (fun K => ⟨K, 1, ⟨⟨K, 1, by simp, rfl⟩, Set.notMem_empty _⟩, SimpleGraph.Reachable.refl _⟩)
        (continuousOn_force hu.equilibrium)⟩
  have : 0 ≤ ∑ K, c K := sum_nonneg fun K _ => hc K
  exact mul_nonneg (by positivity) (Real.sqrt_nonneg _)

end NumericalAnalysis.Test
