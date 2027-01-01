/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FiniteElement.SplitDivergence
public import NumericalAnalysis.FiniteElement.BrezziPitkaranta
public import NumericalAnalysis.FiniteElement.WeakSymmetry

/-!
# Discontinuous linear pressures on the split of a mesh

Continuous velocities of degree two and discontinuous linear pressures, on the mesh divided with the
barycentres, are stable for the Stokes problem if on the initial mesh there are velocities of degree
two stable with the constant pressures. The divergence of the discrete velocities is a discrete
pressure, so the velocities without discrete divergence have divergence zero.

## Main results

* `sum_splitMesh`: integrals on the split of a mesh.
* `mem_lagrangeVelocity_split`: the velocities of the mesh are velocities of the split.
* `exists_splitVelocity`: pressures with mean zero on every simplex of the mesh.
* `split_stable`: the stability, with explicit constant; `scottVogelius_stable` in the plane.
* `trace_eq_zero_of_brokenP1Pressure`: without discrete divergence, without divergence.
-/

@[expose] public section

open Finset MeasureTheory
open scoped InnerProductSpace

namespace NumericalAnalysis

variable {n : ℕ} {𝒯 κ V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V} {𝓑 : Set (Set V)}

/-- A face of the split on the boundary is a face of the mesh. -/
theorem eq_of_meshFace_splitMesh_mem
    (hz : ∀ K L, K ≠ L → univ.centroid ℝ (b K) ∉ convexHull ℝ (Set.range (b L)))
    (h𝓑 : ∀ F ∈ 𝓑, ∃ K i, F = meshFace b K i) {K : 𝒯} {i j : Fin (n + 2)}
    (h : meshFace (splitMesh b) (K, i) j ∈ 𝓑) : j = i := by
  obtain ⟨L, l, h1⟩ := h𝓑 _ h
  rw [← meshFace_splitMesh_self L l] at h1
  by_cases hne : ((K, i), j) = ((L, l), l)
  · simp only [Prod.mk.injEq] at hne
    exact hne.2.trans hne.1.2.symm
  · rcases meshFace_splitMesh_eq hz hne h1 with ⟨h2, -⟩ | ⟨-, -, h2, h3⟩
    · exact h2
    · exact h2.symm.trans h3

/-- **The velocities of the mesh** are velocities of the split. -/
theorem mem_lagrangeVelocity_split {k : ℕ} {φ : 𝒯 → V → V} (hφ : φ ∈ lagrangeVelocity b 𝓑 k)
    (hz : ∀ K L, K ≠ L → univ.centroid ℝ (b K) ∉ convexHull ℝ (Set.range (b L)))
    (h𝓑 : ∀ F ∈ 𝓑, ∃ K i, F = meshFace b K i) :
    (fun p : 𝒯 × Fin (n + 2) => φ p.1) ∈ lagrangeVelocity (splitMesh b) 𝓑 k := by
  refine ⟨fun p l => polySimplex_le _ _ k (hφ.mem p.1 l), ?_, ?_⟩
  · rintro ⟨K, i⟩ ⟨L, l⟩ j m hf x hx
    by_cases hne : ((K, i), j) = ((L, l), m)
    · simp only [Prod.mk.injEq] at hne
      rw [hne.1.1]
    · rcases meshFace_splitMesh_eq hz hne hf with ⟨rfl, rfl, h1, -⟩ | ⟨-, rfl, -⟩
      · rw [meshFace_splitMesh_self] at hx
        exact hφ.trace_eq K L j m h1 x hx
      · rfl
  · rintro ⟨K, i⟩ j hf x hx
    obtain rfl := eq_of_meshFace_splitMesh_mem hz h𝓑 hf
    rw [meshFace_splitMesh_self] at hf hx
    exact hφ.trace_eq_zero K j hf x hx

/-- **The local velocities** of degree two, for a pressure on the split. -/
theorem splitVelocity_mem_lagrangeVelocity (Q : 𝒯 × Fin (n + 2) → V →ᵃ[ℝ] ℝ)
    (hz : ∀ K L, K ≠ L → univ.centroid ℝ (b K) ∉ convexHull ℝ (Set.range (b L)))
    (h𝓑 : ∀ F ∈ 𝓑, ∃ K i, F = meshFace b K i) :
    (fun p : 𝒯 × Fin (n + 2) => splitVelocity (b p.1) (fun i => Q (p.1, i)) p.2) ∈
      lagrangeVelocity (splitMesh b) 𝓑 2 := by
  have h0 : ∀ K i, ∀ x ∈ convexHull ℝ (meshFace b K i),
      splitVelocity (b K) (fun i => Q (K, i)) i x = 0 := fun K i x hx =>
    splitVelocity_eq_zero _ _ (coord_eq_zero_of_mem_meshFace hx)
  refine ⟨fun p l => splitVelocity_mem (b p.1) _ p.2 l, ?_, ?_⟩
  · rintro ⟨K, i⟩ ⟨L, l⟩ j m hf x hx
    by_cases hne : ((K, i), j) = ((L, l), m)
    · simp only [Prod.mk.injEq] at hne
      rw [hne.1.1, hne.1.2]
    · rcases meshFace_splitMesh_eq hz hne hf with ⟨rfl, rfl, h1, -⟩ | ⟨h1, rfl, rfl, rfl⟩
      · rw [meshFace_splitMesh_self] at hx
        exact (h0 K j x hx).trans (h0 L m x (h1 ▸ hx)).symm
      · have h2 := coord_eq_zero_of_mem_meshFace hx
        change (splitBasis (b L) m).coord l x = 0 at h2
        rw [coord_splitBasis_of_ne _ h1, sub_eq_zero] at h2
        exact splitVelocity_eq _ _ h2.symm
  · rintro ⟨K, i⟩ j hf x hx
    obtain rfl := eq_of_meshFace_splitMesh_mem hz h𝓑 hf
    rw [meshFace_splitMesh_self] at hx
    exact h0 K j x hx

variable [Fintype 𝒯] [Fintype κ] {o : OrthonormalBasis κ ℝ V} [MeasurableSpace V]
  [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]

/-- **The integral of a function of the mesh** on the split. -/
theorem sum_splitMesh {f : 𝒯 → V → ℝ}
    (hf : ∀ K, ContinuousOn (f K) (convexHull ℝ (Set.range (b K)))) :
    ∑ p : 𝒯 × Fin (n + 2), μ.real (convexHull ℝ (Set.range (splitMesh b p))) *
        simplexAverage (splitMesh b p) (f p.1) =
      ∑ K, μ.real (convexHull ℝ (Set.range (b K))) * simplexAverage (b K) (f K) := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun K _ => ?_
  rw [simplexAverage_eq_sum_split (b K) (hf K), smul_eq_mul, mul_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  change μ.real (convexHull ℝ (Set.range (splitBasis (b K) i))) * _ = _
  rw [measureReal_splitBasis, mul_left_comm (Measure.real _ _), ← mul_assoc]
  rfl

/-- The norm of a function of the mesh on the split. -/
theorem meshNorm_splitMesh {f : 𝒯 → V → ℝ}
    (hf : ∀ K, ContinuousOn (f K) (convexHull ℝ (Set.range (b K)))) :
    meshNorm μ (splitMesh b) (fun p => f p.1) = meshNorm μ b f := by
  simp only [meshNorm, brokenNorm, one_mul]
  exact congrArg Real.sqrt (sum_splitMesh (f := fun K x => f K x ^ 2) fun K => (hf K).pow 2)

/-- The norm of a gradient of the mesh on the split. -/
theorem gradNorm_splitMesh {A : 𝒯 → V → V →L[ℝ] V}
    (hA : ∀ K, ContinuousOn (A K) (convexHull ℝ (Set.range (b K)))) :
    gradNorm μ (splitMesh b) o (fun p => A p.1) = gradNorm μ b o A :=
  congrArg Real.sqrt (sum_splitMesh (f := fun K x => ∑ k, ‖A K x (o k)‖ ^ 2) fun K =>
    continuousOn_finsetSum _ fun _ _ => ((hA K).clm_apply continuousOn_const).norm.pow 2)

variable [FiniteDimensional ℝ V]

/-- The constant of the local velocities. -/
noncomputable def splitStability (n : ℕ) (γ : ℝ) : ℝ := 49 * (n + 2) ^ 4 * (n + 3) * γ

/-- **Pressures with mean zero on every simplex of the mesh**: they are divergences of velocities
that are zero on the faces of the mesh. -/
theorem exists_splitVelocity {h : 𝒯 → ℝ} {γ : ℝ}
    (hz : ∀ K L, K ≠ L → univ.centroid ℝ (b K) ∉ convexHull ℝ (Set.range (b L)))
    (h𝓑 : ∀ F ∈ 𝓑, ∃ K i, F = meshFace b K i) (hh : ∀ K i j, ‖b K i - b K j‖ ≤ h K)
    (hγ : ∀ K, (∑ k, ∑ i, ((b K).coord i).linear (o k) ^ 2) * h K ^ 2 ≤ γ)
    {Q : 𝒯 × Fin (n + 2) → V →ᵃ[ℝ] ℝ}
    (hQ : ∀ K, ∑ i, simplexAverage (splitMesh b (K, i)) (Q (K, i)) = 0) :
    ∃ v ∈ lagrangeVelocity (splitMesh b) 𝓑 2,
      (∀ p x, LinearMap.trace ℝ V (fderiv ℝ (v p) x) = Q p x) ∧
      gradNorm μ (splitMesh b) o (fun p => fderiv ℝ (v p)) ≤
        √(splitStability n γ) * meshNorm μ (splitMesh b) fun p => Q p := by
  have hv := splitVelocity_mem_lagrangeVelocity (𝓑 := 𝓑) Q hz h𝓑
  refine ⟨_, hv, fun p x => ?_, ?_⟩
  · rw [(hasFDerivAt_splitVelocity (b p.1) (fun i => Q (p.1, i)) p.2 x).fderiv]
    exact trace_splitVelocityDeriv (b p.1) (fun i => Q (p.1, i)) (hQ p.1) p.2 x
  · have hγ0 : ∀ K : 𝒯, 0 ≤ γ := fun K => le_trans (by positivity) (hγ K)
    rcases isEmpty_or_nonempty 𝒯 with h𝒯 | ⟨⟨K₀⟩⟩
    · simp [meshNorm, brokenNorm, gradNorm]
    have hS : 0 ≤ splitStability n γ := by
      have := hγ0 K₀
      unfold splitStability
      positivity
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [mul_pow, Real.sq_sqrt hS, gradNorm_sq, meshNorm_sq, Fintype.sum_prod_type,
      Fintype.sum_prod_type, mul_sum]
    refine sum_le_sum fun K _ => ?_
    set m := μ.real (convexHull ℝ (Set.range (b K)))
    have hm : ∀ i, μ.real (convexHull ℝ (Set.range (splitMesh b (K, i)))) = ((n : ℝ) + 2)⁻¹ * m :=
      measureReal_splitBasis (b K) μ
    simp only [hm, ← mul_sum]
    have h1 : ∀ i, simplexAverage (splitMesh b (K, i)) (fun x => ∑ k, ‖fderiv ℝ
        (splitVelocity (b K) (fun i => Q (K, i)) i) x (o k)‖ ^ 2) ≤
          49 * (n + 2) ^ 2 * γ * splitSum (b K) fun i => Q (K, i) := fun i => by
      rw [← simplexAverage_const (splitMesh b (K, i)) (49 * (n + 2) ^ 2 * γ * _)]
      refine simplexAverage_mono (continuousOn_finsetSum _ fun k _ =>
        ((((isVelocity_of_mem_lagrange hv).contDiff (K, i)).continuous_fderiv
          one_ne_zero).clm_apply continuous_const).norm.pow 2 |>.continuousOn) continuousOn_const
        fun x hx => ?_
      simp only [(hasFDerivAt_splitVelocity (b K) (fun i => Q (K, i)) i x).fderiv]
      refine (sum_le_sum fun k _ => norm_splitVelocityDeriv_le (b K) _ (hh K) hx (o k)).trans ?_
      rw [← mul_sum]
      calc _ = 49 * (n + 2) ^ 2 * splitSum (b K) (fun i => Q (K, i)) *
            ((∑ k, ∑ i, ((b K).coord i).linear (o k) ^ 2) * h K ^ 2) := by ring
        _ ≤ 49 * (n + 2) ^ 2 * splitSum (b K) (fun i => Q (K, i)) * γ :=
            mul_le_mul_of_nonneg_left (hγ K) (mul_nonneg (by positivity)
              (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _))
        _ = _ := by ring
    have h2 : ∑ i, simplexAverage (splitMesh b (K, i)) (fun x => ∑ k, ‖fderiv ℝ
        (splitVelocity (b K) (fun i => Q (K, i)) i) x (o k)‖ ^ 2) ≤
          splitStability n γ *
            ∑ i, simplexAverage (splitMesh b (K, i)) fun x => Q (K, i) x ^ 2 := by
      refine (sum_le_sum fun i _ => h1 i).trans ?_
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h3 := mul_le_mul_of_nonneg_left (splitSum_le (b K) fun i => Q (K, i))
        (by have := hγ0 K; positivity : 0 ≤ (n + 2) * (49 * (n + 2) ^ 2 * γ))
      refine (le_of_eq (by push_cast; ring)).trans (h3.trans_eq ?_)
      unfold splitStability
      change _ = _ * ∑ i, simplexAverage (splitBasis (b K) i) fun x => Q (K, i) x ^ 2
      ring
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left h2 (mul_nonneg (by positivity) measureReal_nonneg)

section Stability

variable {𝓥 : Submodule ℝ (𝒯 → V → V)} {ν C : ℝ} {δ : 𝒯 → ℝ}

/-- **The discontinuous linear pressures** with average zero. -/
noncomputable def brokenP1Pressure (μ : Measure V) (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) :
    Submodule ℝ (𝒯 → V →ᵃ[ℝ] ℝ) :=
  LinearMap.ker (BrokenL2.integral μ ∘ₗ affineFamily b ℝ)

/-- **The piecewise constant pressures** with average zero. -/
def p0Pressure (μ : Measure V) (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) :
    Submodule ℝ (𝒯 → V →ᵃ[ℝ] ℝ) where
  carrier := {q | q ∈ brokenP1Pressure μ b ∧ ∀ K, ∃ c, q K = AffineMap.const ℝ V c}
  add_mem' hq hr := ⟨Submodule.add_mem _ hq.1 hr.1, fun K => by
    obtain ⟨c, hc⟩ := hq.2 K
    obtain ⟨c', hc'⟩ := hr.2 K
    exact ⟨c + c', (congrArg₂ (· + ·) hc hc').trans (AffineMap.ext fun _ => rfl)⟩⟩
  zero_mem' := ⟨Submodule.zero_mem _, fun _ => ⟨0, rfl⟩⟩
  smul_mem' r q hq := ⟨Submodule.smul_mem _ r hq.1, fun K => by
    obtain ⟨c, hc⟩ := hq.2 K
    exact ⟨r • c, (congrArg (r • ·) hc).trans (AffineMap.ext fun _ => rfl)⟩⟩

omit [BorelSpace V] [μ.IsAddHaarMeasure] in
theorem affineFamily_mem_brokenPoly_zero {q : 𝒯 → V →ᵃ[ℝ] ℝ} (hq : q ∈ p0Pressure μ b) :
    affineFamily b ℝ q ∈ brokenPoly b 0 := fun K => by
  obtain ⟨c, hc⟩ := hq.2 K
  exact (congrArg (fun g : V →ᵃ[ℝ] ℝ => (g : V → ℝ) ∈ polySimplex (b K) 0) hc).mpr
    (const_mem_polySimplex c 0)

omit [Fintype 𝒯] [MeasurableSpace V] [BorelSpace V] in
/-- The divergence of a velocity of degree two is affine. -/
theorem exists_affine_divergence {v : 𝒯 → V → V} (hv : v ∈ lagrangeVelocity b 𝓑 2) (K : 𝒯) :
    ∃ g : V →ᵃ[ℝ] ℝ, ∀ x, g x = LinearMap.trace ℝ V (fderiv ℝ (v K) x) := by
  let o := stdOrthonormalBasis ℝ V
  obtain ⟨g, hg⟩ := exists_affineMap_eq ((polySimplex (b K) (2 - 1)).sum_mem
    fun k (_ : k ∈ univ) => inner_fderiv_mem_polySimplex hv K (o k) (o k))
  refine ⟨g, fun x => ?_⟩
  rw [LinearMap.trace_eq_sum_inner _ o, hg, Finset.sum_apply]
  rfl

/-- **Divergences with given averages**: if the velocities `𝓥` are stable with the piecewise
constant pressures, there is a velocity whose divergence has the averages of `q` on the
simplices. -/
theorem IsWeaklyStable.exists_average_eq [FiniteDimensional ℝ 𝓥] (hν : 0 < ν)
    (hb : IsConformingMesh b 𝓑) (h𝓥 : ∀ φ ∈ 𝓥, IsVelocity b 𝓑 φ)
    (hs : IsWeaklyStable μ b o ν δ 𝓥 (p0Pressure μ b) 0 C) {q : brokenContinuous b ℝ}
    (hq : BrokenL2.integral μ q = 0) :
    ∃ v ∈ 𝓥, (∀ K, simplexAverage (b K) (fun x => LinearMap.trace ℝ V (fderiv ℝ (v K) x)) =
        simplexAverage (b K) (q.val K)) ∧
      √ν * gradNorm μ b o (fun K => fderiv ℝ (v K)) ≤ C * meshNorm μ b q.val := by
  let P : p0Pressure μ b →ₗ[ℝ] BrokenL2 μ b ℝ := affineFamily b ℝ ∘ₗ Submodule.subtype _
  have hPn : ∀ r : p0Pressure μ b, ‖P r‖ = meshNorm μ b fun K => r.val K := fun r =>
    norm_eq_brokenNorm (fun _ => zero_le_one) fun K x => by
      change ‖r.val K x‖ ^ 2 = _
      rw [Real.norm_eq_abs, sq_abs, one_mul]
  have hqn : ‖(show BrokenL2 μ b ℝ from q)‖ = meshNorm μ b q.val :=
    norm_eq_brokenNorm (fun _ => zero_le_one) fun K x => by
      change ‖q.val K x‖ ^ 2 = _
      rw [Real.norm_eq_abs, sq_abs, one_mul]
  obtain ⟨v, h1, h2⟩ := exists_forall_inner_eq (G := gradOp μ b o ν ∘ₗ velocityGrad h𝓥)
    (D := divOp μ b ∘ₗ velocityGrad h𝓥) (P := P) hs.right_nonneg
    (fun v h => ((norm_divOp_le hν _).trans_eq (by
      change _ * ‖gradOp μ b o ν (velocityGrad h𝓥 v)‖ = 0
      exact mul_eq_zero_of_right _ h)).antisymm (norm_nonneg _))
    (fun r => by
      obtain ⟨v, hv, h3, h4⟩ := hs.exists_velocity r.val r.property
      refine ⟨⟨v, hv⟩, ?_, ?_⟩
      · rw [hPn]
        rw [zero_mul, zero_mul, add_zero] at h3
        refine h3.trans_eq (sum_congr rfl fun K _ => congrArg _
          (simplexAverage_congr fun x _ => mul_comm _ _))
      · rw [hPn]
        exact (norm_gradOp hν.le _).trans_le h4) q
  have hv := h𝓥 v v.property
  refine ⟨v, v.property, ?_, ?_⟩
  · set D : 𝒯 → V → ℝ := fun K x => LinearMap.trace ℝ V (fderiv ℝ (v.val K) x)
    set r : 𝒯 → ℝ := fun K => simplexAverage (b K) (D K) - simplexAverage (b K) (q.val K)
    have hr : (fun K => AffineMap.const ℝ V (r K)) ∈ p0Pressure μ b := by
      refine ⟨?_, fun K => ⟨_, rfl⟩⟩
      change ∑ K, μ.real (convexHull ℝ (Set.range (b K))) * simplexAverage (b K)
        (fun _ => r K) = 0
      simp only [simplexAverage_const, r, mul_sub, sum_sub_distrib]
      exact (congrArg₂ (· - ·) (hv.isDisplacement.sum_divergence_eq_zero μ hb) hq).trans
        (sub_zero 0)
    have h3 := h1 ⟨_, hr⟩
    have h4 : ∀ f : 𝒯 → V → ℝ, ∑ K, μ.real (convexHull ℝ (Set.range (b K))) *
        simplexAverage (b K) (fun x => f K x * r K) =
          ∑ K, μ.real (convexHull ℝ (Set.range (b K))) * (r K * simplexAverage (b K) (f K)) :=
      fun f => sum_congr rfl fun K _ => congrArg _ (by
        rw [← smul_eq_mul, ← simplexAverage_smul]
        exact simplexAverage_congr fun x _ => mul_comm _ _)
    have h5 := (h4 D).symm.trans (h3.trans (h4 q.val))
    rw [← sub_eq_zero, ← sum_sub_distrib] at h5
    have h6 : ∑ K, μ.real (convexHull ℝ (Set.range (b K))) * r K ^ 2 = 0 := by
      rw [← h5]
      refine sum_congr rfl fun K _ => ?_
      simp only [r]
      ring
    intro K
    have h7 := (sum_eq_zero_iff_of_nonneg fun K _ =>
      mul_nonneg measureReal_nonneg (sq_nonneg _)).1 h6 K (mem_univ K)
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
      ((mul_eq_zero.1 h7).resolve_left (measureReal_convexHull_pos μ (b K)).ne'))
  · rw [← hqn]
    exact (norm_gradOp hν.le (velocityGrad h𝓥 v)).symm.trans_le h2

omit [BorelSpace V] [μ.IsAddHaarMeasure] [FiniteDimensional ℝ V] in
/-- The triangle inequality in `L²`. -/
theorem meshNorm_sub_le {f g : 𝒯 → V → ℝ}
    (hf : ∀ K, ContinuousOn (f K) (convexHull ℝ (Set.range (b K))))
    (hg : ∀ K, ContinuousOn (g K) (convexHull ℝ (Set.range (b K)))) :
    meshNorm μ b (fun K => f K - g K) ≤ meshNorm μ b f + meshNorm μ b g := by
  have h : ∀ k : BrokenL2 μ b ℝ, ‖k‖ = meshNorm μ b k.val := fun k =>
    norm_eq_brokenNorm (fun _ => zero_le_one) fun K x => by
      rw [Real.norm_eq_abs, sq_abs, one_mul]
  let F : BrokenL2 μ b ℝ := ⟨f, hf⟩
  let G : BrokenL2 μ b ℝ := ⟨g, hg⟩
  have h1 := norm_sub_le F G
  rw [h, h, h] at h1
  exact h1

omit [BorelSpace V] [μ.IsAddHaarMeasure] [FiniteDimensional ℝ V] in
/-- The triangle inequality for the gradients. -/
theorem gradNorm_add_le {v w : 𝒯 → V → V} (hv : IsVelocity b 𝓑 v) (hw : IsVelocity b 𝓑 w) :
    gradNorm μ b o (fun K => fderiv ℝ ((v + w) K)) ≤
      gradNorm μ b o (fun K => fderiv ℝ (v K)) + gradNorm μ b o fun K => fderiv ℝ (w K) := by
  have h1 := norm_add_le (gradOp μ b o 1 hv.grad) (gradOp μ b o 1 hw.grad)
  rw [← map_add, norm_gradOp zero_le_one, norm_gradOp zero_le_one, norm_gradOp zero_le_one,
    Real.sqrt_one, one_mul, one_mul, one_mul] at h1
  refine le_of_eq_of_le (congrArg (gradNorm μ b o) (funext fun K => funext fun x => ?_)) h1
  exact fderiv_add ((hv.contDiff K).differentiable one_ne_zero x)
    ((hw.contDiff K).differentiable one_ne_zero x)

/-- **Pressures of the split with the averages on the mesh**: a velocity of the mesh whose
divergence has the average of `q` on every simplex of the mesh. -/
theorem IsWeaklyStable.exists_average_eq_split [FiniteDimensional ℝ 𝓥] (hν : 0 < ν)
    (hb : IsConformingMesh b 𝓑) (h𝓥 : ∀ φ ∈ 𝓥, IsVelocity b 𝓑 φ)
    (hs : IsWeaklyStable μ b o ν δ 𝓥 (p0Pressure μ b) 0 C) {q : 𝒯 × Fin (n + 2) → V →ᵃ[ℝ] ℝ}
    (hq : q ∈ brokenP1Pressure μ (splitMesh b)) :
    ∃ v ∈ 𝓥, (∀ K, simplexAverage (b K) (fun x => LinearMap.trace ℝ V (fderiv ℝ (v K) x)) =
        ((n : ℝ) + 2)⁻¹ * ∑ i, simplexAverage (splitMesh b (K, i)) (q (K, i))) ∧
      √ν * gradNorm μ b o (fun K => fderiv ℝ (v K)) ≤
        C * meshNorm μ (splitMesh b) fun p => q p := by
  have hm : ∀ p : 𝒯 × Fin (n + 2), μ.real (convexHull ℝ (Set.range (splitMesh b p))) =
      ((n : ℝ) + 2)⁻¹ * μ.real (convexHull ℝ (Set.range (b p.1))) := fun p =>
    measureReal_splitBasis (b p.1) μ p.2
  have hn : ((n : ℝ) + 2) ≠ 0 := by positivity
  have hqc : ∀ p, Continuous (q p) := fun p => (q p).continuous_of_finiteDimensional
  -- the averages on the simplices of the mesh
  set c : 𝒯 → ℝ := fun K => ((n : ℝ) + 2)⁻¹ * ∑ i, simplexAverage (splitMesh b (K, i)) (q (K, i))
  let q₀ : brokenContinuous b ℝ := ⟨fun K _ => c K, fun _ => continuousOn_const⟩
  have hq₀ : BrokenL2.integral μ q₀ = 0 := by
    refine Eq.trans ?_ (LinearMap.mem_ker.1 hq)
    change ∑ K, _ * simplexAverage (b K) (fun _ => c K) = ∑ p : 𝒯 × Fin (n + 2), _
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun K _ => ?_
    rw [simplexAverage_const]
    change _ = ∑ i, μ.real (convexHull ℝ (Set.range (splitMesh b (K, i)))) *
      simplexAverage (splitMesh b (K, i)) (q (K, i))
    simp only [hm, ← mul_sum, c]
    ring
  have hq₀n : meshNorm μ b q₀.val ≤ meshNorm μ (splitMesh b) fun p => q p := by
    refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
    rw [meshNorm_sq, meshNorm_sq, Fintype.sum_prod_type]
    refine sum_le_sum fun K _ => ?_
    change _ * simplexAverage (b K) (fun _ => c K ^ 2) ≤ _
    simp only [hm, ← mul_sum]
    rw [simplexAverage_const, mul_right_comm, mul_comm _ (μ.real _)]
    refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
    have h1 := sq_sum_le_card_mul_sum_sq (s := univ)
      (f := fun i => simplexAverage (splitMesh b (K, i)) (q (K, i)))
    have h2 : ∑ i, simplexAverage (splitMesh b (K, i)) (q (K, i)) ^ 2 ≤
        ∑ i, simplexAverage (splitMesh b (K, i)) fun x => q (K, i) x ^ 2 :=
      sum_le_sum fun i _ => by
        have h3 := norm_simplexAverage_sq_le (p := splitMesh b (K, i)) (hqc (K, i)).continuousOn
        simpa only [Real.norm_eq_abs, sq_abs] using h3
    rw [card_univ, Fintype.card_fin] at h1
    push_cast at h1
    rw [mul_pow, inv_pow, sq (_ + _), mul_inv, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [inv_mul_le_iff₀ (by positivity)]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  obtain ⟨v, hv, h1, h2⟩ := hs.exists_average_eq hν hb h𝓥 hq₀
  exact ⟨v, hv, fun K => (h1 K).trans (simplexAverage_const (b K) (c K)),
    h2.trans (mul_le_mul_of_nonneg_left hq₀n hs.right_nonneg)⟩

/-- **The divergence has a right inverse on the split of a mesh**, from the velocities of degree two
to the discontinuous linear pressures, if on the mesh there are velocities of degree two that are
stable with the piecewise constant pressures. -/
theorem exists_velocity_split {h : 𝒯 → ℝ} {γ : ℝ} (hν : 0 < ν)
    (hb : IsConformingMesh b 𝓑)
    (hz : ∀ K L, K ≠ L → univ.centroid ℝ (b K) ∉ convexHull ℝ (Set.range (b L)))
    (h𝓑 : ∀ F ∈ 𝓑, ∃ K i, F = meshFace b K i) (hh : ∀ K i j, ‖b K i - b K j‖ ≤ h K)
    (hγ : ∀ K, (∑ k, ∑ i, ((b K).coord i).linear (o k) ^ 2) * h K ^ 2 ≤ γ)
    (h𝓥 : 𝓥 ≤ lagrangeVelocity b 𝓑 2)
    (hs : IsWeaklyStable μ b o ν δ 𝓥 (p0Pressure μ b) 0 C) :
    ∀ q ∈ brokenP1Pressure μ (splitMesh b), ∃ v ∈ lagrangeVelocity (splitMesh b) 𝓑 2,
      (∀ p x, LinearMap.trace ℝ V (fderiv ℝ (v p) x) = q p x) ∧
      √ν * gradNorm μ (splitMesh b) o (fun p => fderiv ℝ (v p)) ≤
        (C + √ν * √(splitStability n γ) * (1 + √(Fintype.card κ / ν) * C)) *
          meshNorm μ (splitMesh b) fun p => q p := by
  intro q hq
  have h𝓥' : ∀ φ ∈ 𝓥, IsVelocity b 𝓑 φ := fun φ hφ => isVelocity_of_mem_lagrange (h𝓥 hφ)
  have : FiniteDimensional ℝ 𝓥 := Submodule.finiteDimensional_of_le h𝓥
  have hqc : ∀ p, Continuous (q p) := fun p => (q p).continuous_of_finiteDimensional
  have hn : ((n : ℝ) + 2) ≠ 0 := by positivity
  obtain ⟨v₁, hv₁, h1, h2⟩ := hs.exists_average_eq_split hν hb h𝓥' hq
  -- the divergence of a velocity of degree two is affine
  choose g hg using exists_affine_divergence (h𝓥 hv₁)
  have hgc : ∀ K, Continuous (g K) := fun K => (g K).continuous_of_finiteDimensional
  have hQ : ∀ K, ∑ i, simplexAverage (splitMesh b (K, i)) (q (K, i) - g K) = 0 := fun K => by
    have h3 := simplexAverage_eq_sum_split (b K) (hgc K).continuousOn
    have h4 : simplexAverage (b K) (g K) =
        ((n : ℝ) + 2)⁻¹ * ∑ i, simplexAverage (splitMesh b (K, i)) (q (K, i)) := by
      rw [funext (hg K)]
      exact h1 K
    rw [h4, smul_eq_mul, mul_right_inj' (inv_ne_zero hn)] at h3
    have h5 : ∀ i, simplexAverage (splitMesh b (K, i)) (q (K, i) - g K) =
        simplexAverage (splitMesh b (K, i)) (q (K, i)) -
          simplexAverage (splitBasis (b K) i) (g K) := fun i =>
      simplexAverage_sub (hqc (K, i)).continuousOn (hgc K).continuousOn
    rw [sum_congr rfl fun i _ => h5 i, sum_sub_distrib, h3, sub_self]
  obtain ⟨v₂, hv₂, h3, h4⟩ := exists_splitVelocity (o := o) (μ := μ) hz h𝓑 hh hγ
    (Q := fun p => q p - g p.1) hQ
  have hv₁' := mem_lagrangeVelocity_split (h𝓥 hv₁) hz h𝓑
  have hV₁ := isVelocity_of_mem_lagrange hv₁'
  have hV₂ := isVelocity_of_mem_lagrange hv₂
  have hd : ∀ p x, fderiv ℝ (((fun p : 𝒯 × Fin (n + 2) => v₁ p.1) + v₂) p) x = fderiv ℝ (v₁ p.1) x +
      fderiv ℝ (v₂ p) x := fun p x =>
    fderiv_add ((hV₁.contDiff p).differentiable one_ne_zero x)
      ((hV₂.contDiff p).differentiable one_ne_zero x)
  refine ⟨_, Submodule.add_mem _ hv₁' hv₂, fun p x => ?_, ?_⟩
  · rw [hd]
    change LinearMap.trace ℝ V ((fderiv ℝ (v₁ p.1) x : V →ₗ[ℝ] V) + (fderiv ℝ (v₂ p) x :)) = _
    rw [map_add, h3, ← hg]
    exact add_sub_cancel _ _
  · have hV := h𝓥' v₁ hv₁
    set N := meshNorm μ (splitMesh b) fun p => q p
    have h5 : meshNorm μ (splitMesh b) (fun p => (q p - g p.1 : V →ᵃ[ℝ] ℝ)) ≤
        (1 + √(Fintype.card κ / ν) * C) * N := by
      refine (meshNorm_sub_le (f := fun p => q p) (g := fun p => g p.1)
        (fun p => (hqc p).continuousOn) fun p => (hgc p.1).continuousOn).trans ?_
      rw [meshNorm_splitMesh (f := fun K => g K) fun K => (hgc K).continuousOn, add_mul, one_mul,
        mul_assoc]
      refine add_le_add_right ?_ _
      have h6 := norm_divOp_le (μ := μ) (o := o) hν hV.grad
      rw [norm_divOp, norm_gradOp hν.le] at h6
      refine le_trans (le_of_eq (congrArg (meshNorm μ b) ?_)) (h6.trans
        (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)))
      exact funext fun K => funext (hg K)
    calc _ ≤ √ν * (gradNorm μ b o (fun K => fderiv ℝ (v₁ K)) +
          √(splitStability n γ) * ((1 + √(Fintype.card κ / ν) * C) * N)) := by
          refine mul_le_mul_of_nonneg_left ((gradNorm_add_le hV₁ hV₂).trans (add_le_add
            (le_of_eq ?_) (h4.trans (mul_le_mul_of_nonneg_left h5 (Real.sqrt_nonneg _)))))
            (Real.sqrt_nonneg _)
          exact gradNorm_splitMesh (A := fun K => fderiv ℝ (v₁ K)) fun K =>
            ((hV.contDiff K).continuous_fderiv one_ne_zero).continuousOn
      _ ≤ _ := by
          rw [mul_add]
          refine (add_le_add h2 le_rfl).trans_eq ?_
          ring

/-- **Discontinuous linear pressures are stable on the split of a mesh**, with continuous velocities
of degree two, if on the mesh there are velocities of degree two that are stable with the piecewise
constant pressures. -/
theorem split_stable {h : 𝒯 → ℝ} {γ : ℝ} {δ' : 𝒯 × Fin (n + 2) → ℝ} (hν : 0 < ν)
    (hb : IsConformingMesh b 𝓑)
    (hz : ∀ K L, K ≠ L → univ.centroid ℝ (b K) ∉ convexHull ℝ (Set.range (b L)))
    (h𝓑 : ∀ F ∈ 𝓑, ∃ K i, F = meshFace b K i) (hh : ∀ K i j, ‖b K i - b K j‖ ≤ h K)
    (hγ : ∀ K, (∑ k, ∑ i, ((b K).coord i).linear (o k) ^ 2) * h K ^ 2 ≤ γ)
    (h𝓥 : 𝓥 ≤ lagrangeVelocity b 𝓑 2)
    (hs : IsWeaklyStable μ b o ν δ 𝓥 (p0Pressure μ b) 0 C) :
    IsWeaklyStable μ (splitMesh b) o ν δ' (lagrangeVelocity (splitMesh b) 𝓑 2)
      (brokenP1Pressure μ (splitMesh b)) 0
      (C + √ν * √(splitStability n γ) * (1 + √(Fintype.card κ / ν) * C)) where
  left_nonneg := le_rfl
  right_nonneg := by
    have := hs.right_nonneg
    positivity
  exists_velocity q hq := by
    obtain ⟨v, hv, h1, h2⟩ := exists_velocity_split hν hb hz h𝓑 hh hγ h𝓥 hs q hq
    refine ⟨v, hv, le_of_eq ?_, h2⟩
    rw [zero_mul, zero_mul, add_zero, meshNorm_sq]
    simp only [h1, sq]

/-- **Velocities without discrete divergence** have divergence zero, for discontinuous linear
pressures. -/
theorem trace_eq_zero_of_brokenP1Pressure {v : 𝒯 → V → V} (hv : v ∈ lagrangeVelocity b 𝓑 2)
    (hb : IsConformingMesh b 𝓑) (h : ∀ r ∈ brokenP1Pressure μ b,
      ∑ K, μ.real (convexHull ℝ (Set.range (b K))) * simplexAverage (b K)
        (fun x => r K x * LinearMap.trace ℝ V (fderiv ℝ (v K) x)) = 0) (K : 𝒯) (x : V) :
    LinearMap.trace ℝ V (fderiv ℝ (v K) x) = 0 := by
  choose g hg using exists_affine_divergence hv
  have h1 : ∀ K, (g K : V → ℝ) = fun x => LinearMap.trace ℝ V (fderiv ℝ (v K) x) := fun K =>
    funext (hg K)
  have h2 : g ∈ brokenP1Pressure μ b := by
    refine LinearMap.mem_ker.2 (Eq.trans (sum_congr rfl fun K _ => ?_)
      ((isVelocity_of_mem_lagrange hv).isDisplacement.sum_divergence_eq_zero μ hb))
    exact congrArg (fun f => _ * simplexAverage (b K) f) (h1 K)
  have h3 : meshNorm μ b (fun K => g K) = 0 := by
    rw [← sq_eq_zero_iff, meshNorm_sq, ← h g h2]
    simp only [← hg, sq]
  rw [← hg, eq_zero_of_meshNorm_eq_zero h3]
  rfl

/-- **The pair of Scott and Vogelius in the plane**, on the split of a mesh: continuous velocities
of degree two and discontinuous linear pressures are stable, from the pair of Bernardi and Raugel on
the mesh. -/
theorem scottVogelius_stable {b : 𝒯 → AffineBasis (Fin 3) ℝ V} {h : 𝒯 → ℝ} {N : ℕ} {ρ γ β : ℝ}
    {η : Set V → V} {δ' : 𝒯 × Fin 3 → ℝ} (hν : 0 < ν) (hη : IsFaceNormal b η)
    (hb : IsConformingMesh b 𝓑)
    (hr : IsRegularMesh b o (fun K => μ.real (convexHull ℝ (Set.range (b K)))) h N ρ γ)
    (hc : ∀ K i, ((faceGraph b).induce {L | b K i ∈ Set.range (b L)}).Preconnected)
    (hz : ∀ K L, K ≠ L → univ.centroid ℝ (b K) ∉ convexHull ℝ (Set.range (b L)))
    (h𝓑 : ∀ F ∈ 𝓑, ∃ K i, F = meshFace b K i) (hβ : 0 < β)
    (hl : HasInfSup μ b 𝓑 (brokenPoly b 0) β) :
    IsWeaklyStable μ (splitMesh (n := 1) b) o ν δ' (lagrangeVelocity (splitMesh (n := 1) b) 𝓑 2)
      (brokenP1Pressure μ (splitMesh (n := 1) b)) 0
      (√(ν * brStability 0 N ρ γ) / β + √ν * √(splitStability 1 γ) *
        (1 + √(Fintype.card κ / ν) * (√(ν * brStability 0 N ρ γ) / β))) :=
  split_stable (δ := 0) hν hb hz h𝓑 (fun K => hr.edge_le K 0 K (mem_meshStar.2 ⟨0, rfl⟩))
    hr.height_le brVelocity_le (br_stable hν hη hr hc h𝓑 (fun _ hq => hq.2) hβ
      fun q hq => hl (affineFamily b ℝ q) (affineFamily_mem_brokenPoly_zero hq) hq.1)

end Stability

end NumericalAnalysis
