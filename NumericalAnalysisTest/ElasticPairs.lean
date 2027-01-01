/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Analysis.InnerProductSpace.FiniteDimensional
public import NumericalAnalysisTest.DivFree
public import NumericalAnalysisTest.StressPairs

/-!
# Linear elasticity on meshes with one and two simplices: with and without locking

The exact displacement has zero divergence, thus the force does not depend on `l`.

* The linear elements on the barycentric split lock: for `l → ∞` the relative error tends to one.
* With the MINI element for displacement and pressure the error is bounded by the best one, with a
  constant that does not depend on `l`.
* The errors of the mixed elements with weak and with strong symmetry are bounded for every `l`.
-/

@[expose] public section

open Finset MeasureTheory
open scoped InnerProductSpace

namespace NumericalAnalysis.Test

attribute [-simp] AffineBasis.linear_eq_sumCoords

variable {n : ℕ} {𝒯 κ V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Fintype κ] [MeasurableSpace V] [BorelSpace V]
  (μ : Measure V) [μ.IsAddHaarMeasure] (o : OrthonormalBasis κ ℝ V)

/-! ### Displacements -/

section Primal

variable [Fintype 𝒯] {b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V} {𝓑 : Set (Set V)} {G l : ℝ}

/-- One discrete displacement, for the elements of every degree. -/
theorem IsFixture.elasticFEM (hb : IsFixture b 𝓑) (hG : 0 < G) (hl : 0 ≤ l) (k : ℕ) {f : V → V}
    (hf : Continuous f) : ∃! v, IsElasticFEM μ b o G l (fun _ => f) (lagrangeVelocity b 𝓑 k) v :=
  existsUnique_elasticFEM hG hl (fun _ hv => isVelocity_of_mem_lagrange hv)
    (fun _ => hf.continuousOn) fun _ hv h => eq_zero_of_strainNorm_eq_zero hb.conforming hv
      hb.reachable h

variable {c : AffineBasis (Fin (n + 2)) ℝ V}

theorem elasticFEM_existsUnique_one (hG : 0 < G) (hl : 0 ≤ l) (k : ℕ) {f : V → V}
    (hf : Continuous f) : ∃! v, IsElasticFEM μ (oneMesh c) o G l (fun _ => f)
      (lagrangeVelocity (oneMesh c) (oneBoundary c) k) v :=
  (isFixture_oneMesh c).elasticFEM μ o hG hl k hf

theorem elasticFEM_existsUnique_two (hG : 0 < G) (hl : 0 ≤ l) (k : ℕ) {f : V → V}
    (hf : Continuous f) : ∃! v, IsElasticFEM μ (twoMesh c) o G l (fun _ => f)
      (lagrangeVelocity (twoMesh c) (twoBoundary c) k) v :=
  (isFixture_twoMesh c).elasticFEM μ o hG hl k hf

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- A vector on which all the coordinates are constant is zero. -/
theorem eq_zero_of_coord_linear (b : AffineBasis (Fin (n + 2)) ℝ V) {e : V}
    (h : ∀ i, (b.coord i).linear e = 0) : e = 0 := by
  rw [← sum_coord_linear_smul_sub b e 0]
  exact sum_eq_zero fun i _ => by rw [h, zero_smul]

omit [Fintype 𝒯] [MeasurableSpace V] [BorelSpace V] in
/-- **No discrete displacement with zero divergence** for the linear elements on the split, if all
the vertices of the mesh are on the boundary. -/
theorem eq_zero_of_divergence_split (hb : ∀ K j, ∃ i, j ≠ i ∧ meshFace b K i ∈ 𝓑)
    {v : 𝒯 × Fin (n + 2) → V → V} (hv : v ∈ lagrangeVelocity (splitMesh b) 𝓑 1)
    (h0 : ∀ p x, LinearMap.trace ℝ V (fderiv ℝ (v p) x) = 0) : v = 0 := by
  -- the values on two simplices of the split of `K`
  have hE (K : 𝒯) (i j : Fin (n + 2)) {x : V} (hx : x ∈ insert (univ.centroid ℝ (b K))
      (b K '' {i, j}ᶜ)) (hij : j ≠ i) : v (K, i) x = v (K, j) x :=
    hv.trace_eq (K, i) (K, j) j i (by
      rw [meshFace_splitMesh_of_ne hij, meshFace_splitMesh_of_ne hij.symm, Set.pair_comm]) x
      (subset_convexHull ℝ _ (by rwa [meshFace_splitMesh_of_ne hij]))
  -- zero at the vertices of the mesh
  have hV (K : 𝒯) (i j : Fin (n + 2)) (hij : j ≠ i) : v (K, i) (b K j) = 0 := by
    obtain ⟨m, hjm, hm⟩ := hb K j
    have h1 : v (K, m) (b K j) = 0 := by
      refine hv.trace_eq_zero (K, m) m (by rwa [meshFace_splitMesh_self]) _
        (subset_convexHull ℝ _ ?_)
      rw [meshFace_splitMesh_self]
      obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hjm
      exact ⟨r, congrArg (b K) hr⟩
    by_cases him : m = i
    · rwa [← him]
    · rw [hE K i m (Set.mem_insert_of_mem _ ⟨j, by simp [hij, hjm], rfl⟩) him, h1]
  -- the value at the centre is zero, because the divergence is
  have hz (K : 𝒯) (i : Fin (n + 2)) (x : V) : v (K, i) x =
      (splitBasis (b K) i).coord i x • v (K, i) (univ.centroid ℝ (b K)) := by
    rw [congrFun (eq_vertexAffine_of_mem_lagrange hv (K, i)) x, vertexAffine_apply,
      sum_eq_single i (fun j _ hj => ?_) fun h => (h (mem_univ i)).elim]
    · change (splitBasis (b K) i).coord i x • v (K, i) (splitBasis (b K) i i) = _
      rw [splitBasis_self]
    · change (splitBasis (b K) i).coord j x • v (K, i) (splitBasis (b K) i j) = 0
      rw [splitBasis_of_ne _ hj, hV K i j hj, smul_zero]
  have he (K : 𝒯) (i : Fin (n + 2)) : ((b K).coord i).linear
      (v (K, i) (univ.centroid ℝ (b K))) = 0 := by
    set e := v (K, i) (univ.centroid ℝ (b K))
    have h1 : v (K, i) = fun x => (splitBasis (b K) i).coord i x • e := funext (hz K i)
    have h2 := h0 (K, i) 0
    rw [h1, ((hasFDerivAt_affineMap ((splitBasis (b K) i).coord i) 0).smul_const e).fderiv] at h2
    have h3 : ((splitBasis (b K) i).coord i).linear e = 0 := by
      rw [← h2]
      exact (LinearMap.trace_smulRight _ _).symm
    have h4 := coord_linear_sub (splitBasis (b K) i) i e 0
    have h5 := coord_linear_sub (b K) i e 0
    rw [sub_zero] at h4 h5
    rw [h4, coord_splitBasis_self, coord_splitBasis_self, ← mul_sub, ← h5] at h3
    exact (mul_eq_zero.1 h3).resolve_left (by positivity)
  have hc (K : 𝒯) (i j : Fin (n + 2)) : v (K, i) (univ.centroid ℝ (b K)) =
      v (K, j) (univ.centroid ℝ (b K)) := by
    by_cases h : j = i
    · rw [h]
    · exact hE K i j (Set.mem_insert _ _) h
  funext ⟨K, i⟩ x
  rw [hz, eq_zero_of_coord_linear (b K) fun j => (congrArg _ (hc K i j)).trans (he K j), smul_zero]
  rfl

/-- The gradients of the discrete displacements. -/
noncomputable def gradFamily (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) (𝓑 : Set (Set V)) (k : ℕ) :
    lagrangeVelocity b 𝓑 k →ₗ[ℝ] brokenContinuous b (V →L[ℝ] V) where
  toFun v := (isVelocity_of_mem_lagrange v.property).grad
  map_add' v w := Subtype.ext (funext fun K => funext fun x =>
    (fderiv_add (((isVelocity_of_mem_lagrange v.property).contDiff K).differentiable one_ne_zero x)
      (((isVelocity_of_mem_lagrange w.property).contDiff K).differentiable one_ne_zero x)))
  map_smul' r v := Subtype.ext (funext fun K => funext fun x =>
    (fderiv_const_smul (((isVelocity_of_mem_lagrange v.property).contDiff K).differentiable
      one_ne_zero x) r))

omit [BorelSpace V] in
/-- The norm of the divergence is definite. -/
theorem trace_eq_zero_of_meshNorm {v : 𝒯 → V → V} (hv : v ∈ lagrangeVelocity b 𝓑 2)
    (h : meshNorm μ b (fun K x => LinearMap.trace ℝ V (fderiv ℝ (v K) x)) = 0) (K : 𝒯) (x : V) :
    LinearMap.trace ℝ V (fderiv ℝ (v K) x) = 0 := by
  choose g hg using exists_affine_divergence hv
  have h1 : (fun K x => g K x) = fun K x => LinearMap.trace ℝ V (fderiv ℝ (v K) x) :=
    funext fun K => funext (hg K)
  rw [← h1] at h
  rw [← hg, eq_zero_of_meshNorm_eq_zero h]
  rfl

/-- **Locking on the split**: the relative error of the linear elements is at least
`l / (l + 2 G C²)`, and it tends to one for `l → ∞`. -/
theorem IsFixture.locking (hb : IsFixture b 𝓑) (hv : ∀ K j, ∃ i, j ≠ i ∧ meshFace b K i ∈ 𝓑)
    (hz : ∀ K L, K ≠ L → univ.centroid ℝ (b K) ∉ convexHull ℝ (Set.range (b L)))
    (hG : 0 < G) {u : V → V} (hu : IsDivFree 𝓑 u) :
    ∃ f, ∃ C : ℝ, ∀ l ≥ 0, ∀ v,
      IsElasticFEM μ (splitMesh b) o G l f (lagrangeVelocity (splitMesh b) 𝓑 1) v →
      l * strainNorm μ (splitMesh b) o (fun _ => fderiv ℝ u) ≤ (l + 2 * G * C ^ 2) *
        strainNorm μ (splitMesh b) o fun K x => fderiv ℝ u x - fderiv ℝ (v K) x := by
  obtain ⟨f, s, s', h⟩ := hu.exists_isElasticSolution (splitMesh b) o G
  obtain ⟨C, -, hC⟩ := exists_norm_le_of_finiteDimensional
    (divOp μ (splitMesh b) ∘ₗ gradFamily (splitMesh b) 𝓑 1)
    (strainOp μ (splitMesh b) o ∘ₗ gradFamily (splitMesh b) 𝓑 1) fun v h0 => by
      have h1 : v = 0 := by
        rw [LinearMap.comp_apply, norm_divOp] at h0
        exact Subtype.ext (eq_zero_of_divergence_split hv v.property
          (trace_eq_zero_of_meshNorm μ (lagrangeVelocity_mono one_le_two v.property) h0))
      rw [h1, map_zero, norm_zero]
  refine ⟨f, C, fun l hl v hh => elastic_fem_locking hG hl (h l)
    (by rw [Set.union_empty]; exact hb.conforming.split hz)
    (fun _ hv => isVelocity_of_mem_lagrange hv) hh (fun _ x _ => hu.trace_eq x) ?_⟩
  have h1 := hC ⟨v, hh.mem⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, norm_strainOp, norm_divOp] at h1
  exact h1

end Primal

/-! ### Displacement and pressure -/

section Pressure

variable [Fintype 𝒯] {b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V} {𝓑 : Set (Set V)} {G : ℝ}

/-- One discrete displacement and pressure with the MINI element. -/
theorem IsFixture.miniElastic (hb : IsFixture b 𝓑) (hG : 0 < G) {l : ℝ} (hl : 0 < l) {f : V → V}
    (hf : Continuous f) : ∃! z : (𝒯 → V → V) × (𝒯 → V →ᵃ[ℝ] ℝ),
      IsElasticMixedFEM μ b o G l 0 (fun _ => f) (miniVelocity b 𝓑) (p1Pressure μ b) z.1 z.2 := by
  have : FiniteDimensional ℝ (miniVelocity b 𝓑) := Submodule.finiteDimensional_of_le miniVelocity_le
  exact existsUnique_elasticMixedFEM hG hl (fun _ => le_rfl)
    (fun _ hv => isVelocity_of_mem_lagrange (miniVelocity_le hv)) (fun _ => hf.continuousOn)
    (fun _ hv h => eq_zero_of_strainNorm_eq_zero hb.conforming (miniVelocity_le hv) hb.reachable h)
    fun _ _ => eq_zero_of_meshNorm_eq_zero

/-- **No locking**: for a displacement without divergence the error is bounded by the best one in
the discrete space, with one constant for every `l`, and the pressure too. -/
theorem IsFixture.miniElastic_error (hb : IsFixture b 𝓑) (hG : 0 < G) {u : V → V}
    (hu : IsDivFree 𝓑 u) : ∃ f, ∃ C : ℝ, ∀ l > 0, ∀ v q,
      IsElasticMixedFEM μ b o G l 0 f (miniVelocity b 𝓑) (p1Pressure μ b) v q →
      ∀ w ∈ miniVelocity b 𝓑,
        strainNorm μ b o (fun K x => fderiv ℝ u x - fderiv ℝ (v K) x) ≤
            C * strainNorm μ b o (fun K x => fderiv ℝ u x - fderiv ℝ (w K) x) ∧
          meshNorm μ b (fun K => q K) ≤
            C * strainNorm μ b o fun K x => fderiv ℝ u x - fderiv ℝ (w K) x := by
  obtain ⟨f, s, s', h⟩ := hu.exists_isElasticSolution b o G
  have h2G : 0 < 2 * G := by positivity
  obtain ⟨C, hs⟩ := hb.mini μ o h2G
  have hC := hs.right_nonneg
  set c := √(Fintype.card κ) / √(2 * G) with hc'
  have hc : 0 ≤ c := by positivity
  have hg : 0 < √(2 * G) := Real.sqrt_pos.2 h2G
  refine ⟨f, 9 / 4 * (1 + c * C) + (C + 5 / 4 * C) * (1 + c * C) * √(2 * G),
    fun l hl v q hh w hw => ?_⟩
  have h1 := elastic_mixed_fem_error (r := 0) hG hl (fun _ => le_rfl)
    (by rw [Set.union_empty]; exact hb.conforming) (h l)
    (fun _ hv => isVelocity_of_mem_lagrange (miniVelocity_le hv)) hs hh hw (Submodule.zero_mem _)
  have h2 : meshNorm μ b (fun K x => -l * LinearMap.trace ℝ V (fderiv ℝ u x) -
      (0 : 𝒯 → V →ᵃ[ℝ] ℝ) K x) = 0 := by
    simp [hu.trace_eq, meshNorm, brokenNorm, simplexAverage_const]
  have h3 : brokenNorm μ b (fun _ => 0) (fun K _ => ‖affineGrad ((0 : 𝒯 → V →ᵃ[ℝ] ℝ) K)‖) = 0 := by
    simp [brokenNorm]
  have h4 : meshNorm μ b (fun K x => -l * LinearMap.trace ℝ V (fderiv ℝ u x) - q K x) =
      meshNorm μ b fun K => q K := by
    simp [hu.trace_eq, meshNorm, brokenNorm]
  simp only [h2, h3, h4, mul_zero, add_zero, zero_add] at h1
  rw [← hc'] at h1
  set E := strainNorm μ b o fun K x => fderiv ℝ u x - fderiv ℝ (w K) x
  have hE : 0 ≤ E := Real.sqrt_nonneg _
  constructor
  · refine le_trans (le_of_mul_le_mul_left (h1.1.trans_eq ?_) hg)
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right ?_) hE)
    · ring
    · positivity
  · refine h1.2.trans ?_
    have h5 : 0 ≤ 9 / 4 * (1 + c * C) * E := by positivity
    linarith

end Pressure

/-! ### Stress and displacement -/

section Stress

variable [Nonempty κ] [Fintype 𝒯] {b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V} {𝓑 : Set (Set V)} {G : ℝ}
  {f : 𝒯 → V → V} {u : V → V} {u' : 𝒯 → V → V →L[ℝ] V} {s : κ → 𝒯 → V → V}
  {s' : κ → 𝒯 → V → V →L[ℝ] V} {C₀ C₁ C₂ : ℝ}

omit [FiniteDimensional ℝ V] [Nonempty κ] [Fintype 𝒯] [MeasurableSpace V] [BorelSpace V] in
/-- The derivatives of the stress are bounded. -/
theorem exists_bound_row {S : 𝒯 → V → V →L[ℝ] V} {𝓝 : Set (Set V)}
    (h : IsEquilibrated b 𝓝 o f S s s') :
    ∃ M : κ → 𝒯 → ℝ, ∀ i K, ∀ x ∈ convexHull ℝ (Set.range (b K)), ‖s' i K x‖ ≤ M i K := by
  have h1 (i : κ) (K : 𝒯) := ((Set.finite_range (b K)).isCompact_convexHull (𝕜 := ℝ))
    |>.exists_bound_of_continuousOn (h.continuousOn i K)
  choose M hM using h1
  exact ⟨M, hM⟩

/-- **No locking for the stresses with weak symmetry**: one bound of the error for every `l`, if
the exact solution is the same. -/
theorem exists_weakSymmetry_bound (hb : IsFixture b 𝓑) (hG : 0 < G)
    {𝓠 : Submodule ℝ (𝒯 → V →ᵃ[ℝ] ℝ)}
    (hs : IsStableStress (devOp μ b o) (traceOp μ b) (stressDivOp μ b) (Fintype.card κ)
      (polyStress μ b o 1) (LinearMap.range (constantOp μ b))
      (LinearMap.range (rotationOp μ b o 𝓠)) C₀ C₁ C₂)
    (hu : ∀ l, IsElasticSolution b 𝓑 ∅ o G l f u u' s s') :
    ∃ E : ℝ, ∀ l ≥ 0, ∀ σh ∈ polyStress μ b o 1, ∀ uh ∈ LinearMap.range (constantOp μ b),
      ∀ ph ∈ LinearMap.range (rotationOp μ b o 𝓠),
      IsStressSolution (devOp μ b o) (traceOp μ b) (stressDivOp μ b) G l (Fintype.card κ)
        (polyStress μ b o 1) (LinearMap.range (constantOp μ b)) (LinearMap.range
          (rotationOp μ b o 𝓠)) (fun _ => 0) (stressDivOp μ b (hu l).stress) σh uh ph →
      ‖devOp μ b o ((hu l).stress - σh)‖ ≤ E ∧ ‖traceOp μ b ((hu l).stress - σh)‖ ≤ E := by
  obtain ⟨h, N, ρ, γ, hr⟩ := exists_isRegularMesh b o fun K => measureReal_convexHull_pos μ (b K)
  obtain ⟨M, hM⟩ := exists_bound_row o (hu 0).equilibrium
  set E := (1 + C₂) * √((n + 2) * γ * ∑ K, μ.real (convexHull ℝ (Set.range (b K))) *
    ∑ i, (M i K * h K) ^ 2) with hE
  set ε := ‖gradOp μ b o 1 (hu 0).rotation - 0‖ with hε
  refine ⟨max √(E ^ 2 + (2 * G * ε) ^ 2) (√(Fintype.card κ) * E + C₀ * (E + 2 * G * ε)),
    fun l hl σh hσh uh huh ph hph hsol => ?_⟩
  obtain ⟨v, hv, -, huv⟩ := exists_projection (LinearMap.range (constantOp μ b)) ((hu l).field μ)
  have h1 := weakSymmetry_fem_error (𝓥 := ⊥) (r := 0)
    (isStressSpace_polyStress le_rfl hb.conforming bot_le) hs (hu l) hb.conforming hG hl hM
    (fun K i j => hr.edge_le K 0 K (mem_meshStar.2 ⟨0, rfl⟩) i j) hr.height_le hsol hσh huh hph
    (Submodule.zero_mem _) hv huv hE hε
  exact ⟨(Real.le_sqrt_of_sq_le h1.1).trans (le_max_left _ _), h1.2.1.trans (le_max_right _ _)⟩

/-- **No locking for the symmetric stresses**. -/
theorem exists_symmStress_bound (hb : IsConformingMesh b 𝓑) (hG : 0 < G)
    (hs : IsStableStress (devOp μ b o) (traceOp μ b) (stressDivOp μ b) (Fintype.card κ)
      (polyStress μ b o 1) (LinearMap.range (constantOp μ b))
      (LinearMap.range (rotationOp μ b o (brokenP1Pressure μ b))) C₀ C₁ C₂)
    (hu : ∀ l, IsElasticSolution b 𝓑 ∅ o G l f u u' s s') :
    ∃ E : ℝ, ∀ l ≥ 0, ∀ σh ∈ symmStress μ b o 1, ∀ uh ∈ LinearMap.range (constantOp μ b),
      IsStressSolution (devOp μ b o) (traceOp μ b) (stressDivOp μ b) G l (Fintype.card κ)
        (symmStress μ b o 1) (LinearMap.range (constantOp μ b)) ⊥ (fun _ => 0)
        (stressDivOp μ b (hu l).stress) σh uh 0 →
      ‖devOp μ b o ((hu l).stress - σh)‖ ≤ E ∧ ‖traceOp μ b ((hu l).stress - σh)‖ ≤ E := by
  obtain ⟨h, N, ρ, γ, hr⟩ := exists_isRegularMesh b o fun K => measureReal_convexHull_pos μ (b K)
  obtain ⟨M, hM⟩ := exists_bound_row o (hu 0).equilibrium
  set E := (1 + C₂) * √((n + 2) * γ * ∑ K, μ.real (convexHull ℝ (Set.range (b K))) *
    ∑ i, (M i K * h K) ^ 2) with hE
  refine ⟨max E ((√(Fintype.card κ) + C₀) * E), fun l hl σh hσh uh huh hsol => ?_⟩
  obtain ⟨v, hv, -, huv⟩ := exists_projection (LinearMap.range (constantOp μ b)) ((hu l).field μ)
  have h1 := symmStress_fem_error (𝓥 := ⊥) (isStressSpace_polyStress le_rfl hb bot_le) hs (hu l)
    hb hG hl hM (fun K i j => hr.edge_le K 0 K (mem_meshStar.2 ⟨0, rfl⟩) i j) hr.height_le hsol hσh
    huh hv huv hE
  exact ⟨h1.1.trans (le_max_left _ _), h1.2.1.trans (le_max_right _ _)⟩

/-- The stresses with all the linear rotations on the split are stable. -/
theorem IsFixture.splitStress (hb : IsFixture b 𝓑)
    (hz : ∀ K L, K ≠ L → univ.centroid ℝ (b K) ∉ convexHull ℝ (Set.range (b L))) :
    HasStableStress μ o (splitMesh b) (polyStress μ (splitMesh b) o 1)
      (LinearMap.range (rotationOp μ (splitMesh b) o (brokenP1Pressure μ (splitMesh b)))) := by
  obtain ⟨β, hβ, hl⟩ := exists_hasInfSup_splitMesh μ hb.conforming hb.face_to_face hb.face
    hb.boundary hz hb.connected 1
  obtain ⟨β', hβ', hl'⟩ := hb.exists_lifting μ
  obtain ⟨h, N, ρ, γ, hr⟩ := exists_isRegularMesh b o fun K => measureReal_convexHull_pos μ (b K)
  obtain ⟨R, hR⟩ := exists_radius b
  refine ⟨_, _, _, isStableStress_split (B := Fintype.card κ *
    (afwStability n (Fintype.card κ) N ρ γ / β' + √2) / 2) ?_ hb.conforming hz hb.face hR
    (fun K i j => hr.edge_le K 0 K (mem_meshStar.2 ⟨0, rfl⟩) i j) hr.height_le hβ hl
    fun A hA => afw_inf_sup hb.conforming hr hb.star hb.face hβ'
      (fun q hq => hl' q (p0Pressure_le μ hq)) hA⟩
  have := afwStability_nonneg n (Fintype.card κ) N ρ γ
  positivity

end Stress

/-! ### One and two simplices -/

section Meshes

variable (c : AffineBasis (Fin (n + 2)) ℝ V) {Ω : V →L[ℝ] V} {G : ℝ}

/-- **Locking on the split of one simplex**, in any dimension. -/
theorem locking_one (hΩ : ContinuousLinearMap.adjoint Ω = -Ω) (hG : 0 < G) :
    ∃ f, ∃ C : ℝ, ∀ l ≥ 0, ∀ v, IsElasticFEM μ (splitMesh (oneMesh c)) o G l f
        (lagrangeVelocity (splitMesh (oneMesh c)) (oneBoundary c) 1) v →
      l * strainNorm μ (splitMesh (oneMesh c)) o
          (fun _ => fderiv ℝ (curlSq Ω (NumericalAnalysis.bubble c))) ≤ (l + 2 * G * C ^ 2) *
        strainNorm μ (splitMesh (oneMesh c)) o fun K x =>
          fderiv ℝ (curlSq Ω (NumericalAnalysis.bubble c)) x - fderiv ℝ (v K) x :=
  (isFixture_oneMesh c).locking μ o (fun _ j => (exists_ne j).imp fun i hi =>
    ⟨hi.symm, i, rfl⟩) (fun K L h => (h (Subsingleton.elim K L)).elim) hG (isDivFree_oneMesh c hΩ)

/-- **Locking on the split of two simplices**, in dimension at least two. -/
theorem locking_two (c : AffineBasis (Fin (n + 3)) ℝ V)
    (hΩ : ContinuousLinearMap.adjoint Ω = -Ω) (hG : 0 < G) :
    ∃ f, ∃ C : ℝ, ∀ l ≥ 0, ∀ v, IsElasticFEM μ (splitMesh (twoMesh c)) o G l f
        (lagrangeVelocity (splitMesh (twoMesh c)) (twoBoundary c) 1) v →
      l * strainNorm μ (splitMesh (twoMesh c)) o
          (fun _ => fderiv ℝ (curlSq Ω (twoBubble c))) ≤ (l + 2 * G * C ^ 2) *
        strainNorm μ (splitMesh (twoMesh c)) o fun K x =>
          fderiv ℝ (curlSq Ω (twoBubble c)) x - fderiv ℝ (v K) x := by
  refine (isFixture_twoMesh c).locking μ o (fun K j => ?_) (centroid_notMem_twoMesh c) hG
    (isDivFree_twoMesh c hΩ)
  obtain ⟨i, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {0, j}) (t := univ)
    ((card_le_two).trans_lt (by simp))
  simp only [mem_insert, mem_singleton, not_or] at hi
  exact ⟨i, Ne.symm hi.2.2, K, i, hi.2.1, rfl⟩

theorem miniElastic_existsUnique_one (hG : 0 < G) {l : ℝ} (hl : 0 < l) {f : V → V}
    (hf : Continuous f) : ∃! z : (Unit → V → V) × (Unit → V →ᵃ[ℝ] ℝ),
      IsElasticMixedFEM μ (oneMesh c) o G l 0 (fun _ => f)
        (miniVelocity (oneMesh c) (oneBoundary c)) (p1Pressure μ (oneMesh c)) z.1 z.2 :=
  (isFixture_oneMesh c).miniElastic μ o hG hl hf

theorem miniElastic_existsUnique_two (hG : 0 < G) {l : ℝ} (hl : 0 < l) {f : V → V}
    (hf : Continuous f) : ∃! z : (Bool → V → V) × (Bool → V →ᵃ[ℝ] ℝ),
      IsElasticMixedFEM μ (twoMesh c) o G l 0 (fun _ => f)
        (miniVelocity (twoMesh c) (twoBoundary c)) (p1Pressure μ (twoMesh c)) z.1 z.2 :=
  (isFixture_twoMesh c).miniElastic μ o hG hl hf

/-- **No locking of the MINI element on one simplex**: the same constant for every `l`. -/
theorem miniElastic_error_one (hΩ : ContinuousLinearMap.adjoint Ω = -Ω) (hG : 0 < G) :
    ∃ f, ∃ C : ℝ, ∀ l > 0, ∀ v q, IsElasticMixedFEM μ (oneMesh c) o G l 0 f
        (miniVelocity (oneMesh c) (oneBoundary c)) (p1Pressure μ (oneMesh c)) v q →
      ∀ w ∈ miniVelocity (oneMesh c) (oneBoundary c),
        strainNorm μ (oneMesh c) o (fun K x =>
            fderiv ℝ (curlSq Ω (NumericalAnalysis.bubble c)) x - fderiv ℝ (v K) x) ≤
          C * strainNorm μ (oneMesh c) o (fun K x =>
            fderiv ℝ (curlSq Ω (NumericalAnalysis.bubble c)) x - fderiv ℝ (w K) x) ∧
        meshNorm μ (oneMesh c) (fun K => q K) ≤
          C * strainNorm μ (oneMesh c) o fun K x =>
            fderiv ℝ (curlSq Ω (NumericalAnalysis.bubble c)) x - fderiv ℝ (w K) x :=
  (isFixture_oneMesh c).miniElastic_error μ o hG (isDivFree_oneMesh c hΩ)

/-- **No locking of the MINI element on two simplices**. -/
theorem miniElastic_error_two (hΩ : ContinuousLinearMap.adjoint Ω = -Ω) (hG : 0 < G) :
    ∃ f, ∃ C : ℝ, ∀ l > 0, ∀ v q, IsElasticMixedFEM μ (twoMesh c) o G l 0 f
        (miniVelocity (twoMesh c) (twoBoundary c)) (p1Pressure μ (twoMesh c)) v q →
      ∀ w ∈ miniVelocity (twoMesh c) (twoBoundary c),
        strainNorm μ (twoMesh c) o (fun K x =>
            fderiv ℝ (curlSq Ω (twoBubble c)) x - fderiv ℝ (v K) x) ≤
          C * strainNorm μ (twoMesh c) o (fun K x =>
            fderiv ℝ (curlSq Ω (twoBubble c)) x - fderiv ℝ (w K) x) ∧
        meshNorm μ (twoMesh c) (fun K => q K) ≤
          C * strainNorm μ (twoMesh c) o fun K x =>
            fderiv ℝ (curlSq Ω (twoBubble c)) x - fderiv ℝ (w K) x :=
  (isFixture_twoMesh c).miniElastic_error μ o hG (isDivFree_twoMesh c hΩ)

variable [Nonempty κ]

/-- **No locking for the stresses of Arnold, Falk and Winther**, on one simplex. -/
theorem afw_bound_one (hΩ : ContinuousLinearMap.adjoint Ω = -Ω) (hG : 0 < G) :
    ∃ (f : Unit → V → V) (s : κ → Unit → V → V) (s' : κ → Unit → V → V →L[ℝ] V)
      (hu : ∀ l, IsElasticSolution (oneMesh c) (oneBoundary c) ∅ o G l f
        (curlSq Ω (NumericalAnalysis.bubble c))
        (fun _ => fderiv ℝ (curlSq Ω (NumericalAnalysis.bubble c))) s s') (E : ℝ), ∀ l ≥ 0,
      ∀ σh ∈ polyStress μ (oneMesh c) o 1, ∀ uh ∈ LinearMap.range (constantOp μ (oneMesh c)),
      ∀ ph ∈ LinearMap.range (rotationOp μ (oneMesh c) o (p0Pressure μ (oneMesh c))),
      IsStressSolution (devOp μ _ o) (traceOp μ _) (stressDivOp μ _) G l (Fintype.card κ)
        (polyStress μ (oneMesh c) o 1) (LinearMap.range (constantOp μ _)) (LinearMap.range
          (rotationOp μ _ o (p0Pressure μ (oneMesh c)))) (fun _ => 0)
        (stressDivOp μ _ (hu l).stress) σh uh ph →
      ‖devOp μ _ o ((hu l).stress - σh)‖ ≤ E ∧ ‖traceOp μ _ ((hu l).stress - σh)‖ ≤ E := by
  obtain ⟨f, s, s', hu⟩ := (isDivFree_oneMesh c hΩ).exists_isElasticSolution (oneMesh c) o G
  obtain ⟨_, _, _, hs⟩ := (isFixture_oneMesh c).afw μ o
  exact ⟨f, s, s', hu, exists_weakSymmetry_bound μ o (isFixture_oneMesh c) hG hs hu⟩

/-- On two simplices. -/
theorem afw_bound_two (hΩ : ContinuousLinearMap.adjoint Ω = -Ω) (hG : 0 < G) :
    ∃ (f : Bool → V → V) (s : κ → Bool → V → V) (s' : κ → Bool → V → V →L[ℝ] V)
      (hu : ∀ l, IsElasticSolution (twoMesh c) (twoBoundary c) ∅ o G l f
        (curlSq Ω (twoBubble c)) (fun _ => fderiv ℝ (curlSq Ω (twoBubble c))) s s') (E : ℝ),
      ∀ l ≥ 0,
      ∀ σh ∈ polyStress μ (twoMesh c) o 1, ∀ uh ∈ LinearMap.range (constantOp μ (twoMesh c)),
      ∀ ph ∈ LinearMap.range (rotationOp μ (twoMesh c) o (p0Pressure μ (twoMesh c))),
      IsStressSolution (devOp μ _ o) (traceOp μ _) (stressDivOp μ _) G l (Fintype.card κ)
        (polyStress μ (twoMesh c) o 1) (LinearMap.range (constantOp μ _)) (LinearMap.range
          (rotationOp μ _ o (p0Pressure μ (twoMesh c)))) (fun _ => 0)
        (stressDivOp μ _ (hu l).stress) σh uh ph →
      ‖devOp μ _ o ((hu l).stress - σh)‖ ≤ E ∧ ‖traceOp μ _ ((hu l).stress - σh)‖ ≤ E := by
  obtain ⟨f, s, s', hu⟩ := (isDivFree_twoMesh c hΩ).exists_isElasticSolution (twoMesh c) o G
  obtain ⟨_, _, _, hs⟩ := (isFixture_twoMesh c).afw μ o
  exact ⟨f, s, s', hu, exists_weakSymmetry_bound μ o (isFixture_twoMesh c) hG hs hu⟩

/-- **No locking for the symmetric stresses** of Johnson, Křížek and Mercier, on one simplex. -/
theorem johnsonMercier_bound_one (hΩ : ContinuousLinearMap.adjoint Ω = -Ω) (hG : 0 < G) :
    ∃ (f : Unit × Fin (n + 2) → V → V) (s : κ → Unit × Fin (n + 2) → V → V)
      (s' : κ → Unit × Fin (n + 2) → V → V →L[ℝ] V)
      (hu : ∀ l, IsElasticSolution (splitMesh (oneMesh c)) (oneBoundary c) ∅ o G l f
        (curlSq Ω (NumericalAnalysis.bubble c))
        (fun _ => fderiv ℝ (curlSq Ω (NumericalAnalysis.bubble c))) s s') (E : ℝ), ∀ l ≥ 0,
      ∀ σh ∈ symmStress μ (splitMesh (oneMesh c)) o 1,
      ∀ uh ∈ LinearMap.range (constantOp μ (splitMesh (oneMesh c))),
      IsStressSolution (devOp μ _ o) (traceOp μ _) (stressDivOp μ _) G l (Fintype.card κ)
        (symmStress μ (splitMesh (oneMesh c)) o 1) (LinearMap.range (constantOp μ _)) ⊥
        (fun _ => 0) (stressDivOp μ _ (hu l).stress) σh uh 0 →
      ‖devOp μ _ o ((hu l).stress - σh)‖ ≤ E ∧ ‖traceOp μ _ ((hu l).stress - σh)‖ ≤ E := by
  have hz : ∀ K L : Unit, K ≠ L → univ.centroid ℝ (oneMesh c K) ∉
    convexHull ℝ (Set.range (oneMesh c L)) := fun K L h => (h (Subsingleton.elim K L)).elim
  obtain ⟨f, s, s', hu⟩ := (isDivFree_oneMesh c hΩ).exists_isElasticSolution
    (splitMesh (oneMesh c)) o G
  obtain ⟨_, _, _, hs⟩ := (isFixture_oneMesh c).splitStress μ o hz
  exact ⟨f, s, s', hu, exists_symmStress_bound μ o ((isConformingMesh_oneMesh c).split hz) hG hs hu⟩

/-- On two simplices. -/
theorem johnsonMercier_bound_two (hΩ : ContinuousLinearMap.adjoint Ω = -Ω) (hG : 0 < G) :
    ∃ (f : Bool × Fin (n + 2) → V → V) (s : κ → Bool × Fin (n + 2) → V → V)
      (s' : κ → Bool × Fin (n + 2) → V → V →L[ℝ] V)
      (hu : ∀ l, IsElasticSolution (splitMesh (twoMesh c)) (twoBoundary c) ∅ o G l f
        (curlSq Ω (twoBubble c)) (fun _ => fderiv ℝ (curlSq Ω (twoBubble c))) s s') (E : ℝ),
      ∀ l ≥ 0, ∀ σh ∈ symmStress μ (splitMesh (twoMesh c)) o 1,
      ∀ uh ∈ LinearMap.range (constantOp μ (splitMesh (twoMesh c))),
      IsStressSolution (devOp μ _ o) (traceOp μ _) (stressDivOp μ _) G l (Fintype.card κ)
        (symmStress μ (splitMesh (twoMesh c)) o 1) (LinearMap.range (constantOp μ _)) ⊥
        (fun _ => 0) (stressDivOp μ _ (hu l).stress) σh uh 0 →
      ‖devOp μ _ o ((hu l).stress - σh)‖ ≤ E ∧ ‖traceOp μ _ ((hu l).stress - σh)‖ ≤ E := by
  obtain ⟨f, s, s', hu⟩ := (isDivFree_twoMesh c hΩ).exists_isElasticSolution
    (splitMesh (twoMesh c)) o G
  obtain ⟨_, _, _, hs⟩ := (isFixture_twoMesh c).splitStress μ o (centroid_notMem_twoMesh c)
  exact ⟨f, s, s', hu, exists_symmStress_bound μ o
    ((isConformingMesh_twoMesh c).split (centroid_notMem_twoMesh c)) hG hs hu⟩

end Meshes

end NumericalAnalysis.Test
