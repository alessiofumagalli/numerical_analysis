/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FiniteElement.BernardiRaugel
public import NumericalAnalysis.FiniteElement.QuasiInterpolation

/-!
# The Bernardi-Raugel element for the Stokes problem

On a regular simplicial mesh the quasi-interpolation, corrected in the fluxes, is a Fortin operator
for piecewise constant pressures. Hence the discrete inf-sup condition follows from the continuous
one, with explicit constants.

## Main results

* `exists_faceNormal`: every face has a unit normal, the same for the simplices that share it.
* `isBRFamily_brInterp`: **conformity** of the interpolant, zero on the boundary faces.
* `br_fortin`: **the Fortin operator**, with constant `brStability`.
* `br_inf_sup`: **the discrete inf-sup condition**.
-/

@[expose] public section

open Finset

namespace NumericalAnalysis

variable {n : ℕ} {𝒯 V κ : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The face of the simplex `K` opposite to the vertex `i`, as a set of vertices. -/
def meshFace (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) (K : 𝒯) (i : Fin (n + 2)) : Set V :=
  Set.range (b K ∘ i.succAbove)

/-- A choice of a unit normal for each face: the derivatives of the coordinates are multiples of the
normal component. -/
def IsFaceNormal (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) (ν : Set V → V) : Prop :=
  ∀ K i, ‖ν (meshFace b K i)‖ = 1 ∧
    ∃ s : ℝ, ∀ x, ((b K).coord i).linear x = s * inner ℝ (ν (meshFace b K i)) x

/-- **Every mesh has unit normals.** -/
theorem exists_faceNormal (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) : ∃ ν, IsFaceNormal b ν := by
  classical
  have h : ∀ F : Set V, ∃ w : V, ∀ K i, meshFace b K i = F → ‖w‖ = 1 ∧
      ∃ s : ℝ, ∀ x, ((b K).coord i).linear x = s * inner ℝ w x := fun F => by
    by_cases hF : ∃ K i, meshFace b K i = F
    · obtain ⟨K, i, rfl⟩ := hF
      have := (b K).finiteDimensional
      have := FiniteDimensional.completeSpace ℝ V
      set l := ((b K).coord i).linear.toContinuousLinearMap
      set g := (InnerProductSpace.toDual ℝ V).symm l
      have hg : ∀ x, ((b K).coord i).linear x = inner ℝ g x := fun x =>
        (InnerProductSpace.toDual_symm_apply (y := l)).symm
      have hg0 : g ≠ 0 := fun h0 => by
        obtain ⟨j, hj⟩ := exists_ne i
        have h1 := coord_linear_sub (b K) i (b K i) (b K j)
        rw [hg, h0, inner_zero_left, (b K).coord_apply_eq, (b K).coord_apply_ne hj.symm] at h1
        norm_num at h1
      have hgn : ‖g‖ ≠ 0 := norm_ne_zero_iff.2 hg0
      refine ⟨‖g‖⁻¹ • g, fun L j hLj => ⟨norm_smul_inv_norm hg0, ?_⟩⟩
      -- the two coordinates are proportional
      obtain ⟨m, hm⟩ := exists_ne i
      have h2 : ∀ a ∈ meshFace b K i, (b L).coord j a = 0 := fun a ha => by
        rw [← hLj] at ha
        obtain ⟨l, rfl⟩ := ha
        exact (b L).coord_apply_ne (Fin.succAbove_ne j l).symm
      have h3 : ∀ k, k ≠ i → (b L).coord j (b K k) = 0 := fun k hk => by
        obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hk
        exact h2 _ ⟨l, rfl⟩
      refine ⟨(b L).coord j (b K i) * ‖g‖, fun x => ?_⟩
      have h4 := congrArg ((b L).coord j).linear (sum_coord_linear_smul_sub (b K) x (b K m))
      rw [map_sum, sum_eq_single i (fun k _ hk => by
        rw [map_smul, coord_linear_sub, h3 k hk, h3 m hm, sub_zero, smul_zero]) (by simp),
        map_smul, coord_linear_sub, h3 m hm, sub_zero, smul_eq_mul, hg] at h4
      rw [← h4, real_inner_smul_left]
      field_simp
    · exact ⟨0, fun K i h' => (hF ⟨K, i, h'⟩).elim⟩
  choose ν hν using h
  exact ⟨ν, fun K i => hν _ K i rfl⟩

/-- The field of the element on the simplex `K`, with the normals `ν` of the faces. -/
noncomputable def brMeshField (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) (ν : Set V → V)
    (g : 𝒯 → V →ᵃ[ℝ] V) (e : 𝒯 → Fin (n + 2) → ℝ) (K : 𝒯) : V → V :=
  brField (b K) (fun i => ν (meshFace b K i)) (g K) (e K)

/-- **The Bernardi-Raugel space** on a mesh, zero on the faces in `𝓑`: the fields are equal on the
common faces. -/
structure IsBRFamily (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) (ν : Set V → V) (𝓑 : Set (Set V))
    (g : 𝒯 → V →ᵃ[ℝ] V) (e : 𝒯 → Fin (n + 2) → ℝ) : Prop where
  trace_eq : ∀ K L i j, meshFace b K i = meshFace b L j →
    ∀ x ∈ convexHull ℝ (meshFace b K i), brMeshField b ν g e K x = brMeshField b ν g e L x
  trace_eq_zero : ∀ K i, meshFace b K i ∈ 𝓑 →
    ∀ x ∈ convexHull ℝ (meshFace b K i), brMeshField b ν g e K x = 0

/-- The bubbles of a common face are equal on the face. -/
theorem faceBubble_eq_of_face_eq {b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V} {K L : 𝒯}
    {i j : Fin (n + 2)} (h : meshFace b K i = meshFace b L j) {x : V}
    (hx : x ∈ convexHull ℝ (meshFace b K i)) :
    faceBubble (b K) i x = faceBubble (b L) j x := by
  obtain ⟨π, hπ⟩ := exists_perm_of_range_eq
    ((b K).ind.injective.comp Fin.succAbove_right_injective)
    ((b L).ind.injective.comp Fin.succAbove_right_injective) h
  rw [faceBubble, faceBubble, ← Equiv.prod_comp π fun m => (b L).coord (j.succAbove m) x]
  refine prod_congr rfl fun m _ => ?_
  refine affine_eqOn_convexHull ?_ hx
  rintro _ ⟨l, rfl⟩
  have h1 := congrFun hπ l
  simp only [Function.comp_apply] at h1 ⊢
  rw [(b K).coord_apply, ← h1, (b L).coord_apply]
  simp

/-- **The interpolant**: the quasi-interpolant, corrected so that the fluxes are those of `u`. -/
noncomputable def brInterpCoeff (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) (ν : Set V → V)
    (Γ : Set V) (σ : V → 𝒯) (u : V → V) (K : 𝒯) (i : Fin (n + 2)) : ℝ :=
  (2 * n + 1).factorial / n.factorial * simplexAverage (b K ∘ i.succAbove) fun x =>
    innerSL ℝ (ν (meshFace b K i)) (u x - quasiInterp b Γ σ u K x)

theorem quasiInterp_vertex {b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V} {Γ : Set V} {σ : V → 𝒯}
    {u : V → V} {K : 𝒯} {a : V} (ha : a ∈ Set.range (b K)) :
    quasiInterp b Γ σ u K a = nodalAverage b Γ σ u a := by
  obtain ⟨i, rfl⟩ := ha
  rw [quasiInterp, vertexAffine_vertex]

theorem quasiInterp_eq_of_face_eq {b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V} {Γ : Set V}
    {σ : V → 𝒯} {u : V → V} {K L : 𝒯} {i j : Fin (n + 2)} (h : meshFace b K i = meshFace b L j)
    {x : V} (hx : x ∈ convexHull ℝ (meshFace b K i)) :
    quasiInterp b Γ σ u K x = quasiInterp b Γ σ u L x := by
  refine affine_eqOn_convexHull (fun a ha => ?_) hx
  rw [quasiInterp_vertex (Set.range_comp_subset_range _ _ ha),
    quasiInterp_vertex (Set.range_comp_subset_range _ _ (h ▸ ha : a ∈ meshFace b L j))]

theorem coord_eq_zero_of_mem_meshFace {b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V} {K : 𝒯}
    {i : Fin (n + 2)} {x : V} (hx : x ∈ convexHull ℝ (meshFace b K i)) : (b K).coord i x = 0 :=
  coord_eq_zero_of_mem_face (b K) hx

/-- **Conformity of the interpolant.** -/
theorem isBRFamily_brInterp {b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V} (ν : Set V → V)
    {𝓑 : Set (Set V)} (σ : V → 𝒯) {u : V → V} (hu : ∀ F ∈ 𝓑, ∀ x ∈ convexHull ℝ F, u x = 0) :
    IsBRFamily b ν 𝓑 (quasiInterp b (⋃₀ 𝓑) σ u) (brInterpCoeff b ν (⋃₀ 𝓑) σ u) where
  trace_eq K L i j h x hx := by
    have h1 : brInterpCoeff b ν (⋃₀ 𝓑) σ u K i = brInterpCoeff b ν (⋃₀ 𝓑) σ u L j := by
      rw [brInterpCoeff, brInterpCoeff, h]
      congr 1
      rw [simplexAverage_congr (p := b K ∘ i.succAbove) (g := fun x =>
        innerSL ℝ (ν (meshFace b L j)) (u x - quasiInterp b (⋃₀ 𝓑) σ u L x))
        fun y hy => by rw [quasiInterp_eq_of_face_eq h hy]]
      exact simplexAverage_eq_of_range_eq
        ((b K).ind.injective.comp Fin.succAbove_right_injective)
        ((b L).ind.injective.comp Fin.succAbove_right_injective) h _
    rw [brMeshField, brMeshField, brField_face _ _ (coord_eq_zero_of_mem_meshFace hx),
      brField_face _ _ (coord_eq_zero_of_mem_meshFace (h ▸ hx)), quasiInterp_eq_of_face_eq h hx,
      faceBubble_eq_of_face_eq h hx, h1, h]
  trace_eq_zero K i h x hx := by
    have h1 : ∀ y ∈ convexHull ℝ (meshFace b K i), quasiInterp b (⋃₀ 𝓑) σ u K y = 0 :=
      fun y hy => by
        refine affine_eqOn_convexHull (g := 0) (fun a ha => ?_) hy
        rw [quasiInterp_vertex (Set.range_comp_subset_range _ _ ha), nodalAverage,
          ite_eq_left (Set.mem_sUnion.2 ⟨_, h, ha⟩)]
        rfl
    have h2 : brInterpCoeff b ν (⋃₀ 𝓑) σ u K i = 0 := by
      rw [brInterpCoeff, simplexAverage_congr (p := b K ∘ i.succAbove) (g := fun _ => (0 : ℝ))
        fun y hy => by rw [h1 y hy, hu _ h y hy, sub_zero, map_zero], simplexAverage_const,
        mul_zero]
    rw [brMeshField, brField_face _ _ (coord_eq_zero_of_mem_meshFace hx), h1 x hx, h2, zero_mul,
      zero_smul, add_zero]

/-! ### The Fortin operator -/

/-- The operator norm is at most the norm of Hilbert and Schmidt. -/
theorem norm_sq_le_sum_norm_sq [Fintype κ] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (o : OrthonormalBasis κ ℝ V) (A : V →L[ℝ] E) : ‖A‖ ^ 2 ≤ ∑ k, ‖A (o k)‖ ^ 2 := by
  have h0 : 0 ≤ ∑ k, ‖A (o k)‖ ^ 2 := sum_nonneg fun k _ => sq_nonneg _
  have h1 : ‖A‖ ≤ √(∑ k, ‖A (o k)‖ ^ 2) := by
    refine A.opNorm_le_bound (Real.sqrt_nonneg _) fun x => ?_
    have h2 : ‖A x‖ ≤ ∑ k, ‖A (o k)‖ * ‖inner ℝ (o k) x‖ := by
      conv_lhs => rw [← o.sum_repr x, map_sum]
      refine (norm_sum_le _ _).trans_eq (sum_congr rfl fun k _ => ?_)
      rw [map_smul, norm_smul, o.repr_apply_apply, mul_comm]
    refine h2.trans ((Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans_eq ?_)
    rw [o.sum_sq_norm_inner_right, Real.sqrt_sq (norm_nonneg x)]
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (Real.sq_sqrt h0)

/-- The constant of the Fortin operator of the Bernardi-Raugel element, in dimension
`d = n + 2`. -/
noncomputable def brStability (n N : ℕ) (ρ γ : ℝ) : ℝ :=
  2 * quasiInterpStability (n + 1) N ρ γ + 2 * brConstant n * (n + 3) *
    ((1 + 1 / (n + 2)) * quasiInterpError (n + 1) N ρ γ +
      2 * γ / (n + 2) * (1 + quasiInterpStability (n + 1) N ρ γ))

variable [Fintype 𝒯] [Fintype κ] {b : 𝒯 → AffineBasis (Fin (n + 3)) ℝ V} {ν : Set V → V}
  {o : OrthonormalBasis κ ℝ V} {ω h : 𝒯 → ℝ} {N : ℕ} {ρ γ : ℝ} {u : V → V}
  {u' : 𝒯 → V → V →L[ℝ] V} {Γ : Set V} {σ : V → 𝒯}

omit [Fintype κ] [Fintype 𝒯] in
/-- The flux of the interpolant is that of the field. -/
theorem simplexAverage_brMeshField (hν : IsFaceNormal b ν) (hu : IsPiecewiseC1 b u u') (K : 𝒯)
    (i : Fin (n + 3)) :
    simplexAverage (b K ∘ i.succAbove) (fun x => innerSL ℝ (ν (meshFace b K i))
        (brMeshField b ν (quasiInterp b Γ σ u) (brInterpCoeff b ν Γ σ u) K x)) =
      simplexAverage (b K ∘ i.succAbove) fun x => innerSL ℝ (ν (meshFace b K i)) (u x) := by
  have := (b K).finiteDimensional
  set ℓ : Fin (n + 3) → V →L[ℝ] ℝ := fun i => innerSL ℝ (ν (meshFace b K i))
  have hℓ : ℓ i (ν (meshFace b K i)) = 1 := by
    simp only [ℓ, innerSL_apply_apply, real_inner_self_eq_norm_sq, (hν K i).1, one_pow]
  have hs : convexHull ℝ (Set.range (b K ∘ i.succAbove)) ⊆ convexHull ℝ (Set.range (b K)) :=
    convexHull_mono (Set.range_comp_subset_range _ _)
  have h1 : ContinuousOn (fun x => ℓ i (u x)) (convexHull ℝ (Set.range (b K ∘ i.succAbove))) :=
    (ℓ i).continuous.comp_continuousOn
      (ContinuousOn.mono (fun x hx => (hu.hasFDerivWithinAt K x hx).continuousWithinAt) hs)
  have h2 : Continuous fun x => ℓ i (quasiInterp b Γ σ u K x) :=
    (ℓ i).continuous.comp (quasiInterp b Γ σ u K).continuous_of_finiteDimensional
  have h3 := simplexAverage_brField (b := b K) (ν := fun i => ν (meshFace b K i)) (ℓ := ℓ)
    (quasiInterp b Γ σ u K) (brInterpCoeff b ν Γ σ u K) hℓ
  refine h3.trans ?_
  have h4 : simplexAverage (b K ∘ i.succAbove)
      (fun x => ℓ i (u x - quasiInterp b Γ σ u K x)) =
      simplexAverage (b K ∘ i.succAbove) (fun x => ℓ i (u x)) -
        simplexAverage (b K ∘ i.succAbove) fun x => ℓ i (quasiInterp b Γ σ u K x) := by
    simp only [map_sub]
    exact simplexAverage_sub h1 h2.continuousOn
  have h5 : ((n + 1).factorial : ℝ) ≠ 0 := by positivity
  have h6 : ((2 * (n + 1) + 1).factorial : ℝ) ≠ 0 := by positivity
  rw [brInterpCoeff, h4]
  field_simp
  ring

/-- **The interpolant is a Fortin operator** for piecewise constant pressures: it preserves the
average of the divergence on each simplex, and it is stable in the energy norm. -/
theorem br_fortin (hν : IsFaceNormal b ν) (hr : IsRegularMesh b o ω h N ρ γ)
    (hu : IsPiecewiseC1 b u u') (hm : IsNodal b Γ σ u) :
    (∀ K, simplexAverage (b K) (fun x => LinearMap.trace ℝ V
        (fderiv ℝ (brMeshField b ν (quasiInterp b Γ σ u) (brInterpCoeff b ν Γ σ u) K) x)) =
        simplexAverage (b K) fun x => LinearMap.trace ℝ V (u' K x)) ∧
      ∑ K, ω K * ∑ k, simplexAverage (b K) (fun x => ‖lineDeriv ℝ
        (brMeshField b ν (quasiInterp b Γ σ u) (brInterpCoeff b ν Γ σ u) K) x (o k)‖ ^ 2) ≤
        brStability n N ρ γ * ∑ K, ω K * simplexAverage (b K) fun x => ‖u' K x‖ ^ 2 := by
  have hV : ∀ K : 𝒯, CompleteSpace V := fun K => by
    have := (b K).finiteDimensional
    exact FiniteDimensional.completeSpace ℝ V
  constructor
  · intro K
    choose s hs using fun i => (hν K i).2
    exact br_divergence (hu.hasFDerivWithinAt K) (hu.continuousOn K)
      (ℓ := fun i => innerSL ℝ (ν (meshFace b K i)))
      (fun i => simplexAverage_brMeshField hν hu K i) hs
  rcases isEmpty_or_nonempty 𝒯 with h𝒯 | ⟨⟨K₀⟩⟩
  · simp
  have := hV K₀
  set P := quasiInterp b Γ σ u
  set S : 𝒯 → ℝ := fun K => ∑ k, ∑ i, ((b K).coord i).linear (o k) ^ 2
  set a : 𝒯 → ℝ := fun K => simplexAverage (b K) fun x => ‖u' K x‖ ^ 2
  set t : 𝒯 → ℝ := fun K => ∑ k, ‖(P K).linear (o k)‖ ^ 2
  set r : 𝒯 → ℝ := fun K => simplexAverage (b K) fun x => ‖u x - P K x‖ ^ 2
  have hB : 0 ≤ brConstant n := by unfold brConstant; positivity
  have key : ∀ K, ∑ k, simplexAverage (b K) (fun x => ‖lineDeriv ℝ
      (brMeshField b ν P (brInterpCoeff b ν Γ σ u) K) x (o k)‖ ^ 2) ≤
      2 * t K + 2 * brConstant n * (n + 3) * ((1 + 1 / (n + 2)) * (S K * r K) +
        2 * γ / (n + 2) * (a K + t K)) := fun K => by
    have := (b K).finiteDimensional
    set ν' : Fin (n + 3) → V := fun i => ν (meshFace b K i)
    set ℓ : Fin (n + 3) → V →L[ℝ] ℝ := fun i => innerSL ℝ (ν' i)
    set G := (P K).linear.toContinuousLinearMap
    set R := brCorrection (b K) ν' ℓ fun x => u x - P K x
    have hS : 0 ≤ S K := sum_nonneg fun k _ => sum_nonneg fun i _ => sq_nonneg _
    -- the correction
    have h1 := brCorrection_energy_le' (b K) o (ν := ν') (fun i => (hν K i).1.le) (ℓ := ℓ)
      (fun i => by rw [innerSL_apply_norm]; exact (hν K i).1.le) (u := fun x => u x - P K x)
      (u' := fun x => u' K x - G) (fun x hx => (hu.hasFDerivWithinAt K x hx).sub (by
        have h2 : (P K : V → V) = fun x => G x + P K 0 := (P K).decomp
        rw [h2]
        exact (G.hasFDerivAt.add_const _).hasFDerivWithinAt))
      ((hu.continuousOn K).sub continuousOn_const)
      fun i j => hr.edge_le K 0 K (mem_meshStar.2 ⟨0, rfl⟩) j i
    have h2 : simplexAverage (b K) (fun x => ‖u' K x - G‖ ^ 2) ≤ 2 * a K + 2 * t K := by
      have h3 : ContinuousOn (fun x => (2 : ℝ) • ‖u' K x‖ ^ 2) (convexHull ℝ (Set.range (b K))) :=
        ((hu.continuousOn K).norm.fun_pow 2).fun_const_smul 2
      have h4 : ∀ x ∈ convexHull ℝ (Set.range (b K)),
          ‖u' K x - G‖ ^ 2 ≤ (2 : ℝ) • ‖u' K x‖ ^ 2 + 2 * t K := fun x _ => by
        have h5 := norm_sq_le_sum_norm_sq o G
        have h6 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (u' K x) G) 2
        have h7 : ‖G‖ ^ 2 ≤ t K := h5
        simp only [smul_eq_mul]
        nlinarith [sq_nonneg (‖u' K x‖ - ‖G‖)]
      refine (simplexAverage_mono (((hu.continuousOn K).sub continuousOn_const).norm.pow 2)
        (h3.fun_add continuousOn_const) h4).trans_eq ?_
      rw [simplexAverage_add h3 continuousOn_const, simplexAverage_smul, simplexAverage_const,
        smul_eq_mul]
    -- the two parts
    have h3 : ∀ x w, lineDeriv ℝ (brMeshField b ν P (brInterpCoeff b ν Γ σ u) K) x w =
        G w + lineDeriv ℝ R x w := fun x w => by
      have h4 := hasLineDerivAt_brField_zero (b := b K) (ν := ν') (brInterpCoeff b ν Γ σ u K) x w
      have h5 : HasLineDerivAt ℝ (P K) (G w) x w := by
        have h6 : (P K : V → V) = fun x => G x + P K 0 := (P K).decomp
        rw [h6]
        exact (G.hasFDerivAt.add_const _).hasLineDerivAt w
      have h6 : brMeshField b ν P (brInterpCoeff b ν Γ σ u) K = (P K : V → V) + R := by
        ext x
        simp [brMeshField, brField, R, brCorrection, brInterpCoeff, ν', ℓ, P]
      have h7 : HasLineDerivAt ℝ ((P K : V → V) + R) (G w + lineDeriv ℝ R x w) x w := by
        refine HasDerivAt.add h5 ?_
        exact h4.lineDifferentiableAt.hasLineDerivAt
      rw [h6, h7.lineDeriv]
    have hRc : ∀ k, Continuous fun x => lineDeriv ℝ R x (o k) := fun k => by
      have h4 := fun x => (hasLineDerivAt_brField_zero (b := b K) (ν := ν')
        (brInterpCoeff b ν Γ σ u K) x (o k)).lineDeriv
      have h5 : (fun x => lineDeriv ℝ R x (o k)) = _ := funext h4
      rw [h5]
      exact continuous_finsetSum _ fun i _ => (continuous_const.mul
        (continuous_finsetSum _ fun m _ => continuous_const.mul (continuous_finsetProd _ fun j _ =>
          ((b K).coord (i.succAbove j)).continuous_of_finiteDimensional))).smul continuous_const
    have h4 : ∀ k, simplexAverage (b K) (fun x => ‖lineDeriv ℝ
        (brMeshField b ν P (brInterpCoeff b ν Γ σ u) K) x (o k)‖ ^ 2) ≤
        2 * ‖G (o k)‖ ^ 2 + 2 * simplexAverage (b K) fun x => ‖lineDeriv ℝ R x (o k)‖ ^ 2 :=
      fun k => by
        have h5 : Continuous fun x => (2 : ℝ) • ‖lineDeriv ℝ R x (o k)‖ ^ 2 :=
          ((hRc k).norm.fun_pow 2).fun_const_smul 2
        have h6 : Continuous fun _ : V => 2 * ‖G (o k)‖ ^ 2 := continuous_const
        simp only [h3]
        refine (simplexAverage_mono ((continuous_const.add (hRc k)).norm.pow 2).continuousOn
          (h6.fun_add h5).continuousOn fun x _ => ?_).trans_eq ?_
        · have h7 := pow_le_pow_left₀ (norm_nonneg _)
            (norm_add_le (G (o k)) (lineDeriv ℝ R x (o k))) 2
          change ‖G (o k) + lineDeriv ℝ R x (o k)‖ ^ 2 ≤ _
          simp only [smul_eq_mul]
          nlinarith [sq_nonneg (‖G (o k)‖ - ‖lineDeriv ℝ R x (o k)‖)]
        · rw [simplexAverage_add h6.continuousOn h5.continuousOn, simplexAverage_smul,
            simplexAverage_const, smul_eq_mul]
    refine (sum_le_sum fun k _ => h4 k).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    have h5 : ∑ k, simplexAverage (b K) (fun x => ‖lineDeriv ℝ R x (o k)‖ ^ 2) ≤
        brConstant n * (n + 3) * ((1 + 1 / (n + 2)) * (S K * r K) +
          2 * γ / (n + 2) * (a K + t K)) := by
      refine h1.trans ?_
      have h6 : S K * h K ^ 2 * simplexAverage (b K) (fun x => ‖u' K x - G‖ ^ 2) ≤
          γ * (2 * a K + 2 * t K) :=
        mul_le_mul (hr.height_le K) h2 (by
          rw [← simplexAverage_const (b K) (0 : ℝ)]
          exact simplexAverage_mono continuousOn_const
            (((hu.continuousOn K).sub continuousOn_const).norm.pow 2) fun x _ => sq_nonneg _)
          hr.shape_nonneg
      have h7 : brConstant n * (n + 3) * ((1 + 1 / (n + 2)) * (S K * r K) + 1 / (n + 2) *
          (S K * h K ^ 2 * simplexAverage (b K) fun x => ‖u' K x - G‖ ^ 2)) ≤
          brConstant n * (n + 3) * ((1 + 1 / (n + 2)) * (S K * r K) +
            1 / (n + 2) * (γ * (2 * a K + 2 * t K))) := by gcongr
      refine le_of_eq_of_le ?_ (h7.trans_eq ?_) <;> ring
    have h6 : ∑ k, ‖G (o k)‖ ^ 2 = t K := rfl
    rw [h6]
    linarith
  -- the sum on the mesh
  have hT := sum_quasiInterp_linear_sq_le hr hu hm
  have hE := sum_quasiInterp_error_sq_le hr hu hm
  refine (sum_le_sum fun K _ => mul_le_mul_of_nonneg_left (key K) (hr.volume_nonneg K)).trans ?_
  have h1 : ∑ K, ω K * (2 * t K + 2 * brConstant n * (n + 3) * ((1 + 1 / (n + 2)) * (S K * r K) +
      2 * γ / (n + 2) * (a K + t K))) = 2 * ∑ K, ω K * t K + 2 * brConstant n * (n + 3) *
      ((1 + 1 / (n + 2)) * ∑ K, ω K * (S K * r K) +
        2 * γ / (n + 2) * (∑ K, ω K * a K + ∑ K, ω K * t K)) := by
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun K _ => by ring
  rw [h1]
  have hγ := hr.shape_nonneg
  have h2 : 2 * ∑ K, ω K * t K + 2 * brConstant n * (n + 3) *
      ((1 + 1 / (n + 2)) * ∑ K, ω K * (S K * r K) +
        2 * γ / (n + 2) * (∑ K, ω K * a K + ∑ K, ω K * t K)) ≤
      2 * (quasiInterpStability (n + 1) N ρ γ * ∑ K, ω K * a K) + 2 * brConstant n * (n + 3) *
      ((1 + 1 / (n + 2)) * (quasiInterpError (n + 1) N ρ γ * ∑ K, ω K * a K) +
        2 * γ / (n + 2) * (∑ K, ω K * a K +
          quasiInterpStability (n + 1) N ρ γ * ∑ K, ω K * a K)) := by gcongr
  refine h2.trans_eq ?_
  rw [brStability]
  ring

/-- **The discrete inf-sup condition** for the Bernardi-Raugel element and piecewise constant
pressures. Let `u` vanish on the boundary faces `𝓑`, with average divergences `q`, and
`β² |u|₁² ≤ ‖q‖²`. Then there is a discrete field with the same average divergences and
`β² |v|₁² ≤ C ‖q‖²`, where `C` depends only on the dimension and on the regularity of the mesh. -/
theorem br_inf_sup (hν : IsFaceNormal b ν) (hr : IsRegularMesh b o ω h N ρ γ)
    (hu : IsPiecewiseC1 b u u')
    (hc : ∀ K i, ((faceGraph b).induce {L | b K i ∈ Set.range (b L)}).Preconnected)
    {𝓑 : Set (Set V)} (h𝓑 : ∀ F ∈ 𝓑, ∃ K i, F = meshFace b K i)
    (hu0 : ∀ F ∈ 𝓑, ∀ x ∈ convexHull ℝ F, u x = 0) {q : 𝒯 → ℝ}
    (hq : ∀ K, simplexAverage (b K) (fun x => LinearMap.trace ℝ V (u' K x)) = q K) {β : ℝ}
    (hβ : β ^ 2 * ∑ K, ω K * simplexAverage (b K) (fun x => ‖u' K x‖ ^ 2) ≤
      ∑ K, ω K * q K ^ 2) :
    ∃ g e, IsBRFamily b ν 𝓑 g e ∧ (∀ K, simplexAverage (b K) (fun x => LinearMap.trace ℝ V
        (fderiv ℝ (brMeshField b ν g e K) x)) = q K) ∧
      β ^ 2 * ∑ K, ω K * ∑ k, simplexAverage (b K) (fun x => ‖lineDeriv ℝ
        (brMeshField b ν g e K) x (o k)‖ ^ 2) ≤ brStability n N ρ γ * ∑ K, ω K * q K ^ 2 := by
  rcases isEmpty_or_nonempty 𝒯 with h𝒯 | h𝒯
  · exact ⟨fun _ => 0, fun _ => 0, ⟨fun K => h𝒯.elim K, fun K => h𝒯.elim K⟩, fun K => h𝒯.elim K,
      by simp⟩
  have : CompleteSpace V := by
    have := (b (Classical.arbitrary 𝒯)).finiteDimensional
    exact FiniteDimensional.completeSpace ℝ V
  obtain ⟨σ, hσ⟩ := exists_isNodal hc h𝓑 hu0
  obtain ⟨h1, h2⟩ := br_fortin hν hr hu hσ
  refine ⟨_, _, isBRFamily_brInterp ν σ hu0, fun K => (h1 K).trans (hq K), ?_⟩
  have h3 : 0 ≤ brStability n N ρ γ := by
    have h4 := hr.ratio_nonneg
    have h5 := hr.shape_nonneg
    have h6 := poincareConstant_nonneg (n + 1 + 1)
    unfold brStability quasiInterpStability quasiInterpError brConstant
    positivity
  refine (mul_le_mul_of_nonneg_left h2 (sq_nonneg β)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hβ h3

end NumericalAnalysis
