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
      refine ⟨(b L).coord j (b K i) * ‖g‖, fun x => ?_⟩
      rw [coord_linear_eq_of_face_eq hLj.symm, hg, real_inner_smul_left]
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
      fun y hy => quasiInterp_eq_zero_of_mem h hy
    have h2 : brInterpCoeff b ν (⋃₀ 𝓑) σ u K i = 0 := by
      rw [brInterpCoeff, simplexAverage_congr (p := b K ∘ i.succAbove) (g := fun _ => (0 : ℝ))
        fun y hy => by rw [h1 y hy, hu _ h y hy, sub_zero, map_zero], simplexAverage_const,
        mul_zero]
    rw [brMeshField, brField_face _ _ (coord_eq_zero_of_mem_meshFace hx), h1 x hx, h2, zero_mul,
      zero_smul, add_zero]

/-! ### The Fortin operator -/

/-- The constant of the Fortin operator of the Bernardi-Raugel element, in dimension
`d = n + 2`. -/
noncomputable def brStability (n N : ℕ) (ρ γ : ℝ) : ℝ :=
  2 * quasiInterpStability (n + 1) N ρ γ + 2 * brConstant n * (n + 3) *
    quasiInterpTrace (n + 1) N ρ γ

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
  set t : 𝒯 → ℝ := fun K => ∑ k, ‖(P K).linear (o k)‖ ^ 2
  have hfd : ∀ K : 𝒯, FiniteDimensional ℝ V := fun K => (b K).finiteDimensional
  have := hfd K₀
  let G : 𝒯 → V →L[ℝ] V := fun K => (P K).linear.toContinuousLinearMap
  set T : 𝒯 → ℝ := fun K => S K * ((1 + 1 / ((n + 1 : ℕ) + 1)) *
    simplexAverage (b K) (fun x => ‖u x - P K x‖ ^ 2) + h K ^ 2 / ((n + 1 : ℕ) + 1) *
      simplexAverage (b K) fun x => ‖u' K x - G K‖ ^ 2)
  have hB : 0 ≤ brConstant n := by unfold brConstant; positivity
  have key : ∀ K, ∑ k, simplexAverage (b K) (fun x => ‖lineDeriv ℝ
      (brMeshField b ν P (brInterpCoeff b ν Γ σ u) K) x (o k)‖ ^ 2) ≤
      2 * t K + 2 * brConstant n * (n + 3) * T K := fun K => by
    set ν' : Fin (n + 3) → V := fun i => ν (meshFace b K i)
    set ℓ : Fin (n + 3) → V →L[ℝ] ℝ := fun i => innerSL ℝ (ν' i)
    set R := brCorrection (b K) ν' ℓ fun x => u x - P K x
    -- the correction
    have h1 := brCorrection_energy_le' (b K) o (ν := ν') (fun i => (hν K i).1.le) (ℓ := ℓ)
      (fun i => by rw [innerSL_apply_norm]; exact (hν K i).1.le) (u := fun x => u x - P K x)
      (u' := fun x => u' K x - G K) (fun x hx => (hu.hasFDerivWithinAt K x hx).sub (by
        have h2 : (P K : V → V) = fun x => G K x + P K 0 := (P K).decomp
        rw [h2]
        exact ((G K).hasFDerivAt.add_const _).hasFDerivWithinAt))
      ((hu.continuousOn K).sub continuousOn_const)
      fun i j => hr.edge_le K 0 K (mem_meshStar.2 ⟨0, rfl⟩) j i
    -- the two parts
    have h3 : ∀ x w, lineDeriv ℝ (brMeshField b ν P (brInterpCoeff b ν Γ σ u) K) x w =
        G K w + lineDeriv ℝ R x w := fun x w => by
      have h4 := hasLineDerivAt_brField_zero (b := b K) (ν := ν') (brInterpCoeff b ν Γ σ u K) x w
      have h5 : HasLineDerivAt ℝ (P K) (G K w) x w := by
        have h6 : (P K : V → V) = fun x => G K x + P K 0 := (P K).decomp
        rw [h6]
        exact ((G K).hasFDerivAt.add_const _).hasLineDerivAt w
      have h6 : brMeshField b ν P (brInterpCoeff b ν Γ σ u) K = (P K : V → V) + R := by
        ext x
        simp [brMeshField, brField, R, brCorrection, brInterpCoeff, ν', ℓ, P]
      have h7 : HasLineDerivAt ℝ ((P K : V → V) + R) (G K w + lineDeriv ℝ R x w) x w := by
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
        2 * ‖G K (o k)‖ ^ 2 + 2 * simplexAverage (b K) fun x => ‖lineDeriv ℝ R x (o k)‖ ^ 2 :=
      fun k => by
        simp only [h3]
        refine (simplexAverage_norm_add_sq_le (f := fun _ => G K (o k)) continuousOn_const
          (hRc k).continuousOn).trans_eq ?_
        rw [simplexAverage_const]
    refine (sum_le_sum fun k _ => h4 k).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    have h5 : ∑ k, simplexAverage (b K) (fun x => ‖lineDeriv ℝ R x (o k)‖ ^ 2) ≤
        brConstant n * (n + 3) * T K := by
      refine h1.trans_eq ?_
      have h6 : ((n + 1 : ℕ) + 1 : ℝ) = n + 2 := by push_cast; ring
      simp only [T, S, h6]
      ring
    have h6 : ∑ k, ‖G K (o k)‖ ^ 2 = t K := rfl
    rw [h6]
    linarith
  -- the sum on the mesh
  have hT := sum_quasiInterp_linear_sq_le hr hu hm
  have hE := sum_quasiInterp_trace_le hr hu hm (G := G) fun _ _ => rfl
  refine (sum_le_sum fun K _ => mul_le_mul_of_nonneg_left (key K) (hr.volume_nonneg K)).trans ?_
  have h1 : ∑ K, ω K * (2 * t K + 2 * brConstant n * (n + 3) * T K) =
      2 * ∑ K, ω K * t K + 2 * brConstant n * (n + 3) * ∑ K, ω K * T K := by
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun K _ => by ring
  have h2 := mul_le_mul_of_nonneg_left hE
    (by positivity : 0 ≤ 2 * brConstant n * ((n : ℝ) + 3))
  rw [h1, brStability]
  linarith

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
    unfold brStability quasiInterpTrace quasiInterpStability quasiInterpError brConstant
    positivity
  refine (mul_le_mul_of_nonneg_left h2 (sq_nonneg β)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hβ h3

end NumericalAnalysis
