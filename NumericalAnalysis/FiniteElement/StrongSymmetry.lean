/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FiniteElement.ScottVogelius
public import NumericalAnalysis.FiniteElement.StressError

/-!
# Mixed elements for elasticity with symmetric stresses

If the rotations are all the discontinuous linear ones, a piecewise linear stress without discrete
asymmetry is symmetric. So a stable method with weak symmetry gives a stable method with symmetric
stresses. On the split of a mesh with the barycentres this is the element of Johnson and Mercier.

## Main results

* `symmStress`: the symmetric stresses with polynomial rows.
* `mem_symmStress_of_inner_eq_zero`: the discrete symmetry is the exact symmetry.
* `isStableStress_symmStress`: from weak to strong symmetry.
* `symmStress_fem_error`: first order, with constants that do not depend on `l`.
-/

@[expose] public section

open Finset MeasureTheory
open scoped InnerProductSpace

namespace NumericalAnalysis

variable {n : ℕ} {𝒯 κ V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Fintype κ] [Fintype 𝒯] [MeasurableSpace V]

/-- **The symmetric stresses with rows of degree `k`**, with continuous normal component, piecewise
constant divergence, and mean of the trace zero. -/
def symmStress (μ : Measure V) (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) (o : OrthonormalBasis κ ℝ V)
    (k : ℕ) : Submodule ℝ (brokenContinuous b (V →L[ℝ] V) × brokenContinuous b V) where
  carrier := {τ | τ ∈ polyStress μ b o k ∧
    ∀ K x, ContinuousLinearMap.adjoint (τ.1.val K x) = τ.1.val K x}
  add_mem' {σ τ} hσ hτ := ⟨Submodule.add_mem _ hσ.1 hτ.1, fun K x =>
    (map_add ContinuousLinearMap.adjoint (σ.1.val K x) (τ.1.val K x)).trans
      (congrArg₂ (· + ·) (hσ.2 K x) (hτ.2 K x))⟩
  zero_mem' := ⟨Submodule.zero_mem _, fun _ _ => map_zero ContinuousLinearMap.adjoint⟩
  smul_mem' r τ hτ := ⟨Submodule.smul_mem _ r hτ.1, fun K x =>
    (map_smulₛₗ ContinuousLinearMap.adjoint r (τ.1.val K x)).trans
      (congrArg₂ (· • ·) (conj_trivial r) (hτ.2 K x))⟩

variable {μ : Measure V} {b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V} {o : OrthonormalBasis κ ℝ V}
  {k : ℕ} {τ : brokenContinuous b (V →L[ℝ] V) × brokenContinuous b V}

theorem symmStress_le : symmStress μ b o k ≤ polyStress μ b o k := fun _ hτ => hτ.1

/-- A stress with linear rows is affine on each simplex. -/
theorem IsPolyStress.exists_affine (hτ : IsPolyStress μ b o 1 τ) (K : 𝒯) :
    ∃ S : V →ᵃ[ℝ] V →L[ℝ] V, ∀ x, S x = τ.1.val K x := by
  refine ⟨vertexAffine (b K) fun i => τ.1.val K (b K i), fun x => ?_⟩
  rw [eq_sum_entries (o := o) (τ.1.val K x), eq_sum_entries (o := o) (vertexAffine _ _ x)]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => congrArg (· • _) ?_
  obtain ⟨g, hg⟩ := exists_affineMap_eq (hτ.mem K i j)
  have h1 := affine_ext (b K) (g := g) (f := ((innerSL ℝ (o i)).toLinearMap ∘ₗ
    (ContinuousLinearMap.apply ℝ V (o j)).toLinearMap).toAffineMap.comp
      (vertexAffine (b K) fun i => τ.1.val K (b K i))) fun l => by
    rw [hg]
    exact congrArg (fun A : V →L[ℝ] V => ⟪o i, A (o j)⟫_ℝ) (vertexAffine_vertex (b K) _ l)
  exact (congrFun (congrArg DFunLike.coe h1) x).trans (congrFun hg x)

variable [μ.IsAddHaarMeasure]

omit [Fintype κ] in
/-- Every discontinuous affine skew-symmetric field is a rotation. -/
theorem mem_skewFamily_brokenP1Pressure {A : 𝒯 → V →ᵃ[ℝ] V →L[ℝ] V}
    (hA : ∀ K x, ContinuousLinearMap.adjoint (A K x) = -A K x) :
    A ∈ skewFamily (brokenP1Pressure μ b) := by
  refine ⟨hA, fun v w => ?_⟩
  let q : 𝒯 → V →ᵃ[ℝ] ℝ := fun K => ((innerSL ℝ v).toLinearMap ∘ₗ
    (ContinuousLinearMap.apply ℝ V w).toLinearMap).toAffineMap.comp (A K)
  obtain ⟨c, hc⟩ := exists_sum_sub_const_eq_zero (μ := μ) (b := b) q
  exact ⟨c, _, LinearMap.mem_ker.2 hc, fun K x => (sub_add_cancel (q K x) c).symm⟩

/-- **The discrete symmetry is the exact symmetry** for linear rows, if the rotations are all the
discontinuous linear ones. -/
theorem mem_symmStress_of_inner_eq_zero (hτ : τ ∈ polyStress μ b o 1)
    (h : ∀ r ∈ LinearMap.range (rotationOp μ b o (brokenP1Pressure μ b)),
      ⟪devOp μ b o τ, r⟫_ℝ = 0) : τ ∈ symmStress μ b o 1 := by
  choose S hS using IsPolyStress.exists_affine hτ
  -- the skew-symmetric part is one of the rotations
  let A : 𝒯 → V →ᵃ[ℝ] V →L[ℝ] V := fun K =>
    (ContinuousLinearMap.id ℝ (V →L[ℝ] V) - symPartL V).toLinearMap.toAffineMap.comp (S K)
  have hA : ∀ K x, A K x = τ.1.val K x - symPart (τ.1.val K x) := fun K x => by
    rw [← hS]
    rfl
  have hskew : ∀ K x, ContinuousLinearMap.adjoint (A K x) = -A K x := fun K x => by
    rw [hA]
    exact adjoint_sub_symPart _
  have h1 := h _ ⟨⟨A, mem_skewFamily_brokenP1Pressure hskew⟩, rfl⟩
  have h2 : ⟪devOp μ b o τ, gradOp μ b o 1 (affineFamily b _ A)⟫_ℝ =
      ‖gradOp μ b o 1 (affineFamily b _ A)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, BrokenL2.inner_def, BrokenL2.inner_def]
    refine sum_congr rfl fun K _ => congrArg _ (simplexAverage_congr fun x _ => ?_)
    refine (inner_gradL_one (o := o) (devL V (τ.1.val K x)) (A K x)).trans
      (Eq.trans ?_ (inner_gradL_one (o := o) (A K x) (A K x)).symm)
    have h3 : τ.1.val K x = symPart (τ.1.val K x) + A K x := by
      rw [hA]
      abel
    rw [devL_apply, frob_devPart_of_skew o _ (hskew K x), h3, frob_add_left,
      frob_eq_zero_of_skew o (adjoint_symPart _) (hskew K x), zero_add]
  have h3 := sq_eq_zero_iff.1 (h2.symm.trans h1)
  have h4 : ∀ K, A K = 0 := fun K => affine_ext (b K) fun i =>
    eq_zero_of_gradL_eq_zero (o := o) (BrokenL2.eq_zero_of_norm_eq_zero
      (fun K => measureReal_convexHull_pos μ (b K)) h3 K (subset_convexHull ℝ _ ⟨i, rfl⟩))
  refine ⟨hτ, fun K x => ?_⟩
  have h5 : τ.1.val K x = symPart (τ.1.val K x) := by
    rw [← sub_eq_zero, ← hA, h4]
    rfl
  rw [h5]
  exact adjoint_symPart _

/-- **Stable symmetric stresses** from a stable method with weak symmetry. -/
theorem isStableStress_symmStress {C₀ C₁ C₂ : ℝ}
    (hs : IsStableStress (devOp μ b o) (traceOp μ b) (stressDivOp μ b) (Fintype.card κ)
      (polyStress μ b o 1) (LinearMap.range (constantOp μ b))
      (LinearMap.range (rotationOp μ b o (brokenP1Pressure μ b))) C₀ C₁ C₂) :
    IsStableStress (devOp μ b o) (traceOp μ b) (stressDivOp μ b) (Fintype.card κ)
      (symmStress μ b o 1) (LinearMap.range (constantOp μ b)) ⊥ C₀ C₁ 0 :=
  hs.strong symmStress_le fun _ => mem_symmStress_of_inner_eq_zero

/-- **Existence and uniqueness** of the discrete solution with symmetric stresses, for any data. -/
theorem existsUnique_symmStress [Nonempty κ] {C₀ C₁ C₂ G l : ℝ}
    (hs : IsStableStress (devOp μ b o) (traceOp μ b) (stressDivOp μ b) (Fintype.card κ)
      (symmStress μ b o k) (LinearMap.range (constantOp μ b)) ⊥ C₀ C₁ C₂) (hG : 0 < G) (hl : 0 ≤ l)
    (F : Module.Dual ℝ (brokenContinuous b (V →L[ℝ] V) × brokenContinuous b V))
    (g : BrokenL2 μ b V) :
    ∃! z : symmStress μ b o k × LinearMap.range (constantOp μ b),
      IsStressSolution (devOp μ b o) (traceOp μ b) (stressDivOp μ b) G l (Fintype.card κ)
        (symmStress μ b o k) (LinearMap.range (constantOp μ b)) ⊥ F g z.1
        (z.2 : BrokenL2 μ b V) 0 := by
  have : FiniteDimensional ℝ (symmStress μ b o k) :=
    Submodule.finiteDimensional_of_le symmStress_le
  exact hs.existsUnique_strong hG hl (by positivity) (fun τ hτ h =>
    IsPolyStress.eq_zero_of_norm_eq_zero hτ.1 ((stressNorm_devOp τ).symm.trans h))
    (fun _ => eq_zero_of_norm_constantOp_eq_zero) F g

variable [BorelSpace V]

/-- **Error of the mixed elements with symmetric stresses**, of first order and with constants that
do not depend on `l`: `M i K` bounds the derivatives of the row `i` of the stress on `K`, and `v` is
the projection of the displacement on the piecewise constant fields. -/
theorem symmStress_fem_error [Nonempty κ] {𝓑 : Set (Set V)} {𝓥 : Submodule ℝ (𝒯 → V → V)}
    {C₀ C₁ C₂ G l : ℝ} {f : 𝒯 → V → V} {u : V → V} {u' : 𝒯 → V → V →L[ℝ] V} {s : κ → 𝒯 → V → V}
    {s' : κ → 𝒯 → V → V →L[ℝ] V} (hW : IsStressSpace μ b o 𝓥 (polyStress μ b o 1))
    (hs : IsStableStress (devOp μ b o) (traceOp μ b) (stressDivOp μ b) (Fintype.card κ)
      (polyStress μ b o 1) (LinearMap.range (constantOp μ b))
      (LinearMap.range (rotationOp μ b o (brokenP1Pressure μ b))) C₀ C₁ C₂)
    (hu : IsElasticSolution b 𝓑 ∅ o G l f u u' s s') (hb : IsConformingMesh b 𝓑) (hG : 0 < G)
    (hl : 0 ≤ l) {M : κ → 𝒯 → ℝ} {h : 𝒯 → ℝ} {γ : ℝ}
    (hM : ∀ i K, ∀ x ∈ convexHull ℝ (Set.range (b K)), ‖s' i K x‖ ≤ M i K)
    (hh : ∀ K i j, ‖b K i - b K j‖ ≤ h K)
    (hγ : ∀ K, (∑ k, ∑ i, ((b K).coord i).linear (o k) ^ 2) * h K ^ 2 ≤ γ)
    {σh : brokenContinuous b (V →L[ℝ] V) × brokenContinuous b V} {uh : BrokenL2 μ b V}
    (hsol : IsStressSolution (devOp μ b o) (traceOp μ b) (stressDivOp μ b) G l (Fintype.card κ)
      (symmStress μ b o 1) (LinearMap.range (constantOp μ b)) ⊥ (fun _ => 0)
      (stressDivOp μ b hu.stress) σh uh 0) (hσh : σh ∈ symmStress μ b o 1)
    (huh : uh ∈ LinearMap.range (constantOp μ b)) {v : BrokenL2 μ b V}
    (hv : v ∈ LinearMap.range (constantOp μ b))
    (huv : ∀ v' ∈ LinearMap.range (constantOp μ b), ⟪hu.field μ - v, v'⟫_ℝ = 0) {E : ℝ}
    (hE : E = (1 + C₂) * √((n + 2) * γ * ∑ K, μ.real (convexHull ℝ (Set.range (b K))) *
      ∑ i, (M i K * h K) ^ 2)) :
    ‖devOp μ b o (hu.stress - σh)‖ ≤ E ∧
      ‖traceOp μ b (hu.stress - σh)‖ ≤ (√(Fintype.card κ) + C₀) * E ∧
      ‖v - uh‖ ≤ C₁ * (E / (2 * G)) := by
  have hd : (0 : ℝ) < Fintype.card κ := by positivity
  have hs' := isStableStress_symmStress hs
  obtain ⟨z, hz, hz1, hz2, hzE⟩ := hu.exists_interpolant hW hs hb hM hh hγ
  rw [← hE] at hzE
  -- the interpolant is symmetric
  have hsymm : ∀ r ∈ LinearMap.range (rotationOp μ b o (brokenP1Pressure μ b)),
      ⟪devOp μ b o hu.stress, r⟫_ℝ = 0 := by
    rintro _ ⟨⟨A, hA⟩, rfl⟩
    exact inner_devOp_eq_zero_of_symm (fun _ _ _ => adjoint_hooke _ _ _) fun K x _ => hA.1 K x
  have hz' : z ∈ symmStress μ b o 1 := mem_symmStress_of_inner_eq_zero hz fun r hr => by
    have h1 := hz2 r hr
    rwa [map_sub, inner_sub_left, hsymm r hr, zero_sub, neg_eq_zero] at h1
  have hex := (hu.isStressSolution (μ := μ) (𝓠 := brokenP1Pressure μ b) hb hG hl hW.equilibrated
    (LinearMap.range (constantOp μ b))).strong symmStress_le fun τ hτ =>
      inner_devOp_eq_zero_of_symm (fun K x _ => hτ.2 K x) fun K x _ => adjoint_sub_symPart _
  have hz3 : ∀ r ∈ (⊥ : Submodule ℝ (BrokenL2 μ b (PiLp 2 fun _ : κ => V))),
      ⟪devOp μ b o (hu.stress - z), r⟫_ℝ = 0 := fun r hr => by
    rw [(Submodule.mem_bot ℝ).1 hr, inner_zero_right]
  have h0r := (⊥ : Submodule ℝ (BrokenL2 μ b (PiLp 2 fun _ : κ => V))).zero_mem
  obtain ⟨-, h1, h2⟩ := hs'.stress_error hG hl hd hex hsol hσh h0r hz' hz1 hz3 h0r
  obtain ⟨h3, -⟩ := hs'.multiplier_error hG hl hd hex hsol hσh huh h0r hz' hz1 hz3 h0r hv huv
  have h0 := stressNorm_nonneg (N := devOp μ b o) (T := traceOp μ b) (d := Fintype.card κ)
    (hu.stress - z)
  have h5 := norm_trace_le_stressNorm (N := devOp μ b o) (T := traceOp μ b) hd (hu.stress - z)
  have hC0 := hs.trace_nonneg
  have hC1 := hs.div_nonneg
  rw [sub_self, norm_zero, mul_zero] at h1 h2 h3
  rw [add_zero] at h2 h3
  rw [zero_pow two_ne_zero, add_zero] at h1
  refine ⟨(le_of_sq_le_sq h1 h0).trans hzE, h2.trans ?_, h3.trans ?_⟩
  · rw [add_mul]
    refine add_le_add (h5.trans ?_) ?_ <;> gcongr
  · gcongr

end NumericalAnalysis
