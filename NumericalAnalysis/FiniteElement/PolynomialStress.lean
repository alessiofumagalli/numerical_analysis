/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FiniteElement.BrezziPitkaranta
public import NumericalAnalysis.FiniteElement.StressStability

/-!
# Polynomial stresses with weak symmetry

The stresses whose rows are polynomials of degree `k`, with continuous normal component and
constant divergence on each simplex. They are stable with piecewise constant displacements and with
the rotations of every pair for the Stokes problem with velocities of degree `k + 1`: the pairs of
Taylor-Hood, Bernardi-Raugel and MINI give elements for elasticity in any dimension.

## Main definitions

* `polyStress`: the space of the stresses.

## Main results

* `isStressSpace_polyStress`: it contains the rows of RT0 and the stresses of the velocities.
* `isStableStress_polyStress`: stability with the rotations of a stable pair.
* `isStableStress_taylorHood`, `isStableStress_br`, `isStableStress_mini`: the three elements.
-/

@[expose] public section

open Finset MeasureTheory
open scoped InnerProductSpace

namespace NumericalAnalysis

section Entries

variable {κ X V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fintype κ]
  {o : OrthonormalBasis κ ℝ V} {P : Submodule ℝ (X → ℝ)}

/-- A linear map from its entries. -/
theorem eq_sum_entries (A : V →L[ℝ] V) :
    A = ∑ i, ∑ j, ⟪o i, A (o j)⟫_ℝ • InnerProductSpace.rankOne ℝ (o i) (o j) := by
  refine ContinuousLinearMap.coe_injective (o.toBasis.ext fun j => ?_)
  have h1 : ∀ i, ∑ k, ⟪o i, A (o k)⟫_ℝ • InnerProductSpace.rankOne ℝ (o i) (o k) (o j) =
      ⟪o i, A (o j)⟫_ℝ • o i := fun i => by
    rw [sum_eq_single j (fun k _ h => by
      rw [InnerProductSpace.rankOne_apply, o.inner_eq_zero h, zero_smul, smul_zero]) (by simp),
      InnerProductSpace.rankOne_apply, o.inner_eq_one, one_smul]
  simp only [o.coe_toBasis, ContinuousLinearMap.coe_coe, _root_.sum_apply, _root_.smul_apply, h1]
  simpa only [o.repr_apply_apply] using (o.sum_repr (A (o j))).symm

/-- The linear functions of a matrix are in every space that contains the entries. -/
theorem mem_of_entries_mem {A : X → V →L[ℝ] V}
    (hA : ∀ i j, (fun x => ⟪o i, A x (o j)⟫_ℝ) ∈ P) (ℓ : (V →L[ℝ] V) →ₗ[ℝ] ℝ) :
    (fun x => ℓ (A x)) ∈ P := by
  refine (congrArg (· ∈ P) (funext fun x => ?_)).mpr (P.sum_mem fun i (_ : i ∈ univ) =>
    P.sum_mem fun j (_ : j ∈ univ) => P.smul_mem (ℓ (InnerProductSpace.rankOne ℝ (o i) (o j)))
      (hA i j))
  conv_lhs => rw [eq_sum_entries (o := o) (A x)]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

end Entries

variable {n : ℕ} {𝒯 κ V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Fintype κ] [Fintype 𝒯] [MeasurableSpace V] (μ : Measure V)
  (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) (o : OrthonormalBasis κ ℝ V) (k : ℕ)

/-- **The stresses with rows of degree `k`**, with continuous normal component, piecewise constant
divergence, and mean of the trace zero. -/
structure IsPolyStress (τ : brokenContinuous b (V →L[ℝ] V) × brokenContinuous b V) : Prop where
  mem : ∀ K i j, (fun x => ⟪o i, τ.1.val K x (o j)⟫_ℝ) ∈ polySimplex (b K) k
  normal : ∀ l K L i j, meshFace b K i = meshFace b L j → ∀ x ∈ convexHull ℝ (meshFace b K i),
    ((b K).coord i).linear (stressRow o τ.1.val l K x) =
      ((b K).coord i).linear (stressRow o τ.1.val l L x)
  div_eq : ∀ i K x, LinearMap.trace ℝ V (fderiv ℝ (stressRow o τ.1.val i K) x) =
    ⟪o i, τ.2.val K x⟫_ℝ
  div_const : ∀ K x, τ.2.val K x = τ.2.val K 0
  mean_trace : BrokenL2.integral μ (traceOp μ b τ) = 0

variable {μ b o k} {τ σ : brokenContinuous b (V →L[ℝ] V) × brokenContinuous b V}

theorem IsPolyStress.contDiff (h : IsPolyStress μ b o k τ) {m : WithTop ℕ∞} (K : 𝒯) :
    ContDiff ℝ m (τ.1.val K) := by
  rw [show τ.1.val K = fun x => ∑ i, ∑ j, ⟪o i, τ.1.val K x (o j)⟫_ℝ •
    InnerProductSpace.rankOne ℝ (o i) (o j) from funext fun x => eq_sum_entries _]
  exact ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
    (contDiff_of_mem_polySimplex (h.mem K i j)).smul contDiff_const

theorem IsPolyStress.contDiff_row (h : IsPolyStress μ b o k τ) {m : WithTop ℕ∞} (i : κ) (K : 𝒯) :
    ContDiff ℝ m (stressRow o τ.1.val i K) :=
  (rowL (o i)).contDiff.comp (h.contDiff K)

theorem IsPolyStress.add_smul (h : IsPolyStress μ b o k τ) (h' : IsPolyStress μ b o k σ) (r : ℝ) :
    IsPolyStress μ b o k (τ + r • σ) := by
  have hrow : ∀ i K, stressRow o (τ + r • σ).1.val i K =
      fun x => stressRow o τ.1.val i K x + r • stressRow o σ.1.val i K x := fun i K =>
    funext fun x => (map_add (rowL (o i)) _ _).trans (congrArg _ (map_smul (rowL (o i)) r _))
  refine ⟨fun K i j => ?_, fun l K L i j hf x hx => ?_, fun i K x => ?_, fun K x => ?_, ?_⟩
  · refine (congrArg (· ∈ polySimplex (b K) k) (funext fun x => ?_)).mpr
      (Submodule.add_mem _ (h.mem K i j) (Submodule.smul_mem _ r (h'.mem K i j)))
    change ⟪o i, τ.1.val K x (o j) + r • σ.1.val K x (o j)⟫_ℝ = _
    rw [inner_add_right, real_inner_smul_right]
    rfl
  · rw [hrow, hrow, map_add, map_add, map_smul, map_smul, h.normal l K L i j hf x hx,
      h'.normal l K L i j hf x hx]
  · have h1 := ((h.contDiff_row (m := 1) i K).differentiable one_ne_zero x).hasFDerivAt.add
      (((h'.contDiff_row (m := 1) i K).differentiable one_ne_zero x).hasFDerivAt.const_smul r)
    have h2 := (congrArg (fun A : V →L[ℝ] V => traceL V A) h1.fderiv).trans
      ((map_add (traceL V) _ _).trans (congrArg _ (map_smul (traceL V) r _)))
    rw [hrow]
    refine h2.trans ?_
    change LinearMap.trace ℝ V (fderiv ℝ (stressRow o τ.1.val i K) x) +
      r * LinearMap.trace ℝ V (fderiv ℝ (stressRow o σ.1.val i K) x) =
        ⟪o i, τ.2.val K x + r • σ.2.val K x⟫_ℝ
    rw [h.div_eq, h'.div_eq, inner_add_right, real_inner_smul_right]
  · exact congrArg₂ (fun a b => a + r • b) (h.div_const K x) (h'.div_const K x)
  · have h1 : ∀ f g : brokenContinuous b ℝ, BrokenL2.integral μ (f + r • g) =
        BrokenL2.integral μ f + r * BrokenL2.integral μ g := fun f g => by
      rw [map_add, map_smul, smul_eq_mul]
    rw [map_add, map_smul]
    refine (h1 _ _).trans ?_
    rw [h.mean_trace, h'.mean_trace, mul_zero, add_zero]

theorem isPolyStress_zero : IsPolyStress μ b o k 0 := by
  have hrow : ∀ i K, stressRow o
      (0 : brokenContinuous b (V →L[ℝ] V) × brokenContinuous b V).1.val i K = fun _ => 0 :=
    fun i K => funext fun x => map_zero (rowL (o i))
  refine ⟨fun K i j => ?_, fun l K L i j _ x _ => ?_, fun i K x => ?_, fun _ _ => rfl, ?_⟩
  · refine (congrArg (· ∈ polySimplex (b K) k) (funext fun x => ?_)).mpr (Submodule.zero_mem _)
    exact inner_zero_right (o i)
  · rw [hrow, hrow]
  · rw [hrow, fderiv_fun_const]
    exact (map_zero _).trans (inner_zero_right (o i)).symm
  · rw [map_zero]
    exact map_zero (BrokenL2.integral μ)

variable (μ b o k) in
/-- **The space of the stresses with rows of degree `k`**. -/
def polyStress : Submodule ℝ (brokenContinuous b (V →L[ℝ] V) × brokenContinuous b V) where
  carrier := {τ | IsPolyStress μ b o k τ}
  add_mem' {σ τ} h h' := by
    have h1 : IsPolyStress μ b o k (σ + (1 : ℝ) • τ) := IsPolyStress.add_smul h h' 1
    rwa [one_smul] at h1
  zero_mem' := isPolyStress_zero
  smul_mem' r τ h := by
    have h1 : IsPolyStress μ b o k (0 + r • τ) := isPolyStress_zero.add_smul h r
    rwa [zero_add] at h1

/-- The stress determines its divergence. -/
theorem IsPolyStress.ext (h : IsPolyStress μ b o k τ) (h' : IsPolyStress μ b o k σ)
    (h1 : τ.1 = σ.1) : τ = σ := by
  refine Prod.ext h1 (Subtype.ext (funext fun K => funext fun x => ?_))
  refine InnerProductSpace.ext_inner_left_basis o.toBasis fun i => ?_
  rw [o.coe_toBasis, ← h.div_eq, ← h'.div_eq, h1]

instance finiteDimensional_polyStress : FiniteDimensional ℝ (polyStress μ b o k) := by
  -- a stress is given by its entries
  let E : polyStress μ b o k →ₗ[ℝ] (K : 𝒯) → κ → κ → polySimplex (b K) k :=
    { toFun τ K i j := ⟨_, τ.property.mem K i j⟩
      map_add' σ τ := funext fun K => funext fun i => funext fun j => Subtype.ext (funext fun x =>
        inner_add_right (o i) _ _)
      map_smul' r τ := funext fun K => funext fun i => funext fun j => Subtype.ext (funext fun x =>
        real_inner_smul_right (o i) _ r) }
  refine FiniteDimensional.of_injective E fun σ τ h => ?_
  have h1 : σ.val.1 = τ.val.1 := Subtype.ext (funext fun K => funext fun x => by
    rw [eq_sum_entries (o := o) (σ.val.1.val K x), eq_sum_entries (o := o) (τ.val.1.val K x)]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => congrArg (· • _)
      (congrFun (congrArg Subtype.val (congrFun (congrFun (congrFun h K) i) j)) x))
  exact Subtype.ext (σ.property.ext τ.property h1)

variable [BorelSpace V] [μ.IsAddHaarMeasure] {𝓑 : Set (Set V)} {𝓥 : Submodule ℝ (𝒯 → V → V)}

/-- **The polynomial stresses are a space for weak symmetry**: they contain the rows of RT0 and the
stresses of the velocities of degree `k + 1`. -/
theorem isStressSpace_polyStress (hk : 1 ≤ k) (hb : IsConformingMesh b 𝓑)
    (h𝓥 : 𝓥 ≤ lagrangeVelocity b 𝓑 (k + 1)) :
    IsStressSpace μ b o 𝓥 (polyStress μ b o k) where
  equilibrated τ hτ := ⟨stressRow o τ.1.val, fun i K => fderiv ℝ (stressRow o τ.1.val i K),
    { row := fun i K x _ w => ContinuousLinearMap.adjoint_inner_left _ _ _
      hasFDerivWithinAt := fun i K x _ => ((hτ.contDiff_row (m := 1) i K).differentiable
        one_ne_zero x).hasFDerivAt.hasFDerivWithinAt
      continuousOn := fun i K => ((hτ.contDiff_row (m := 1) i K).continuous_fderiv
        one_ne_zero).continuousOn
      normal := hτ.normal
      normal_eq_zero := fun _ _ _ h => h.elim
      eq := fun i K x _ => by
        rw [hτ.div_eq]
        exact (inner_neg_right (o i) _).symm }⟩
  mean_trace _ hτ := hτ.mean_trace
  div_mem τ hτ := ⟨fun K => τ.2.val K 0, Subtype.ext (funext fun K => funext fun x =>
    (hτ.div_const K x).symm)⟩
  rt0_mem τ h1 h2 h3 := by
    refine ⟨fun K i j => ?_, fun l K L i j hf x hx => ?_, h2, fun K x => ?_, h3⟩
    · obtain ⟨a, c, h⟩ := (h1 i).1 K
      refine polySimplex_mono hk ((congrArg (· ∈ polySimplex (b K) 1) (funext fun x => ?_)).mpr
        (affineMap_mem_polySimplex (((innerSL ℝ (o j) : V →ₗ[ℝ] ℝ).toAffineMap.comp
          (AffineMap.const ℝ V a + c • AffineMap.id ℝ V)))))
      refine (ContinuousLinearMap.adjoint_inner_left _ _ _).symm.trans ((real_inner_comm _ _).trans
        (congrArg (fun a => ⟪o j, a⟫_ℝ) (congrFun h x)))
    · exact ((h1 l).2 K L i j hf x hx).symm
    · refine InnerProductSpace.ext_inner_left_basis o.toBasis fun i => ?_
      obtain ⟨a, c, -, h⟩ := exists_rt0_eq ((h1 i).1 K) (b K)
      rw [o.coe_toBasis, ← h2, ← h2, h, h]
  velocity_mem φ hφ Ω hΩ S hS := by
    have hv := h𝓥 hφ
    have hc : ∀ K, ContDiff ℝ 2 (φ K) := contDiff_of_mem_lagrange hv
    have hrow : ∀ i, stressRow o S.val i =
        fun K x => velocityStressRow Ω (o i) (fderiv ℝ (φ K) x) := fun i =>
      funext fun K => funext fun x => congrArg (rowL (o i)) (hS K x)
    have he := isEquilibrated_velocityStress (o := o) hΩ hc hv.trace_eq
    refine ⟨fun K i j => ?_, fun l K L i j hf x hx => ?_, fun i K x => ?_, fun _ _ => rfl, ?_⟩
    · have h1 : ∀ i j, (fun x => ⟪o i, fderiv ℝ (φ K) x (o j)⟫_ℝ) ∈ polySimplex (b K) k :=
        fun i j => by
          refine (congrArg (· ∈ polySimplex (b K) k) (funext fun x => ?_)).mpr
            (fderiv_mem_polySimplex (hv.mem K (innerSL ℝ (o i) : V →ₗ[ℝ] ℝ)) (o j))
          exact (congrArg (fun A : V →L[ℝ] ℝ => A (o j)) (((innerSL ℝ (o i)).hasFDerivAt.comp x
            ((hc K).differentiable two_ne_zero x).hasFDerivAt).fderiv)).symm
      refine (congrArg (· ∈ polySimplex (b K) k) (funext fun x => ?_)).mpr
        (mem_of_entries_mem h1 (((innerSL ℝ (o i)).toLinearMap ∘ₗ
          (ContinuousLinearMap.apply ℝ V (o j)).toLinearMap) ∘ₗ velocityStress Ω))
      exact congrArg (fun A : V →L[ℝ] V => ⟪o i, A (o j)⟫_ℝ) (hS K x)
    · rw [hrow]
      exact he.normal l K L i j hf x hx
    · rw [hrow]
      have h1 := ((velocityStressRow Ω (o i)).hasFDerivAt.comp x
        (((hc K).fderiv_right (m := 1) le_rfl).differentiable one_ne_zero x).hasFDerivAt).fderiv
      refine (congrArg (fun A : V →L[ℝ] V => LinearMap.trace ℝ V A) h1).trans ?_
      refine (trace_velocityStressRow hΩ (fun v w => (hc K).contDiffAt.isSymmSndFDerivAt
        (by simp) v w) (o i)).trans (inner_zero_right (o i)).symm
    · -- the trace is twice the divergence of `Ω φ`
      have h1 : ∀ K x, HasFDerivAt (fun x => Ω (φ K x)) (Ω ∘L fderiv ℝ (φ K) x) x := fun K x =>
        Ω.hasFDerivAt.comp x ((hc K).differentiable two_ne_zero x).hasFDerivAt
      have h2 : IsVelocity b 𝓑 fun K x => Ω (φ K x) :=
        ⟨fun K => Ω.contDiff.comp ((hc K).of_le one_le_two),
          fun K L i j hf x hx => congrArg Ω (hv.trace_eq K L i j hf x hx),
          fun K i hf x hx => (congrArg Ω (hv.trace_eq_zero K i hf x hx)).trans (map_zero Ω)⟩
      refine Eq.trans ?_ ((congrArg (2 * ·)
        (h2.isDisplacement.sum_divergence_eq_zero μ hb)).trans (mul_zero 2))
      rw [mul_sum]
      refine sum_congr rfl fun K _ => ?_
      rw [mul_left_comm, ← smul_eq_mul (2 : ℝ), ← simplexAverage_smul]
      refine congrArg _ (simplexAverage_congr fun x _ => ?_)
      change LinearMap.trace ℝ V (S.val K x) = 
        2 * LinearMap.trace ℝ V (fderiv ℝ (fun x => Ω (φ K x)) x : V →L[ℝ] V)
      rw [hS, trace_velocityStress hΩ, (h1 K x).fderiv]
      exact congrArg _ (LinearMap.trace_comp_comm' (Ω : V →ₗ[ℝ] V) _)

variable {𝓠 : Submodule ℝ (𝒯 → V →ᵃ[ℝ] ℝ)} {δ h : 𝒯 → ℝ} {C β γ ρ R : ℝ} {N : ℕ} {x₀ : V}

/-- **Polynomial stresses with weak symmetry are stable**, in any dimension: piecewise constant
displacements, and the rotations of a stable pair with velocities of degree `k + 1`. -/
theorem isStableStress_polyStress [Nonempty κ] (hk : 1 ≤ k) (hb : IsConformingMesh b 𝓑)
    (hR : ∀ K i, ‖b K i - x₀‖ ≤ R) (hh : ∀ K i j, ‖b K i - b K j‖ ≤ h K)
    (hγ : ∀ K, (∑ k, ∑ i, ((b K).coord i).linear (o k) ^ 2) * h K ^ 2 ≤ γ) (hβ : 0 < β)
    (hl : HasInfSup μ b 𝓑 β) (h𝓥 : 𝓥 ≤ lagrangeVelocity b 𝓑 (k + 1))
    (hs : IsWeaklyStable μ b o 1 δ 𝓥 𝓠 0 C)
    (h𝓠 : ∀ q ∈ 𝓠, BrokenL2.integral μ (affineFamily b ℝ q) = 0) :
    IsStableStress (devOp μ b o) (traceOp μ b) (stressDivOp μ b) (Fintype.card κ)
      (polyStress μ b o k) (LinearMap.range (constantOp μ b))
      (LinearMap.range (rotationOp μ b o 𝓠)) (Fintype.card κ * √(Fintype.card κ) / β)
      (√(rt0Stability n γ R / β ^ 2 + (R / (n + 1)) ^ 2) *
        (1 + rotationStability (Fintype.card κ) C))
      (rotationStability (Fintype.card κ) C) :=
  isStableStress_of_stokes (isStressSpace_polyStress hk hb h𝓥) hb hR hh hγ hβ hl hs
    (fun _ hφ => isVelocity_of_mem_lagrange (h𝓥 hφ)) h𝓠

/-- **The element of Taylor-Hood for elasticity**: stresses with linear rows, that is in BDM1,
piecewise constant displacements, continuous and piecewise linear rotations. -/
theorem isStableStress_taylorHood [Nonempty κ] (hb : IsConformingMesh b 𝓑)
    (hr : IsRegularMesh b o (fun K => μ.real (convexHull ℝ (Set.range (b K)))) h N ρ γ)
    (hc : ∀ K i, ((faceGraph b).induce {L | b K i ∈ Set.range (b L)}).Preconnected)
    (h𝓑 : ∀ F ∈ 𝓑, ∃ K i, F = meshFace b K i)
    (hin : ∀ K, ∃ a, ∀ i ≠ a, ∀ F ∈ 𝓑, b K i ∈ F → b K a ∉ F) (hR : ∀ K i, ‖b K i - x₀‖ ≤ R)
    (hβ : 0 < β) (hl : HasInfSup μ b 𝓑 β) :
    IsStableStress (devOp μ b o) (traceOp μ b) (stressDivOp μ b) (Fintype.card κ)
      (polyStress μ b o 1) (LinearMap.range (constantOp μ b))
      (LinearMap.range (rotationOp μ b o (p1Pressure μ b))) (Fintype.card κ * √(Fintype.card κ) / β)
      (√(rt0Stability n γ R / β ^ 2 + (R / (n + 1)) ^ 2) *
        (1 + rotationStability (Fintype.card κ) (√(taylorHoodStability n N ρ γ β) / β ^ 2)))
      (rotationStability (Fintype.card κ) (√(taylorHoodStability n N ρ γ β) / β ^ 2)) := by
  have hs := taylorHood_stable (δ := 0) one_pos hb hr hc h𝓑 hin (𝓠 := p1Pressure μ b)
    (fun _ hq => hq.1) hβ fun q hq => hl (affineFamily b ℝ q) hq.2
  rw [one_mul] at hs
  exact isStableStress_polyStress le_rfl hb hR
    (fun K => hr.edge_le K 0 K (mem_meshStar.2 ⟨0, rfl⟩)) hr.height_le hβ hl le_rfl hs
    fun _ hq => hq.2

/-- **Stresses that contain the ones of PEERS**, from the MINI element: rows of degree `d`,
piecewise constant displacements, continuous and piecewise linear rotations. -/
theorem isStableStress_mini [Nonempty κ] (hn : n + 1 ≤ k) (hb : IsConformingMesh b 𝓑)
    (hr : IsRegularMesh b o (fun K => μ.real (convexHull ℝ (Set.range (b K)))) h N ρ γ)
    (hc : ∀ K i, ((faceGraph b).induce {L | b K i ∈ Set.range (b L)}).Preconnected)
    (h𝓑 : ∀ F ∈ 𝓑, ∃ K i, F = meshFace b K i)
    (hR : ∀ K i, ‖b K i - x₀‖ ≤ R) (hβ : 0 < β) (hl : HasInfSup μ b 𝓑 β) :
    IsStableStress (devOp μ b o) (traceOp μ b) (stressDivOp μ b) (Fintype.card κ)
      (polyStress μ b o k) (LinearMap.range (constantOp μ b))
      (LinearMap.range (rotationOp μ b o (p1Pressure μ b))) (Fintype.card κ * √(Fintype.card κ) / β)
      (√(rt0Stability n γ R / β ^ 2 + (R / (n + 1)) ^ 2) *
        (1 + rotationStability (Fintype.card κ) (√(miniStability n N ρ γ) / β)))
      (rotationStability (Fintype.card κ) (√(miniStability n N ρ γ) / β)) := by
  have hs := mini_stable (δ := 0) one_pos hb hr hc h𝓑 (𝓠 := p1Pressure μ b)
    (fun _ hq => hq.1) hβ fun q hq => hl (affineFamily b ℝ q) hq.2
  rw [one_mul] at hs
  exact isStableStress_polyStress ((Nat.le_add_left 1 n).trans hn) hb hR
    (fun K => hr.edge_le K 0 K (mem_meshStar.2 ⟨0, rfl⟩)) hr.height_le hβ hl
    (miniVelocity_le.trans (lagrangeVelocity_mono (Nat.succ_le_succ hn))) hs fun _ hq => hq.2

/-- **The element of Arnold, Falk and Winther** of lowest order in the plane, from the pair of
Bernardi and Raugel: linear rows, piecewise constant displacements and rotations. In dimension `d`
the rows have degree `d - 1`. -/
theorem isStableStress_br [Nonempty κ] {b : 𝒯 → AffineBasis (Fin (n + 3)) ℝ V} {η : Set V → V}
    (hη : IsFaceNormal b η) (hn : n + 1 ≤ k) (hb : IsConformingMesh b 𝓑)
    (hr : IsRegularMesh b o (fun K => μ.real (convexHull ℝ (Set.range (b K)))) h N ρ γ)
    (hc : ∀ K i, ((faceGraph b).induce {L | b K i ∈ Set.range (b L)}).Preconnected)
    (h𝓑 : ∀ F ∈ 𝓑, ∃ K i, F = meshFace b K i)
    (hR : ∀ K i, ‖b K i - x₀‖ ≤ R) (hβ : 0 < β) (hl : HasInfSup μ b 𝓑 β)
    (h𝓠c : ∀ q ∈ 𝓠, ∀ K, ∃ c, q K = AffineMap.const ℝ V c)
    (h𝓠 : ∀ q ∈ 𝓠, BrokenL2.integral μ (affineFamily b ℝ q) = 0) :
    IsStableStress (devOp μ b o) (traceOp μ b) (stressDivOp μ b) (Fintype.card κ)
      (polyStress μ b o k) (LinearMap.range (constantOp μ b))
      (LinearMap.range (rotationOp μ b o 𝓠)) (Fintype.card κ * √(Fintype.card κ) / β)
      (√(rt0Stability (n + 1) γ R / β ^ 2 + (R / (n + 2)) ^ 2) *
        (1 + rotationStability (Fintype.card κ) (√(brStability n N ρ γ) / β)))
      (rotationStability (Fintype.card κ) (√(brStability n N ρ γ) / β)) := by
  have hs := br_stable (μ := μ) (o := o) (𝓠 := 𝓠) (δ := 0) one_pos hη hr hc h𝓑 h𝓠c hβ
    fun q hq => hl (affineFamily b ℝ q) (h𝓠 q hq)
  rw [one_mul] at hs
  rw [show (n + 2 : ℝ) = (n + 1 : ℕ) + 1 by push_cast; ring]
  exact isStableStress_polyStress ((Nat.le_add_left 1 n).trans hn) hb hR
    (fun K => hr.edge_le K 0 K (mem_meshStar.2 ⟨0, rfl⟩)) hr.height_le hβ hl
    (brVelocity_le.trans (lagrangeVelocity_mono (Nat.succ_le_succ hn))) hs h𝓠

end NumericalAnalysis
