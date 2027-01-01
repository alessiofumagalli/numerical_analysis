/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FiniteElement.RaviartThomasStability
public import NumericalAnalysis.FiniteElement.WeakSymmetry
public import NumericalAnalysis.Variational.HellingerReissner

/-!
# Mixed elements for elasticity with weak symmetry, on a mesh of any dimension

A stress is a pair of families of functions, the stress itself and its divergence. A space of
stresses that contains the rows of RT0 and the stresses of the velocities of a stable pair for the
Stokes problem is stable with piecewise constant displacements and with the rotations whose entries
are the pressures of the pair.

## Main definitions

* `devOp`, `traceOp`, `stressDivOp`: deviatoric part, trace and divergence of a stress.
* `IsStressSpace`: the properties of the space of the stresses.

## Main results

* `isStableStress_of_stokes`: the stability, with its three constants.
-/

@[expose] public section

open Finset MeasureTheory
open scoped InnerProductSpace

namespace NumericalAnalysis

section Rows

variable {κ V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fintype κ]

/-- **The linear map with the rows** `t i` in the basis `o`. -/
noncomputable def rowMap (o : OrthonormalBasis κ ℝ V) (t : κ → V) : V →L[ℝ] V :=
  ∑ i, InnerProductSpace.rankOne ℝ (o i) (t i)

variable {o : OrthonormalBasis κ ℝ V} {t : κ → V}

theorem rowMap_apply (w : V) : rowMap o t w = ∑ i, ⟪t i, w⟫_ℝ • o i :=
  map_sum (ContinuousLinearMap.apply ℝ V w) _ univ

theorem inner_rowMap (i : κ) (w : V) : ⟪o i, rowMap o t w⟫_ℝ = ⟪t i, w⟫_ℝ := by
  rw [rowMap_apply, o.orthonormal.inner_right_fintype]

theorem frob_rowMap : frob o (rowMap o t) (rowMap o t) = ∑ i, ‖t i‖ ^ 2 := by
  simp only [frob_self, ← o.sum_sq_inner_right, inner_rowMap]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by simp only [real_inner_comm]

/-- The deviatoric part as a continuous linear map. -/
noncomputable def devL (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : (V →L[ℝ] V) →L[ℝ] V →L[ℝ] V :=
  ContinuousLinearMap.id ℝ _ - ((Module.finrank ℝ V : ℝ)⁻¹ • traceL V).smulRight
    (ContinuousLinearMap.id ℝ V)

theorem devL_apply [FiniteDimensional ℝ V] (A : V →L[ℝ] V) : devL V A = devPart A := by
  rw [devPart, div_eq_inv_mul]
  rfl

end Rows

section Operators

variable {n : ℕ} {𝒯 κ V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Fintype κ] [Fintype 𝒯] [MeasurableSpace V] (μ : Measure V)
  (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) (o : OrthonormalBasis κ ℝ V)

/-- The deviatoric part of a stress, given with its divergence. -/
noncomputable def devOp : brokenContinuous b (V →L[ℝ] V) × brokenContinuous b V →ₗ[ℝ]
    BrokenL2 μ b (PiLp 2 fun _ : κ => V) :=
  BrokenL2.mul μ (fun _ _ => gradL o 1 ∘L devL V) (fun _ => continuousOn_const) ∘ₗ
    LinearMap.fst ℝ _ _

/-- The trace of a stress. -/
noncomputable def traceOp :
    brokenContinuous b (V →L[ℝ] V) × brokenContinuous b V →ₗ[ℝ] BrokenL2 μ b ℝ :=
  divOp μ b ∘ₗ LinearMap.fst ℝ _ _

/-- The divergence of a stress. -/
def stressDivOp : brokenContinuous b (V →L[ℝ] V) × brokenContinuous b V →ₗ[ℝ] BrokenL2 μ b V where
  toFun τ := τ.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The piecewise constant fields. -/
def constantOp : (𝒯 → V) →ₗ[ℝ] BrokenL2 μ b V where
  toFun g := ⟨fun K _ => g K, fun _ => continuousOn_const⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The rotations of the pressures `𝓠`, as functions on the mesh. -/
noncomputable def rotationOp (𝓠 : Submodule ℝ (𝒯 → V →ᵃ[ℝ] ℝ)) :
    skewFamily 𝓠 →ₗ[ℝ] BrokenL2 μ b (PiLp 2 fun _ : κ => V) :=
  gradOp μ b o 1 ∘ₗ affineFamily b (V →L[ℝ] V) ∘ₗ (skewFamily 𝓠).subtype

/-- **The rows of a stress** on a mesh, in the basis `o`. -/
noncomputable def stressRow (S : 𝒯 → V → V →L[ℝ] V) (i : κ) (K : 𝒯) (x : V) : V :=
  rowL (o i) (S K x)

/-- **A space of stresses** on a mesh, each one with its divergence: the rows have continuous normal
component, the divergence is piecewise constant, the trace has mean zero. It contains the stresses
with rows in RT0 and the ones of the velocities `𝓥`. -/
structure IsStressSpace (𝓥 : Submodule ℝ (𝒯 → V → V))
    (Wh : Submodule ℝ (brokenContinuous b (V →L[ℝ] V) × brokenContinuous b V)) : Prop where
  equilibrated : ∀ τ ∈ Wh, ∃ s s', IsEquilibrated b ∅ o (-τ.2.val) τ.1.val s s'
  mean_trace : ∀ τ ∈ Wh, BrokenL2.integral μ (traceOp μ b τ) = 0
  div_mem : ∀ τ ∈ Wh, stressDivOp μ b τ ∈ LinearMap.range (constantOp μ b)
  rt0_mem : ∀ τ, (∀ i, IsRT0Family b (stressRow o τ.1.val i)) →
    (∀ i K x, LinearMap.trace ℝ V (fderiv ℝ (stressRow o τ.1.val i K) x) = ⟪o i, τ.2.val K x⟫_ℝ) →
    BrokenL2.integral μ (traceOp μ b τ) = 0 → τ ∈ Wh
  velocity_mem : ∀ φ ∈ 𝓥, ∀ Ω : V →L[ℝ] V, ContinuousLinearMap.adjoint Ω = -Ω →
    ∀ S : brokenContinuous b (V →L[ℝ] V),
      (∀ K x, S.val K x = velocityStress Ω (fderiv ℝ (φ K) x)) → (S, 0) ∈ Wh

variable {μ b o}

omit [FiniteDimensional ℝ V] [MeasurableSpace V] in
theorem inner_gradL_one (A B : V →L[ℝ] V) : ⟪gradL o 1 A, gradL o 1 B⟫_ℝ = frob o A B :=
  (inner_gradL zero_le_one A B).trans (one_mul _)

theorem norm_devOp (τ : brokenContinuous b (V →L[ℝ] V) × brokenContinuous b V) :
    ‖devOp μ b o τ‖ = gradNorm μ b o fun K x => devPart (τ.1.val K x) := by
  have h := norm_gradOp (μ := μ) (o := o) zero_le_one (⟨fun K x => devL V (τ.1.val K x), fun K =>
    (devL V).continuous.comp_continuousOn (τ.1.property K)⟩ : brokenContinuous b (V →L[ℝ] V))
  rw [Real.sqrt_one, one_mul] at h
  exact h.trans (by simp only [devL_apply])

theorem stressNorm_devOp (τ : brokenContinuous b (V →L[ℝ] V) × brokenContinuous b V) :
    stressNorm (devOp μ b o) (traceOp μ b) (Fintype.card κ) τ = ‖gradOp μ b o 1 τ.1‖ := by
  refine (sq_eq_sq₀ (stressNorm_nonneg _) (norm_nonneg _)).1 ?_
  rw [stressNorm_sq (Nat.cast_nonneg _), BrokenL2.norm_sq_eq, BrokenL2.norm_sq_eq,
    BrokenL2.norm_sq_eq, sum_div, ← sum_add_distrib]
  refine sum_congr rfl fun K _ => ?_
  rw [mul_div_assoc, ← mul_add, div_eq_inv_mul, ← smul_eq_mul (_⁻¹), ← simplexAverage_smul,
    ← simplexAverage_add (((devOp μ b o τ).property K).norm.fun_pow 2)
      ((((traceOp μ b τ).property K).norm.fun_pow 2).fun_const_smul _)]
  refine congrArg _ (simplexAverage_congr fun x _ => ?_)
  change ‖gradL o 1 (devL V (τ.1.val K x))‖ ^ 2 +
    (Fintype.card κ : ℝ)⁻¹ * ‖LinearMap.trace ℝ V (τ.1.val K x)‖ ^ 2 =
      ‖gradL o 1 (τ.1.val K x)‖ ^ 2
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq (gradL o 1 _), inner_gradL_one,
    inner_gradL_one, devL_apply, frob_self_eq_devPart o (τ.1.val K x), Real.norm_eq_abs, sq_abs,
    Module.finrank_eq_card_basis o.toBasis, inv_mul_eq_div]

variable [BorelSpace V] [μ.IsAddHaarMeasure] {𝓑 : Set (Set V)} {𝓥 : Submodule ℝ (𝒯 → V → V)}
  {𝓠 : Submodule ℝ (𝒯 → V →ᵃ[ℝ] ℝ)} {δ h : 𝒯 → ℝ} {C β γ R : ℝ} {x₀ : V}
  {Wh : Submodule ℝ (brokenContinuous b (V →L[ℝ] V) × brokenContinuous b V)}

omit [BorelSpace V] [μ.IsAddHaarMeasure] in
theorem inner_gradOp_id (S : brokenContinuous b (V →L[ℝ] V)) :
    ⟪gradOp μ b o 1 S, gradOp μ b o 1 ⟨fun _ _ => ContinuousLinearMap.id ℝ V,
      fun _ => continuousOn_const⟩⟫_ℝ = BrokenL2.integral μ (divOp μ b S) :=
  sum_congr rfl fun _ _ => congrArg _ (simplexAverage_congr fun _ _ =>
    (inner_gradL_one _ _).trans ((frob_comm o _ _).trans (frob_id_left o _)))

/-- The displacements are tested by the stresses with rows in RT0. -/
theorem IsStressSpace.exists_div (hW : IsStressSpace μ b o 𝓥 Wh) (hb : IsConformingMesh b 𝓑)
    (hR : ∀ K i, ‖b K i - x₀‖ ≤ R) (hh : ∀ K i j, ‖b K i - b K j‖ ≤ h K)
    (hγ : ∀ K, (∑ k, ∑ i, ((b K).coord i).linear (o k) ^ 2) * h K ^ 2 ≤ γ) (hβ : 0 < β)
    (hl : HasInfSup μ b 𝓑 β) (g : 𝒯 → V) : ∃ τ ∈ Wh,
      ‖constantOp μ b g‖ ^ 2 ≤ ⟪constantOp μ b g, stressDivOp μ b τ⟫_ℝ ∧
      ‖gradOp μ b o 1 τ.1‖ ≤ √(rt0Stability n γ R / β ^ 2 + (R / (n + 1)) ^ 2) *
        ‖constantOp μ b g‖ := by
  rcases isEmpty_or_nonempty 𝒯 with h𝒯 | ⟨⟨K₀⟩⟩
  · have h0 : ∀ f : BrokenL2 μ b (PiLp 2 fun _ : κ => V), ‖f‖ = 0 := fun f =>
      pow_eq_zero_iff two_ne_zero |>.1 ((BrokenL2.norm_sq_eq f).trans (Fintype.sum_empty _))
    have h1 : ‖constantOp μ b g‖ = 0 :=
      pow_eq_zero_iff two_ne_zero |>.1 ((BrokenL2.norm_sq_eq _).trans (Fintype.sum_empty _))
    exact ⟨0, Wh.zero_mem, by rw [h1, map_zero, inner_zero_right, zero_pow two_ne_zero],
      by rw [h0, h1, mul_zero]⟩
  choose v t hv ht hvt hvn using fun i => rt0_inf_sup hb hR hh hγ hβ hl fun K => ⟪o i, g K⟫_ℝ
  have hvd : ∀ i K, Differentiable ℝ (v i K) := fun i K => by
    obtain ⟨a, c, h⟩ := (hv i).1 K
    rw [h]
    fun_prop
  let S : brokenContinuous b (V →L[ℝ] V) := ⟨fun K x => rowMap o fun i => v i K x, fun K =>
    (continuous_finsetSum _ fun i _ => (InnerProductSpace.rankOne ℝ (o i)).continuous.comp
      (hvd i K).continuous).continuousOn⟩
  let D : brokenContinuous b V := ⟨fun K _ => ∑ i, t i K • o i, fun _ => continuousOn_const⟩
  let I : brokenContinuous b (V →L[ℝ] V) :=
    ⟨fun _ _ => ContinuousLinearMap.id ℝ V, fun _ => continuousOn_const⟩
  have hU : ‖constantOp μ b g‖ ^ 2 =
      ∑ i, ∑ K, μ.real (convexHull ℝ (Set.range (b K))) * ⟪o i, g K⟫_ℝ ^ 2 := by
    rw [BrokenL2.norm_sq_eq, sum_comm]
    refine sum_congr rfl fun K _ => ?_
    rw [← mul_sum, o.sum_sq_inner_right]
    exact congrArg _ (simplexAverage_const (b K) (‖g K‖ ^ 2))
  obtain ⟨c, hc, hn⟩ := exists_sub_smul_orthogonal (gradOp μ b o 1 S) (gradOp μ b o 1 I)
  rw [← map_smul, ← map_sub] at hc hn
  have hrow : ∀ i, stressRow o (S - c • I).val i = fun K x => v i K x - c • o i := fun i => by
    funext K x
    change ContinuousLinearMap.adjoint ((rowMap o fun i => v i K x) -
      c • ContinuousLinearMap.id ℝ V) (o i) = _
    refine ext_inner_right ℝ fun w => ?_
    rw [ContinuousLinearMap.adjoint_inner_left, _root_.sub_apply, _root_.smul_apply,
      ContinuousLinearMap.id_apply, inner_sub_right, inner_rowMap, inner_sub_left,
      real_inner_smul_left, real_inner_smul_right]
  refine ⟨(S - c • I, D), hW.rt0_mem _ (fun i => ?_) (fun i K x => ?_) ?_, ?_, hn.trans ?_⟩
  · rw [hrow]
    exact (hv i).sub (isRT0Family_const (c • o i))
  · rw [hrow, fderiv_sub_const, ht]
    exact (o.orthonormal.inner_right_fintype (fun i => t i K) i).symm
  · rw [← hc]
    exact (inner_gradOp_id _).symm
  · rw [hU, ← sum_congr rfl fun i _ => hvt i, BrokenL2.inner_def, sum_comm]
    refine (sum_congr rfl fun K _ => ?_).le
    rw [← mul_sum]
    refine congrArg _ (Eq.trans ?_ (simplexAverage_const (b K) ⟪g K, ∑ i, t i K • o i⟫_ℝ).symm)
    rw [inner_sum]
    exact sum_congr rfl fun i _ => by rw [real_inner_smul_right, real_inner_comm, mul_comm]
  · refine le_of_sq_le_sq ?_ (by positivity)
    have hγ0 : 0 ≤ γ := (by positivity : (0 : ℝ) ≤ _).trans (hγ K₀)
    have hA : 0 ≤ rt0Stability n γ R / β ^ 2 + (R / (n + 1)) ^ 2 := by
      unfold rt0Stability
      positivity
    rw [mul_pow, hU, mul_sum, Real.sq_sqrt hA]
    refine le_trans ?_ (sum_le_sum fun i _ => hvn i)
    rw [BrokenL2.norm_sq_eq, sum_comm]
    refine (sum_congr rfl fun K _ => ?_).le
    rw [← mul_sum, ← simplexAverage_sum univ fun i _ =>
      (hvd i K).continuous.continuousOn.norm.fun_pow 2]
    refine congrArg _ (simplexAverage_congr fun x _ => ?_)
    exact (real_inner_self_eq_norm_sq _).symm.trans ((inner_gradL_one _ _).trans frob_rowMap)

/-- **Mixed elements with weak symmetry are stable**, if the rows are tested by RT0 and the
rotations by the velocities of a stable pair for the Stokes problem. -/
theorem isStableStress_of_stokes [Nonempty κ] [FiniteDimensional ℝ Wh]
    (hW : IsStressSpace μ b o 𝓥 Wh) (hb : IsConformingMesh b 𝓑) (hR : ∀ K i, ‖b K i - x₀‖ ≤ R)
    (hh : ∀ K i j, ‖b K i - b K j‖ ≤ h K)
    (hγ : ∀ K, (∑ k, ∑ i, ((b K).coord i).linear (o k) ^ 2) * h K ^ 2 ≤ γ) (hβ : 0 < β)
    (hl : HasInfSup μ b 𝓑 β) (hs : IsWeaklyStable μ b o 1 δ 𝓥 𝓠 0 C)
    (h𝓥 : ∀ φ ∈ 𝓥, IsVelocity b 𝓑 φ)
    (h𝓠 : ∀ q ∈ 𝓠, BrokenL2.integral μ (affineFamily b ℝ q) = 0) :
    IsStableStress (devOp μ b o) (traceOp μ b) (stressDivOp μ b) (Fintype.card κ) Wh
      (LinearMap.range (constantOp μ b)) (LinearMap.range (rotationOp μ b o 𝓠))
      (Fintype.card κ * √(Fintype.card κ) / β)
      (√(rt0Stability n γ R / β ^ 2 + (R / (n + 1)) ^ 2) *
        (1 + rotationStability (Fintype.card κ) C)) (rotationStability (Fintype.card κ) C) := by
  have hC := hs.right_nonneg
  have hμ := fun K => measureReal_convexHull_pos μ (b K)
  refine isStableStress_of_divFree (Nat.cast_nonneg _) (by positivity) (Real.sqrt_nonneg _)
    (by unfold rotationStability; positivity) hW.div_mem (fun τ hτ h0 => ?_)
    (fun τ hτ h0 => ?_) ?_ ?_
  · obtain ⟨s, s', h1⟩ := hW.equilibrated τ hτ
    have h2 : IsEquilibrated b ∅ o 0 τ.1.val s s' := { h1 with
      eq := fun i K x hx => (h1.eq i K x hx).trans (congrArg (fun a => ⟪o i, a⟫_ℝ)
        (neg_eq_zero.2 (BrokenL2.eq_zero_of_norm_eq_zero hμ h0 K hx))) }
    have h3 := h2.trace_le hb hβ (hl (traceOp μ b τ) (hW.mean_trace τ hτ))
    have h4 : ‖traceOp μ b τ‖ = meshNorm μ b fun K x => LinearMap.trace ℝ V (τ.1.val K x) :=
      norm_eq_brokenNorm (fun _ => zero_le_one) fun K x => by
        rw [one_mul, ← sq_abs (LinearMap.trace ℝ V _)]
        rfl
    rw [norm_devOp, h4, div_mul_eq_mul_div, le_div_iff₀' hβ]
    exact h3
  · obtain ⟨s, s', h1⟩ := hW.equilibrated τ hτ
    rw [stressNorm_devOp] at h0
    have h2 : ∀ K, ∀ x ∈ convexHull ℝ (Set.range (b K)), τ.2.val K x = 0 := fun K x hx =>
      neg_eq_zero.1 (h1.force_eq_zero (fun y hy => ?_) hx)
    · refine pow_eq_zero_iff two_ne_zero |>.1 ((BrokenL2.norm_sq_eq _).trans
        (sum_eq_zero fun K _ => mul_eq_zero_of_right _ ?_))
      refine (simplexAverage_congr fun x hx => ?_).trans (simplexAverage_const (b K) (0 : ℝ))
      exact (congrArg (fun a => ‖a‖ ^ 2) (h2 K x hx)).trans (by simp)
    · have h3 : gradL o 1 (τ.1.val K y) = 0 := BrokenL2.eq_zero_of_norm_eq_zero hμ h0 K hy
      have h4 := inner_gradL_one (o := o) (τ.1.val K y) (τ.1.val K y)
      rw [h3, inner_zero_left, frob_self, eq_comm,
        sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _] at h4
      exact ContinuousLinearMap.coe_injective (o.toBasis.ext fun k => by
        simpa using h4 k (mem_univ k))
  · rintro _ ⟨g, rfl⟩
    simp only [stressNorm_devOp]
    exact hW.exists_div hb hR hh hγ hβ hl g
  · rintro _ ⟨⟨A, hA⟩, rfl⟩
    have hconst : ∀ Ω : V →L[ℝ] V, ContinuousLinearMap.adjoint Ω = -Ω →
        ∀ S : brokenContinuous b (V →L[ℝ] V), (∀ K x, S.val K x = Ω) → (S, 0) ∈ Wh :=
      fun Ω hΩ S hS => by
        have hrow : ∀ i, stressRow o S.val i = fun _ _ => rowL (o i) Ω := fun i =>
          funext fun K => funext fun x => congrArg (rowL (o i)) (hS K x)
        refine hW.rt0_mem _ (fun i => ?_) (fun i K x => ?_) ?_
        · rw [hrow]
          exact isRT0Family_const _
        · rw [hrow, fderiv_fun_const]
          exact (map_zero _).trans (inner_zero_right (o i)).symm
        · refine (BrokenL2.integral_congr (g := 0) fun K x _ => ?_).trans (map_zero _)
          change LinearMap.trace ℝ V (S.val K x) = 0
          rw [hS, ← frob_id_left o]
          exact frob_eq_zero_of_skew o ContinuousLinearMap.adjoint_id hΩ
    obtain ⟨S, hS, h1, h2⟩ := exists_divFree_stress hb hs h𝓥 h𝓠
      (𝓦 := Wh.comap (LinearMap.inl ℝ _ _)) hW.velocity_mem hconst hA
    refine ⟨(S, 0), hS, norm_zero, h1.trans_eq ?_, (stressNorm_devOp _).trans_le h2⟩
    refine sum_congr rfl fun K _ => congrArg _ (simplexAverage_congr fun x _ => ?_)
    refine (inner_gradL_one _ _).trans (Eq.trans ?_ (inner_gradL_one (o := o) (A K x)
      (devL V (S.val K x))).symm)
    rw [devL_apply, frob_comm o _ (devPart _), frob_devPart_of_skew o _ (hA.1 K x), frob_comm]
    rfl

end Operators

end NumericalAnalysis
