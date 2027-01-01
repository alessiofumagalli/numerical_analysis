/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FiniteElement.ElasticityError
public import NumericalAnalysis.FiniteElement.PolynomialStress

/-!
# Error of the mixed elements with weak symmetry on a mesh

The exact solution of linear elasticity, with its stress and with the skew-symmetric part of the
gradient as rotation, satisfies the equations of Hellinger and Reissner for all the discrete
stresses with continuous normal components. The stress is interpolated row by row in RT0.

## Main results

* `IsElasticSolution.isStressSolution`: consistency.
* `IsStressSpace.exists_interp`: interpolation of the stress, of first order.
* `weakSymmetry_fem_error`: error of the stress, of the displacement and of the rotation, with
  constants that do not depend on `l`.
* `existsUnique_weakSymmetry`: the discrete problem with polynomial stresses has one solution.
-/

@[expose] public section

open Finset MeasureTheory
open scoped InnerProductSpace

namespace NumericalAnalysis

variable {n : ℕ} {𝒯 κ V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Fintype κ] {o : OrthonormalBasis κ ℝ V}
  {b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V} {𝓓 𝓝 𝓑 : Set (Set V)} {G l : ℝ} {f : 𝒯 → V → V}
  {u : V → V} {u' : 𝒯 → V → V →L[ℝ] V} {s : κ → 𝒯 → V → V} {s' : κ → 𝒯 → V → V →L[ℝ] V}

/-- The stress of the exact solution, with its divergence `-f`. -/
noncomputable def IsElasticSolution.stress (hu : IsElasticSolution b 𝓓 𝓝 o G l f u u' s s') :
    brokenContinuous b (V →L[ℝ] V) × brokenContinuous b V :=
  (⟨fun K x => hooke G l (u' K x), hu.equilibrium.continuousOn_stress⟩,
    ⟨fun K x => -f K x, fun K => (hu.equilibrium.continuousOn_force K).neg⟩)

/-- The rotation of the exact solution: the skew-symmetric part of the gradient. -/
noncomputable def IsElasticSolution.rotation (hu : IsElasticSolution b 𝓓 𝓝 o G l f u u' s s') :
    brokenContinuous b (V →L[ℝ] V) :=
  ⟨fun K x => u' K x - symPart (u' K x), fun K => (hu.displacement.continuousOn K).sub
    ((symPartL V).continuous.comp_continuousOn (hu.displacement.continuousOn K))⟩

variable [Fintype 𝒯] [MeasurableSpace V] {μ : Measure V}

/-- The displacement of the exact solution, as a function on the mesh. -/
def IsElasticSolution.field (hu : IsElasticSolution b 𝓓 𝓝 o G l f u u' s s') (μ : Measure V) :
    BrokenL2 μ b V :=
  ⟨fun _ => u, fun K x hx => (hu.displacement.hasFDerivWithinAt K x hx).continuousWithinAt⟩

variable [BorelSpace V] [μ.IsAddHaarMeasure] {𝓠 : Submodule ℝ (𝒯 → V →ᵃ[ℝ] ℝ)}
  {Wh : Submodule ℝ (brokenContinuous b (V →L[ℝ] V) × brokenContinuous b V)}

omit [BorelSpace V] [μ.IsAddHaarMeasure] in
/-- A symmetric stress is orthogonal to the skew-symmetric fields. -/
theorem inner_devOp_eq_zero_of_symm {τ : brokenContinuous b (V →L[ℝ] V) × brokenContinuous b V}
    (hτ : ∀ K, ∀ x ∈ convexHull ℝ (Set.range (b K)),
      ContinuousLinearMap.adjoint (τ.1.val K x) = τ.1.val K x) {A : brokenContinuous b (V →L[ℝ] V)}
    (hA : ∀ K, ∀ x ∈ convexHull ℝ (Set.range (b K)),
      ContinuousLinearMap.adjoint (A.val K x) = -A.val K x) :
    ⟪devOp μ b o τ, gradOp μ b o 1 A⟫_ℝ = 0 := by
  refine (sum_eq_zero fun K _ => mul_eq_zero_of_right _ ?_)
  refine (simplexAverage_congr fun x hx => ?_).trans (simplexAverage_const (b K) (0 : ℝ))
  refine (inner_gradL_one (o := o) (devL V (τ.1.val K x)) (A.val K x)).trans ?_
  rw [devL_apply, frob_devPart_of_skew o _ (hA K x hx)]
  exact frob_eq_zero_of_skew o (hτ K x hx) (hA K x hx)

omit [BorelSpace V] [μ.IsAddHaarMeasure] in
/-- **The compliance inverts Hooke's law**: the product of energy with the stress of a displacement
is the integral of the product with its strain. -/
theorem complianceForm_hooke (hG : 0 < G) (hl : 0 ≤ l)
    {σ : brokenContinuous b (V →L[ℝ] V) × brokenContinuous b V} {A : brokenContinuous b (V →L[ℝ] V)}
    (hσ : ∀ K x, σ.1.val K x = hooke G l (A.val K x))
    (τ : brokenContinuous b (V →L[ℝ] V) × brokenContinuous b V) :
    complianceForm (devOp μ b o) (traceOp μ b) G l (Fintype.card κ) σ τ =
      ⟪gradOp μ b o 1 τ.1, strainOp μ b o A⟫_ℝ := by
  have hd : (Module.finrank ℝ V : ℝ) = Fintype.card κ := by
    rw [Module.finrank_eq_card_basis o.toBasis]
  have key : ∀ (c₁ c₂ : ℝ) (g₁ g₂ : brokenContinuous b ℝ),
      c₁ * BrokenL2.integral μ g₁ + c₂ * BrokenL2.integral μ g₂ =
        BrokenL2.integral μ (c₁ • g₁ + c₂ • g₂) := fun _ _ _ _ => by
    simp only [map_add, map_smul, smul_eq_mul]
  rw [complianceForm_apply, BrokenL2.inner_eq_integral, BrokenL2.inner_eq_integral,
    BrokenL2.inner_eq_integral, key]
  refine sum_congr rfl fun K _ => congrArg _ (simplexAverage_congr fun x _ => ?_)
  set T := τ.1.val K x
  have h1 : symPart (A.val K x) = compliance G l (hooke G l (A.val K x)) :=
    (compliance_hooke _ (by positivity) hG.ne').symm
  change 1 / (2 * G) * ⟪gradL o 1 (devL V (σ.1.val K x)), gradL o 1 (devL V T)⟫_ℝ +
    1 / (Fintype.card κ * (2 * G + Fintype.card κ * l)) *
      ⟪LinearMap.trace ℝ V (σ.1.val K x), LinearMap.trace ℝ V T⟫_ℝ =
    ⟪gradL o 1 T, gradL o 1 (symPart (A.val K x))⟫_ℝ
  rw [hσ, inner_gradL_one, inner_gradL_one, devL_apply, devL_apply, h1, frob_comm o T,
    frob_compliance o _ T (by positivity) hG.ne', hd]
  change _ + _ * (LinearMap.trace ℝ V T * LinearMap.trace ℝ V _) = _
  ring

omit [BorelSpace V] [μ.IsAddHaarMeasure] in
/-- **Duality of the energies**: the product of a stress with a strain against the energy of the
stress and the one of the displacement. -/
theorem abs_inner_strainOp_le [Nonempty κ] (hG : 0 < G) (hl : 0 ≤ l)
    (τ : brokenContinuous b (V →L[ℝ] V) × brokenContinuous b V)
    (A : brokenContinuous b (V →L[ℝ] V)) : |⟪gradOp μ b o 1 τ.1, strainOp μ b o A⟫_ℝ| ≤
      formNorm (elasticForm (strainOp μ b o) (divOp μ b) G l) A *
        formNorm (complianceForm (devOp μ b o) (traceOp μ b) G l (Fintype.card κ)) τ := by
  let H : (V →L[ℝ] V) →L[ℝ] V →L[ℝ] V := (2 * G) • symPartL V +
    (l • traceL V).smulRight (ContinuousLinearMap.id ℝ V)
  let σ : brokenContinuous b (V →L[ℝ] V) × brokenContinuous b V :=
    (⟨fun K x => hooke G l (A.val K x), fun K => H.continuous.comp_continuousOn (A.property K)⟩, 0)
  have h1 := complianceForm_hooke (μ := μ) (o := o) hG hl (σ := σ) (A := A) fun _ _ => rfl
  have h2 : formNorm (complianceForm (devOp μ b o) (traceOp μ b) G l (Fintype.card κ)) σ =
      formNorm (elasticForm (strainOp μ b o) (divOp μ b) G l) A := by
    rw [formNorm, formNorm, h1, elasticForm_eq, BrokenL2.inner_eq_integral]
    refine congrArg _ (BrokenL2.integral_congr fun K x _ => ?_)
    change ⟪gradL o 1 (hooke G l (A.val K x)), gradL o 1 (symPart (A.val K x))⟫_ℝ =
      2 * G * ⟪(gradL o 1 ∘L symPartL V) (A.val K x), (gradL o 1 ∘L symPartL V) (A.val K x)⟫_ℝ +
        l * (LinearMap.trace ℝ V (A.val K x) * LinearMap.trace ℝ V (A.val K x))
    rw [inner_gradL_one, frob_hooke, inner_strain, trace_symPart,
      symPart_eq_self _ (adjoint_symPart _)]
  rw [← h1 τ, ← h2]
  exact abs_le_formNorm_mul complianceForm_isSymm (complianceForm_self_nonneg hG hl
    (Nat.cast_pos.2 Fintype.card_pos)) σ τ

/-- **Consistency**: the exact solution satisfies the equations of the discrete problem. -/
theorem IsElasticSolution.isStressSolution (hu : IsElasticSolution b 𝓑 ∅ o G l f u u' s s')
    (hb : IsConformingMesh b 𝓑) (hG : 0 < G) (hl : 0 ≤ l)
    (hW : ∀ τ ∈ Wh, ∃ s s', IsEquilibrated b ∅ o (-τ.2.val) τ.1.val s s')
    (Uh : Submodule ℝ (BrokenL2 μ b V)) :
    IsStressSolution (devOp μ b o) (traceOp μ b) (stressDivOp μ b) G l (Fintype.card κ) Wh Uh
      (LinearMap.range (rotationOp μ b o 𝓠)) (fun _ => 0) (stressDivOp μ b hu.stress) hu.stress
      (hu.field μ) (gradOp μ b o 1 hu.rotation) where
  constitutive τ hτ := by
    obtain ⟨r, r', h⟩ := hW τ hτ
    have hw := h.weak μ (𝓓 := 𝓑) (by rwa [Set.union_empty])
      (hu.displacement.isDisplacement hu.eq_zero)
    have key : ∀ g₁ g₂ g₃ : brokenContinuous b ℝ, BrokenL2.integral μ g₁ +
        BrokenL2.integral μ g₂ + BrokenL2.integral μ g₃ = BrokenL2.integral μ (g₁ + g₂ + g₃) :=
      fun _ _ _ => by simp only [map_add]
    rw [complianceForm_hooke hG hl (A := ⟨u', hu.displacement.continuousOn⟩) fun _ _ => rfl,
      BrokenL2.inner_eq_integral, BrokenL2.inner_eq_integral, BrokenL2.inner_eq_integral, key]
    refine Eq.trans (sum_congr rfl fun K _ => congrArg _ (simplexAverage_congr fun x _ => ?_)) hw
    set T := τ.1.val K x
    change ⟪gradL o 1 T, gradL o 1 (symPart (u' K x))⟫_ℝ + ⟪τ.2.val K x, u x⟫_ℝ +
        ⟪gradL o 1 (devL V T), gradL o 1 (u' K x - symPart (u' K x))⟫_ℝ =
      frob o T (u' K x) - ⟪-τ.2.val K x, u x⟫_ℝ
    rw [inner_gradL_one, inner_gradL_one, devL_apply,
      frob_devPart_of_skew o _ (adjoint_sub_symPart (u' K x)), sub_eq_add_neg (u' K x),
      ← neg_one_smul ℝ (symPart _), frob_add_right, frob_smul_right, inner_neg_left]
    ring
  equilibrium _ _ := rfl
  symmetry := by
    rintro _ ⟨⟨A, hA⟩, rfl⟩
    exact inner_devOp_eq_zero_of_symm (fun _ _ _ => adjoint_hooke _ _ _) fun K x _ => hA.1 K x

/-- **Interpolation error of RT0** on a simplex, from a bound `M` of the derivatives: it is of first
order, with the constant of the shape. -/
theorem norm_rt0Interp_sub_sq_le (b : AffineBasis (Fin (n + 2)) ℝ V) {v : V → V}
    {v' : V → V →L[ℝ] V} (hv : ∀ x ∈ convexHull ℝ (Set.range b),
      HasFDerivWithinAt v (v' x) (convexHull ℝ (Set.range b)) x) {M h γ : ℝ}
    (hM : ∀ x ∈ convexHull ℝ (Set.range b), ‖v' x‖ ≤ M) (hh : ∀ i j, ‖b i - b j‖ ≤ h)
    (hγ : (∑ k, ∑ i, (b.coord i).linear (o k) ^ 2) * h ^ 2 ≤ γ) {x : V}
    (hx : x ∈ convexHull ℝ (Set.range b)) :
    ‖rt0Interp b (fun i => simplexMeasure (b ∘ i.succAbove)) v x - v x‖ ^ 2 ≤
      (n + 2) * γ * (M * h) ^ 2 := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x hx)
  have h1 := norm_rt0Interp_sub_le (fun i => isFaceMeasure_simplexMeasure b i) hh hM0
    (fun x hx y hy => (convex_convexHull ℝ _).norm_image_sub_le_of_norm_hasFDerivWithin_le hv hM
      hy hx) hx
  have h2 : ∀ i, ‖(b.coord i).linear.toContinuousLinearMap‖ ^ 2 ≤
      ∑ k, (b.coord i).linear (o k) ^ 2 := fun i => by
    have h3 : ‖(b.coord i).linear.toContinuousLinearMap‖ ≤ √(∑ k, (b.coord i).linear (o k) ^ 2) :=
      ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun w => by
        refine le_of_sq_le_sq ?_ (by positivity)
        rw [mul_pow, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _), Real.norm_eq_abs, sq_abs]
        exact sq_linear_le_sum o _ w
    refine (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans_eq (Real.sq_sqrt ?_)
    exact sum_nonneg fun _ _ => sq_nonneg _
  have h3 : (∑ i, ‖(b.coord i).linear.toContinuousLinearMap‖) ^ 2 ≤
      (n + 2) * ∑ k, ∑ i, (b.coord i).linear (o k) ^ 2 := by
    refine sq_sum_le_card_mul_sum_sq.trans ?_
    rw [card_univ, Fintype.card_fin, sum_comm]
    push_cast
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => h2 i) (by positivity)
  calc _ ≤ (M * h ^ 2 * ∑ i, ‖(b.coord i).linear.toContinuousLinearMap‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = (M * h) ^ 2 * h ^ 2 * (∑ i, ‖(b.coord i).linear.toContinuousLinearMap‖) ^ 2 := by ring
    _ ≤ (M * h) ^ 2 * h ^ 2 * ((n + 2) * ∑ k, ∑ i, (b.coord i).linear (o k) ^ 2) := by gcongr
    _ = (n + 2) * ((∑ k, ∑ i, (b.coord i).linear (o k) ^ 2) * h ^ 2) * (M * h) ^ 2 := by ring
    _ ≤ _ := by gcongr

omit [μ.IsAddHaarMeasure] in
/-- **Interpolation of a stress** in every space for the weak symmetry: the discrete displacements
do not see the error of the divergence, and the error of the stress is of first order. -/
theorem IsStressSpace.exists_interp {𝓥 : Submodule ℝ (𝒯 → V → V)} (hW : IsStressSpace μ b o 𝓥 Wh)
    {σ : brokenContinuous b (V →L[ℝ] V) × brokenContinuous b V}
    (hσ : IsEquilibrated b ∅ o (-σ.2.val) σ.1.val s s')
    (hσ0 : BrokenL2.integral μ (traceOp μ b σ) = 0) {M : κ → 𝒯 → ℝ} {h : 𝒯 → ℝ} {γ : ℝ}
    (hM : ∀ i K, ∀ x ∈ convexHull ℝ (Set.range (b K)), ‖s' i K x‖ ≤ M i K)
    (hh : ∀ K i j, ‖b K i - b K j‖ ≤ h K)
    (hγ : ∀ K, (∑ k, ∑ i, ((b K).coord i).linear (o k) ^ 2) * h K ^ 2 ≤ γ) :
    ∃ w ∈ Wh, (∀ g, ⟪stressDivOp μ b (σ - w), constantOp μ b g⟫_ℝ = 0) ∧
      ‖gradOp μ b o 1 (σ - w).1‖ ^ 2 ≤ (n + 2) * γ *
        ∑ K, μ.real (convexHull ℝ (Set.range (b K))) * ∑ i, (M i K * h K) ^ 2 := by
  have hsc : ∀ i K, ContinuousOn (s i K) (convexHull ℝ (Set.range (b K))) := fun i K x hx =>
    (hσ.hasFDerivWithinAt i K x hx).continuousWithinAt
  obtain ⟨w, hw, hD, hA⟩ := hW.exists_mem_of_rows (v := fun i K =>
      rt0Interp (b K) (fun j => simplexMeasure (b K ∘ j.succAbove)) (s i K))
    (t := fun i K => simplexAverage (b K) fun x => LinearMap.trace ℝ V (s' i K x))
    (fun i => isRT0Family_rt0Interp (hsc i) fun K L k j e => simplexAverage_congr fun x hx =>
      (hσ.normal i K L k j e x hx).symm)
    fun i K => trace_fderiv_rt0Interp_eq_average (b K) (hσ.hasFDerivWithinAt i K)
      (hσ.continuousOn i K)
  refine ⟨w, hw, fun g => ?_, (hA σ.1 hσ0).trans ?_⟩
  · refine sum_eq_zero fun K _ => mul_eq_zero_of_right _ ?_
    have hc : ∀ i, ContinuousOn (fun x => LinearMap.trace ℝ V (s' i K x))
        (convexHull ℝ (Set.range (b K))) := fun i =>
      (traceL V).continuous.comp_continuousOn (hσ.continuousOn i K)
    have h1 : ∀ i, simplexAverage (b K) (fun x => ⟪o i, g K⟫_ℝ • (LinearMap.trace ℝ V (s' i K x) -
        simplexAverage (b K) fun x => LinearMap.trace ℝ V (s' i K x))) = 0 := fun i => by
      rw [simplexAverage_smul, simplexAverage_sub (hc i) continuousOn_const, simplexAverage_const,
        sub_self, smul_zero]
    rw [← sum_eq_zero (s := univ) fun i _ => h1 i, ← simplexAverage_sum univ fun i _ =>
      ((hc i).fun_sub continuousOn_const).fun_const_smul _]
    refine simplexAverage_congr fun x hx => ?_
    change ⟪σ.2.val K x - w.2.val K x, g K⟫_ℝ = _
    rw [hD, ← o.sum_inner_mul_inner]
    refine sum_congr rfl fun i _ => ?_
    have h2 := hσ.eq i K x hx
    rw [Pi.neg_apply, Pi.neg_apply, inner_neg_right, neg_inj] at h2
    rw [real_inner_comm, inner_sub_right, ← h2, o.orthonormal.inner_right_fintype, smul_eq_mul,
      mul_comm]
  · rw [mul_sum]
    refine sum_le_sum fun K _ => ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
    have hrow : ∀ i, ∀ x ∈ convexHull ℝ (Set.range (b K)), stressRow o σ.1.val i K x = s i K x :=
      fun i x hx => ext_inner_right ℝ fun w =>
        (ContinuousLinearMap.adjoint_inner_left _ _ _).trans (hσ.row i K x hx w).symm
    have h1 : ∀ i, Continuous
        (rt0Interp (b K) (fun j => simplexMeasure (b K ∘ j.succAbove)) (s i K)) := fun i => by
      obtain ⟨a, c, h⟩ := rt0Field_mem (b K)
        (rt0Dof (b K) (fun j => simplexMeasure (b K ∘ j.succAbove)) (s i K))
      rw [rt0Interp, h]
      fun_prop
    rw [simplexAverage_congr fun x hx => sum_congr rfl fun i _ => by rw [hrow i x hx],
      ← simplexAverage_const (b K) ((n + 2) * γ * ∑ i, (M i K * h K) ^ 2)]
    refine simplexAverage_mono (continuousOn_finsetSum _ fun i _ =>
      ((hsc i K).sub (h1 i).continuousOn).norm.pow 2) continuousOn_const fun x hx => ?_
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [norm_sub_rev]
    exact norm_rt0Interp_sub_sq_le (b K) (hσ.hasFDerivWithinAt i K) (hM i K) (hh K) (hγ K) hx

/-- The trace of the exact stress has mean zero. -/
theorem IsElasticSolution.mean_trace (hu : IsElasticSolution b 𝓑 ∅ o G l f u u' s s')
    (hb : IsConformingMesh b 𝓑) : BrokenL2.integral μ (traceOp μ b hu.stress) = 0 := by
  have h1 := (hu.displacement.isDisplacement hu.eq_zero).sum_divergence_eq_zero μ hb
  refine Eq.trans ?_ ((congrArg ((2 * G + Module.finrank ℝ V * l) * ·) h1).trans (mul_zero _))
  rw [mul_sum]
  refine sum_congr rfl fun K _ => ?_
  rw [mul_left_comm, ← smul_eq_mul (2 * G + _), ← simplexAverage_smul]
  exact congrArg _ (simplexAverage_congr fun x _ => trace_hooke _)

/-- **The interpolant of the exact stress**, with the discrete divergence and the discrete asymmetry
of the stress. -/
theorem IsElasticSolution.exists_interpolant {𝓥 : Submodule ℝ (𝒯 → V → V)} {C₀ C₁ C₂ : ℝ}
    (hu : IsElasticSolution b 𝓑 ∅ o G l f u u' s s') (hW : IsStressSpace μ b o 𝓥 Wh)
    (hs : IsStableStress (devOp μ b o) (traceOp μ b) (stressDivOp μ b) (Fintype.card κ) Wh
      (LinearMap.range (constantOp μ b)) (LinearMap.range (rotationOp μ b o 𝓠)) C₀ C₁ C₂)
    (hb : IsConformingMesh b 𝓑) {M : κ → 𝒯 → ℝ} {h : 𝒯 → ℝ} {γ : ℝ}
    (hM : ∀ i K, ∀ x ∈ convexHull ℝ (Set.range (b K)), ‖s' i K x‖ ≤ M i K)
    (hh : ∀ K i j, ‖b K i - b K j‖ ≤ h K)
    (hγ : ∀ K, (∑ k, ∑ i, ((b K).coord i).linear (o k) ^ 2) * h K ^ 2 ≤ γ) :
    ∃ z ∈ Wh, (∀ v ∈ LinearMap.range (constantOp μ b), ⟪stressDivOp μ b (hu.stress - z), v⟫_ℝ = 0) ∧
      (∀ r ∈ LinearMap.range (rotationOp μ b o 𝓠), ⟪devOp μ b o (hu.stress - z), r⟫_ℝ = 0) ∧
      stressNorm (devOp μ b o) (traceOp μ b) (Fintype.card κ) (hu.stress - z) ≤
        (1 + C₂) * √((n + 2) * γ * ∑ K, μ.real (convexHull ℝ (Set.range (b K))) *
          ∑ i, (M i K * h K) ^ 2) := by
  have hσ : IsEquilibrated b ∅ o (-hu.stress.2.val) hu.stress.1.val s s' := by
    have h1 := hu.equilibrium
    rwa [← neg_neg f] at h1
  obtain ⟨w, hw, hw1, hw2⟩ := hW.exists_interp hσ (hu.mean_trace hb) hM hh hγ
  obtain ⟨z, hz, hz1, hz2, hz3⟩ := hs.exists_interpolant (Nat.cast_nonneg _) hu.stress hw le_rfl
    (by rintro _ ⟨g, rfl⟩; rw [hw1, zero_mul])
  refine ⟨z, hz, hz1, hz2, hz3.trans ?_⟩
  rw [mul_zero, add_zero, stressNorm_devOp]
  exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hw2)
    (add_nonneg zero_le_one hs.asym_nonneg)

/-- **Error of the mixed elements with weak symmetry**, of first order and with constants that do
not depend on `l`: `M i K` bounds the derivatives of the row `i` of the stress on `K`, `r` is any
discrete rotation and `v` the projection of the displacement on the piecewise constant fields. -/
theorem weakSymmetry_fem_error [Nonempty κ] {𝓥 : Submodule ℝ (𝒯 → V → V)} {C₀ C₁ C₂ : ℝ}
    (hW : IsStressSpace μ b o 𝓥 Wh)
    (hs : IsStableStress (devOp μ b o) (traceOp μ b) (stressDivOp μ b) (Fintype.card κ) Wh
      (LinearMap.range (constantOp μ b)) (LinearMap.range (rotationOp μ b o 𝓠)) C₀ C₁ C₂)
    (hu : IsElasticSolution b 𝓑 ∅ o G l f u u' s s') (hb : IsConformingMesh b 𝓑) (hG : 0 < G)
    (hl : 0 ≤ l) {M : κ → 𝒯 → ℝ} {h : 𝒯 → ℝ} {γ : ℝ}
    (hM : ∀ i K, ∀ x ∈ convexHull ℝ (Set.range (b K)), ‖s' i K x‖ ≤ M i K)
    (hh : ∀ K i j, ‖b K i - b K j‖ ≤ h K)
    (hγ : ∀ K, (∑ k, ∑ i, ((b K).coord i).linear (o k) ^ 2) * h K ^ 2 ≤ γ)
    {σh : brokenContinuous b (V →L[ℝ] V) × brokenContinuous b V} {uh : BrokenL2 μ b V}
    {ph : BrokenL2 μ b (PiLp 2 fun _ : κ => V)}
    (hsol : IsStressSolution (devOp μ b o) (traceOp μ b) (stressDivOp μ b) G l (Fintype.card κ) Wh
      (LinearMap.range (constantOp μ b)) (LinearMap.range (rotationOp μ b o 𝓠)) (fun _ => 0)
      (stressDivOp μ b hu.stress) σh uh ph) (hσh : σh ∈ Wh)
    (huh : uh ∈ LinearMap.range (constantOp μ b)) (hph : ph ∈ LinearMap.range (rotationOp μ b o 𝓠))
    {r : BrokenL2 μ b (PiLp 2 fun _ : κ => V)} (hr : r ∈ LinearMap.range (rotationOp μ b o 𝓠))
    {v : BrokenL2 μ b V} (hv : v ∈ LinearMap.range (constantOp μ b))
    (huv : ∀ v' ∈ LinearMap.range (constantOp μ b), ⟪hu.field μ - v, v'⟫_ℝ = 0) {E ε : ℝ}
    (hE : E = (1 + C₂) * √((n + 2) * γ * ∑ K, μ.real (convexHull ℝ (Set.range (b K))) *
      ∑ i, (M i K * h K) ^ 2)) (hε : ε = ‖gradOp μ b o 1 hu.rotation - r‖) :
    ‖devOp μ b o (hu.stress - σh)‖ ^ 2 ≤ E ^ 2 + (2 * G * ε) ^ 2 ∧
      ‖traceOp μ b (hu.stress - σh)‖ ≤ √(Fintype.card κ) * E + C₀ * (E + 2 * G * ε) ∧
      ‖v - uh‖ ≤ C₁ * (E / (2 * G) + 2 * ε) ∧ ‖r - ph‖ ≤ C₂ * (E / (2 * G) + 2 * ε) := by
  have hd : (0 : ℝ) < Fintype.card κ := by positivity
  obtain ⟨z, hz, hz1, hz2, hzE⟩ := hu.exists_interpolant hW hs hb hM hh hγ
  rw [← hE] at hzE
  have hex := hu.isStressSolution (μ := μ) (𝓠 := 𝓠) hb hG hl hW.equilibrated
    (LinearMap.range (constantOp μ b))
  obtain ⟨-, h1, h2⟩ := hs.stress_error hG hl hd hex hsol hσh hph hz hz1 hz2 hr
  obtain ⟨h3, h4⟩ := hs.multiplier_error hG hl hd hex hsol hσh huh hph hz hz1 hz2 hr hv huv
  have h0 := stressNorm_nonneg (N := devOp μ b o) (T := traceOp μ b) (d := Fintype.card κ)
    (hu.stress - z)
  have h5 := norm_trace_le_stressNorm (N := devOp μ b o) (T := traceOp μ b) hd (hu.stress - z)
  have hC0 := hs.trace_nonneg
  have hC1 := hs.div_nonneg
  have hC2 := hs.asym_nonneg
  rw [← hε] at h1 h2 h3 h4
  refine ⟨h1.trans ?_, h2.trans ?_, h3.trans ?_, h4.trans ?_⟩
  · gcongr
  · refine add_le_add (h5.trans ?_) ?_ <;> gcongr
  · gcongr
  · gcongr

omit [BorelSpace V] in
/-- The norm of the polynomial stresses is definite. -/
theorem IsPolyStress.eq_zero_of_norm_eq_zero {k : ℕ}
    {τ : brokenContinuous b (V →L[ℝ] V) × brokenContinuous b V} (hτ : IsPolyStress μ b o k τ)
    (h : ‖gradOp μ b o 1 τ.1‖ = 0) : τ = 0 := by
  refine hτ.ext isPolyStress_zero (Subtype.ext (funext fun K => funext fun x => ?_))
  rw [eq_sum_entries (o := o) (τ.1.val K x)]
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  have h1 := eq_zero_of_mem_polySimplex (hτ.mem K i j) fun y hy => by
    rw [eq_zero_of_gradL_eq_zero (o := o) (BrokenL2.eq_zero_of_norm_eq_zero
      (fun K => measureReal_convexHull_pos μ (b K)) h K hy), _root_.zero_apply, inner_zero_right]
  rw [congrFun h1 x, Pi.zero_apply, zero_smul]

omit [BorelSpace V] [Fintype κ] [FiniteDimensional ℝ V] in
/-- The norm of the piecewise constant fields is definite. -/
theorem eq_zero_of_norm_constantOp_eq_zero {v : BrokenL2 μ b V}
    (hv : v ∈ LinearMap.range (constantOp μ b)) (h : ‖v‖ = 0) : v = 0 := by
  obtain ⟨g, rfl⟩ := hv
  have h1 : g = 0 := funext fun K => BrokenL2.eq_zero_of_norm_eq_zero
    (fun K => measureReal_convexHull_pos μ (b K)) h K (subset_convexHull ℝ _ ⟨0, rfl⟩)
  rw [h1, map_zero]

omit [BorelSpace V] in
/-- **Existence and uniqueness** of the discrete solution with polynomial stresses, for any data. -/
theorem existsUnique_weakSymmetry [Nonempty κ] {k : ℕ} {C₀ C₁ C₂ : ℝ}
    (hs : IsStableStress (devOp μ b o) (traceOp μ b) (stressDivOp μ b) (Fintype.card κ)
      (polyStress μ b o k) (LinearMap.range (constantOp μ b))
      (LinearMap.range (rotationOp μ b o 𝓠)) C₀ C₁ C₂) (hG : 0 < G) (hl : 0 ≤ l)
    (F : Module.Dual ℝ (brokenContinuous b (V →L[ℝ] V) × brokenContinuous b V))
    (g : BrokenL2 μ b V) :
    ∃! z : polyStress μ b o k × LinearMap.range (constantOp μ b) ×
        LinearMap.range (rotationOp μ b o 𝓠),
      IsStressSolution (devOp μ b o) (traceOp μ b) (stressDivOp μ b) G l (Fintype.card κ)
        (polyStress μ b o k) (LinearMap.range (constantOp μ b))
        (LinearMap.range (rotationOp μ b o 𝓠)) F g z.1 (z.2.1 : BrokenL2 μ b V)
        (z.2.2 : BrokenL2 μ b (PiLp 2 fun _ : κ => V)) := by
  refine hs.existsUnique hG hl (by positivity) (fun τ hτ h => hτ.eq_zero_of_norm_eq_zero
    ((stressNorm_devOp τ).symm.trans h)) (fun _ => eq_zero_of_norm_constantOp_eq_zero) ?_ F g
  rintro _ ⟨A, rfl⟩ h
  have h1 : A = 0 := Subtype.ext (funext fun K => affine_ext (b K) fun i =>
    eq_zero_of_gradL_eq_zero (o := o) (BrokenL2.eq_zero_of_norm_eq_zero
      (fun K => measureReal_convexHull_pos μ (b K)) h K (subset_convexHull ℝ _ ⟨i, rfl⟩)))
  rw [h1, map_zero]

end NumericalAnalysis
