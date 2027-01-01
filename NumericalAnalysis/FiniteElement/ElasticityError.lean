/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FiniteElement.Korn
public import NumericalAnalysis.FiniteElement.StokesConvergence
public import NumericalAnalysis.Variational.Elasticity

/-!
# Linear elasticity: errors of conforming finite elements

The problem is `-div σ = f` with `σ = 2 G ε(u) + l div(u) I`, `u = 0` on the faces in `𝓓` and no
traction on the ones in `𝓝`. The shear modulus is `G`, since `μ` is the measure, and `l` is the
other constant of Lamé.

## Main definitions

* `IsElasticSolution`, `IsElasticFEM`: the exact solution and the discrete problem.

## Main results

* `elastic_fem_energy`, `elastic_fem_error`: quasi-optimality, in energy and for the strain.
* `gradNorm_error_of_korn`: from the strain to the gradient, with the constant of Korn.
* `elastic_fem_interp`: first order, with the factor `√(1 + d l / (2 G))`.
* `elastic_fem_locking`: the lower bound of the error for a displacement with zero divergence.
* `existsUnique_elasticFEM`: existence and uniqueness of the discrete displacement.
-/

@[expose] public section

open Finset MeasureTheory
open scoped InnerProductSpace

namespace NumericalAnalysis

variable {n : ℕ} {𝒯 κ V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Fintype κ]

/-- **The exact solution of linear elasticity**: the stress of Hooke's law is in equilibrium with
`f`. -/
structure IsElasticSolution (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) (𝓓 𝓝 : Set (Set V))
    (o : OrthonormalBasis κ ℝ V) (G l : ℝ) (f : 𝒯 → V → V) (u : V → V) (u' : 𝒯 → V → V →L[ℝ] V)
    (s : κ → 𝒯 → V → V) (s' : κ → 𝒯 → V → V →L[ℝ] V) : Prop where
  displacement : IsPiecewiseC1 b u u'
  eq_zero : ∀ F ∈ 𝓓, ∀ x ∈ convexHull ℝ F, u x = 0
  equilibrium : IsEquilibrated b 𝓝 o f (fun K x => hooke G l (u' K x)) s s'

variable [Fintype 𝒯] [MeasurableSpace V] (μ : Measure V)

/-- **The discrete problem** in the displacements `𝓥`. -/
structure IsElasticFEM (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) (o : OrthonormalBasis κ ℝ V)
    (G l : ℝ) (f : 𝒯 → V → V) (𝓥 : Submodule ℝ (𝒯 → V → V)) (v : 𝒯 → V → V) : Prop where
  mem : v ∈ 𝓥
  eq : ∀ w ∈ 𝓥, ∑ K, μ.real (convexHull ℝ (Set.range (b K))) * simplexAverage (b K)
    (fun x => 2 * G * frob o (symPart (fderiv ℝ (v K) x)) (symPart (fderiv ℝ (w K) x)) +
      l * (LinearMap.trace ℝ V (fderiv ℝ (v K) x) * LinearMap.trace ℝ V (fderiv ℝ (w K) x)) -
        ⟪f K x, w K x⟫_ℝ) = 0

/-! ### The operators -/

/-- The symmetric part as a continuous linear map. -/
noncomputable def symPartL (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : (V →L[ℝ] V) →L[ℝ] V →L[ℝ] V :=
  LinearMap.toContinuousLinearMap
    { toFun := symPart
      map_add' := fun A B => by
        simp only [symPart, map_add]
        module
      map_smul' := fun r A => by
        rw [symPart, map_smulₛₗ, conj_trivial, symPart, RingHom.id_apply]
        module }

variable (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) (o : OrthonormalBasis κ ℝ V)

/-- The strain of the displacements. -/
noncomputable def strainOp :
    brokenContinuous b (V →L[ℝ] V) →ₗ[ℝ] BrokenL2 μ b (PiLp 2 fun _ : κ => V) :=
  BrokenL2.mul μ (fun _ _ => gradL o 1 ∘L symPartL V) fun _ => continuousOn_const

variable {μ b o}

omit [Fintype 𝒯] [MeasurableSpace V] in
theorem inner_strain (A B : V →L[ℝ] V) :
    ⟪(gradL o 1 ∘L symPartL V) A, (gradL o 1 ∘L symPartL V) B⟫_ℝ =
      frob o (symPart A) (symPart B) :=
  (inner_gradL zero_le_one _ _).trans (one_mul _)

theorem norm_strainOp (A : brokenContinuous b (V →L[ℝ] V)) :
    ‖strainOp μ b o A‖ = strainNorm μ b o A.val := by
  have h0 : 0 ≤ strainNorm μ b o A.val := Real.sqrt_nonneg _
  refine (sq_eq_sq₀ (norm_nonneg _) h0).1 ?_
  rw [strainNorm, gradNorm_sq, BrokenL2.norm_sq_eq]
  refine sum_congr rfl fun K _ => congrArg _ (simplexAverage_congr fun x _ => ?_)
  rw [← real_inner_self_eq_norm_sq, ← frob_self]
  exact inner_strain (A.val K x) (A.val K x)

/-- The strain is not larger than the gradient. -/
theorem strainNorm_le (A : brokenContinuous b (V →L[ℝ] V)) :
    strainNorm μ b o A.val ≤ gradNorm μ b o A.val := by
  have h1 : 1 * ‖strainOp μ b o A‖ ^ 2 ≤ ‖gradOp μ b o 1 A‖ ^ 2 :=
    BrokenL2.norm_sq_le fun K x _ => by
      rw [one_mul, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      refine (inner_strain (A.val K x) (A.val K x)).trans_le ((frob_symPart_le o _).trans_eq ?_)
      exact ((inner_gradL zero_le_one _ _).trans (one_mul _)).symm
  rw [one_mul, norm_strainOp, norm_gradOp zero_le_one, Real.sqrt_one, one_mul] at h1
  exact le_of_sq_le_sq h1 (Real.sqrt_nonneg _)

/-- The divergence against the strain. -/
theorem norm_divOp_le_strain (A : brokenContinuous b (V →L[ℝ] V)) :
    ‖divOp μ b A‖ ≤ √(Fintype.card κ) * ‖strainOp μ b o A‖ := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · have h1 : ‖divOp μ b A‖ ^ 2 ≤ 0 := by
      rw [BrokenL2.norm_sq_eq]
      refine (sum_eq_zero fun K _ => ?_).le
      rw [simplexAverage_congr (g := fun _ => (0 : ℝ)) fun x _ => ?_, simplexAverage_const,
        mul_zero]
      change ‖LinearMap.trace ℝ V (A.val K x)‖ ^ 2 = 0
      rw [LinearMap.trace_eq_sum_inner _ o, Fintype.sum_empty, norm_zero, zero_pow two_ne_zero]
    exact (pow_eq_zero_iff two_ne_zero).1 (h1.antisymm (sq_nonneg _)) |>.trans_le (by positivity)
  have hd : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.2 Fintype.card_pos
  have h1 : (Fintype.card κ : ℝ)⁻¹ * ‖divOp μ b A‖ ^ 2 ≤ ‖strainOp μ b o A‖ ^ 2 :=
    BrokenL2.norm_sq_le fun K x _ => by
      rw [← real_inner_self_eq_norm_sq (F := PiLp 2 fun _ : κ => V), inv_mul_le_iff₀ hd]
      change ‖LinearMap.trace ℝ V (A.val K x)‖ ^ 2 ≤ _
      rw [Real.norm_eq_abs, sq_abs]
      exact (sq_trace_le_symPart o _).trans_eq (congrArg _ (inner_strain _ _).symm)
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt hd.le]
  exact (inv_mul_le_iff₀ hd).1 h1

variable {G l K₀ : ℝ} {𝓓 𝓝 : Set (Set V)} {f : 𝒯 → V → V} {u : V → V} {u' : 𝒯 → V → V →L[ℝ] V}
  {s : κ → 𝒯 → V → V} {s' : κ → 𝒯 → V → V →L[ℝ] V} {𝓥 : Submodule ℝ (𝒯 → V → V)}
  {v w : 𝒯 → V → V}

/-- The form of elasticity as an integral. -/
theorem elasticForm_eq (A B : brokenContinuous b (V →L[ℝ] V)) :
    elasticForm (strainOp μ b o) (divOp μ b) G l A B =
      BrokenL2.integral μ ((2 * G) • BrokenL2.pointwiseInner (strainOp μ b o A) (strainOp μ b o B) +
        l • BrokenL2.pointwiseInner (divOp μ b A) (divOp μ b B)) := by
  rw [elasticForm, map_add, map_smul, map_smul]
  rfl

variable [BorelSpace V] [μ.IsAddHaarMeasure]

/-- The gradient of the exact displacement. -/
def IsElasticSolution.grad (hu : IsElasticSolution b 𝓓 𝓝 o G l f u u' s s') :
    brokenContinuous b (V →L[ℝ] V) := ⟨u', hu.displacement.continuousOn⟩

/-- **The principle of virtual work** for the exact solution. -/
theorem IsElasticSolution.weak (hu : IsElasticSolution b 𝓓 𝓝 o G l f u u' s s')
    (hb : IsConformingMesh b (𝓓 ∪ 𝓝)) (hw : IsVelocity b 𝓓 w) :
    ∑ K, μ.real (convexHull ℝ (Set.range (b K))) * simplexAverage (b K)
      (fun x => 2 * G * frob o (symPart (u' K x)) (symPart (fderiv ℝ (w K) x)) +
        l * (LinearMap.trace ℝ V (u' K x) * LinearMap.trace ℝ V (fderiv ℝ (w K) x)) -
          ⟪f K x, w K x⟫_ℝ) = 0 := by
  rw [← hu.equilibrium.weak μ hb hw]
  refine sum_congr rfl fun K _ => congrArg _ (simplexAverage_congr fun x _ => ?_)
  rw [← frob_hooke]
  rfl

/-- **Galerkin orthogonality**. -/
theorem IsElasticFEM.orthogonality (hu : IsElasticSolution b 𝓓 𝓝 o G l f u u' s s')
    (hb : IsConformingMesh b (𝓓 ∪ 𝓝)) (hh : IsElasticFEM μ b o G l f 𝓥 v)
    (hv : IsVelocity b 𝓓 v) (hw : IsVelocity b 𝓓 w) (hw' : w ∈ 𝓥) :
    elasticForm (strainOp μ b o) (divOp μ b) G l (hu.grad - hv.grad) hw.grad = 0 := by
  let ψ : brokenContinuous b (V →L[ℝ] V) → brokenContinuous b ℝ := fun A =>
    (2 * G) • BrokenL2.pointwiseInner (strainOp μ b o A) (strainOp μ b o hw.grad) +
      l • BrokenL2.pointwiseInner (divOp μ b A) (divOp μ b hw.grad)
  let φ : brokenContinuous b ℝ := ⟨fun K x => ⟪f K x, w K x⟫_ℝ, fun K =>
    (hu.equilibrium.continuousOn_force K).inner (𝕜 := ℝ) (hw.contDiff K).continuous.continuousOn⟩
  have h0 : ∀ (A : brokenContinuous b (V →L[ℝ] V)) K x, (ψ A - φ).val K x =
      2 * G * frob o (symPart (A.val K x)) (symPart (fderiv ℝ (w K) x)) +
        l * (LinearMap.trace ℝ V (A.val K x) * LinearMap.trace ℝ V (fderiv ℝ (w K) x)) -
          ⟪f K x, w K x⟫_ℝ := fun A K x => by
    rw [← inner_strain, mul_comm (LinearMap.trace ℝ V (A.val K x))]
    rfl
  have h1 : BrokenL2.integral μ (ψ hu.grad - φ) = 0 := by
    rw [← hu.weak (μ := μ) hb hw]
    exact sum_congr rfl fun K _ => congrArg _ (simplexAverage_congr fun x _ => h0 _ K x)
  have h2 : BrokenL2.integral μ (ψ hv.grad - φ) = 0 := by
    rw [← hh.eq w hw']
    exact sum_congr rfl fun K _ => congrArg _ (simplexAverage_congr fun x _ => h0 _ K x)
  rw [map_sub, sub_eq_zero] at h1 h2
  rw [elasticForm_sub_left, elasticForm_eq, elasticForm_eq, sub_eq_zero]
  exact h1.trans h2.symm

/-- **Quasi-optimality in energy**, with constant one. -/
theorem elastic_fem_energy (hG : 0 ≤ G) (hl : 0 ≤ l)
    (hu : IsElasticSolution b 𝓓 𝓝 o G l f u u' s s') (hb : IsConformingMesh b (𝓓 ∪ 𝓝))
    (h𝓥 : ∀ v ∈ 𝓥, IsVelocity b 𝓓 v) (hh : IsElasticFEM μ b o G l f 𝓥 v) (hw : w ∈ 𝓥) :
    2 * G * strainNorm μ b o (fun K x => u' K x - fderiv ℝ (v K) x) ^ 2 +
        l * meshNorm μ b (fun K x => LinearMap.trace ℝ V (u' K x - fderiv ℝ (v K) x :
          V →L[ℝ] V)) ^ 2 ≤
      2 * G * strainNorm μ b o (fun K x => u' K x - fderiv ℝ (w K) x) ^ 2 +
        l * meshNorm μ b (fun K x => LinearMap.trace ℝ V (u' K x - fderiv ℝ (w K) x :
          V →L[ℝ] V)) ^ 2 := by
  have hv := h𝓥 v hh.mem
  have hw' := h𝓥 w hw
  have hvw := 𝓥.sub_mem hh.mem hw
  have h1 := elastic_cea hG hl (u := hu.grad) (w := hw'.grad) (uh := hv.grad) (by
    rw [hw'.grad_sub hv (h𝓥 _ hvw)]
    exact hh.orthogonality hu hb hv (h𝓥 _ hvw) hvw)
  rw [elasticForm_self, elasticForm_self, norm_strainOp, norm_strainOp, norm_divOp, norm_divOp]
    at h1
  exact h1

/-- **Quasi-optimality for the strain**. The constant grows as the square root of `l`. -/
theorem elastic_fem_error (hG : 0 < G) (hl : 0 ≤ l)
    (hu : IsElasticSolution b 𝓓 𝓝 o G l f u u' s s') (hb : IsConformingMesh b (𝓓 ∪ 𝓝))
    (h𝓥 : ∀ v ∈ 𝓥, IsVelocity b 𝓓 v) (hh : IsElasticFEM μ b o G l f 𝓥 v) (hw : w ∈ 𝓥) :
    strainNorm μ b o (fun K x => u' K x - fderiv ℝ (v K) x) ≤
      √(1 + Fintype.card κ * l / (2 * G)) *
        strainNorm μ b o fun K x => u' K x - fderiv ℝ (w K) x := by
  have hv := h𝓥 v hh.mem
  have hw' := h𝓥 w hw
  have hvw := 𝓥.sub_mem hh.mem hw
  have h1 := elastic_cea_strain hG hl (u := hu.grad) (w := hw'.grad) (uh := hv.grad) (by
    rw [hw'.grad_sub hv (h𝓥 _ hvw)]
    exact hh.orthogonality hu hb hv (h𝓥 _ hvw) hvw) (norm_divOp_le_strain _)
  rw [norm_strainOp, norm_strainOp, Real.sq_sqrt (Nat.cast_nonneg _)] at h1
  exact h1

omit [BorelSpace V] [μ.IsAddHaarMeasure] in
/-- **From the strain to the gradient**, if `K₀` is the constant of Korn for the discrete
displacements. By `korn`, `K₀ = √2` if the displacements are zero on the whole boundary. -/
theorem gradNorm_error_of_korn (hu : IsPiecewiseC1 b u u') (hv : IsVelocity b 𝓓 v)
    (hw : IsVelocity b 𝓓 w) (hwv : IsVelocity b 𝓓 (w - v)) (hK : 0 ≤ K₀)
    (hKorn : gradNorm μ b o (fun K => fderiv ℝ ((w - v) K)) ≤
      K₀ * strainNorm μ b o fun K => fderiv ℝ ((w - v) K)) :
    gradNorm μ b o (fun K x => u' K x - fderiv ℝ (v K) x) ≤
      (1 + K₀) * gradNorm μ b o (fun K x => u' K x - fderiv ℝ (w K) x) +
        K₀ * strainNorm μ b o fun K x => u' K x - fderiv ℝ (v K) x := by
  let U : brokenContinuous b (V →L[ℝ] V) := ⟨u', hu.continuousOn⟩
  have hg : ∀ A : brokenContinuous b (V →L[ℝ] V), ‖gradOp μ b o 1 A‖ = gradNorm μ b o A.val :=
    fun A => by rw [norm_gradOp zero_le_one, Real.sqrt_one, one_mul]
  have h1 : gradNorm μ b o (U - hv.grad).val ≤
      gradNorm μ b o (U - hw.grad).val + gradNorm μ b o (hw.grad - hv.grad).val := by
    rw [← hg, ← hg, ← hg, ← sub_add_sub_cancel U hw.grad hv.grad, map_add]
    exact norm_add_le _ _
  have h2 : strainNorm μ b o (hw.grad - hv.grad).val ≤
      strainNorm μ b o (U - hw.grad).val + strainNorm μ b o (U - hv.grad).val := by
    rw [← norm_strainOp, ← norm_strainOp, ← norm_strainOp,
      ← sub_sub_sub_cancel_left hv.grad hw.grad U, map_sub]
    exact (norm_sub_le _ _).trans_eq (add_comm _ _)
  have h3 := h2.trans (add_le_add_left (strainNorm_le (μ := μ) (o := o) (U - hw.grad)) _)
  have h4 : gradNorm μ b o (hw.grad - hv.grad).val ≤
      K₀ * strainNorm μ b o (hw.grad - hv.grad).val := by
    rw [hv.grad_sub hw hwv]
    exact hKorn
  have h5 := h1.trans (add_le_add_right (h4.trans (mul_le_mul_of_nonneg_left h3 hK)) _)
  refine h5.trans_eq ?_
  change _ = (1 + K₀) * gradNorm μ b o (U - hw.grad).val + K₀ * strainNorm μ b o (U - hv.grad).val
  ring

/-- **First order of convergence**, when the discrete displacements contain the continuous and
piecewise affine interpolant of `u`: `M K` is a Lipschitz constant of the derivative of `u` and `t`
is the shape constant of the mesh. The factor `√(1 + d l / (2 G))` is the one of locking. -/
theorem elastic_fem_interp (hG : 0 < G) (hl : 0 ≤ l)
    (hu : IsElasticSolution b 𝓓 𝓝 o G l f u u' s s') (hb : IsConformingMesh b (𝓓 ∪ 𝓝))
    (h𝓥 : ∀ v ∈ 𝓥, IsVelocity b 𝓓 v) (hh : IsElasticFEM μ b o G l f 𝓥 v)
    (huI : (fun K => ⇑(vertexAffine (b K) fun i => u (b K i))) ∈ 𝓥) {M h : 𝒯 → ℝ} {t : ℝ}
    (hM : ∀ K, 0 ≤ M K)
    (hL : ∀ K, ∀ x ∈ convexHull ℝ (Set.range (b K)), ∀ y ∈ convexHull ℝ (Set.range (b K)),
      ‖u' K y - u' K x‖ ≤ M K * ‖y - x‖) (hhK : ∀ K i j, ‖b K i - b K j‖ ≤ h K)
    (ht : ∀ K v, h K * ∑ i, |((b K).coord i).linear v| ≤ t * ‖v‖) :
    strainNorm μ b o (fun K x => u' K x - fderiv ℝ (v K) x) ≤
      √(1 + Fintype.card κ * l / (2 * G)) * (√(Fintype.card κ) * t / 2 *
        √(∑ K, μ.real (convexHull ℝ (Set.range (b K))) * (M K * h K) ^ 2)) := by
  refine (elastic_fem_error hG hl hu hb h𝓥 hh huI).trans
    (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  exact (strainNorm_le (hu.grad - (h𝓥 _ huI).grad)).trans
    (gradNorm_sub_interp_le hu.displacement hM hL hhK ht)

/-- **Locking**: the exact displacement has zero divergence, and the discrete ones are controlled by
their divergence with the constant `C`. The relative error is at least `l / (l + 2 G C²)`. -/
theorem elastic_fem_locking (hG : 0 < G) (hl : 0 ≤ l)
    (hu : IsElasticSolution b 𝓓 𝓝 o G l f u u' s s') (hb : IsConformingMesh b (𝓓 ∪ 𝓝))
    (h𝓥 : ∀ v ∈ 𝓥, IsVelocity b 𝓓 v) (hh : IsElasticFEM μ b o G l f 𝓥 v) {C : ℝ}
    (hdiv : ∀ K, ∀ x ∈ convexHull ℝ (Set.range (b K)), LinearMap.trace ℝ V (u' K x) = 0)
    (hC : strainNorm μ b o (fun K => fderiv ℝ (v K)) ≤
      C * meshNorm μ b fun K x => LinearMap.trace ℝ V (fderiv ℝ (v K) x)) :
    l * strainNorm μ b o u' ≤
      (l + 2 * G * C ^ 2) * strainNorm μ b o fun K x => u' K x - fderiv ℝ (v K) x := by
  have hv := h𝓥 v hh.mem
  have h1 := (elastic_locking hG hl (C := C) (u := hu.grad) (uh := hv.grad) (by
    refine (pow_eq_zero_iff two_ne_zero).1 ?_
    rw [BrokenL2.norm_sq_eq]
    refine sum_eq_zero fun K _ => ?_
    rw [simplexAverage_congr (g := fun _ => (0 : ℝ)) fun x hx => ?_, simplexAverage_const, mul_zero]
    change ‖LinearMap.trace ℝ V (u' K x)‖ ^ 2 = 0
    rw [hdiv K x hx, norm_zero, zero_pow two_ne_zero])
    (hh.orthogonality hu hb hv hv hh.mem) (by rw [norm_strainOp, norm_divOp]; exact hC)).2
  rw [norm_strainOp, norm_strainOp] at h1
  exact h1

omit [BorelSpace V] [μ.IsAddHaarMeasure] in
/-- **Existence and uniqueness** of the discrete displacement, if only zero has zero strain. -/
theorem existsUnique_elasticFEM [FiniteDimensional ℝ 𝓥] (hG : 0 < G) (hl : 0 ≤ l)
    (h𝓥 : ∀ v ∈ 𝓥, IsVelocity b 𝓓 v)
    (hf : ∀ K, ContinuousOn (f K) (convexHull ℝ (Set.range (b K))))
    (h0 : ∀ v ∈ 𝓥, strainNorm μ b o (fun K => fderiv ℝ (v K)) = 0 → v = 0) :
    ∃! v, IsElasticFEM μ b o G l f 𝓥 v := by
  let J := velocityGrad h𝓥
  let F := velocityLoad μ h𝓥 hf
  let B : 𝓥 →ₗ[ℝ] 𝓥 →ₗ[ℝ] ℝ :=
    (2 * G) • (innerₗ _).compl₁₂ (strainOp μ b o ∘ₗ J) (strainOp μ b o ∘ₗ J) +
      l • (innerₗ _).compl₁₂ (divOp μ b ∘ₗ J) (divOp μ b ∘ₗ J)
  have hB : ∀ v w, B v w = elasticForm (strainOp μ b o) (divOp μ b) G l (J v) (J w) :=
    fun _ _ => rfl
  have h1 : ∀ v w : 𝓥, ∑ K, μ.real (convexHull ℝ (Set.range (b K))) * simplexAverage (b K)
      (fun x => 2 * G * frob o (symPart (fderiv ℝ (v.val K) x)) (symPart (fderiv ℝ (w.val K) x)) +
        l * (LinearMap.trace ℝ V (fderiv ℝ (v.val K) x) *
          LinearMap.trace ℝ V (fderiv ℝ (w.val K) x)) - ⟪f K x, w.val K x⟫_ℝ) =
      B v w - F w := fun v w => by
    change _ = _ - BrokenL2.integral μ _
    rw [hB, elasticForm_eq, ← map_sub]
    refine sum_congr rfl fun K _ => congrArg _ (simplexAverage_congr fun x _ => ?_)
    rw [← inner_strain, mul_comm (LinearMap.trace ℝ V (fderiv ℝ (v.val K) x))]
    rfl
  obtain ⟨v, ⟨-, h2⟩, h3⟩ := existsUnique_of_forall_self_eq_zero B ⊤ (fun v _ h => by
    refine Subtype.ext (h0 v v.property ?_)
    rw [hB, elasticForm_self, norm_strainOp] at h
    have h4 : 0 ≤ l * ‖divOp μ b (J v)‖ ^ 2 := by positivity
    have h5 : 2 * G * strainNorm μ b o (J v).val ^ 2 ≤ 0 := by linarith
    exact (pow_eq_zero_iff two_ne_zero).1 ((nonpos_of_mul_nonpos_right h5
      (by positivity)).antisymm (sq_nonneg _))) F
  refine ⟨v, ⟨v.property, fun w hw => ?_⟩, fun v' hv' => ?_⟩
  · exact (h1 v ⟨w, hw⟩).trans (sub_eq_zero.2 (h2 ⟨w, hw⟩ trivial))
  · exact congrArg Subtype.val (h3 ⟨v', hv'.mem⟩ ⟨trivial, fun w _ =>
      sub_eq_zero.1 ((h1 _ _).symm.trans (hv'.eq w w.property))⟩)

end NumericalAnalysis
