/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FiniteElement.AdvectionDiffusion
public import NumericalAnalysis.FiniteElement.Equilibrium
public import NumericalAnalysis.Variational.StabilizedMixed

/-!
# Errors of finite element methods for the Stokes problem

The problem is `-ν Δ u + ∇ p = f`, `div u = 0`, with `u = 0` on the boundary faces. The velocities
are continuous on the mesh and smooth on each simplex, the pressures are affine on each simplex, and
the term `∑ δ_K ∫_K ∇ p · ∇ q` stabilizes the pairs without an inf-sup condition.

## Main definitions

* `IsStokesSolution`: the exact solution, with continuous normal stresses.
* `IsStokesFEM`: the discrete problem.
* `IsWeaklyStable`: the weak inf-sup condition; with `C₁ = 0` it is the usual one.

## Main results

* `IsStokesSolution.weak`: the exact solution satisfies the equations of the discrete problem.
* `stokes_error`: errors of the velocity and of the pressure, with explicit
  constants.
-/

@[expose] public section

open Finset MeasureTheory
open scoped InnerProductSpace

namespace NumericalAnalysis

section Definitions

variable {n : ℕ} {𝒯 κ V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable [Fintype κ]

/-- **The exact solution** of the Stokes problem with viscosity `ν`: `s i` is the row `i` of the
stress `ν ∇ u - p I` in the basis `o`, with continuous normal components and divergence `-f i`. -/
structure IsStokesSolution (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) (𝓑 : Set (Set V))
    (o : OrthonormalBasis κ ℝ V) (ν : ℝ) (f : 𝒯 → V → V) (u : V → V) (u' : 𝒯 → V → V →L[ℝ] V)
    (p : 𝒯 → V → ℝ) (s : κ → 𝒯 → V → V) (s' : κ → 𝒯 → V → V →L[ℝ] V) : Prop where
  velocity : IsPiecewiseC1 b u u'
  eq_zero : ∀ F ∈ 𝓑, ∀ x ∈ convexHull ℝ F, u x = 0
  divergence : ∀ K, ∀ x ∈ convexHull ℝ (Set.range (b K)), LinearMap.trace ℝ V (u' K x) = 0
  pressure : ∀ K, ContinuousOn (p K) (convexHull ℝ (Set.range (b K)))
  stress : ∀ i K, ∀ x ∈ convexHull ℝ (Set.range (b K)), ∀ w,
    ⟪s i K x, w⟫_ℝ = ν * ⟪o i, u' K x w⟫_ℝ - p K x * ⟪o i, w⟫_ℝ
  hasFDerivWithinAt : ∀ i K, ∀ x ∈ convexHull ℝ (Set.range (b K)),
    HasFDerivWithinAt (s i K) (s' i K x) (convexHull ℝ (Set.range (b K))) x
  continuousOn : ∀ i K, ContinuousOn (s' i K) (convexHull ℝ (Set.range (b K)))
  normal : ∀ i K L k l, meshFace b K k = meshFace b L l → ∀ x ∈ convexHull ℝ (meshFace b K k),
    ((b K).coord k).linear (s i K x) = ((b K).coord k).linear (s i L x)
  eq : ∀ i K, ∀ x ∈ convexHull ℝ (Set.range (b K)),
    -LinearMap.trace ℝ V (s' i K x) = ⟪o i, f K x⟫_ℝ

variable [Fintype 𝒯] [MeasurableSpace V] (μ : Measure V)

/-- **The discrete Stokes problem** with the velocities `𝓥`, the pressures `𝓠` and the
stabilization with weights `δ`. -/
structure IsStokesFEM (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) (o : OrthonormalBasis κ ℝ V) (ν : ℝ)
    (δ : 𝒯 → ℝ) [FiniteDimensional ℝ V] (f : 𝒯 → V → V) (𝓥 : Submodule ℝ (𝒯 → V → V))
    (𝓠 : Submodule ℝ (𝒯 → V →ᵃ[ℝ] ℝ)) (v : 𝒯 → V → V) (q : 𝒯 → V →ᵃ[ℝ] ℝ) : Prop where
  velocity_mem : v ∈ 𝓥
  pressure_mem : q ∈ 𝓠
  momentum : ∀ w ∈ 𝓥, ∑ K, μ.real (convexHull ℝ (Set.range (b K))) * simplexAverage (b K)
    (fun x => ν * ∑ k, ⟪fderiv ℝ (v K) x (o k), fderiv ℝ (w K) x (o k)⟫_ℝ -
      q K x * LinearMap.trace ℝ V (fderiv ℝ (w K) x) - ⟪f K x, w K x⟫_ℝ) = 0
  mass : ∀ r ∈ 𝓠, ∑ K, μ.real (convexHull ℝ (Set.range (b K))) * simplexAverage (b K)
    (fun x => r K x * LinearMap.trace ℝ V (fderiv ℝ (v K) x) +
      δ K * ⟪affineGrad (q K), affineGrad (r K)⟫_ℝ) = 0

/-- The norm in `L²` of a gradient, with the sum of the squares of the partial derivatives. -/
noncomputable def gradNorm (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) (o : OrthonormalBasis κ ℝ V)
    (A : 𝒯 → V → V →L[ℝ] V) : ℝ :=
  √(∑ K, μ.real (convexHull ℝ (Set.range (b K))) *
    simplexAverage (b K) fun x => ∑ k, ‖A K x (o k)‖ ^ 2)

/-- The norm in `L²` of a scalar function. -/
noncomputable def meshNorm (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) (q : 𝒯 → V → ℝ) : ℝ :=
  brokenNorm μ b (fun _ => 1) q

/-- **The weak inf-sup condition**: for every pressure there is a velocity that controls its norm,
up to the stabilization. With `C₁ = 0` it is the inf-sup condition with constant `√ν / C₂`. -/
structure IsWeaklyStable (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) (o : OrthonormalBasis κ ℝ V)
    (ν : ℝ) (δ : 𝒯 → ℝ) [FiniteDimensional ℝ V] (𝓥 : Submodule ℝ (𝒯 → V → V))
    (𝓠 : Submodule ℝ (𝒯 → V →ᵃ[ℝ] ℝ)) (C₁ C₂ : ℝ) : Prop where
  left_nonneg : 0 ≤ C₁
  right_nonneg : 0 ≤ C₂
  exists_velocity : ∀ q ∈ 𝓠, ∃ v ∈ 𝓥,
    meshNorm μ b (fun K => q K) ^ 2 ≤
      ∑ K, μ.real (convexHull ℝ (Set.range (b K))) * simplexAverage (b K)
        (fun x => q K x * LinearMap.trace ℝ V (fderiv ℝ (v K) x)) +
      C₁ * meshNorm μ b (fun K => q K) * brokenNorm μ b δ (fun K _ => ‖affineGrad (q K)‖) ∧
    √ν * gradNorm μ b o (fun K => fderiv ℝ (v K)) ≤ C₂ * meshNorm μ b fun K => q K

end Definitions

section Operators

variable {n : ℕ} {𝒯 κ V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Fintype κ] {o : OrthonormalBasis κ ℝ V}

omit [FiniteDimensional ℝ V] in
/-- **The trace** is bounded with the sum of the squares of the partial derivatives. -/
theorem sq_trace_le (o : OrthonormalBasis κ ℝ V) (L : V →L[ℝ] V) :
    LinearMap.trace ℝ V L ^ 2 ≤ Fintype.card κ * ∑ k, ‖L (o k)‖ ^ 2 := by
  rw [LinearMap.trace_eq_sum_inner _ o]
  refine sq_sum_le_card_mul_sum_sq.trans ?_
  rw [card_univ]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => ?_) (Nat.cast_nonneg _)
  have h1 := abs_real_inner_le_norm (o k) (L (o k))
  rw [o.norm_eq_one, one_mul] at h1
  exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) h1 2)

/-- The derivative of an affine map. -/
theorem fderiv_affineMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : V →ᵃ[ℝ] E)
    (x v : V) : fderiv ℝ g x v = g.linear v := by
  have h1 : (g : V → E) = fun x => g.linear.toContinuousLinearMap x + g 0 := g.decomp
  have h2 : HasFDerivAt g g.linear.toContinuousLinearMap x := by
    rw [h1]
    exact (ContinuousLinearMap.hasFDerivAt _).add_const _
  rw [h2.fderiv]
  rfl

/-- The partial derivatives with the weight `√ν`. -/
noncomputable def gradL (o : OrthonormalBasis κ ℝ V) (ν : ℝ) :
    (V →L[ℝ] V) →L[ℝ] PiLp 2 fun _ : κ => V :=
  √ν • ((PiLp.continuousLinearEquiv 2 ℝ fun _ : κ => V).symm : (κ → V) →L[ℝ] _) ∘L
    ContinuousLinearMap.pi fun k => ContinuousLinearMap.apply ℝ V (o k)

omit [FiniteDimensional ℝ V] in
theorem inner_gradL {ν : ℝ} (hν : 0 ≤ ν) (A B : V →L[ℝ] V) :
    ⟪gradL o ν A, gradL o ν B⟫_ℝ = ν * ∑ k, ⟪A (o k), B (o k)⟫_ℝ := by
  have h1 : ∀ A : V →L[ℝ] V, gradL o ν A = √ν • WithLp.toLp 2 fun k => A (o k) := fun _ => rfl
  rw [h1, h1, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, Real.mul_self_sqrt hν,
    PiLp.inner_apply]

variable [Fintype 𝒯] [MeasurableSpace V] (μ : Measure V)
  (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V)

/-- The gradient of the velocities, with the weight `√ν`. -/
noncomputable def gradOp (o : OrthonormalBasis κ ℝ V) (ν : ℝ) :
    brokenContinuous b (V →L[ℝ] V) →ₗ[ℝ] BrokenL2 μ b (PiLp 2 fun _ : κ => V) :=
  BrokenL2.mul μ (fun _ _ => gradL o ν) fun _ => continuousOn_const

/-- The divergence of the velocities. -/
noncomputable def divOp : brokenContinuous b (V →L[ℝ] V) →ₗ[ℝ] BrokenL2 μ b ℝ :=
  BrokenL2.mul μ (fun _ _ => traceL V) fun _ => continuousOn_const

/-- The value of the pressures, given with their gradients. -/
noncomputable def pressureOp : brokenContinuous b (ℝ × V) →ₗ[ℝ] BrokenL2 μ b ℝ :=
  BrokenL2.mul μ (fun _ _ => ContinuousLinearMap.fst ℝ ℝ V) fun _ => continuousOn_const

/-- The gradient of the pressures, with the weights `√δ`. -/
noncomputable def stabilizationOp (δ : 𝒯 → ℝ) :
    brokenContinuous b (ℝ × V) →ₗ[ℝ] BrokenL2 μ b V :=
  BrokenL2.mul μ (fun K _ => √(δ K) • ContinuousLinearMap.snd ℝ ℝ V) fun _ => continuousOn_const

variable {μ b}

omit [FiniteDimensional ℝ V] in
theorem gradNorm_sq (A : 𝒯 → V → V →L[ℝ] V) :
    gradNorm μ b o A ^ 2 = ∑ K, μ.real (convexHull ℝ (Set.range (b K))) *
      simplexAverage (b K) fun x => ∑ k, ‖A K x (o k)‖ ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun K _ => mul_nonneg measureReal_nonneg
    (smul_nonneg (by positivity) (integral_nonneg fun _ => sum_nonneg fun _ _ => sq_nonneg _)))

omit [FiniteDimensional ℝ V] in
theorem norm_gradOp {ν : ℝ} (hν : 0 ≤ ν) (A : brokenContinuous b (V →L[ℝ] V)) :
    ‖gradOp μ b o ν A‖ = √ν * gradNorm μ b o A.val := by
  have h0 : 0 ≤ gradNorm μ b o A.val := Real.sqrt_nonneg _
  refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg ν) h0)).1 ?_
  rw [mul_pow, Real.sq_sqrt hν, gradNorm_sq, BrokenL2.norm_sq_eq, mul_sum]
  refine sum_congr rfl fun K _ => ?_
  rw [mul_left_comm, ← smul_eq_mul ν, ← simplexAverage_smul]
  refine congrArg _ (simplexAverage_congr fun x _ => ?_)
  change ‖gradL o ν (A.val K x)‖ ^ 2 = _
  rw [← real_inner_self_eq_norm_sq, inner_gradL hν, smul_eq_mul]
  simp only [real_inner_self_eq_norm_sq]

omit [FiniteDimensional ℝ V] in
theorem meshNorm_sq (q : 𝒯 → V → ℝ) :
    meshNorm μ b q ^ 2 = ∑ K, μ.real (convexHull ℝ (Set.range (b K))) *
      simplexAverage (b K) fun x => q K x ^ 2 := by
  rw [meshNorm, brokenNorm_sq μ fun _ => zero_le_one]
  simp only [one_mul]

theorem norm_divOp (A : brokenContinuous b (V →L[ℝ] V)) :
    ‖divOp μ b A‖ = meshNorm μ b fun K x => LinearMap.trace ℝ V (A.val K x) :=
  norm_eq_brokenNorm (fun _ => zero_le_one) fun K x => by
    change ‖LinearMap.trace ℝ V (A.val K x)‖ ^ 2 = _
    rw [Real.norm_eq_abs, sq_abs, one_mul]

omit [FiniteDimensional ℝ V] in
theorem norm_pressureOp (q : brokenContinuous b (ℝ × V)) :
    ‖pressureOp μ b q‖ = meshNorm μ b fun K x => (q.val K x).1 :=
  norm_eq_brokenNorm (fun _ => zero_le_one) fun K x => by
    change ‖(q.val K x).1‖ ^ 2 = _
    rw [Real.norm_eq_abs, sq_abs, one_mul]

omit [FiniteDimensional ℝ V] in
theorem norm_stabilizationOp {δ : 𝒯 → ℝ} (hδ : ∀ K, 0 ≤ δ K) (q : brokenContinuous b (ℝ × V)) :
    ‖stabilizationOp μ b δ q‖ = brokenNorm μ b δ fun K x => ‖(q.val K x).2‖ :=
  norm_eq_brokenNorm hδ fun K x => by
    change ‖√(δ K) • (q.val K x).2‖ ^ 2 = _
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hδ K)]

/-- The divergence against the gradient. -/
theorem norm_divOp_le {ν : ℝ} (hν : 0 < ν) (A : brokenContinuous b (V →L[ℝ] V)) :
    ‖divOp μ b A‖ ≤ √(Fintype.card κ / ν) * ‖gradOp μ b o ν A‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  refine le_of_sub_nonneg ?_
  rw [BrokenL2.norm_sq_eq, BrokenL2.norm_sq_eq, mul_sum, ← sum_sub_distrib]
  refine sum_nonneg fun K _ => ?_
  rw [mul_left_comm, ← mul_sub]
  refine mul_nonneg measureReal_nonneg (sub_nonneg.2 ?_)
  rw [← smul_eq_mul (_ / _), ← simplexAverage_smul]
  refine simplexAverage_mono (((divOp μ b A).property K).norm.pow 2)
    ((((gradOp μ b o ν A).property K).norm.pow 2).fun_const_smul _) fun x _ => ?_
  change ‖LinearMap.trace ℝ V (A.val K x)‖ ^ 2 ≤ _ / ν * ‖gradL o ν (A.val K x)‖ ^ 2
  rw [← real_inner_self_eq_norm_sq (gradL o ν _), inner_gradL hν.le, Real.norm_eq_abs, sq_abs]
  simp only [real_inner_self_eq_norm_sq]
  refine (sq_trace_le o _).trans_eq ?_
  field_simp

end Operators

section Mesh

variable {n : ℕ} {𝒯 κ V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Fintype κ] {o : OrthonormalBasis κ ℝ V} [Fintype 𝒯] [MeasurableSpace V]
  {μ : Measure V} {b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V} {𝓑 : Set (Set V)} {ν : ℝ} {δ : 𝒯 → ℝ}
  {f : 𝒯 → V → V} {u : V → V} {u' : 𝒯 → V → V →L[ℝ] V} {p : 𝒯 → V → ℝ} {s : κ → 𝒯 → V → V}
  {s' : κ → 𝒯 → V → V →L[ℝ] V} {𝓥 : Submodule ℝ (𝒯 → V → V)}
  {𝓠 : Submodule ℝ (𝒯 → V →ᵃ[ℝ] ℝ)} {v w : 𝒯 → V → V} {q r : 𝒯 → V →ᵃ[ℝ] ℝ} {C₁ C₂ : ℝ}

/-- The gradient of a discrete velocity. -/
noncomputable def IsVelocity.grad (hv : IsVelocity b 𝓑 v) : brokenContinuous b (V →L[ℝ] V) :=
  ⟨fun K => fderiv ℝ (v K), fun K => ((hv.contDiff K).continuous_fderiv one_ne_zero).continuousOn⟩

omit [FiniteDimensional ℝ V] [Fintype 𝒯] [MeasurableSpace V] in
theorem IsVelocity.grad_sub (hv : IsVelocity b 𝓑 v) (hw : IsVelocity b 𝓑 w)
    (h : IsVelocity b 𝓑 (w - v)) : hw.grad - hv.grad = h.grad :=
  Subtype.ext (funext fun K => funext fun x => (fderiv_sub
    ((hw.contDiff K).differentiable one_ne_zero x)
      ((hv.contDiff K).differentiable one_ne_zero x)).symm)

/-- The value and the gradient of a discrete pressure. -/
noncomputable def pressureJet (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) (q : 𝒯 → V →ᵃ[ℝ] ℝ) :
    brokenContinuous b (ℝ × V) :=
  ⟨fun K x => (q K x, affineGrad (q K)), fun K =>
    (q K).continuous_of_finiteDimensional.continuousOn.prodMk continuousOn_const⟩

omit [Fintype 𝒯] [MeasurableSpace V] in
theorem pressureJet_sub (q r : 𝒯 → V →ᵃ[ℝ] ℝ) :
    pressureJet b r - pressureJet b q = pressureJet b (r - q) := by
  refine Subtype.ext (funext fun K => funext fun x => ?_)
  change (r K x - q K x, affineGrad (r K) - affineGrad (q K)) =
    ((r K - q K) x, affineGrad (r K - q K))
  rw [affineGrad_sub]
  rfl

/-- The gradients of the velocities of a space, as a linear map. -/
noncomputable def velocityGrad (h𝓥 : ∀ v ∈ 𝓥, IsVelocity b 𝓑 v) :
    𝓥 →ₗ[ℝ] brokenContinuous b (V →L[ℝ] V) where
  toFun v := (h𝓥 v v.property).grad
  map_add' v w := Subtype.ext (funext fun K => funext fun x =>
    fderiv_add (((h𝓥 v v.property).contDiff K).differentiable one_ne_zero x)
      (((h𝓥 w w.property).contDiff K).differentiable one_ne_zero x))
  map_smul' r v := Subtype.ext (funext fun K => funext fun x =>
    fderiv_const_smul (((h𝓥 v v.property).contDiff K).differentiable one_ne_zero x) r)

/-- The values and the gradients of the pressures of a space, as a linear map. -/
noncomputable def pressureJetL (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V)
    (𝓠 : Submodule ℝ (𝒯 → V →ᵃ[ℝ] ℝ)) : 𝓠 →ₗ[ℝ] brokenContinuous b (ℝ × V) where
  toFun q := pressureJet b q
  map_add' q r := Subtype.ext (funext fun K => funext fun x => Prod.ext rfl
    (ext_inner_right ℝ fun w => by
      change ⟪affineGrad (q.val K + r.val K), w⟫_ℝ =
        ⟪affineGrad (q.val K) + affineGrad (r.val K), w⟫_ℝ
      rw [inner_add_left, inner_affineGrad, inner_affineGrad, inner_affineGrad]
      rfl))
  map_smul' t q := Subtype.ext (funext fun K => funext fun x => Prod.ext rfl
    (ext_inner_right ℝ fun w => by
      change ⟪affineGrad (t • q.val K), w⟫_ℝ = ⟪t • affineGrad (q.val K), w⟫_ℝ
      rw [real_inner_smul_left, inner_affineGrad, inner_affineGrad]
      rfl))

/-- The work of the force, as a linear form on the velocities of a space. -/
noncomputable def velocityLoad (μ : Measure V) (h𝓥 : ∀ v ∈ 𝓥, IsVelocity b 𝓑 v)
    (hf : ∀ K, ContinuousOn (f K) (convexHull ℝ (Set.range (b K)))) : 𝓥 →ₗ[ℝ] ℝ :=
  let L : 𝓥 →ₗ[ℝ] brokenContinuous b ℝ :=
    { toFun := fun v => ⟨fun K x => ⟪f K x, v.val K x⟫_ℝ, fun K =>
        (hf K).inner (𝕜 := ℝ) ((h𝓥 v v.property).contDiff K).continuous.continuousOn⟩
      map_add' := fun v w => Subtype.ext (funext fun K => funext fun x =>
        inner_add_right (f K x) (v.val K x) (w.val K x))
      map_smul' := fun r v => Subtype.ext (funext fun K => funext fun x =>
        real_inner_smul_right (f K x) (v.val K x) r) }
  BrokenL2.integral μ ∘ₗ L

/-- The gradient of the exact velocity. -/
def IsStokesSolution.grad (hu : IsStokesSolution b 𝓑 o ν f u u' p s s') :
    brokenContinuous b (V →L[ℝ] V) := ⟨u', hu.velocity.continuousOn⟩

/-- The exact pressure, with zero in the place of the gradient, which the method does not use. -/
def IsStokesSolution.jet (hu : IsStokesSolution b 𝓑 o ν f u u' p s s') :
    brokenContinuous b (ℝ × V) :=
  ⟨fun K x => (p K x, 0), fun K => (hu.pressure K).prodMk continuousOn_const⟩

omit [FiniteDimensional ℝ V] [Fintype 𝒯] [MeasurableSpace V] in
/-- The stress `ν ∇ u - p I` is in equilibrium with the force. -/
theorem IsStokesSolution.isEquilibrated (hu : IsStokesSolution b 𝓑 o ν f u u' p s s') :
    IsEquilibrated b ∅ o f (fun K x => ν • u' K x - p K x • ContinuousLinearMap.id ℝ V) s s' where
  row i K x hx w := by
    rw [hu.stress i K x hx, ← real_inner_smul_right, ← real_inner_smul_right, ← inner_sub_right]
    rfl
  hasFDerivWithinAt := hu.hasFDerivWithinAt
  continuousOn := hu.continuousOn
  normal := hu.normal
  normal_eq_zero _ _ _ h := h.elim
  eq := hu.eq

variable [BorelSpace V] [μ.IsAddHaarMeasure]

/-- **The exact solution satisfies the equations of the discrete problem**, for every conforming
velocity. -/
theorem IsStokesSolution.weak (hu : IsStokesSolution b 𝓑 o ν f u u' p s s')
    (hb : IsConformingMesh b 𝓑) (hw : IsVelocity b 𝓑 w) :
    ∑ K, μ.real (convexHull ℝ (Set.range (b K))) * simplexAverage (b K)
      (fun x => ν * ∑ k, ⟪u' K x (o k), fderiv ℝ (w K) x (o k)⟫_ℝ -
        p K x * LinearMap.trace ℝ V (fderiv ℝ (w K) x) - ⟪f K x, w K x⟫_ℝ) = 0 := by
  rw [← hu.isEquilibrated.weak μ (by rwa [Set.union_empty]) hw.isDisplacement]
  refine sum_congr rfl fun K _ => congrArg _ (simplexAverage_congr fun x _ => ?_)
  rw [LinearMap.trace_eq_sum_inner _ o, mul_sum, mul_sum, ← sum_sub_distrib]
  refine congrArg (· - _) (sum_congr rfl fun k _ => ?_)
  rw [← real_inner_smul_left, ← real_inner_smul_left]
  exact (inner_sub_left _ _ _).symm

/-- **The equation of the error** for the velocity. -/
theorem IsStokesFEM.momentum_error (hν : 0 ≤ ν) (hu : IsStokesSolution b 𝓑 o ν f u u' p s s')
    (hb : IsConformingMesh b 𝓑) (hh : IsStokesFEM μ b o ν δ f 𝓥 𝓠 v q) (hv : IsVelocity b 𝓑 v)
    (hw : IsVelocity b 𝓑 w) (hw' : w ∈ 𝓥) :
    ⟪gradOp μ b o ν (hu.grad - hv.grad), gradOp μ b o ν hw.grad⟫_ℝ =
      ⟪pressureOp μ b (hu.jet - pressureJet b q), divOp μ b hw.grad⟫_ℝ := by
  have hg : ∀ {A : V → V →L[ℝ] V} {B : V → V →L[ℝ] V} {s : Set V}, ContinuousOn A s →
      ContinuousOn B s → ContinuousOn (fun x => ν * ∑ k, ⟪A x (o k), B x (o k)⟫_ℝ) s :=
    fun hA hB => (continuousOn_finsetSum _ fun k _ => (hA.clm_apply continuousOn_const).inner
      (𝕜 := ℝ) (hB.clm_apply continuousOn_const)).const_mul _
  have hf : ∀ K, ContinuousOn (fun x => ⟪f K x, w K x⟫_ℝ) (convexHull ℝ (Set.range (b K))) :=
    fun K => (hu.isEquilibrated.continuousOn_force K).inner (𝕜 := ℝ)
      (hw.contDiff K).continuous.continuousOn
  have ht : ∀ K, ContinuousOn (fun x => LinearMap.trace ℝ V (fderiv ℝ (w K) x))
      (convexHull ℝ (Set.range (b K))) := fun K =>
    (traceL V).continuous.comp_continuousOn (hw.grad.property K)
  let ψ₁ : brokenContinuous b ℝ := ⟨_, fun K => ((hg (hu.velocity.continuousOn K)
    (hw.grad.property K)).fun_sub ((hu.pressure K).fun_mul (ht K))).fun_sub (hf K)⟩
  let ψ₂ : brokenContinuous b ℝ := ⟨_, fun K => ((hg (hv.grad.property K)
    (hw.grad.property K)).fun_sub ((q K).continuous_of_finiteDimensional.continuousOn.fun_mul
      (ht K))).fun_sub (hf K)⟩
  have h1 : BrokenL2.integral μ ψ₁ = 0 := hu.weak hb hw
  have h2 : BrokenL2.integral μ ψ₂ = 0 := hh.momentum w hw'
  rw [← sub_eq_zero, BrokenL2.inner_eq_integral, BrokenL2.inner_eq_integral, ← map_sub,
    BrokenL2.integral_congr (g := ψ₁ - ψ₂) fun K x _ => ?_, map_sub, h1, h2, sub_zero]
  change ⟪gradL o ν (u' K x - fderiv ℝ (v K) x), gradL o ν (fderiv ℝ (w K) x)⟫_ℝ -
      LinearMap.trace ℝ V (fderiv ℝ (w K) x) * (p K x - q K x) =
    (ν * ∑ k, ⟪u' K x (o k), fderiv ℝ (w K) x (o k)⟫_ℝ -
      p K x * LinearMap.trace ℝ V (fderiv ℝ (w K) x) - ⟪f K x, w K x⟫_ℝ) -
    (ν * ∑ k, ⟪fderiv ℝ (v K) x (o k), fderiv ℝ (w K) x (o k)⟫_ℝ -
      q K x * LinearMap.trace ℝ V (fderiv ℝ (w K) x) - ⟪f K x, w K x⟫_ℝ)
  rw [inner_gradL hν]
  simp only [FunLike.coe_sub, Pi.sub_apply, inner_sub_left, sum_sub_distrib]
  ring

omit [BorelSpace V] [μ.IsAddHaarMeasure] in
/-- **The equation of the error** for the pressure. -/
theorem IsStokesFEM.mass_error (hδ : ∀ K, 0 ≤ δ K)
    (hu : IsStokesSolution b 𝓑 o ν f u u' p s s') (hh : IsStokesFEM μ b o ν δ f 𝓥 𝓠 v q)
    (hv : IsVelocity b 𝓑 v) (hr : r ∈ 𝓠) :
    ⟪pressureOp μ b (pressureJet b r), divOp μ b (hu.grad - hv.grad)⟫_ℝ =
      ⟪stabilizationOp μ b δ (pressureJet b q), stabilizationOp μ b δ (pressureJet b r)⟫_ℝ := by
  let ψ : brokenContinuous b ℝ := ⟨_, fun K =>
    ((r K).continuous_of_finiteDimensional.continuousOn.fun_mul
      ((traceL V).continuous.comp_continuousOn (hv.grad.property K))).fun_add
        (continuousOn_const (c := δ K * ⟪affineGrad (q K), affineGrad (r K)⟫_ℝ))⟩
  have h1 : BrokenL2.integral μ ψ = 0 := hh.mass r hr
  rw [← sub_eq_zero, BrokenL2.inner_eq_integral, BrokenL2.inner_eq_integral, ← map_sub,
    BrokenL2.integral_congr (g := -ψ) fun K x hx => ?_, map_neg, h1, neg_zero]
  change LinearMap.trace ℝ V (u' K x - fderiv ℝ (v K) x : V →L[ℝ] V) * r K x -
      ⟪√(δ K) • affineGrad (q K), √(δ K) • affineGrad (r K)⟫_ℝ =
    -(r K x * LinearMap.trace ℝ V (fderiv ℝ (v K) x) +
      δ K * ⟪affineGrad (q K), affineGrad (r K)⟫_ℝ)
  rw [ContinuousLinearMap.toLinearMap_sub, map_sub, hu.divergence K x hx, real_inner_smul_left,
    real_inner_smul_right, ← mul_assoc (√(δ K)), Real.mul_self_sqrt (hδ K)]
  ring

/-- **Error estimate** against every discrete velocity `w` and pressure `r`. The constants depend on
the constants of the weak inf-sup condition and on the dimension, the cardinality of `κ`. -/
theorem stokes_error (hν : 0 < ν) (hδ : ∀ K, 0 ≤ δ K) (hb : IsConformingMesh b 𝓑)
    (hu : IsStokesSolution b 𝓑 o ν f u u' p s s') (h𝓥 : ∀ v ∈ 𝓥, IsVelocity b 𝓑 v)
    (hs : IsWeaklyStable μ b o ν δ 𝓥 𝓠 C₁ C₂) (hh : IsStokesFEM μ b o ν δ f 𝓥 𝓠 v q)
    (hw : w ∈ 𝓥) (hr : r ∈ 𝓠) :
    let Eu := √ν * gradNorm μ b o fun K x => u' K x - fderiv ℝ (w K) x
    let Ep := meshNorm μ b fun K x => p K x - r K x
    let c := √(Fintype.card κ / ν)
    let B := (1 + c * (C₁ + C₂)) * Eu + c * Ep + brokenNorm μ b δ fun K _ => ‖affineGrad (r K)‖
    √ν * gradNorm μ b o (fun K x => u' K x - fderiv ℝ (v K) x) ≤ 9 / 4 * B ∧
      meshNorm μ b (fun K x => p K x - q K x) ≤ Ep + (C₂ + 5 / 4 * (C₁ + C₂)) * B := by
  have hv := h𝓥 v hh.velocity_mem
  have hw' := h𝓥 w hw
  have hwv := 𝓥.sub_mem hw hh.velocity_mem
  have hrq := 𝓠.sub_mem hr hh.pressure_mem
  have hwv' := h𝓥 _ hwv
  obtain ⟨z, hz, h1, h2⟩ := hs.exists_velocity _ hrq
  have hz' := h𝓥 z hz
  have h3 := stabilized_mixed_error_total (G := gradOp μ b o ν) (D := divOp μ b)
    (P := pressureOp μ b) (T := stabilizationOp μ b δ) (u := hu.grad) (w := hw'.grad)
    (uh := hv.grad) (v := hz'.grad) (p := hu.jet) (r := pressureJet b r) (ph := pressureJet b q)
    (c := √(Fintype.card κ / ν)) (Real.sqrt_nonneg _) hs.left_nonneg hs.right_nonneg
    (norm_divOp_le hν _) (norm_divOp_le hν _) (norm_divOp_le hν _)
    (by rw [hv.grad_sub hw' hwv']; exact hh.momentum_error hν.le hu hb hv hwv' hwv)
    (hh.momentum_error hν.le hu hb hv hz' hz)
    (by rw [pressureJet_sub]; exact hh.mass_error hδ hu hv hrq)
    (by
      rw [pressureJet_sub, norm_pressureOp, norm_stabilizationOp hδ]
      refine h1.trans_eq (congrArg (· + _) (sum_congr rfl fun K _ => congrArg _
        (simplexAverage_congr fun x _ => mul_comm _ _))))
    (by rw [pressureJet_sub, norm_gradOp hν.le, norm_pressureOp]; exact h2)
  rw [norm_gradOp hν.le, norm_gradOp hν.le, norm_pressureOp, norm_pressureOp,
    norm_stabilizationOp hδ] at h3
  exact h3

end Mesh

end NumericalAnalysis
