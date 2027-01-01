/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FiniteElement.BrokenL2
public import NumericalAnalysis.Variational.ResidualStabilization

/-!
# The stabilized form of the advection-diffusion-reaction problem

The operator `-div (ε ∇ u) + β · ∇ u + σ u` has the symmetric part
`-div (ε ∇ u) + (σ - div β / 2) u` and the skew-symmetric part `β · ∇ u + div β / 2 u`. The
stabilized form of `NumericalAnalysis.Variational.ResidualStabilization` is realized on the jets of
the functions on a mesh: gradient, value, and minus the divergence of the flux.

## Main results

* `TransportData`, `TransportData.IsAdmissible`: the data and their hypotheses.
* `TransportData.form`: the stabilized form.
* `TransportData.form_eq`: the form is the integral on the mesh of `TransportData.integrand`.
-/

@[expose] public section

open Finset MeasureTheory
open scoped InnerProductSpace

namespace NumericalAnalysis

/-! ### Data -/

section Data

variable {n : ℕ} {𝒯 V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **The data** of `-div (ε ∇ u) + β · ∇ u + σ u = f`: the diffusion `ε`, constant on each simplex,
the velocity `β` with its derivative, the reaction `σ`, and the stabilization parameter `δ`. -/
structure TransportData (𝒯 V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  /-- diffusion -/
  ε : 𝒯 → ℝ
  /-- velocity -/
  β : V → V
  /-- derivative of the velocity -/
  β' : 𝒯 → V → V →L[ℝ] V
  /-- reaction -/
  σ : 𝒯 → V → ℝ
  /-- stabilization parameter -/
  δ : 𝒯 → ℝ

namespace TransportData

variable (d : TransportData 𝒯 V)

/-- Half of the divergence of the velocity. -/
noncomputable def halfDiv (K : 𝒯) (x : V) : ℝ := LinearMap.trace ℝ V (d.β' K x) / 2

/-- The coefficient of order zero of the symmetric part, `σ - div β / 2`. -/
noncomputable def reaction (K : 𝒯) (x : V) : ℝ := d.σ K x - d.halfDiv K x

/-- The skew-symmetric part of the operator, `β · g + div β w / 2` for a function `w` with
gradient `g`. -/
noncomputable def skew (K : 𝒯) (g : V) (w : ℝ) (x : V) : ℝ := ⟪d.β x, g⟫_ℝ + d.halfDiv K x * w

/-- The operator at a point, for a function with gradient `g`, value `w` and minus the divergence of
the flux `l`. -/
noncomputable def operator (K : 𝒯) (g : V) (w l : ℝ) (x : V) : ℝ := l + ⟪d.β x, g⟫_ℝ + d.σ K x * w

/-- **The hypotheses on the data**: positive diffusion and parameter, piecewise `C¹` velocity,
nonnegative symmetric part, small parameter with respect to it. -/
structure IsAdmissible (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) (ρ : ℝ) : Prop where
  diffusion_pos : ∀ K, 0 < d.ε K
  parameter_pos : ∀ K, 0 < d.δ K
  velocity : IsPiecewiseC1 b d.β d.β'
  continuousOn : ∀ K, ContinuousOn (d.σ K) (convexHull ℝ (Set.range (b K)))
  reaction_nonneg : ∀ K, ∀ x ∈ convexHull ℝ (Set.range (b K)), 0 ≤ d.reaction K x
  parameter_le : ∀ K, ∀ x ∈ convexHull ℝ (Set.range (b K)),
    (1 + ρ ^ 2) * d.δ K * d.reaction K x ≤ 1

end TransportData

end Data

/-! ### The abstract form on the mesh -/

section Form

variable {n : ℕ} {𝒯 V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V} {ρ : ℝ} {d : TransportData 𝒯 V}

namespace TransportData.IsAdmissible

variable (hd : d.IsAdmissible b ρ)
include hd

omit [FiniteDimensional ℝ V] in
theorem continuousOn_velocity (K : 𝒯) : ContinuousOn d.β (convexHull ℝ (Set.range (b K))) :=
  fun x hx => (hd.velocity.hasFDerivWithinAt K x hx).continuousWithinAt

theorem continuousOn_halfDiv (K : 𝒯) :
    ContinuousOn (d.halfDiv K) (convexHull ℝ (Set.range (b K))) := by
  have h : Continuous fun L : V →L[ℝ] V => LinearMap.trace ℝ V L :=
    ((LinearMap.trace ℝ V).comp (ContinuousLinearMap.coeLM ℝ)).continuous_of_finiteDimensional
  exact (h.comp_continuousOn (hd.velocity.continuousOn K)).div_const 2

theorem continuousOn_reaction (K : 𝒯) :
    ContinuousOn (d.reaction K) (convexHull ℝ (Set.range (b K))) :=
  (hd.continuousOn K).sub (hd.continuousOn_halfDiv K)

end TransportData.IsAdmissible

/-- Gradient, value and minus the divergence of the flux, at a point. -/
abbrev Jet (V : Type*) := V × ℝ × ℝ

namespace TransportData

/-- The value of a jet. -/
def valueL (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] : Jet V →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ V (ℝ × ℝ))

variable (d) in
/-- The skew-symmetric part, on jets. -/
noncomputable def skewL (K : 𝒯) (x : V) : Jet V →L[ℝ] ℝ :=
  (innerSL ℝ (d.β x)).comp (ContinuousLinearMap.fst ℝ V (ℝ × ℝ)) + d.halfDiv K x • valueL V

variable (d) in
/-- The symmetric part, on jets. -/
noncomputable def symmL (K : 𝒯) (x : V) : Jet V →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ V (ℝ × ℝ)) +
    d.reaction K x • valueL V

variable (d) in
/-- The energy, on jets. -/
noncomputable def energyL (K : 𝒯) (x : V) : Jet V →L[ℝ] WithLp 2 (V × ℝ) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ V ℝ).symm.toContinuousLinearMap.comp
    ((√(d.ε K) • ContinuousLinearMap.fst ℝ V (ℝ × ℝ)).prod (√(d.reaction K x) • valueL V))

theorem continuousOn_skewL (hd : d.IsAdmissible b ρ) (K : 𝒯) :
    ContinuousOn (d.skewL K) (convexHull ℝ (Set.range (b K))) :=
  ((((ContinuousLinearMap.compL ℝ (Jet V) V ℝ).flip
    (ContinuousLinearMap.fst ℝ V (ℝ × ℝ))).continuous.comp (innerSL ℝ).continuous).comp_continuousOn
      (hd.continuousOn_velocity K)).add ((hd.continuousOn_halfDiv K).smul continuousOn_const)

theorem continuousOn_symmL (hd : d.IsAdmissible b ρ) (K : 𝒯) :
    ContinuousOn (d.symmL K) (convexHull ℝ (Set.range (b K))) :=
  continuousOn_const.add ((hd.continuousOn_reaction K).smul continuousOn_const)

theorem continuousOn_energyL (hd : d.IsAdmissible b ρ) (K : 𝒯) :
    ContinuousOn (d.energyL K) (convexHull ℝ (Set.range (b K))) := by
  refine ((ContinuousLinearMap.compL ℝ (Jet V) (V × ℝ) (WithLp 2 (V × ℝ)))
    (WithLp.prodContinuousLinearEquiv 2 ℝ V ℝ).symm.toContinuousLinearMap).continuous
      |>.comp_continuousOn ?_
  exact (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp_continuousOn
    (continuousOn_const.prodMk (((hd.continuousOn_reaction K).sqrt).smul continuousOn_const))

omit [FiniteDimensional ℝ V] in
theorem skewL_apply (K : 𝒯) (x : V) (p : Jet V) : d.skewL K x p = d.skew K p.1 p.2.1 x := rfl

omit [FiniteDimensional ℝ V] in
theorem symmL_apply (K : 𝒯) (x : V) (p : Jet V) :
    d.symmL K x p = p.2.2 + d.reaction K x * p.2.1 := rfl

omit [FiniteDimensional ℝ V] in
theorem inner_energyL (hd : d.IsAdmissible b ρ) {K : 𝒯} {x : V}
    (hx : x ∈ convexHull ℝ (Set.range (b K))) (p v : Jet V) :
    ⟪d.energyL K x p, d.energyL K x v⟫_ℝ =
      d.ε K * ⟪p.1, v.1⟫_ℝ + d.reaction K x * p.2.1 * v.2.1 := by
  rw [WithLp.prod_inner_apply]
  change ⟪√(d.ε K) • p.1, √(d.ε K) • v.1⟫_ℝ +
    ⟪√(d.reaction K x) * p.2.1, √(d.reaction K x) * v.2.1⟫_ℝ = _
  rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
    Real.mul_self_sqrt (hd.diffusion_pos K).le]
  congr 1
  change √(d.reaction K x) * v.2.1 * (√(d.reaction K x) * p.2.1) = _
  rw [mul_mul_mul_comm, Real.mul_self_sqrt (hd.reaction_nonneg K x hx)]
  ring

/-! ### The form as an integral -/

variable [Fintype 𝒯] [MeasurableSpace V] (μ : Measure V)

/-- The integrand of the form, for two jets. -/
noncomputable def integrand (d : TransportData 𝒯 V) (ρ : ℝ) (K : 𝒯) (x : V) (p v : Jet V) : ℝ :=
  d.ε K * ⟪p.1, v.1⟫_ℝ + d.reaction K x * p.2.1 * v.2.1 +
    (d.skew K p.1 p.2.1 x * v.2.1 - p.2.1 * d.skew K v.1 v.2.1 x) / 2 +
      d.δ K * (p.2.2 + d.reaction K x * p.2.1 + d.skew K p.1 p.2.1 x) *
        (d.skew K v.1 v.2.1 x + ρ * (v.2.2 + d.reaction K x * v.2.1))

/-- The square root of the parameter times the skew-symmetric part. -/
noncomputable def skewOp (hd : d.IsAdmissible b ρ) :
    brokenContinuous b (Jet V) →ₗ[ℝ] BrokenL2 μ b ℝ :=
  BrokenL2.mul μ (fun K x => √(d.δ K) • d.skewL K x) fun K =>
    (continuousOn_skewL hd K).fun_const_smul _

/-- The square root of the parameter times the symmetric part. -/
noncomputable def symmOp (hd : d.IsAdmissible b ρ) :
    brokenContinuous b (Jet V) →ₗ[ℝ] BrokenL2 μ b ℝ :=
  BrokenL2.mul μ (fun K x => √(d.δ K) • d.symmL K x) fun K =>
    (continuousOn_symmL hd K).fun_const_smul _

/-- The energy. -/
noncomputable def energyOp (hd : d.IsAdmissible b ρ) :
    brokenContinuous b (Jet V) →ₗ[ℝ] BrokenL2 μ b (WithLp 2 (V × ℝ)) :=
  BrokenL2.mul μ d.energyL (continuousOn_energyL hd)

/-- The value divided by the square root of the parameter. -/
noncomputable def valueOp (_hd : d.IsAdmissible b ρ) :
    brokenContinuous b (Jet V) →ₗ[ℝ] BrokenL2 μ b ℝ :=
  BrokenL2.mul μ (fun K _ => (√(d.δ K))⁻¹ • valueL V) fun _ => continuousOn_const

/-- The skew-symmetric form of the transport. -/
noncomputable def skewForm (hd : d.IsAdmissible b ρ) :
    brokenContinuous b (Jet V) →ₗ[ℝ] brokenContinuous b (Jet V) →ₗ[ℝ] ℝ :=
  (1 / 2 : ℝ) • ((innerₗ (BrokenL2 μ b ℝ)).compl₁₂ (BrokenL2.mul μ d.skewL (continuousOn_skewL hd))
      (BrokenL2.mul μ (fun _ _ => valueL V) fun _ => continuousOn_const) -
    (innerₗ (BrokenL2 μ b ℝ)).compl₁₂ (BrokenL2.mul μ (fun _ _ => valueL V) fun _ =>
      continuousOn_const) (BrokenL2.mul μ d.skewL (continuousOn_skewL hd)))

/-- **The stabilized form** on the jets. -/
noncomputable def form (hd : d.IsAdmissible b ρ) :
    brokenContinuous b (Jet V) →ₗ[ℝ] brokenContinuous b (Jet V) →ₗ[ℝ] ℝ :=
  residualForm (energyOp μ hd) (skewForm μ hd) (symmOp μ hd) (skewOp μ hd) ρ

theorem skewForm_self (hd : d.IsAdmissible b ρ) (v : brokenContinuous b (Jet V)) :
    skewForm μ hd v v = 0 := by
  let D := BrokenL2.mul μ d.skewL (continuousOn_skewL hd)
  let W := BrokenL2.mul (b := b) μ (fun _ _ => valueL V) fun _ => continuousOn_const
  change (1 / 2 : ℝ) * (⟪D v, W v⟫_ℝ - ⟪W v, D v⟫_ℝ) = 0
  rw [real_inner_comm, sub_self, mul_zero]

/-- **The form is the integral** of `integrand`. -/
theorem form_eq (hd : d.IsAdmissible b ρ) (p v : brokenContinuous b (Jet V))
    (ψ : brokenContinuous b ℝ) (h : ∀ K, ∀ x ∈ convexHull ℝ (Set.range (b K)),
      ψ.val K x = d.integrand ρ K x (p.val K x) (v.val K x)) :
    form μ hd p v = BrokenL2.integral μ ψ := by
  let D := BrokenL2.mul μ d.skewL (continuousOn_skewL hd)
  let W := BrokenL2.mul (b := b) μ (fun _ _ => valueL V) fun _ => continuousOn_const
  have h1 : form μ hd p v = BrokenL2.integral μ (
      BrokenL2.pointwiseInner (energyOp μ hd p) (energyOp μ hd v) + (1 / 2 : ℝ) •
        (BrokenL2.pointwiseInner (D p) (W v) - BrokenL2.pointwiseInner (W p) (D v)) +
      BrokenL2.pointwiseInner (symmOp μ hd p + skewOp μ hd p)
        (skewOp μ hd v + ρ • symmOp μ hd v)) := by
    rw [map_add, map_add, map_smul, map_sub]
    rfl
  rw [h1]
  refine BrokenL2.integral_congr fun K x hx => ?_
  rw [h K x hx]
  change ⟪d.energyL K x (p.val K x), d.energyL K x (v.val K x)⟫_ℝ +
    (1 / 2 : ℝ) * (⟪d.skewL K x (p.val K x), (v.val K x).2.1⟫_ℝ -
      ⟪(p.val K x).2.1, d.skewL K x (v.val K x)⟫_ℝ) +
        ⟪√(d.δ K) * d.symmL K x (p.val K x) + √(d.δ K) * d.skewL K x (p.val K x),
          √(d.δ K) * d.skewL K x (v.val K x) + ρ * (√(d.δ K) * d.symmL K x (v.val K x))⟫_ℝ = _
  rw [inner_energyL hd hx]
  simp only [RCLike.inner_apply, conj_trivial, skewL_apply, symmL_apply]
  have h2 := Real.mul_self_sqrt (hd.parameter_pos K).le
  rw [integrand]
  linear_combination ((p.val K x).2.2 + d.reaction K x * (p.val K x).2.1 +
    d.skew K (p.val K x).1 (p.val K x).2.1 x) * (d.skew K (v.val K x).1 (v.val K x).2.1 x +
      ρ * ((v.val K x).2.2 + d.reaction K x * (v.val K x).2.1)) * h2

end TransportData

end Form

end NumericalAnalysis
