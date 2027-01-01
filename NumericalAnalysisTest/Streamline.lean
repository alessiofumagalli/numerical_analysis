/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FiniteDifference.ExponentialFitting
public import NumericalAnalysis.FiniteElement.AdvectionDiffusion
public import NumericalAnalysisTest.FirstOrder
public import NumericalAnalysisTest.PoissonMesh

/-!
# Tests of the stabilized methods for advection and diffusion

* Two sets of data in any dimension: a constant velocity without reaction, and the velocity `x`,
  that has a divergence, with a constant reaction. The operators have the values computed by hand.
* On the interval `(0, 2)` with two elements the discrete solution is computed by hand: the method
  is the one of Galerkin with the viscosity `ε + δ a ^ 2`. With the parameter of the exponential
  fitting, the value in the middle is the exact one for every Péclet number.
* On one and two simplices in any dimension: existence, uniqueness and error, with a constant that
  does not depend on the diffusion.
-/

@[expose] public section

open Finset MeasureTheory
open scoped InnerProductSpace

namespace NumericalAnalysis.Test

attribute [-simp] AffineBasis.linear_eq_sumCoords

/-! ## Data -/

section Data

variable {n : ℕ} {𝒯 V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A constant velocity `a`, without reaction. -/
noncomputable abbrev wind (𝒯 : Type*) (ε : ℝ) (a : V) (δ : ℝ) : TransportData 𝒯 V where
  ε _ := ε
  β _ := a
  β' _ _ := 0
  σ _ _ := 0
  δ _ := δ

/-- The velocity `x`, with divergence equal to the dimension, and the reaction `s`. -/
noncomputable abbrev spring (𝒯 V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (ε s δ : ℝ) :
    TransportData 𝒯 V where
  ε _ := ε
  β x := x
  β' _ _ := .id ℝ V
  σ _ _ := s
  δ _ := δ

theorem wind_values (ε δ : ℝ) (a g x : V) (w l : ℝ) (K : 𝒯) :
    (wind 𝒯 ε a δ).halfDiv K x = 0 ∧ (wind 𝒯 ε a δ).reaction K x = 0 ∧
      (wind 𝒯 ε a δ).skew K g w x = ⟪a, g⟫_ℝ ∧
        (wind 𝒯 ε a δ).operator K g w l x = l + ⟪a, g⟫_ℝ := by
  simp [TransportData.halfDiv, TransportData.reaction, TransportData.skew, TransportData.operator]

theorem spring_values [FiniteDimensional ℝ V] (ε s δ : ℝ) (g x : V) (w l : ℝ) (K : 𝒯) :
    (spring 𝒯 V ε s δ).halfDiv K x = Module.finrank ℝ V / 2 ∧
      (spring 𝒯 V ε s δ).reaction K x = s - Module.finrank ℝ V / 2 ∧
        (spring 𝒯 V ε s δ).skew K g w x = ⟪x, g⟫_ℝ + Module.finrank ℝ V / 2 * w ∧
          (spring 𝒯 V ε s δ).operator K g w l x = l + ⟪x, g⟫_ℝ + s * w := by
  simp [TransportData.halfDiv, TransportData.reaction, TransportData.skew, TransportData.operator,
    LinearMap.trace_id]

variable {b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V}

/-- Without reaction every positive parameter is admissible. -/
theorem isAdmissible_wind {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (a : V) (ρ : ℝ) :
    (wind 𝒯 ε a δ).IsAdmissible b ρ where
  diffusion_pos _ := hε
  parameter_pos _ := hδ
  velocity := ⟨fun _ _ _ => hasFDerivWithinAt_const _ _ _, fun _ => continuousOn_const⟩
  continuousOn _ := continuousOn_const
  reaction_nonneg K x _ := (wind_values ε δ a 0 x 0 0 K).2.1.ge
  parameter_le K x _ := by
    rw [(wind_values ε δ a 0 x 0 0 K).2.1, mul_zero]
    exact zero_le_one

theorem isAdmissible_spring [FiniteDimensional ℝ V] {ε s δ ρ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hs : (Module.finrank ℝ V / 2 : ℝ) ≤ s)
    (h : (1 + ρ ^ 2) * δ * (s - Module.finrank ℝ V / 2) ≤ 1) :
    (spring 𝒯 V ε s δ).IsAdmissible b ρ where
  diffusion_pos _ := hε
  parameter_pos _ := hδ
  velocity := ⟨fun _ _ _ => hasFDerivWithinAt_id _ _, fun _ => continuousOn_const⟩
  continuousOn _ := continuousOn_const
  reaction_nonneg K x _ := by
    rw [(spring_values ε s δ 0 x 0 0 K).2.1]
    linarith
  parameter_le K x _ := by rwa [(spring_values ε s δ 0 x 0 0 K).2.1]

/-- Without a reaction the velocity `x` is not admissible: it has a positive divergence. -/
theorem not_isAdmissible_spring [Nonempty 𝒯] [Nontrivial V] [FiniteDimensional ℝ V] (ε δ ρ : ℝ) :
    ¬(spring 𝒯 V ε 0 δ).IsAdmissible b ρ := fun h => by
  have h1 := h.reaction_nonneg (Classical.arbitrary 𝒯) _
    (subset_convexHull ℝ _ (Set.mem_range_self 0))
  rw [(spring_values ε 0 δ 0 _ 0 0 _).2.1] at h1
  have h2 : (0 : ℝ) < Module.finrank ℝ V := Nat.cast_pos.2 Module.finrank_pos
  linarith

/-- The maps at a point, on two jets, for the constant velocity. -/
theorem wind_jets {ε δ : ℝ} (hε : 0 ≤ ε) (a g r x : V) (w z l m ρ : ℝ) (K : 𝒯) :
    TransportData.valueL V ((g, w, l) : Jet V) = w ∧
      (wind 𝒯 ε a δ).skewL K x ((g, w, l) : Jet V) = ⟪a, g⟫_ℝ ∧
        (wind 𝒯 ε a δ).symmL K x ((g, w, l) : Jet V) = l ∧
          ‖(wind 𝒯 ε a δ).energyL K x ((g, w, l) : Jet V)‖ ^ 2 = ε * ‖g‖ ^ 2 ∧
            (wind 𝒯 ε a δ).integrand ρ K x ((g, w, l) : Jet V) ((r, z, m) : Jet V) =
              ε * ⟪g, r⟫_ℝ + (⟪a, g⟫_ℝ * z - w * ⟪a, r⟫_ℝ) / 2 +
                δ * (l + ⟪a, g⟫_ℝ) * (⟪a, r⟫_ℝ + ρ * m) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · simp [TransportData.skewL, TransportData.halfDiv]
  · simp [TransportData.symmL, (wind_values ε δ a 0 x 0 0 K).2.1]
  · rw [WithLp.prod_norm_sq_eq_of_L2]
    simp [TransportData.energyL, (wind_values ε δ a 0 x 0 0 K).2.1, norm_smul, mul_pow,
      Real.sq_sqrt hε]
  · simp [TransportData.integrand, (wind_values ε δ a 0 x 0 0 K).2.1,
      (wind_values ε δ a g x w 0 K).2.2.1, (wind_values ε δ a r x z 0 K).2.2.1]

/-- The maps at a point for the velocity `x` in the plane. -/
theorem spring_jets {ε s δ : ℝ} (hε : 0 ≤ ε) (hs : 1 ≤ s) (w l ρ : ℝ) (K : 𝒯) :
    let g : Space 2 := EuclideanSpace.single 0 3
    let x : Space 2 := EuclideanSpace.single 0 2
    (spring 𝒯 (Space 2) ε s δ).skewL K x ((g, w, l) : Jet (Space 2)) = 6 + w ∧
      (spring 𝒯 (Space 2) ε s δ).symmL K x ((g, w, l) : Jet (Space 2)) = l + (s - 1) * w ∧
        ‖(spring 𝒯 (Space 2) ε s δ).energyL K x ((g, w, l) : Jet (Space 2))‖ ^ 2 =
          9 * ε + (s - 1) * w ^ 2 ∧
          (spring 𝒯 (Space 2) ε s δ).integrand ρ K x ((g, w, l) : Jet (Space 2))
            ((g, w, l) : Jet (Space 2)) = 9 * ε + (s - 1) * w ^ 2 +
              δ * (l + (s - 1) * w + (6 + w)) * (6 + w + ρ * (l + (s - 1) * w)) := by
  intro g x
  have hg : ‖g‖ ^ 2 = 9 := by
    rw [PiLp.norm_single]
    norm_num
  have hxg : ⟪x, g⟫_ℝ = 6 := by
    change ⟪(EuclideanSpace.single 0 2 : Space 2), EuclideanSpace.single 0 3⟫_ℝ = 6
    rw [EuclideanSpace.inner_single_left]
    norm_num
  have h1 (y : Space 2) (z : ℝ) : (spring 𝒯 (Space 2) ε s δ).skew K y z x = ⟪x, y⟫_ℝ + z := by
    rw [(spring_values ε s δ y x z 0 K).2.2.1]
    simp
  have h2 : (spring 𝒯 (Space 2) ε s δ).reaction K x = s - 1 := by
    rw [(spring_values ε s δ 0 x 0 0 K).2.1]
    simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [TransportData.skewL_apply, h1, hxg]
  · rw [TransportData.symmL_apply, h2]
  · rw [WithLp.prod_norm_sq_eq_of_L2]
    simp [TransportData.energyL, h2, norm_smul, mul_pow, Real.sq_sqrt hε,
      Real.sq_sqrt (sub_nonneg.2 hs), hg, TransportData.valueL]
    ring
  · simp only [TransportData.integrand, h1, h2, real_inner_self_eq_norm_sq, hg, hxg]
    ring

end Data

/-! ## The operators on the meshes -/

section Operators

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] (μ : Measure V) (c : AffineBasis (Fin (n + 2)) ℝ V)

/-- **One simplex in any dimension, constant velocity**: for an affine function with gradient `g`
the operators are constant. The symmetric part of the residual is zero. -/
theorem wind_norms {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (a : V) (ρ : ℝ) (g : Unit → V →ᵃ[ℝ] ℝ) :
    let hd : (wind Unit ε a δ).IsAdmissible (oneMesh c) ρ := isAdmissible_wind hε hδ a ρ
    let ω := μ.real (convexHull ℝ (Set.range c))
    ‖TransportData.energyOp μ hd (affineJet (oneMesh c) g)‖ ^ 2 =
        ω * (ε * ‖affineGrad (g ())‖ ^ 2) ∧
      ‖TransportData.skewOp μ hd (affineJet (oneMesh c) g)‖ ^ 2 =
        ω * (δ * ⟪a, affineGrad (g ())⟫_ℝ ^ 2) ∧
      ‖TransportData.symmOp μ hd (affineJet (oneMesh c) g)‖ ^ 2 = 0 ∧
      ‖TransportData.valueOp μ hd (affineJet (oneMesh c) g)‖ ^ 2 =
        ω * (δ⁻¹ * simplexAverage c fun x => g () x ^ 2) := by
  intro hd ω
  have hc (r : ℝ) : simplexAverage c (fun _ => r) = r := simplexAverage_const c r
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [BrokenL2.norm_sq_eq, Fintype.sum_unique, ← hc (ε * _)]
    exact congrArg _ (congrArg _ (funext fun x =>
      (wind_jets (δ := δ) hε.le a _ 0 x _ 0 0 0 0 ()).2.2.2.1))
  · rw [BrokenL2.norm_sq_eq, Fintype.sum_unique, ← hc (δ * _)]
    refine congrArg _ (congrArg _ (funext fun x => ?_))
    change ‖√δ • (wind Unit ε a δ).skewL () x _‖ ^ 2 = _
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hδ.le, Real.norm_eq_abs, sq_abs]
    exact congrArg (fun t => δ * t ^ 2) (wind_jets (δ := δ) hε.le a _ 0 x _ 0 0 0 0 ()).2.1
  · rw [BrokenL2.norm_sq_eq, Fintype.sum_unique, ← mul_zero ω, ← hc 0]
    refine congrArg _ (congrArg _ (funext fun x => ?_))
    change ‖√δ • (wind Unit ε a δ).symmL () x _‖ ^ 2 = _
    rw [show (wind Unit ε a δ).symmL () x ((affineJet (oneMesh c) g).val () x) = 0 from
      (wind_jets (δ := δ) hε.le a _ 0 x _ 0 0 0 0 ()).2.2.1]
    simp
  · rw [BrokenL2.norm_sq_eq, Fintype.sum_unique, ← smul_eq_mul δ⁻¹, ← simplexAverage_smul]
    refine congrArg _ (congrArg _ (funext fun x => ?_))
    change ‖(√δ)⁻¹ • g () x‖ ^ 2 = _
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hδ.le,
      Real.norm_eq_abs, sq_abs, smul_eq_mul]

/-- The velocity `x` on the interval `(0, 1)`, with reaction `1 / 2 + r`. -/
theorem isAdmissible_line {ε r δ ρ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hr : 0 ≤ r)
    (h : (1 + ρ ^ 2) * δ * r ≤ 1) :
    (spring Unit ℝ ε (1 / 2 + r) δ).IsAdmissible (oneMesh unitSeg) ρ :=
  isAdmissible_spring hε hδ (by simpa using hr) (by simpa using h)

theorem spring_line (ε r δ g w x : ℝ) : (spring Unit ℝ ε (1 / 2 + r) δ).reaction () x = r ∧
    (spring Unit ℝ ε (1 / 2 + r) δ).skew () g w x = g * x + w / 2 := by
  rw [(spring_values ε _ δ 0 x 0 0 ()).2.1, (spring_values ε _ δ g x w 0 ()).2.2.1]
  constructor
  · simp
  · simp
    ring

/-- The function `x` and the constant function one. -/
noncomputable abbrev idMap : ℝ →ᵃ[ℝ] ℝ := AffineMap.id ℝ ℝ

noncomputable abbrev oneMap : ℝ →ᵃ[ℝ] ℝ := AffineMap.const ℝ ℝ 1

theorem grad_line (g : ℝ →ᵃ[ℝ] ℝ) : affineGrad g = g.linear 1 := by
  rw [← inner_affineGrad g 1]
  simp

/-- **The operators on the interval**, for the function `x`. -/
theorem spring_norms {ε r δ ρ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hr : 0 ≤ r)
    (h : (1 + ρ ^ 2) * δ * r ≤ 1) :
    let hd := isAdmissible_line hε hδ hr h
    let v := affineJet (oneMesh unitSeg) fun _ => idMap
    ‖TransportData.energyOp volume hd v‖ ^ 2 = ε + r / 3 ∧
      ‖TransportData.skewOp volume hd v‖ ^ 2 = 3 / 4 * δ ∧
      ‖TransportData.symmOp volume hd v‖ ^ 2 = δ * r ^ 2 / 3 ∧
      ‖TransportData.valueOp volume hd v‖ ^ 2 = 1 / (3 * δ) := by
  intro hd v
  have hs : √δ ^ 2 = δ := Real.sq_sqrt hδ.le
  have hi : ∫ t in (0 : ℝ)..1, t ^ 2 = 1 / 3 := by norm_num [integral_pow]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [norm_energyOp_sq, transportEnergy, Fintype.sum_unique, volume_unitSeg, one_mul]
    have h1 (x : ℝ) : (spring Unit ℝ ε (1 / 2 + r) δ).ε () * ‖affineGrad idMap‖ ^ 2 +
        (spring Unit ℝ ε (1 / 2 + r) δ).reaction () x * idMap x ^ 2 = ε + r * x ^ 2 := by
      rw [(spring_line ε r δ 0 0 x).1, grad_line]
      simp
    refine (congrArg _ (funext h1)).trans ?_
    rw [average_unitSeg (by fun_prop), intervalIntegral.integral_add (by simp)
      ((by fun_prop : Continuous fun t : ℝ => r * t ^ 2).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, hi]
    simp
    ring
  · rw [BrokenL2.norm_sq_eq, Fintype.sum_unique, volume_unitSeg, one_mul]
    have h1 (x : ℝ) : ‖√δ • (spring Unit ℝ ε (1 / 2 + r) δ).skew () (affineGrad idMap) x x‖ ^ 2 =
        9 / 4 * δ * x ^ 2 := by
      rw [(spring_line ε r δ _ x x).2, grad_line, smul_eq_mul, Real.norm_eq_abs, sq_abs, mul_pow,
        hs]
      simp
      ring
    refine (congrArg _ (funext h1)).trans ?_
    rw [average_unitSeg (by fun_prop), intervalIntegral.integral_const_mul, hi]
    ring
  · rw [BrokenL2.norm_sq_eq, Fintype.sum_unique, volume_unitSeg, one_mul]
    have h1 (x : ℝ) : ‖√δ • (0 + (spring Unit ℝ ε (1 / 2 + r) δ).reaction () x * x)‖ ^ 2 =
        δ * r ^ 2 * x ^ 2 := by
      rw [(spring_line ε r δ 0 0 x).1, smul_eq_mul, Real.norm_eq_abs, sq_abs, mul_pow, hs]
      ring
    refine (congrArg _ (funext h1)).trans ?_
    rw [average_unitSeg (by fun_prop), intervalIntegral.integral_const_mul, hi]
    ring
  · rw [BrokenL2.norm_sq_eq, Fintype.sum_unique, volume_unitSeg, one_mul]
    have h1 (x : ℝ) : ‖(√δ)⁻¹ • x‖ ^ 2 = δ⁻¹ * x ^ 2 := by
      rw [smul_eq_mul, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow, hs]
    refine (congrArg _ (funext h1)).trans ?_
    rw [average_unitSeg (by fun_prop), intervalIntegral.integral_const_mul, hi]
    field_simp

omit [FiniteDimensional ℝ V] in
theorem inner_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f g : BrokenL2 μ (oneMesh c) E) : ⟪f, g⟫_ℝ = μ.real (convexHull ℝ (Set.range c)) *
      simplexAverage c fun x => ⟪f.val () x, g.val () x⟫_ℝ :=
  (BrokenL2.inner_def f g).trans (Fintype.sum_unique _)

omit [FiniteDimensional ℝ V] in
theorem integral_one (ψ : brokenContinuous (oneMesh c) ℝ) :
    BrokenL2.integral μ ψ = μ.real (convexHull ℝ (Set.range c)) * simplexAverage c (ψ.val ()) := by
  change ∑ K : Unit, _ = _
  exact Fintype.sum_unique _

theorem skewForm_one {d : TransportData Unit V} {ρ : ℝ} (hd : d.IsAdmissible (oneMesh c) ρ)
    (g w : Unit → V →ᵃ[ℝ] ℝ) :
    TransportData.skewForm μ hd (affineJet (oneMesh c) g) (affineJet (oneMesh c) w) =
      1 / 2 * (μ.real (convexHull ℝ (Set.range c)) * simplexAverage c (fun x =>
          d.skewL () x ((affineJet (oneMesh c) g).val () x) * w () x) -
        μ.real (convexHull ℝ (Set.range c)) * simplexAverage c fun x =>
          g () x * d.skewL () x ((affineJet (oneMesh c) w).val () x)) := by
  have h : TransportData.skewForm μ hd (affineJet (oneMesh c) g) (affineJet (oneMesh c) w) =
      1 / 2 * (⟪BrokenL2.mul μ d.skewL (TransportData.continuousOn_skewL hd)
        (affineJet (oneMesh c) g), BrokenL2.mul μ (fun _ _ => TransportData.valueL V)
          (fun _ => continuousOn_const) (affineJet (oneMesh c) w)⟫_ℝ -
        ⟪BrokenL2.mul μ (fun _ _ => TransportData.valueL V) (fun _ => continuousOn_const)
          (affineJet (oneMesh c) g), BrokenL2.mul μ d.skewL (TransportData.continuousOn_skewL hd)
            (affineJet (oneMesh c) w)⟫_ℝ) := rfl
  rw [h, inner_one, inner_one]
  simp only [RCLike.inner_apply, conj_trivial]
  refine congrArg (1 / 2 * ·) (congrArg₂ (· - ·) ?_ ?_) <;>
    exact congrArg (_ * ·) (congrArg _ (funext fun x => mul_comm _ _))

/-- **The forms for a constant velocity** on one simplex, for two affine functions. -/
theorem wind_forms {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (a : V) (ρ r : ℝ) (g w : Unit → V →ᵃ[ℝ] ℝ) :
    let hd : (wind Unit ε a δ).IsAdmissible (oneMesh c) ρ := isAdmissible_wind hε hδ a ρ
    let ω := μ.real (convexHull ℝ (Set.range c))
    let m := fun q : Unit → V →ᵃ[ℝ] ℝ => simplexAverage c (q ())
    TransportData.skewForm μ hd (affineJet (oneMesh c) g) (affineJet (oneMesh c) w) =
        ω * ((⟪a, affineGrad (g ())⟫_ℝ * m w - ⟪a, affineGrad (w ())⟫_ℝ * m g) / 2) ∧
      TransportData.form μ hd (affineJet (oneMesh c) g) (affineJet (oneMesh c) w) =
        ω * (ε * ⟪affineGrad (g ()), affineGrad (w ())⟫_ℝ +
          (⟪a, affineGrad (g ())⟫_ℝ * m w - ⟪a, affineGrad (w ())⟫_ℝ * m g) / 2 +
            δ * ⟪a, affineGrad (g ())⟫_ℝ * ⟪a, affineGrad (w ())⟫_ℝ) ∧
      loadForm (f := fun _ _ => r) μ hd (fun _ => continuousOn_const) (affineJet (oneMesh c) w) =
        ω * (r * (m w + δ * ⟪a, affineGrad (w ())⟫_ℝ)) := by
  intro hd ω m
  have hc (q : V →ᵃ[ℝ] ℝ) : ContinuousOn q (convexHull ℝ (Set.range c)) :=
    q.continuous_of_finiteDimensional.continuousOn
  have hm (α β γ : ℝ) : simplexAverage c (fun x => α + β * g () x + γ * w () x) =
      α + β * m g + γ * m w := by
    have h1 : ContinuousOn (fun x => β * g () x) (convexHull ℝ (Set.range c)) :=
      continuousOn_const.mul (hc _)
    have h2 : ContinuousOn (fun x => γ * w () x) (convexHull ℝ (Set.range c)) :=
      continuousOn_const.mul (hc _)
    have h3 : ContinuousOn (fun x => α + β * g () x) (convexHull ℝ (Set.range c)) :=
      continuousOn_const.add h1
    rw [simplexAverage_add h3 h2, simplexAverage_add continuousOn_const h1, simplexAverage_const]
    exact congrArg₂ (fun s t => α + s + t) (simplexAverage_smul c β (g ()))
      (simplexAverage_smul c γ (w ()))
  have hj (q : Unit → V →ᵃ[ℝ] ℝ) (x : V) :
      (wind Unit ε a δ).skewL () x ((affineJet (oneMesh c) q).val () x) =
        ⟪a, affineGrad (q ())⟫_ℝ := (wind_jets (δ := δ) hε.le a _ 0 x _ 0 0 0 0 ()).2.1
  refine ⟨?_, ?_, ?_⟩
  · rw [skewForm_one]
    have h1 (x : V) : (wind Unit ε a δ).skewL () x ((affineJet (oneMesh c) g).val () x) * w () x =
        0 + 0 * g () x + ⟪a, affineGrad (g ())⟫_ℝ * w () x := by
      rw [hj]
      ring
    have h2 (x : V) : g () x * (wind Unit ε a δ).skewL () x ((affineJet (oneMesh c) w).val () x) =
        0 + ⟪a, affineGrad (w ())⟫_ℝ * g () x + 0 * w () x := by
      rw [hj]
      ring
    rw [funext h1, funext h2, hm, hm]
    ring
  · rw [TransportData.form_eq μ hd _ _ ⟨fun _ x => (ε * ⟪affineGrad (g ()), affineGrad (w ())⟫_ℝ +
      δ * ⟪a, affineGrad (g ())⟫_ℝ * ⟪a, affineGrad (w ())⟫_ℝ) +
        -⟪a, affineGrad (w ())⟫_ℝ / 2 * g () x + ⟪a, affineGrad (g ())⟫_ℝ / 2 * w () x, fun _ =>
          (continuousOn_const.add (continuousOn_const.mul (hc _))).add
            (continuousOn_const.mul (hc _))⟩ fun _ x _ => ?_]
    · refine (integral_one μ c _).trans ((congrArg (ω * ·) (hm _ _ _)).trans ?_)
      ring
    · refine Eq.trans ?_ (wind_jets (δ := δ) hε.le a (affineGrad (g ())) (affineGrad (w ())) x
        (g () x) (w () x) 0 0 ρ ()).2.2.2.2.symm
      ring
  · refine (integral_one μ c _).trans ?_
    have h1 (x : V) : loadL (wind Unit ε a δ) ρ (fun _ _ => r) () x
        ((affineJet (oneMesh c) w).val () x) =
          r * (δ * ⟪a, affineGrad (w ())⟫_ℝ) + 0 * g () x + r * w () x := by
      have h2 := hj w x
      have h3 : (wind Unit ε a δ).symmL () x ((affineJet (oneMesh c) w).val () x) = 0 :=
        (wind_jets (δ := δ) hε.le a _ 0 x _ 0 0 0 0 ()).2.2.1
      change r * (w () x + δ * ((wind Unit ε a δ).skewL () x _ +
        ρ * (wind Unit ε a δ).symmL () x _)) = _
      rw [h2, h3]
      ring
    refine (congrArg (ω * ·) ((congrArg _ (funext h1)).trans (hm _ _ _))).trans ?_
    ring

/-- **The forms on the interval** for the functions `x` and `1`. -/
theorem spring_forms {ε r δ ρ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hr : 0 ≤ r)
    (h : (1 + ρ ^ 2) * δ * r ≤ 1) :
    let hd := isAdmissible_line hε hδ hr h
    let v := affineJet (oneMesh unitSeg) fun _ => idMap
    let w := affineJet (oneMesh unitSeg) fun _ => oneMap
    TransportData.skewForm volume hd v w = 1 / 4 ∧
      TransportData.form volume hd v v =
        ε + r / 3 + δ * (r + 3 / 2) * (3 / 2 + ρ * r) / 3 ∧
      loadForm (f := fun _ _ => 1) volume hd (fun _ => continuousOn_const) v =
        1 / 2 + δ * (3 / 2 + ρ * r) / 2 := by
  intro hd v w
  have hl (α β γ : ℝ) : simplexAverage unitSeg (fun x => α + β * x + γ * x ^ 2) =
      α + β / 2 + γ / 3 := by
    rw [average_unitSeg (by fun_prop), intervalIntegral.integral_add
      ((by fun_prop : Continuous fun t : ℝ => α + β * t).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun t : ℝ => γ * t ^ 2).intervalIntegrable _ _),
      intervalIntegral.integral_add (by simp)
      ((by fun_prop : Continuous fun t : ℝ => β * t).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id]
    norm_num [integral_pow]
    ring
  have hr (x : ℝ) : (spring Unit ℝ ε (1 / 2 + r) δ).reaction () x = r := (spring_line ε r δ 0 0 x).1
  have hv (x : ℝ) : (spring Unit ℝ ε (1 / 2 + r) δ).skewL () x (v.val () x) = 3 / 2 * x := by
    refine ((spring_line ε r δ (affineGrad idMap) x x).2).trans ?_
    rw [grad_line]
    simp
    ring
  have hw (x : ℝ) : (spring Unit ℝ ε (1 / 2 + r) δ).skewL () x (w.val () x) = 1 / 2 := by
    refine ((spring_line ε r δ (affineGrad oneMap) 1 x).2).trans ?_
    rw [grad_line]
    simp
  have hsv (x : ℝ) : (spring Unit ℝ ε (1 / 2 + r) δ).symmL () x (v.val () x) = r * x := by
    refine (TransportData.symmL_apply () x _).trans ?_
    rw [hr]
    exact zero_add _
  refine ⟨?_, ?_, ?_⟩
  · rw [skewForm_one, volume_unitSeg, one_mul, one_mul]
    have h1 (x : ℝ) :
        (spring Unit ℝ ε (1 / 2 + r) δ).skewL () x (v.val () x) * oneMap x =
          0 + 3 / 2 * x + 0 * x ^ 2 := by
      rw [hv]
      simp
    have h2 (x : ℝ) :
        idMap x * (spring Unit ℝ ε (1 / 2 + r) δ).skewL () x (w.val () x) =
          0 + 1 / 2 * x + 0 * x ^ 2 := by
      rw [hw]
      simp
      ring
    rw [funext h1, funext h2, hl, hl]
    norm_num
  · rw [TransportData.form_eq volume hd _ _ ⟨fun _ x => ε + 0 * x +
      (r + δ * (r + 3 / 2) * (3 / 2 + ρ * r)) * x ^ 2, fun _ => by fun_prop⟩ fun _ x _ => ?_]
    · refine (integral_one volume unitSeg _).trans ?_
      rw [volume_unitSeg, one_mul]
      refine (hl _ _ _).trans ?_
      ring
    · have h2 : affineGrad idMap = 1 := by
        rw [grad_line]
        simp
      have h1 : (spring Unit ℝ ε (1 / 2 + r) δ).skew () 1 x x = 3 / 2 * x := h2 ▸ hv x
      change _ = (spring Unit ℝ ε (1 / 2 + r) δ).integrand ρ () x (affineGrad idMap, x, 0)
        (affineGrad idMap, x, 0)
      simp only [TransportData.integrand, h2, h1, hr]
      simp
      ring
  · refine (integral_one volume unitSeg _).trans ?_
    rw [volume_unitSeg, one_mul]
    have h1 (x : ℝ) : loadL (spring Unit ℝ ε (1 / 2 + r) δ) ρ (fun _ _ => 1) () x (v.val () x) =
        0 + (1 + δ * (3 / 2 + ρ * r)) * x + 0 * x ^ 2 := by
      change 1 * (x + δ * ((spring Unit ℝ ε (1 / 2 + r) δ).skewL () x _ +
        ρ * (spring Unit ℝ ε (1 / 2 + r) δ).symmL () x _)) = _
      rw [hv, hsv]
      ring
    refine (congrArg _ (funext h1)).trans ((hl _ _ _).trans ?_)
    ring

end Operators

/-! ## The solution by hand on the interval `(0, 2)` -/

section Line

/-- The continuous functions, affine on the two intervals and zero in `0` and `2`. -/
theorem isP1Family_line {g : Bool → ℝ →ᵃ[ℝ] ℝ} :
    IsP1Family (twoMesh unitSeg) (twoBoundary unitSeg) g ↔
      ∃ s, ∀ K, g K = crAffine (twoMesh unitSeg K) (Pi.single 0 s) := by
  refine ⟨fun h => (isCRFamily_two unitSeg).1 h.isCRFamily, fun ⟨s, hs⟩ => ?_⟩
  have h1 (K : Bool) (x : ℝ) : g K x = (1 - (twoMesh unitSeg K).coord 0 x) * s := by
    rw [hs, crAffine_apply, sum_eq_single 0 (fun i _ hi => by simp [hi]) (by simp)]
    simp
  refine ⟨fun K L i j h x hx => ?_, fun K i h x hx => ?_⟩
  · by_cases hKL : K = L
    · rw [hKL]
    · obtain rfl := eq_zero_of_meshFace_eq unitSeg hKL h
      obtain rfl := eq_zero_of_meshFace_eq unitSeg (Ne.symm hKL) h.symm
      rw [h1, h1, coord_eq_zero_of_mem_meshFace hx, coord_eq_zero_of_mem_meshFace (h ▸ hx)]
  · have hi : i = 1 := by
      have h2 : i ≠ 0 := by
        rintro rfl
        obtain ⟨L, j, hj, h3⟩ := h
        by_cases hKL : K = L
        · subst hKL
          exact hj (eq_of_meshFace_eq unitSeg h3).symm
        · exact hj (eq_zero_of_meshFace_eq unitSeg (Ne.symm hKL) h3.symm)
      exact Fin.eq_one_of_ne_zero i h2
    subst hi
    have h3 := (twoMesh unitSeg K).sum_coord_apply_eq_one x
    rw [Fin.sum_univ_two, coord_eq_zero_of_mem_meshFace hx, add_zero] at h3
    rw [h1, h3, sub_self, zero_mul]

/-- The hat, for short. -/
noncomputable abbrev hat (s : ℝ) (K : Bool) : ℝ →ᵃ[ℝ] ℝ :=
  crAffine (twoMesh unitSeg K) (Pi.single 0 s)

theorem grad_hat (s : ℝ) : affineGrad (hat s false) = s ∧ affineGrad (hat s true) = -s := by
  rw [grad_line, grad_line, (hat_linear s 1).1, (hat_linear s 1).2, mul_one]
  exact ⟨rfl, rfl⟩

/-- **The method on two elements**, for two hats: it is the one of Galerkin with the viscosity
`ε + δ a ^ 2`. The transport does not appear, because of the symmetry. -/
theorem supg_hat (ε a δ ρ c s t : ℝ) : ∑ K, volume.real (convexHull ℝ (Set.range
    (twoMesh unitSeg K))) * simplexAverage (twoMesh unitSeg K) (fun x =>
      (wind Bool ε a δ).ε K * ⟪affineGrad (hat t K), affineGrad (hat s K)⟫_ℝ +
        (⟪(wind Bool ε a δ).β x, affineGrad (hat t K)⟫_ℝ + (wind Bool ε a δ).σ K x * hat t K x - c)
          * (hat s K x + (wind Bool ε a δ).δ K * ((wind Bool ε a δ).skew K (affineGrad (hat s K))
            (hat s K x) x + ρ * ((wind Bool ε a δ).reaction K x * hat s K x)))) =
      (2 * (ε + δ * a ^ 2) * t - c) * s := by
  have h0 : (fun x => (wind Bool ε a δ).ε false * ⟪affineGrad (hat t false),
      affineGrad (hat s false)⟫_ℝ + (⟪(wind Bool ε a δ).β x, affineGrad (hat t false)⟫_ℝ +
        (wind Bool ε a δ).σ false x * hat t false x - c) * (hat s false x +
          (wind Bool ε a δ).δ false * ((wind Bool ε a δ).skew false (affineGrad (hat s false))
            (hat s false x) x + ρ * ((wind Bool ε a δ).reaction false x * hat s false x)))) =
      fun x => (ε * t * s + (a * t - c) * (δ * a * s)) + (a * t - c) * s * x := by
    ext x
    rw [(wind_values ε δ a _ x _ 0 false).2.2.1, (wind_values ε δ a 0 x 0 0 false).2.1,
      (grad_hat s).1, (grad_hat t).1, (hat_unitSeg s x).1]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  have h1 : (fun x => (wind Bool ε a δ).ε true * ⟪affineGrad (hat t true),
      affineGrad (hat s true)⟫_ℝ + (⟪(wind Bool ε a δ).β x, affineGrad (hat t true)⟫_ℝ +
        (wind Bool ε a δ).σ true x * hat t true x - c) * (hat s true x +
          (wind Bool ε a δ).δ true * ((wind Bool ε a δ).skew true (affineGrad (hat s true))
            (hat s true x) x + ρ * ((wind Bool ε a δ).reaction true x * hat s true x)))) =
      fun x => (ε * t * s + (a * t + c) * (δ * a * s) - 2 * (a * t + c) * s) +
        (a * t + c) * s * x := by
    ext x
    rw [(wind_values ε δ a _ x _ 0 true).2.2.1, (wind_values ε δ a 0 x 0 0 true).2.1,
      (grad_hat s).2, (grad_hat t).2, (hat_unitSeg s x).2]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  rw [Fintype.sum_bool, volume_two, volume_two, h0, h1, (average_line _ _).1, (average_line _ _).2]
  ring

/-- **The discrete solution**: the value in the middle is `c / (2 (ε + δ a ^ 2))`. -/
theorem supg_line {ε a δ ρ c : ℝ} (h : ε + δ * a ^ 2 ≠ 0) {g : Bool → ℝ →ᵃ[ℝ] ℝ} :
    IsSUPGSolution volume (twoMesh unitSeg) (twoBoundary unitSeg) (wind Bool ε a δ) ρ
      (fun _ _ => c) g ↔ g = hat (c / (2 * (ε + δ * a ^ 2))) := by
  constructor
  · intro hg
    obtain ⟨t, ht⟩ := isP1Family_line.1 hg.mem
    obtain rfl : g = hat t := funext ht
    have h1 := (supg_hat ε a δ ρ c 1 t).symm.trans
      (hg.eq (hat 1) (isP1Family_line.2 ⟨1, fun _ => rfl⟩))
    have h2 : t = c / (2 * (ε + δ * a ^ 2)) := by
      rw [eq_div_iff (by simpa using h)]
      linarith
    rw [← h2]
  · rintro rfl
    refine ⟨isP1Family_line.2 ⟨_, fun _ => rfl⟩, fun w hw => ?_⟩
    obtain ⟨s, hs⟩ := isP1Family_line.1 hw
    obtain rfl : w = hat s := funext hs
    refine (supg_hat ε a δ ρ c s _).trans ?_
    rw [mul_div_cancel₀ _ (by simpa using h), sub_self, zero_mul]

/-- The energy and the norm of the method for the hat: the second one has the viscosity
`ε + δ a ^ 2`. -/
theorem energy_hat (ε a δ s : ℝ) :
    transportEnergy volume (twoMesh unitSeg) (wind Bool ε a δ) (fun K _ => affineGrad (hat s K))
        (fun K => hat s K) = 2 * ε * s ^ 2 ∧
      supgNormSq volume (twoMesh unitSeg) (wind Bool ε a δ) (fun K _ => affineGrad (hat s K))
        (fun K => hat s K) = 2 * (ε + δ * a ^ 2) * s ^ 2 := by
  have hc (K : Bool) (r : ℝ) : simplexAverage (twoMesh unitSeg K) (fun _ => r) = r :=
    simplexAverage_const _ r
  have h1 : transportEnergy volume (twoMesh unitSeg) (wind Bool ε a δ)
      (fun K _ => affineGrad (hat s K)) (fun K => hat s K) = 2 * ε * s ^ 2 := by
    simp only [transportEnergy, (wind_values ε δ a 0 _ 0 0 _).2.1, zero_mul, add_zero, hc,
      volume_two, Fintype.sum_bool, (grad_hat s).1, (grad_hat s).2, Real.norm_eq_abs, sq_abs]
    ring
  refine ⟨h1, ?_⟩
  rw [supgNormSq, h1]
  simp only [(wind_values ε δ a _ _ _ 0 _).2.2.1, hc, volume_two, Fintype.sum_bool, (grad_hat s).1,
    (grad_hat s).2, RCLike.inner_apply, conj_trivial]
  ring

/-- **Without stabilization** the solution explodes when the diffusion goes to zero, with the
parameter `h / (2 a)` it is at most `c / a`, the maximum slope of the characteristics. -/
theorem supg_bounded {ε a c : ℝ} (hε : 0 < ε) (ha : 0 < a) (hc : 0 ≤ c) :
    c / (2 * (ε + 1 / (2 * a) * a ^ 2)) ≤ c / a ∧
      c / (2 * (ε + 0 * a ^ 2)) = c / (2 * ε) := by
  constructor
  · refine div_le_div_of_nonneg_left hc ha ?_
    have h : 2 * (ε + 1 / (2 * a) * a ^ 2) = 2 * ε + a := by
      field_simp
    linarith
  · rw [zero_mul, add_zero]

/-- **Exact solution on the line**, from the two derivatives. -/
theorem isTransportSolution_line {𝒯 : Type*} {b : 𝒯 → AffineBasis (Fin 2) ℝ ℝ} {𝓑 : Set (Set ℝ)}
    {ε a δ c : ℝ} (hε : 0 < ε) {u u₁ u₂ : ℝ → ℝ} (h1 : ∀ x, HasDerivAt u (u₁ x) x)
    (h2 : ∀ x, HasDerivAt u₁ (u₂ x) x) (hu : Continuous u₂)
    (h0 : ∀ F ∈ 𝓑, ∀ x ∈ convexHull ℝ F, u x = 0) (h : ∀ x, -(ε * u₂ x) + a * u₁ x = c) :
    IsTransportSolution b 𝓑 (wind 𝒯 ε a δ) (fun _ _ => c) u (fun _ x => ε * u₁ x)
      (fun _ x => toMap (ε * u₂ x)) where
  eq_zero K i hi := h0 _ hi
  hasFDerivWithinAt K x _ := by
    refine ((h1 x).hasFDerivAt.congr_fderiv ?_).hasFDerivWithinAt
    ext
    simp [hε.ne']
  hasFDerivWithinAt_flux K x _ := ((h2 x).const_mul ε).hasFDerivAt.hasFDerivWithinAt
  continuousOn _ := (continuous_toMap (continuous_const.mul hu)).continuousOn
  normal _ _ _ _ _ _ _ := rfl
  eq K x _ := by
    rw [trace_toMap]
    simp only [smul_eq_mul, inv_mul_cancel_left₀ hε.ne', RCLike.inner_apply, conj_trivial, zero_mul,
      add_zero]
    linarith [h x]

/-- The solution of `-ε u'' + a u' = c` on `(0, 2)`, with a boundary layer in `2`. -/
noncomputable def layer (ε a c x : ℝ) : ℝ :=
  c / a * (x - 2 * (Real.exp (a * x / ε) - 1) / (Real.exp (2 * a / ε) - 1))

theorem isTransportSolution_layer {ε a : ℝ} (hε : 0 < ε) (ha : 0 < a) (δ c : ℝ) :
    ∃ q q', IsTransportSolution (twoMesh unitSeg) (twoBoundary unitSeg) (wind Bool ε a δ)
      (fun _ _ => c) (layer ε a c) q q' := by
  set E := Real.exp (2 * a / ε) - 1 with hE
  have hE0 : 0 < E := sub_pos.2 (Real.one_lt_exp_iff.2 (by positivity))
  have he (x : ℝ) : HasDerivAt (fun x => Real.exp (a * x / ε)) (Real.exp (a * x / ε) * (a / ε)) x :=
    ((((hasDerivAt_id x).const_mul a).div_const ε).exp).congr_deriv (by simp)
  refine ⟨_, _, isTransportSolution_line hε
    (u₁ := fun x => c / a * (1 - 2 * (Real.exp (a * x / ε) * (a / ε)) / E))
    (u₂ := fun x => c / a * (-(2 * (Real.exp (a * x / ε) * (a / ε) * (a / ε)) / E)))
    (fun x => ?_) (fun x => ?_) (by fun_prop) (fun F hF x hx => ?_) fun x => ?_⟩
  · exact ((hasDerivAt_id x).sub ((((he x).sub_const 1).const_mul 2).div_const E)).const_mul (c / a)
  · exact ((((((he x).mul_const (a / ε)).const_mul 2).div_const E).const_sub 1)).const_mul (c / a)
  · rcases mul_eq_zero.1 (zero_on_twoBoundary F hF x hx) with h | h
    · rw [h]
      simp [layer]
    · rw [show x = 2 by linarith, layer, mul_comm a 2, ← hE, mul_div_cancel_right₀ _ hE0.ne',
        sub_self, mul_zero]
  · field_simp
    ring

/-- **The parameter of the exponential fitting gives the exact value in the node**, for every Péclet
number `a / (2 ε)`. -/
theorem supg_exact {ε a δ ρ c : ℝ} (hε : 0 < ε) (ha : 0 < a)
    (hδ : ε + δ * a ^ 2 = fittedViscosity ε a 1) {g : Bool → ℝ →ᵃ[ℝ] ℝ}
    (hg : IsSUPGSolution volume (twoMesh unitSeg) (twoBoundary unitSeg) (wind Bool ε a δ) ρ
      (fun _ _ => c) g) (K : Bool) : g K 1 = layer ε a c 1 := by
  have hX : 1 < Real.exp (a / ε) := Real.one_lt_exp_iff.2 (by positivity)
  have h1 : Real.exp (2 * a / ε) = Real.exp (a / ε) ^ 2 := by
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have h2 : g K 1 = c / (2 * fittedViscosity ε a 1) := by
    have h3 : ε + δ * a ^ 2 ≠ 0 := by
      have h4 : 0 < 1 - Real.exp (-(a * 1 / ε)) :=
        sub_pos.2 (Real.exp_lt_one_iff.2 (neg_lt_zero.2 (by positivity)))
      rw [hδ, fittedViscosity]
      positivity
    rw [(supg_line h3).1 hg, ← hδ]
    cases K
    · rw [(hat_unitSeg _ _).1, mul_one]
    · rw [(hat_unitSeg _ _).2]
      norm_num
  rw [h2, fittedViscosity, layer, mul_one, h1, Real.exp_neg]
  set X := Real.exp (a / ε)
  have h3 : X ^ 2 - 1 = (X - 1) * (X + 1) := by ring
  have h4 : X - 1 ≠ 0 := (sub_pos.2 hX).ne'
  have h5 : X + 1 ≠ 0 := by positivity
  have h6 : X ≠ 0 := by positivity
  rw [h3]
  have h7 : 1 - X⁻¹ = (X - 1) / X := by field_simp
  have h8 : 1 + X⁻¹ = (X + 1) / X := by field_simp
  rw [h7, h8]
  field_simp
  ring

/-- **The error is orthogonal** to the hat, for the exact solution with the layer. -/
theorem supg_orthogonal {ε a δ ρ c : ℝ} (hε : 0 < ε) (ha : 0 < a) (hδ : 0 < δ) (s : ℝ) :
    ∃ q q', ∃ hu : IsTransportSolution (twoMesh unitSeg) (twoBoundary unitSeg) (wind Bool ε a δ)
      (fun _ _ => c) (layer ε a c) q q', TransportData.form volume
        (isAdmissible_wind hε hδ a ρ) (hu.jet - affineJet (twoMesh unitSeg)
          (hat (c / (2 * (ε + δ * a ^ 2))))) (affineJet (twoMesh unitSeg) (hat s)) = 0 := by
  obtain ⟨q, q', hu⟩ := isTransportSolution_layer hε ha δ c
  exact ⟨q, q', hu, ((supg_line (by positivity)).2 rfl).orthogonality _
    (isConformingMesh_twoMesh unitSeg) hu (isP1Family_line.2 ⟨s, fun _ => rfl⟩)⟩

end Line

/-! ## Any dimension -/

section Meshes

variable {n : ℕ} {𝒯 V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V} {𝓑 : Set (Set V)} {u : V → ℝ}

/-- The representation of Riesz, linear because the field is real. -/
noncomputable def riesz (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : (V →L[ℝ] ℝ) →L[ℝ] V :=
  LinearMap.toContinuousLinearMap
    { toFun := (InnerProductSpace.toDual ℝ V).symm
      map_add' := map_add _
      map_smul' := fun r ℓ => by rw [map_smulₛₗ]; rfl }

/-- The derivative of the gradient. -/
noncomputable def hess (u : V → ℝ) (x : V) : V →L[ℝ] V := riesz V ∘L fderiv ℝ (fderiv ℝ u) x

theorem hasFDerivAt_gradient (hu : ContDiff ℝ 2 u) (x : V) :
    HasFDerivAt (gradient u) (hess u x) x :=
  (riesz V).hasFDerivAt.comp x ((hu.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
    x).hasFDerivAt

theorem continuous_hess (hu : ContDiff ℝ 2 u) : Continuous (hess u) :=
  continuous_const.clm_comp ((hu.fderiv_right (m := 1) le_rfl).continuous_fderiv one_ne_zero)

/-- The right hand side for which `u` is the solution. -/
noncomputable def force (d : TransportData 𝒯 V) (u : V → ℝ) (K : 𝒯) (x : V) : ℝ :=
  d.operator K (gradient u x) (u x) (-LinearMap.trace ℝ V (d.ε K • hess u x)) x

/-- **Every function of class `C²`** that is zero on the boundary is a solution. -/
theorem isTransportSolution_smooth (d : TransportData 𝒯 V) {ε : ℝ} (hε : 0 < ε)
    (hd : ∀ K, d.ε K = ε) (hu : ContDiff ℝ 2 u) (h0 : ∀ F ∈ 𝓑, ∀ x ∈ convexHull ℝ F, u x = 0) :
    IsTransportSolution b 𝓑 d (force d u) u (fun K x => d.ε K • gradient u x)
      (fun K x => d.ε K • hess u x) where
  eq_zero K i hi := h0 _ hi
  hasFDerivWithinAt K x _ := by
    refine ((hu.differentiable two_ne_zero x).hasFDerivAt.congr_fderiv ?_).hasFDerivWithinAt
    rw [hd, map_smul, inv_smul_smul₀ hε.ne']
    exact ((InnerProductSpace.toDual ℝ V).apply_symm_apply (fderiv ℝ u x)).symm
  hasFDerivWithinAt_flux K x _ := ((hasFDerivAt_gradient hu x).const_smul _).hasFDerivWithinAt
  continuousOn K := ((continuous_hess hu).const_smul (d.ε K)).continuousOn
  normal K L i j _ x _ := by rw [hd, hd]
  eq K x _ := by
    rw [force, TransportData.operator, hd, inv_smul_smul₀ hε.ne']
    rfl

theorem continuous_force (d : TransportData 𝒯 V) (hβ : Continuous d.β)
    (hσ : ∀ K, Continuous (d.σ K)) (hu : ContDiff ℝ 2 u) (K : 𝒯) : Continuous (force d u K) := by
  have h : Continuous fun L : V →L[ℝ] V => LinearMap.trace ℝ V L :=
    ((LinearMap.trace ℝ V).comp (ContinuousLinearMap.coeLM ℝ)).continuous_of_finiteDimensional
  have h1 : Continuous (gradient u) :=
    continuous_iff_continuousAt.2 fun x => (hasFDerivAt_gradient hu x).continuousAt
  exact ((h.comp ((continuous_hess hu).const_smul (d.ε K))).neg.add (hβ.inner h1)).add
    ((hσ K).mul hu.continuous)

/-- The edges have a common bound, and the coordinates a shape constant. -/
theorem exists_shape [Finite 𝒯] (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) : ∃ h > 0, ∃ s : ℝ,
    (∀ K i j, ‖b K i - b K j‖ ≤ h) ∧ ∀ K v, h * ∑ i, |((b K).coord i).linear v| ≤ s * ‖v‖ := by
  have := Fintype.ofFinite 𝒯
  obtain ⟨R, hR⟩ := exists_radius b
  have h0 (K : 𝒯) (i : Fin (n + 2)) : ‖b K i‖ ≤ R := by simpa using hR K i
  set L : 𝒯 → Fin (n + 2) → V →L[ℝ] ℝ := fun K i =>
    ((b K).coord i).linear.toContinuousLinearMap
  refine ⟨2 * |R| + 1, by positivity, (2 * |R| + 1) * ∑ K, ∑ i, ‖L K i‖, fun K i j => ?_,
    fun K v => ?_⟩
  · have h1 := norm_sub_le (b K i) (b K j)
    have h2 := h0 K i
    have h3 := h0 K j
    have h4 := le_abs_self R
    linarith
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ∑ i, |((b K).coord i).linear v| ≤ ∑ i, ‖L K i‖ * ‖v‖ :=
          sum_le_sum fun i _ => (L K i).le_opNorm v
      _ = (∑ i, ‖L K i‖) * ‖v‖ := (sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (single_le_sum (f := fun K => ∑ i, ‖L K i‖)
          (fun K _ => sum_nonneg fun i _ => norm_nonneg _) (mem_univ K)) (norm_nonneg v)

/-- A bound of the second derivatives on the simplices. -/
theorem exists_bound_hess (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) (hu : ContDiff ℝ 2 u) :
    ∃ M : 𝒯 → ℝ, ∀ K, ∀ x ∈ convexHull ℝ (Set.range (b K)), ‖hess u x‖ ≤ M K := by
  have h (K : 𝒯) := ((Set.finite_range (b K)).isCompact_convexHull (𝕜 := ℝ))
    |>.exists_bound_of_continuousOn (continuous_hess hu).continuousOn
  choose M hM using h
  exact ⟨M, hM⟩

variable [Fintype 𝒯] [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]

/-- **The estimate does not depend on the diffusion**: for a constant velocity, when the Péclet
number is at least one, there is one discrete solution and its error has a bound that is the same
for every `ε`. -/
theorem IsFixture.supg_robust (hb : IsFixture b 𝓑) (hu : ContDiff ℝ 2 u)
    (h0 : ∀ F ∈ 𝓑, ∀ x ∈ convexHull ℝ F, u x = 0) {a : V} (ha : a ≠ 0) (ρ : ℝ) :
    ∃ h > 0, ∃ C : ℝ, ∀ ε > 0, 2 * ε ≤ ‖a‖ * h →
      let d := wind 𝒯 ε a (h / (2 * ‖a‖))
      (∃! g, IsSUPGSolution μ b 𝓑 d ρ (force d u) g) ∧
        ∀ g, IsSUPGSolution μ b 𝓑 d ρ (force d u) g →
          supgNormSq μ b d (fun K x => gradient u x - affineGrad (g K)) (fun K x => u x - g K x) ≤
            C := by
  obtain ⟨h, hh, s, hE, hs⟩ := exists_shape b
  obtain ⟨M, hM⟩ := exists_bound_hess b hu
  have ha' : 0 < ‖a‖ := norm_pos_iff.2 ha
  refine ⟨h, hh, ∑ K, μ.real (convexHull ℝ (Set.range (b K))) * ((5 / 2 * s ^ 2 + 6 +
    5 / 8 * (1 + ρ ^ 2) * (2 * (n + 1) + 2 * s + 1) ^ 2) * (M K ^ 2 * ‖a‖ * h ^ 3)),
    fun ε hε hP => ⟨?_, fun g hg => ?_⟩⟩
  · exact existsUnique_supg (isAdmissible_wind hε (by positivity) a ρ) hb.conforming
      (fun K => (continuous_force _ continuous_const (fun _ => continuous_const) hu K).continuousOn)
      hb.reachable
  · have hd : (wind 𝒯 ε a (h / (2 * ‖a‖))).IsAdmissible b ρ :=
      isAdmissible_wind hε (by positivity) a ρ
    have h1 := supg_error_advection hd hb.conforming
      (isTransportSolution_smooth _ hε (fun _ => rfl) hu h0) hg (M := M) (h := fun _ => h)
      (s := fun _ => s) (B := fun _ => ‖a‖) (C := fun _ => 0) hE hs
      (fun K x hx => by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
        exact mul_le_mul_of_nonneg_left (hM K x hx) hε.le)
      (fun _ _ _ => le_rfl) (fun _ _ _ => by simp) (fun _ => rfl) (fun _ => hP)
      (fun _ => by simp)
    simp only [inv_smul_smul₀ hε.ne'] at h1
    exact h1

/-- **The velocity `x` with a reaction**: every diffusion and every small parameter. -/
theorem IsFixture.supg_spring (hb : IsFixture b 𝓑) (hu : ContDiff ℝ 2 u) {ε s δ ρ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ)
    (hs : (Module.finrank ℝ V / 2 : ℝ) ≤ s)
    (h : (1 + ρ ^ 2) * δ * (s - Module.finrank ℝ V / 2) ≤ 1) :
    ∃! g, IsSUPGSolution μ b 𝓑 (spring 𝒯 V ε s δ) ρ (force (spring 𝒯 V ε s δ) u) g :=
  existsUnique_supg (isAdmissible_spring hε hδ hs h) hb.conforming (fun K =>
    (continuous_force _ continuous_id (fun _ => continuous_const) hu K).continuousOn) hb.reachable

variable (c : AffineBasis (Fin (n + 2)) ℝ V)

omit [MeasurableSpace V] [BorelSpace V] [Fintype 𝒯] [FiniteDimensional ℝ V] in
theorem bubble_zero_on (F : Set V) (hF : F ∈ oneBoundary c) :
    ∀ x ∈ convexHull ℝ F, NumericalAnalysis.bubble c x = 0 := by
  obtain ⟨i, rfl⟩ := hF
  exact fun x hx => NumericalAnalysis.bubble_eq_zero
    (coord_eq_zero_of_mem_meshFace (b := oneMesh c) (K := ()) hx)

omit [MeasurableSpace V] [BorelSpace V] [Fintype 𝒯] [FiniteDimensional ℝ V] in
theorem twoBubble_zero_on (F : Set V) (hF : F ∈ twoBoundary c) :
    ∀ x ∈ convexHull ℝ F, twoBubble c x = 0 := by
  obtain ⟨K, i, hi, rfl⟩ := hF
  refine fun x hx => prod_eq_zero (mem_erase.2 ⟨hi, mem_univ i⟩) ?_
  have h := coord_eq_zero_of_mem_meshFace hx
  cases K
  · rw [show c.coord i x = 0 from h, zero_mul]
  · rw [show (mirror c).coord i x = 0 from h, mul_zero]

/-- The product of the coordinates of one simplex. -/
noncomputable abbrev oneBubble (c : AffineBasis (Fin (n + 2)) ℝ V) : V → ℝ :=
  NumericalAnalysis.bubble c

/-- **One simplex**, with the bubble as solution: the discrete one is zero, and the norm of the
bubble does not depend on the diffusion. -/
theorem supg_robust_one {a : V} (ha : a ≠ 0) (ρ : ℝ) : ∃ h > 0, ∃ C : ℝ, ∀ ε > 0, 2 * ε ≤ ‖a‖ * h →
    let d := wind Unit ε a (h / (2 * ‖a‖))
    (∃! g, IsSUPGSolution μ (oneMesh c) (oneBoundary c) d ρ (force d (oneBubble c)) g) ∧
      ∀ g, IsSUPGSolution μ (oneMesh c) (oneBoundary c) d ρ (force d (oneBubble c)) g →
        supgNormSq μ (oneMesh c) d (fun K x => gradient (oneBubble c) x - affineGrad (g K))
          (fun K x => oneBubble c x - g K x) ≤ C :=
  (isFixture_oneMesh c).supg_robust μ (contDiff_bubble' c) (bubble_zero_on c) ha ρ

/-- **Two simplices**, for the methods of Galerkin least squares and of Douglas and Wang too. -/
theorem supg_robust_two {a : V} (ha : a ≠ 0) (ρ : ℝ) : ∃ h > 0, ∃ C : ℝ, ∀ ε > 0, 2 * ε ≤ ‖a‖ * h →
    let d := wind Bool ε a (h / (2 * ‖a‖))
    (∃! g, IsSUPGSolution μ (twoMesh c) (twoBoundary c) d ρ (force d (twoBubble c)) g) ∧
      ∀ g, IsSUPGSolution μ (twoMesh c) (twoBoundary c) d ρ (force d (twoBubble c)) g →
        supgNormSq μ (twoMesh c) d (fun K x => gradient (twoBubble c) x - affineGrad (g K))
          (fun K x => twoBubble c x - g K x) ≤ C :=
  (isFixture_twoMesh c).supg_robust μ (contDiff_twoBubble c) (twoBubble_zero_on c) ha ρ

/-- **The velocity `x`** on two simplices, with the smallest reaction that is admissible: there the
symmetric part is zero and every parameter is admissible. -/
theorem supg_spring_two {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (ρ : ℝ) :
    let d := spring Bool V ε (Module.finrank ℝ V / 2) δ
    ∃! g, IsSUPGSolution μ (twoMesh c) (twoBoundary c) d ρ (force d (twoBubble c)) g :=
  (isFixture_twoMesh c).supg_spring μ (contDiff_twoBubble c) hε hδ le_rfl
    (by simp)

/-- On the interval `(0, 2)` with an explicit right hand side and a reaction. -/
theorem supg_spring_line {ε : ℝ} (hε : 0 < ε) : ∃! g, IsSUPGSolution volume (twoMesh unitSeg)
    (twoBoundary unitSeg) (spring Bool ℝ ε 1 1) 1 (fun _ x => x ^ 2) g :=
  existsUnique_supg (isAdmissible_spring hε one_pos (by norm_num) (by norm_num))
    (isConformingMesh_twoMesh unitSeg) (fun _ => by fun_prop) (reachable_twoMesh unitSeg)

end Meshes

end NumericalAnalysis.Test
