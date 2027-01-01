/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FiniteElement.BrezziPitkaranta
public import NumericalAnalysis.FiniteElement.ElasticityError

/-!
# Nearly incompressible elasticity: displacement and pressure

With the pressure `p = -l div u` as an unknown, the discrete spaces that are stable for the Stokes
problem give error estimates where no constant grows with `l`. The stabilization with the
gradients of the pressures is allowed, with weights `δ` that can be zero.

## Main definitions

* `IsElasticMixedFEM`: the discrete problem for displacement and pressure.

## Main results

* `elastic_mixed_fem_error`: errors of the displacement and of the pressure, robust in `l`.
* `elastic_mixed_fem_interp`: first order of convergence, robust in `l`.
* `existsUnique_elasticMixedFEM`: existence and uniqueness.
-/

@[expose] public section

open Finset MeasureTheory
open scoped InnerProductSpace

namespace NumericalAnalysis

variable {n : ℕ} {𝒯 κ V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Fintype κ] [Fintype 𝒯] [MeasurableSpace V] (μ : Measure V)

/-- **The discrete problem** in the displacements `𝓥` and the pressures `𝓠`, with a stabilization of
weights `δ`. -/
structure IsElasticMixedFEM (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) (o : OrthonormalBasis κ ℝ V)
    (G l : ℝ) (δ : 𝒯 → ℝ) (f : 𝒯 → V → V) (𝓥 : Submodule ℝ (𝒯 → V → V))
    (𝓠 : Submodule ℝ (𝒯 → V →ᵃ[ℝ] ℝ)) (v : 𝒯 → V → V) (q : 𝒯 → V →ᵃ[ℝ] ℝ) : Prop where
  displacement_mem : v ∈ 𝓥
  pressure_mem : q ∈ 𝓠
  momentum : ∀ w ∈ 𝓥, ∑ K, μ.real (convexHull ℝ (Set.range (b K))) * simplexAverage (b K)
    (fun x => 2 * G * frob o (symPart (fderiv ℝ (v K) x)) (symPart (fderiv ℝ (w K) x)) -
      q K x * LinearMap.trace ℝ V (fderiv ℝ (w K) x) - ⟪f K x, w K x⟫_ℝ) = 0
  mass : ∀ r ∈ 𝓠, ∑ K, μ.real (convexHull ℝ (Set.range (b K))) * simplexAverage (b K)
    (fun x => r K x * LinearMap.trace ℝ V (fderiv ℝ (v K) x) + l⁻¹ * (q K x * r K x) +
      δ K * ⟪affineGrad (q K), affineGrad (r K)⟫_ℝ) = 0

variable {μ} {b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V} {o : OrthonormalBasis κ ℝ V}
  {G l C₁ C₂ : ℝ} {δ : 𝒯 → ℝ} {𝓓 𝓝 : Set (Set V)} {f : 𝒯 → V → V} {u : V → V}
  {u' : 𝒯 → V → V →L[ℝ] V} {s : κ → 𝒯 → V → V} {s' : κ → 𝒯 → V → V →L[ℝ] V}
  {𝓥 : Submodule ℝ (𝒯 → V → V)} {𝓠 : Submodule ℝ (𝒯 → V →ᵃ[ℝ] ℝ)} {v w : 𝒯 → V → V}
  {q r : 𝒯 → V →ᵃ[ℝ] ℝ}

/-- The pressure `-l div u` of the exact solution, with zero in the place of its gradient, which the
method does not use. -/
noncomputable def IsElasticSolution.jet (hu : IsElasticSolution b 𝓓 𝓝 o G l f u u' s s') :
    brokenContinuous b (ℝ × V) :=
  ⟨fun K x => (-l * LinearMap.trace ℝ V (u' K x), 0), fun K =>
    (continuousOn_const.mul ((traceL V).continuous.comp_continuousOn
      (hu.displacement.continuousOn K))).prodMk continuousOn_const⟩

/-- **The equation of the error** for the displacement. -/
theorem IsElasticMixedFEM.momentum_error [BorelSpace V] [μ.IsAddHaarMeasure]
    (hu : IsElasticSolution b 𝓓 𝓝 o G l f u u' s s') (hb : IsConformingMesh b (𝓓 ∪ 𝓝))
    (hh : IsElasticMixedFEM μ b o G l δ f 𝓥 𝓠 v q) (hv : IsVelocity b 𝓓 v)
    (hw : IsVelocity b 𝓓 w) (hw' : w ∈ 𝓥) :
    2 * G * ⟪strainOp μ b o (hu.grad - hv.grad), strainOp μ b o hw.grad⟫_ℝ =
      ⟪pressureOp μ b (hu.jet - pressureJet b q), divOp μ b hw.grad⟫_ℝ := by
  let φ : brokenContinuous b ℝ := ⟨fun K x => ⟪f K x, w K x⟫_ℝ, fun K =>
    (hu.equilibrium.continuousOn_force K).inner (𝕜 := ℝ) (hw.contDiff K).continuous.continuousOn⟩
  let ψ : brokenContinuous b (V →L[ℝ] V) → brokenContinuous b (ℝ × V) → brokenContinuous b ℝ :=
    fun A p => (2 * G) • BrokenL2.pointwiseInner (strainOp μ b o A) (strainOp μ b o hw.grad) -
      BrokenL2.pointwiseInner (pressureOp μ b p) (divOp μ b hw.grad)
  have h0 : ∀ A p K x, (ψ A p - φ).val K x =
      2 * G * frob o (symPart (A.val K x)) (symPart (fderiv ℝ (w K) x)) -
        (p.val K x).1 * LinearMap.trace ℝ V (fderiv ℝ (w K) x) - ⟪f K x, w K x⟫_ℝ :=
    fun A p K x => by
      rw [← inner_strain, mul_comm (p.val K x).1]
      rfl
  have h1 : BrokenL2.integral μ (ψ hu.grad hu.jet - φ) = 0 := by
    rw [← hu.weak (μ := μ) hb hw]
    refine sum_congr rfl fun K _ => congrArg _
      (simplexAverage_congr fun x _ => (h0 _ _ K x).trans ?_)
    change _ - (-l * LinearMap.trace ℝ V (u' K x)) * _ - _ = _
    change 2 * G * frob o (symPart (u' K x)) _ - _ - _ = _
    ring
  have h2 : BrokenL2.integral μ (ψ hv.grad (pressureJet b q) - φ) = 0 := by
    rw [← hh.momentum w hw']
    exact sum_congr rfl fun K _ => congrArg _ (simplexAverage_congr fun x _ => h0 _ _ K x)
  have h3 : ∀ A p, BrokenL2.integral μ (ψ A p) =
      2 * G * ⟪strainOp μ b o A, strainOp μ b o hw.grad⟫_ℝ -
        ⟪pressureOp μ b p, divOp μ b hw.grad⟫_ℝ := fun A p => by
    rw [map_sub, map_smul]
    rfl
  rw [map_sub, h3, sub_eq_zero] at h1 h2
  rw [map_sub, map_sub, inner_sub_left, inner_sub_left]
  linarith

/-- **The equation of the error** for the pressure. -/
theorem IsElasticMixedFEM.mass_error (hl : 0 < l) (hδ : ∀ K, 0 ≤ δ K)
    (hu : IsElasticSolution b 𝓓 𝓝 o G l f u u' s s')
    (hh : IsElasticMixedFEM μ b o G l δ f 𝓥 𝓠 v q) (hv : IsVelocity b 𝓓 v) (hr : r ∈ 𝓠) :
    ⟪pressureOp μ b (pressureJet b r), divOp μ b (hu.grad - hv.grad)⟫_ℝ +
        l⁻¹ * ⟪pressureOp μ b (hu.jet - pressureJet b q), pressureOp μ b (pressureJet b r)⟫_ℝ =
      ⟪stabilizationOp μ b δ (pressureJet b q), stabilizationOp μ b δ (pressureJet b r)⟫_ℝ := by
  let ψ : brokenContinuous b ℝ := ⟨_, fun K =>
    (((r K).continuous_of_finiteDimensional.continuousOn.fun_mul
      ((traceL V).continuous.comp_continuousOn (hv.grad.property K))).fun_add
        (((q K).continuous_of_finiteDimensional.continuousOn.fun_mul
          (r K).continuous_of_finiteDimensional.continuousOn).const_mul l⁻¹)).fun_add
            (continuousOn_const (c := δ K * ⟪affineGrad (q K), affineGrad (r K)⟫_ℝ))⟩
  have h1 : BrokenL2.integral μ ψ = 0 := hh.mass r hr
  rw [← sub_eq_zero, BrokenL2.inner_eq_integral, BrokenL2.inner_eq_integral,
    BrokenL2.inner_eq_integral, ← smul_eq_mul, ← map_smul, ← map_add, ← map_sub,
    BrokenL2.integral_congr (g := -ψ) fun K x _ => ?_, map_neg, h1, neg_zero]
  change LinearMap.trace ℝ V (u' K x - fderiv ℝ (v K) x : V →L[ℝ] V) * r K x +
      l⁻¹ * (r K x * (-l * LinearMap.trace ℝ V (u' K x) - q K x)) -
        ⟪√(δ K) • affineGrad (q K), √(δ K) • affineGrad (r K)⟫_ℝ =
    -(r K x * LinearMap.trace ℝ V (fderiv ℝ (v K) x) + l⁻¹ * (q K x * r K x) +
      δ K * ⟪affineGrad (q K), affineGrad (r K)⟫_ℝ)
  rw [ContinuousLinearMap.toLinearMap_sub, map_sub, real_inner_smul_left, real_inner_smul_right,
    ← mul_assoc (√(δ K)), Real.mul_self_sqrt (hδ K)]
  field_simp
  ring

/-- **Errors robust in `l`**, for every pair that is weakly stable for the Stokes problem with
viscosity `2 G`, against every discrete displacement `w` and pressure `r`. The only term with `l` is
`1 / √l`, which is bounded for `l` away from zero. -/
theorem elastic_mixed_fem_error [BorelSpace V] [μ.IsAddHaarMeasure] (hG : 0 < G) (hl : 0 < l)
    (hδ : ∀ K, 0 ≤ δ K) (hb : IsConformingMesh b (𝓓 ∪ 𝓝))
    (hu : IsElasticSolution b 𝓓 𝓝 o G l f u u' s s') (h𝓥 : ∀ v ∈ 𝓥, IsVelocity b 𝓓 v)
    (hst : IsWeaklyStable μ b o (2 * G) δ 𝓥 𝓠 C₁ C₂)
    (hh : IsElasticMixedFEM μ b o G l δ f 𝓥 𝓠 v q) (hw : w ∈ 𝓥) (hr : r ∈ 𝓠) :
    let Eu := √(2 * G) * strainNorm μ b o fun K x => u' K x - fderiv ℝ (w K) x
    let Ep := meshNorm μ b fun K x => -l * LinearMap.trace ℝ V (u' K x) - r K x
    let c := √(Fintype.card κ) / √(2 * G)
    let B := (1 + c * (C₁ + C₂)) * Eu + (c + 1 / √l) * Ep +
      brokenNorm μ b δ fun K _ => ‖affineGrad (r K)‖
    √(2 * G) * strainNorm μ b o (fun K x => u' K x - fderiv ℝ (v K) x) ≤ 9 / 4 * B ∧
      meshNorm μ b (fun K x => -l * LinearMap.trace ℝ V (u' K x) - q K x) ≤
        Ep + (C₂ + 5 / 4 * (C₁ + C₂)) * B := by
  have hv := h𝓥 v hh.displacement_mem
  have hw' := h𝓥 w hw
  have hwv := 𝓥.sub_mem hw hh.displacement_mem
  have hrq := 𝓠.sub_mem hr hh.pressure_mem
  have hwv' := h𝓥 _ hwv
  obtain ⟨z, hz, h1, h2⟩ := hst.exists_velocity _ hrq
  have hz' := h𝓥 z hz
  have h3 := elastic_mixed_error (E := strainOp μ b o) (D := divOp μ b) (P := pressureOp μ b)
    (S := stabilizationOp μ b δ) (u := hu.grad) (w := hw'.grad) (uh := hv.grad) (v := hz'.grad)
    (p := hu.jet) (r := pressureJet b r) (ph := pressureJet b q) hG hl (Real.sqrt_nonneg _)
    hst.left_nonneg hst.right_nonneg (norm_divOp_le_strain _) (norm_divOp_le_strain _)
    (norm_divOp_le_strain _)
    (Subtype.ext (funext fun K => funext fun x => smul_zero _))
    (by rw [hv.grad_sub hw' hwv']; exact hh.momentum_error hu hb hv hwv' hwv)
    (hh.momentum_error hu hb hv hz' hz)
    (by rw [pressureJet_sub]; exact hh.mass_error hl hδ hu hv hrq)
    (by
      rw [pressureJet_sub, norm_pressureOp, norm_stabilizationOp hδ]
      refine h1.trans_eq (congrArg (· + _) (sum_congr rfl fun K _ => congrArg _
        (simplexAverage_congr fun x _ => mul_comm _ _))))
    (by
      rw [pressureJet_sub, norm_strainOp, norm_pressureOp]
      exact (mul_le_mul_of_nonneg_left (strainNorm_le _) (Real.sqrt_nonneg _)).trans h2)
  rw [norm_strainOp, norm_strainOp, norm_pressureOp, norm_pressureOp, norm_stabilizationOp hδ] at h3
  exact h3

omit [FiniteDimensional ℝ V] in
/-- The norm depends only on the values on the mesh. -/
theorem meshNorm_congr {g g' : 𝒯 → V → ℝ}
    (h : ∀ K, ∀ x ∈ convexHull ℝ (Set.range (b K)), g K x = g' K x) :
    meshNorm μ b g = meshNorm μ b g' :=
  congrArg Real.sqrt (sum_congr rfl fun K _ => by
    rw [simplexAverage_congr fun x hx => congrArg (· ^ 2) (h K x hx)])

/-- **First order of convergence, robust in `l`**, for the problem with `u = 0` on the whole
boundary and continuous affine pressures of average zero: `M K` is a Lipschitz constant of the
derivative of `u`, `R K` of the pressure `p = -l div u`, `t` is the shape constant of the mesh and
`2 G δ_K ≤ α h_K²`. The displacements are any space that is weakly stable and contains the affine
interpolant of `u`. The only factor with `l` is `√(2 G / l)`. -/
theorem elastic_mixed_fem_interp [BorelSpace V] [μ.IsAddHaarMeasure] (hG : 0 < G) (hl : 0 < l)
    (hδ : ∀ K, 0 ≤ δ K) {α t : ℝ} {h M R : 𝒯 → ℝ} {p : V → ℝ} (hα : 0 ≤ α)
    (hδα : ∀ K, 2 * G * δ K ≤ α * h K ^ 2) (hb : IsConformingMesh b 𝓓)
    (hu : IsElasticSolution b 𝓓 ∅ o G l f u u' s s') (h𝓥 : ∀ v ∈ 𝓥, IsVelocity b 𝓓 v)
    (h𝓥' : ∀ v ∈ 𝓥, ∀ K, ContDiff ℝ 2 (v K)) {A₁ A₂ : ℝ}
    (hst : IsWeaklyStable μ b o (2 * G) δ 𝓥 (p1Pressure μ b) (√(2 * G) * A₁) (√(2 * G) * A₂))
    (hh : IsElasticMixedFEM μ b o G l δ f 𝓥 (p1Pressure μ b) v q)
    (huI : (fun K => ⇑(vertexAffine (b K) fun i => u (b K i))) ∈ 𝓥) (hM : ∀ K, 0 ≤ M K)
    (hML : ∀ K, ∀ x ∈ convexHull ℝ (Set.range (b K)), ∀ y ∈ convexHull ℝ (Set.range (b K)),
      ‖u' K y - u' K x‖ ≤ M K * ‖y - x‖) (hR : ∀ K, 0 ≤ R K)
    (hp : ∀ K, ∀ x ∈ convexHull ℝ (Set.range (b K)), p x = -l * LinearMap.trace ℝ V (u' K x))
    (hRL : ∀ K, ∀ x ∈ convexHull ℝ (Set.range (b K)), ∀ y ∈ convexHull ℝ (Set.range (b K)),
      |p y - p x| ≤ R K * ‖y - x‖) (hhK : ∀ K i j, ‖b K i - b K j‖ ≤ h K) (ht0 : 0 ≤ t)
    (ht : ∀ K v, h K * ∑ i, |((b K).coord i).linear v| ≤ t * ‖v‖) :
    let d : ℝ := Fintype.card κ
    let Eu := √d * t / 2 * √(∑ K, μ.real (convexHull ℝ (Set.range (b K))) * (M K * h K) ^ 2)
    let Ep := √(∑ K, μ.real (convexHull ℝ (Set.range (b K))) * (R K * h K) ^ 2)
    let B := (1 + √d * (A₁ + A₂)) * (2 * G * Eu) + (√d + √(2 * G / l) + √α * t) * Ep
    2 * G * strainNorm μ b o (fun K x => u' K x - fderiv ℝ (v K) x) ≤ 9 / 4 * B ∧
      2 * G * gradNorm μ b o (fun K x => u' K x - fderiv ℝ (v K) x) ≤
        (1 + √2) * (2 * G * Eu) + √2 * (9 / 4 * B) ∧
      meshNorm μ b (fun K x => p x - q K x) ≤ Ep + (A₂ + 5 / 4 * (A₁ + A₂)) * B := by
  intro d Eu Ep B
  have hG' : 0 < 2 * G := by positivity
  have hs := Real.mul_self_sqrt hG'.le
  have hs0 := Real.sqrt_pos.2 hG'
  have hl0 := Real.sqrt_pos.2 hl
  have hpc : ∀ K, ContinuousOn p (convexHull ℝ (Set.range (b K))) := fun K =>
    (continuousOn_const.mul ((traceL V).continuous.comp_continuousOn
      (hu.displacement.continuousOn K))).congr (hp K)
  -- the average of the pressure
  have hp0 : ∑ K, μ.real (convexHull ℝ (Set.range (b K))) * simplexAverage (b K) p = 0 := by
    have h1 := sum_divergence_eq_zero μ hb hu.displacement.hasFDerivWithinAt
      hu.displacement.continuousOn (fun _ _ _ _ _ => rfl) fun K i hi =>
        (simplexAverage_congr fun x hx => by rw [hu.eq_zero _ hi x hx, map_zero]).trans
          (simplexAverage_const _ (0 : ℝ))
    rw [← mul_zero (-l), ← h1, mul_sum]
    refine sum_congr rfl fun K _ => ?_
    rw [mul_left_comm, ← smul_eq_mul (-l), ← simplexAverage_smul]
    exact congrArg _ (simplexAverage_congr (hp K))
  obtain ⟨m, hpI⟩ := exists_sub_const_mem_p1Pressure (μ := μ) (b := b) p
  have h1 := elastic_mixed_fem_error hG hl hδ (by rwa [Set.union_empty]) hu h𝓥 hst hh huI hpI
  have hC₁ := hst.left_nonneg
  have hC₂ := hst.right_nonneg
  have h0 := gradNorm_sub_interp_le (μ := μ) (o := o) hu.displacement hM hML hhK ht
  have h2 := (strainNorm_le (μ := μ) (o := o) (hu.grad - (h𝓥 _ huI).grad)).trans h0
  have h3 : meshNorm μ b (fun K x => -l * LinearMap.trace ℝ V (u' K x) -
      (vertexAffine (b K) (fun i => p (b K i)) - AffineMap.const ℝ V m) x) ≤ Ep := by
    have hc : ∀ K, ContinuousOn (fun x => (vertexAffine (b K) (fun i => p (b K i)) -
        AffineMap.const ℝ V m : V →ᵃ[ℝ] ℝ) x) (convexHull ℝ (Set.range (b K))) := fun K =>
      (AffineMap.continuous_of_finiteDimensional _).continuousOn
    rw [← meshNorm_congr fun K x hx => congrArg (· - _) (hp K x hx)]
    refine (meshNorm_le_sub_const (fun K => (hpc K).fun_sub (hc K)) ?_ m).trans ?_
    · simp only [fun K => simplexAverage_sub (hpc K) (hc K), mul_sub, sum_sub_distrib]
      rw [hp0, hpI.2, sub_zero]
    · refine (congrArg (meshNorm μ b) (funext fun K => funext fun x => ?_)).trans_le
        (meshNorm_sub_interp_le hpc hR hRL hhK)
      change p x - (vertexAffine (b K) (fun i => p (b K i)) x - m) - m = _
      ring
  have h4 := brokenNorm_grad_interp_le (μ := μ) hδ hG' hα hδα ht0 hR hRL hhK ht
  have h5 : ∀ K, affineGrad (vertexAffine (b K) (fun i => p (b K i)) - AffineMap.const ℝ V m) =
      affineGrad (vertexAffine (b K) fun i => p (b K i)) := fun K =>
    ext_inner_right ℝ fun v => by
      rw [inner_affineGrad, inner_affineGrad, AffineMap.sub_linear, AffineMap.const_linear,
        sub_zero]
  simp only [h5] at h1
  set c := √d / √(2 * G)
  have h6 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg (2 * G)))
    (by positivity : 0 ≤ 1 + c * (√(2 * G) * A₁ + √(2 * G) * A₂))
  have h7 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ c + 1 / √l)
  have h8 := add_le_add (add_le_add h6 h7) h4
  -- the constants
  set B₀ := (1 + c * (√(2 * G) * A₁ + √(2 * G) * A₂)) * (√(2 * G) * Eu) + (c + 1 / √l) * Ep +
    √(α / (2 * G)) * t * Ep
  have hB : √(2 * G) * B₀ = B := by
    have e1 : √(2 * G) * c = √d := mul_div_cancel₀ _ hs0.ne'
    have e2 : √(2 * G) * (1 / √l) = √(2 * G / l) := by
      rw [Real.sqrt_div hG'.le, mul_one_div]
    have e3 : √(2 * G) * √(α / (2 * G)) = √α := by
      rw [← Real.sqrt_mul hG'.le, mul_div_cancel₀ _ hG'.ne']
    simp only [B₀, B]
    linear_combination (1 + c * √(2 * G) * (A₁ + A₂)) * Eu * hs +
      ((A₁ + A₂) * (2 * G * Eu) + Ep) * e1 + Ep * e2 + t * Ep * e3
  have h9 : 2 * G * strainNorm μ b o (fun K x => u' K x - fderiv ℝ (v K) x) ≤ 9 / 4 * B := by
    have h10 := mul_le_mul_of_nonneg_left
      (h1.1.trans (mul_le_mul_of_nonneg_left h8 (by norm_num))) hs0.le
    rw [← mul_assoc, hs, mul_left_comm, hB] at h10
    exact h10
  refine ⟨h9, ?_, ?_⟩
  · have hwv := 𝓥.sub_mem huI hh.displacement_mem
    have h10 := gradNorm_error_of_korn (μ := μ) (o := o) hu.displacement (h𝓥 _ hh.displacement_mem)
      (h𝓥 _ huI) (h𝓥 _ hwv) (Real.sqrt_nonneg 2) (korn hb (h𝓥 _ hwv) (h𝓥' _ hwv))
    have h11 := mul_le_mul_of_nonneg_left h10 hG'.le
    have h12 := mul_le_mul_of_nonneg_left h0 (by positivity : 0 ≤ (1 + √2) * (2 * G))
    have h13 := mul_le_mul_of_nonneg_left h9 (Real.sqrt_nonneg 2)
    simp only [Eu, d]
    linarith
  · rw [meshNorm_congr fun K x hx => congrArg (· - q K x) (hp K x hx)]
    refine (h1.2.trans (add_le_add h3 (mul_le_mul_of_nonneg_left h8 (by positivity)))).trans_eq ?_
    rw [← hB]
    ring

/-- **Existence and uniqueness** of the discrete displacement and pressure, if only zero has zero
strain. The inf-sup condition is not necessary here, but it is for the estimates. -/
theorem existsUnique_elasticMixedFEM [FiniteDimensional ℝ 𝓥] [FiniteDimensional ℝ 𝓠] (hG : 0 < G)
    (hl : 0 < l) (hδ : ∀ K, 0 ≤ δ K) (h𝓥 : ∀ v ∈ 𝓥, IsVelocity b 𝓓 v)
    (hf : ∀ K, ContinuousOn (f K) (convexHull ℝ (Set.range (b K))))
    (hv0 : ∀ v ∈ 𝓥, strainNorm μ b o (fun K => fderiv ℝ (v K)) = 0 → v = 0)
    (hq0 : ∀ q ∈ 𝓠, meshNorm μ b (fun K => q K) = 0 → q = 0) :
    ∃! z : (𝒯 → V → V) × (𝒯 → V →ᵃ[ℝ] ℝ), IsElasticMixedFEM μ b o G l δ f 𝓥 𝓠 z.1 z.2 := by
  let J₁ := velocityGrad h𝓥
  let J₂ := pressureJetL b 𝓠
  let F := velocityLoad μ h𝓥 hf
  have h1 := existsUnique_elastic_mixed (E := strainOp μ b o ∘ₗ J₁) (D := divOp μ b ∘ₗ J₁)
    (P := pressureOp μ b ∘ₗ J₂) (S := stabilizationOp μ b δ ∘ₗ J₂) hG hl
    (fun v h => by
      rw [LinearMap.comp_apply, norm_strainOp] at h
      exact Subtype.ext (hv0 v v.property h))
    (fun q h => by
      rw [LinearMap.comp_apply, norm_pressureOp] at h
      exact Subtype.ext (hq0 q q.property h)) F 0
  have h2 : ∀ (v w : 𝓥) (q : 𝓠), ∑ K, μ.real (convexHull ℝ (Set.range (b K))) *
      simplexAverage (b K) (fun x => 2 * G * frob o (symPart (fderiv ℝ (v.val K) x))
        (symPart (fderiv ℝ (w.val K) x)) - q.val K x * LinearMap.trace ℝ V (fderiv ℝ (w.val K) x) -
          ⟪f K x, w.val K x⟫_ℝ) = 2 * G * ⟪strainOp μ b o (J₁ v), strainOp μ b o (J₁ w)⟫_ℝ -
            ⟪pressureOp μ b (J₂ q), divOp μ b (J₁ w)⟫_ℝ - F w := fun v w q => by
    change _ = _ - _ - BrokenL2.integral μ _
    rw [BrokenL2.inner_eq_integral, BrokenL2.inner_eq_integral, ← smul_eq_mul (2 * G),
      ← map_smul, ← map_sub, ← map_sub]
    refine sum_congr rfl fun K _ => congrArg _ (simplexAverage_congr fun x _ => ?_)
    rw [← inner_strain, mul_comm (q.val K x)]
    rfl
  have h3 : ∀ (v : 𝓥) (q r : 𝓠), ∑ K, μ.real (convexHull ℝ (Set.range (b K))) *
      simplexAverage (b K) (fun x => r.val K x * LinearMap.trace ℝ V (fderiv ℝ (v.val K) x) +
        l⁻¹ * (q.val K x * r.val K x) + δ K * ⟪affineGrad (q.val K), affineGrad (r.val K)⟫_ℝ) =
          ⟪pressureOp μ b (J₂ r), divOp μ b (J₁ v)⟫_ℝ +
            l⁻¹ * ⟪pressureOp μ b (J₂ q), pressureOp μ b (J₂ r)⟫_ℝ +
            ⟪stabilizationOp μ b δ (J₂ q), stabilizationOp μ b δ (J₂ r)⟫_ℝ := fun v q r => by
    rw [BrokenL2.inner_eq_integral, BrokenL2.inner_eq_integral, BrokenL2.inner_eq_integral,
      ← smul_eq_mul, ← map_smul, ← map_add, ← map_add]
    refine sum_congr rfl fun K _ => congrArg _ (simplexAverage_congr fun x _ => ?_)
    change _ = LinearMap.trace ℝ V (fderiv ℝ (v.val K) x) * r.val K x +
      l⁻¹ * (r.val K x * q.val K x) +
        ⟪√(δ K) • affineGrad (q.val K), √(δ K) • affineGrad (r.val K)⟫_ℝ
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc (√(δ K)),
      Real.mul_self_sqrt (hδ K)]
    ring
  obtain ⟨⟨v, q⟩, ⟨h4, h5⟩, h6⟩ := h1
  refine ⟨(v, q), ⟨v.property, q.property, fun w hw => ?_, fun r hr => ?_⟩, fun ⟨v', q'⟩ hz => ?_⟩
  · exact (h2 v ⟨w, hw⟩ q).trans (sub_eq_zero.2 (h4 ⟨w, hw⟩))
  · exact (h3 v q ⟨r, hr⟩).trans (h5 ⟨r, hr⟩)
  · have h7 := h6 (⟨v', hz.displacement_mem⟩, ⟨q', hz.pressure_mem⟩)
      ⟨fun w => sub_eq_zero.1 ((h2 _ w _).symm.trans (hz.momentum w w.property)),
        fun r => (h3 _ _ r).symm.trans (hz.mass r r.property)⟩
    exact Prod.ext (congrArg (fun z => z.1.val) h7) (congrArg (fun z => z.2.val) h7)

/-! ### Continuous affine displacements and pressures -/

/-- The norm of the strain is definite on the continuous and piecewise affine displacements that are
zero on the boundary, if every simplex is connected to the boundary through the faces. -/
theorem eq_zero_of_strainNorm_eq_zero [BorelSpace V] [μ.IsAddHaarMeasure]
    (hb : IsConformingMesh b 𝓓) (hv : v ∈ lagrangeVelocity b 𝓓 1)
    (hc : ∀ K, ∃ L i, (faceGraph b).Reachable K L ∧ meshFace b L i ∈ 𝓓)
    (h : strainNorm μ b o (fun K => fderiv ℝ (v K)) = 0) : v = 0 := by
  have h1 := korn (μ := μ) (o := o) hb (isVelocity_of_mem_lagrange hv) 
    (contDiff_of_mem_lagrange hv)
  rw [h, mul_zero] at h1
  exact eq_zero_of_gradNorm_eq_zero hv hc (h1.antisymm (Real.sqrt_nonneg _))

end NumericalAnalysis
