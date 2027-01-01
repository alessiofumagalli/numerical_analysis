/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FiniteElement.CrouzeixRaviartMixed
public import NumericalAnalysis.FiniteElement.Simplex
public import NumericalAnalysis.FiniteElement.TaylorHood
public import NumericalAnalysis.FiniteElement.TransportForm

/-!
# SUPG and least squares stabilization of advection-diffusion with linear elements

The problem is `-div (ε ∇ u) + β · ∇ u + σ u = f` on a conforming simplicial mesh of any dimension,
with `ε` constant on each simplex. The velocity does not need to have divergence zero: the symmetric
part has the coefficient `σ - div β / 2`, which must be nonnegative. The methods are SUPG (`ρ = 0`),
Galerkin least squares (`ρ = 1`) and the one of Douglas and Wang (`ρ = -1`).

## Main results

* `IsTransportSolution`, `IsSUPGSolution`: the exact and the discrete problem.
* `existsUnique_supg`: existence and uniqueness of the discrete solution.
* `supg_error`: the error with respect to any discrete function, without constants of the mesh.
* `supg_error_interp`: convergence with explicit constants, for every parameter.
* `supg_error_advection`: order `3 / 2` in the advection dominated case.
-/

@[expose] public section

open Finset MeasureTheory
open scoped InnerProductSpace

namespace NumericalAnalysis

section Definitions

variable {n : ℕ} {𝒯 V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **Continuous affine functions on a mesh**, zero on the faces in `𝓑`. -/
structure IsP1Family (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) (𝓑 : Set (Set V))
    (g : 𝒯 → V →ᵃ[ℝ] ℝ) : Prop where
  continuous : IsContinuousFamily b g
  eq_zero : ∀ K i, meshFace b K i ∈ 𝓑 → ∀ x ∈ convexHull ℝ (meshFace b K i), g K x = 0

theorem IsP1Family.sub {b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V} {𝓑 : Set (Set V)}
    {g w : 𝒯 → V →ᵃ[ℝ] ℝ} (hg : IsP1Family b 𝓑 g) (hw : IsP1Family b 𝓑 w) :
    IsP1Family b 𝓑 fun K => g K - w K where
  continuous K L i j h x hx := by
    simp only [FunLike.coe_sub, Pi.sub_apply, hg.continuous K L i j h x hx,
      hw.continuous K L i j h x hx]
  eq_zero K i h x hx := by
    simp only [FunLike.coe_sub, Pi.sub_apply, hg.eq_zero K i h x hx,
      hw.eq_zero K i h x hx, sub_zero]

/-- **The exact solution** of `-div (ε ∇ u) + β · ∇ u + σ u = f`, with flux `q = ε ∇ u`: `u` is
continuous and zero on `𝓑`, the equation holds on each simplex, and the normal components of the
flux are continuous. -/
structure IsTransportSolution (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) (𝓑 : Set (Set V))
    (d : TransportData 𝒯 V) (f : 𝒯 → V → ℝ) (u : V → ℝ) (q : 𝒯 → V → V) (q' : 𝒯 → V → V →L[ℝ] V) :
    Prop where
  eq_zero : ∀ K i, meshFace b K i ∈ 𝓑 → ∀ x ∈ convexHull ℝ (meshFace b K i), u x = 0
  hasFDerivWithinAt : ∀ K, ∀ x ∈ convexHull ℝ (Set.range (b K)),
    HasFDerivWithinAt u ((d.ε K)⁻¹ • innerSL ℝ (q K x)) (convexHull ℝ (Set.range (b K))) x
  hasFDerivWithinAt_flux : ∀ K, ∀ x ∈ convexHull ℝ (Set.range (b K)),
    HasFDerivWithinAt (q K) (q' K x) (convexHull ℝ (Set.range (b K))) x
  continuousOn : ∀ K, ContinuousOn (q' K) (convexHull ℝ (Set.range (b K)))
  normal : ∀ K L i j, meshFace b K i = meshFace b L j → ∀ x ∈ convexHull ℝ (meshFace b K i),
    ((b K).coord i).linear (q K x) = ((b K).coord i).linear (q L x)
  eq : ∀ K, ∀ x ∈ convexHull ℝ (Set.range (b K)), -LinearMap.trace ℝ V (q' K x) +
    ⟪d.β x, (d.ε K)⁻¹ • q K x⟫_ℝ + d.σ K x * u x = f K x

variable [FiniteDimensional ℝ V] [Fintype 𝒯] [MeasurableSpace V] (μ : Measure V)

/-- **The stabilized method** with linear elements: `ρ = 0` is SUPG, `ρ = 1` is GLS, `ρ = -1` is the
method of Douglas and Wang. The Laplacian of the discrete functions is zero on each simplex. -/
structure IsSUPGSolution (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) (𝓑 : Set (Set V))
    (d : TransportData 𝒯 V) (ρ : ℝ) (f : 𝒯 → V → ℝ) (g : 𝒯 → V →ᵃ[ℝ] ℝ) : Prop where
  mem : IsP1Family b 𝓑 g
  eq : ∀ w, IsP1Family b 𝓑 w → ∑ K, μ.real (convexHull ℝ (Set.range (b K))) *
    simplexAverage (b K) (fun x => d.ε K * ⟪affineGrad (g K), affineGrad (w K)⟫_ℝ +
      (⟪d.β x, affineGrad (g K)⟫_ℝ + d.σ K x * g K x - f K x) *
        (w K x + d.δ K * (d.skew K (affineGrad (w K)) (w K x) x +
          ρ * (d.reaction K x * w K x)))) = 0

/-- The energy `∫ ε |g|² + (σ - div β / 2) w²`, for a function `w` with gradient `g`. -/
noncomputable def transportEnergy (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) (d : TransportData 𝒯 V)
    (g : 𝒯 → V → V) (w : 𝒯 → V → ℝ) : ℝ :=
  ∑ K, μ.real (convexHull ℝ (Set.range (b K))) *
    simplexAverage (b K) fun x => d.ε K * ‖g K x‖ ^ 2 + d.reaction K x * w K x ^ 2

/-- The square of **the norm of the method**: the energy, and the derivative along the streamlines
with weight `δ`. -/
noncomputable def supgNormSq (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) (d : TransportData 𝒯 V)
    (g : 𝒯 → V → V) (w : 𝒯 → V → ℝ) : ℝ :=
  transportEnergy μ b d g w + ∑ K, μ.real (convexHull ℝ (Set.range (b K))) *
    simplexAverage (b K) fun x => d.δ K * d.skew K (g K x) (w K x) x ^ 2

end Definitions

section Mesh

variable {n : ℕ} {𝒯 V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [Fintype 𝒯] {μ : Measure V}
  {b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V} {𝓑 : Set (Set V)} {d : TransportData 𝒯 V} {ρ : ℝ}
  {f : 𝒯 → V → ℝ} {u : V → ℝ} {q : 𝒯 → V → V} {q' : 𝒯 → V → V →L[ℝ] V} {g p w : 𝒯 → V →ᵃ[ℝ] ℝ}

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [Fintype 𝒯] in
theorem hasFDerivWithinAt_affineMap [FiniteDimensional ℝ V] (g : V →ᵃ[ℝ] ℝ) (s : Set V) (x : V) :
    HasFDerivWithinAt g (innerSL ℝ (affineGrad g)) s x := by
  have h1 : innerSL ℝ (affineGrad g) = g.linear.toContinuousLinearMap := by
    ext v
    exact inner_affineGrad g v
  have h2 : (g : V → ℝ) = fun x => g.linear.toContinuousLinearMap x + g 0 := g.decomp
  rw [h1, h2]
  exact ((ContinuousLinearMap.hasFDerivAt _).add_const _).hasFDerivWithinAt

omit [MeasurableSpace V] [Fintype 𝒯] in
theorem affineGrad_sub (g w : V →ᵃ[ℝ] ℝ) : affineGrad (g - w) = affineGrad g - affineGrad w := by
  refine ext_inner_right ℝ fun v => ?_
  rw [inner_sub_left, inner_affineGrad, inner_affineGrad, inner_affineGrad]
  rfl

omit [MeasurableSpace V] [Fintype 𝒯] in
theorem TransportData.IsAdmissible.continuousOn_skew (hd : d.IsAdmissible b ρ) {K : 𝒯} {y : V → V}
    {z : V → ℝ} (hy : ContinuousOn y (convexHull ℝ (Set.range (b K))))
    (hz : ContinuousOn z (convexHull ℝ (Set.range (b K)))) :
    ContinuousOn (fun x => d.skew K (y x) (z x) x) (convexHull ℝ (Set.range (b K))) :=
  ((hd.continuousOn_velocity K).inner (𝕜 := ℝ) hy).add ((hd.continuousOn_halfDiv K).mul hz)

/-- The jet of an affine function. -/
noncomputable def affineJet (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) (g : 𝒯 → V →ᵃ[ℝ] ℝ) :
    brokenContinuous b (Jet V) :=
  ⟨fun K x => (affineGrad (g K), g K x, 0), fun K => continuousOn_const.prodMk
    ((g K).continuous_of_finiteDimensional.continuousOn.prodMk continuousOn_const)⟩

omit [MeasurableSpace V] [Fintype 𝒯] in
theorem affineJet_sub (p g : 𝒯 → V →ᵃ[ℝ] ℝ) :
    affineJet b p - affineJet b g = affineJet b fun K => p K - g K := by
  refine Subtype.ext (funext fun K => funext fun x => ?_)
  change (affineGrad (p K) - affineGrad (g K), p K x - g K x, (0 : ℝ) - 0) =
    (affineGrad (p K - g K), (p K - g K) x, 0)
  rw [affineGrad_sub, sub_zero]
  rfl

/-- The jet of the exact solution. -/
noncomputable def IsTransportSolution.jet (hu : IsTransportSolution b 𝓑 d f u q q') :
    brokenContinuous b (Jet V) :=
  ⟨fun K x => ((d.ε K)⁻¹ • q K x, u x, -LinearMap.trace ℝ V (q' K x)), fun K => by
    refine ContinuousOn.prodMk (ContinuousOn.fun_const_smul (fun x hx =>
      (hu.hasFDerivWithinAt_flux K x hx).continuousWithinAt) _) (ContinuousOn.prodMk (fun x hx =>
        (hu.hasFDerivWithinAt K x hx).continuousWithinAt) ?_)
    have h : Continuous fun L : V →L[ℝ] V => LinearMap.trace ℝ V L :=
      ((LinearMap.trace ℝ V).comp (ContinuousLinearMap.coeLM ℝ)).continuous_of_finiteDimensional
    exact (h.comp_continuousOn (hu.continuousOn K)).neg⟩

variable [BorelSpace V] [μ.IsAddHaarMeasure]

/-- **The transport is skew-symmetric**: `u` is any piecewise `C¹` continuous function and `w` is
discrete. -/
theorem sum_transport_eq_zero (hd : d.IsAdmissible b ρ) (hb : IsConformingMesh b 𝓑)
    {φ : 𝒯 → V → ℝ} {φ' : 𝒯 → V → V} (hφ : ∀ K, ∀ x ∈ convexHull ℝ (Set.range (b K)),
      HasFDerivWithinAt (φ K) (innerSL ℝ (φ' K x)) (convexHull ℝ (Set.range (b K))) x)
    (hφ' : ∀ K, ContinuousOn (φ' K) (convexHull ℝ (Set.range (b K))))
    (hc : ∀ K L i j, meshFace b K i = meshFace b L j → ∀ x ∈ convexHull ℝ (meshFace b K i),
      φ K x = φ L x) (hw : IsP1Family b 𝓑 w) :
    ∑ K, μ.real (convexHull ℝ (Set.range (b K))) * simplexAverage (b K) (fun x =>
      d.skew K (φ' K x) (φ K x) x * w K x + φ K x * d.skew K (affineGrad (w K)) (w K x) x) = 0 := by
  have hwc : ∀ K, Continuous (w K) := fun K => (w K).continuous_of_finiteDimensional
  have hφc : ∀ K, ContinuousOn (φ K) (convexHull ℝ (Set.range (b K))) := fun K x hx =>
    (hφ K x hx).continuousWithinAt
  rw [← sum_integral_divergence_smul μ hb (v := fun _ => d.β) (v' := d.β')
    hd.velocity.hasFDerivWithinAt hd.velocity.continuousOn (q := fun K x => φ K x * w K x)
    (q' := fun K x => φ K x • innerSL ℝ (affineGrad (w K)) + w K x • innerSL ℝ (φ' K x))
    (fun K x hx => (hφ K x hx).mul (hasFDerivWithinAt_affineMap (w K) _ x))
    (fun K => ((hφc K).smul continuousOn_const).add
      ((hwc K).continuousOn.smul ((innerSL ℝ).continuous.comp_continuousOn (hφ' K))))
    (fun K L i j h x hx => ⟨by rw [hc K L i j h x hx, hw.continuous K L i j h x hx], rfl⟩)
    fun K i h x hx => by rw [hw.eq_zero K i h x hx, mul_zero, zero_mul]]
  refine sum_congr rfl fun K _ => congrArg _ (simplexAverage_congr fun x _ => ?_)
  change _ = φ K x * w K x * LinearMap.trace ℝ V (d.β' K x) +
    (φ K x * ⟪affineGrad (w K), d.β x⟫_ℝ + w K x * ⟪φ' K x, d.β x⟫_ℝ)
  simp only [TransportData.skew, TransportData.halfDiv, real_inner_comm (d.β x)]
  ring

/-- **The flux** against a discrete function. -/
theorem IsTransportSolution.sum_flux_eq_zero (hu : IsTransportSolution b 𝓑 d f u q q')
    (hb : IsConformingMesh b 𝓑) (hw : IsP1Family b 𝓑 w) :
    ∑ K, μ.real (convexHull ℝ (Set.range (b K))) * simplexAverage (b K) (fun x =>
      w K x * LinearMap.trace ℝ V (q' K x) + ⟪affineGrad (w K), q K x⟫_ℝ) = 0 :=
  sum_integral_divergence_smul μ hb hu.hasFDerivWithinAt_flux hu.continuousOn
    (q := fun K => w K) (q' := fun K _ => innerSL ℝ (affineGrad (w K)))
    (fun K x _ => hasFDerivWithinAt_affineMap (w K) _ x) (fun _ => continuousOn_const)
    (fun K L i j h x hx => ⟨hw.continuous K L i j h x hx, hu.normal K L i j h x hx⟩)
    fun K i h x hx => by rw [hw.eq_zero K i h x hx, zero_mul]

/-- **Strong consistency**: the error of the method is orthogonal to the discrete functions. -/
theorem IsSUPGSolution.orthogonality (hd : d.IsAdmissible b ρ) (hb : IsConformingMesh b 𝓑)
    (hu : IsTransportSolution b 𝓑 d f u q q') (hg : IsSUPGSolution μ b 𝓑 d ρ f g)
    (hw : IsP1Family b 𝓑 w) :
    TransportData.form μ hd (hu.jet - affineJet b g) (affineJet b w) = 0 := by
  have hq : ∀ K, ContinuousOn (q K) (convexHull ℝ (Set.range (b K))) := fun K x hx =>
    (hu.hasFDerivWithinAt_flux K x hx).continuousWithinAt
  have h1 := sum_transport_eq_zero (μ := μ) hd hb (φ := fun K x => u x - g K x)
    (φ' := fun K x => (d.ε K)⁻¹ • q K x - affineGrad (g K))
    (fun K x hx => by
      rw [map_sub, map_smul]
      exact (hu.hasFDerivWithinAt K x hx).sub (hasFDerivWithinAt_affineMap (g K) _ x))
    (fun K => ((hq K).fun_const_smul _).sub continuousOn_const)
    (fun K L i j h x hx => by rw [hg.mem.continuous K L i j h x hx]) hw
  have h2 := hu.sum_flux_eq_zero (μ := μ) hb hw
  have h3 := hg.eq w hw
  have hj := hu.jet.property
  have hgc : ∀ K, ContinuousOn (g K) (convexHull ℝ (Set.range (b K))) := fun K =>
    (g K).continuous_of_finiteDimensional.continuousOn
  have hwc : ∀ K, ContinuousOn (w K) (convexHull ℝ (Set.range (b K))) := fun K =>
    (w K).continuous_of_finiteDimensional.continuousOn
  have huc : ∀ K, ContinuousOn u (convexHull ℝ (Set.range (b K))) := fun K x hx =>
    (hu.hasFDerivWithinAt K x hx).continuousWithinAt
  have htr : ∀ K, ContinuousOn (fun x => LinearMap.trace ℝ V (q' K x))
      (convexHull ℝ (Set.range (b K))) := fun K => by
    have h4 : Continuous fun L : V →L[ℝ] V => LinearMap.trace ℝ V L :=
      ((LinearMap.trace ℝ V).comp (ContinuousLinearMap.coeLM ℝ)).continuous_of_finiteDimensional
    exact h4.comp_continuousOn (hu.continuousOn K)
  have hβ := hd.continuousOn_velocity
  have hfc : ∀ K, ContinuousOn (f K) (convexHull ℝ (Set.range (b K))) := fun K =>
    (((htr K).fun_neg.fun_add ((hβ K).inner (𝕜 := ℝ) ((hq K).fun_const_smul (d.ε K)⁻¹))).fun_add
      ((hd.continuousOn K).fun_mul (huc K))).congr fun x hx => (hu.eq K x hx).symm
  have hη : ∀ K, ContinuousOn (fun x => (d.ε K)⁻¹ • q K x - affineGrad (g K))
      (convexHull ℝ (Set.range (b K))) := fun K =>
    ((hq K).fun_const_smul _).fun_sub continuousOn_const
  have hsw := fun K => hd.continuousOn_skew (K := K) (y := fun _ => affineGrad (w K))
    continuousOn_const (hwc K)
  let ψ₁ : brokenContinuous b ℝ := ⟨_, fun K => ((hd.continuousOn_skew (hη K)
    ((huc K).fun_sub (hgc K))).fun_mul (hwc K)).fun_add (((huc K).fun_sub (hgc K)).fun_mul (hsw K))⟩
  let ψ₂ : brokenContinuous b ℝ := ⟨_, fun K => ((hwc K).fun_mul (htr K)).fun_add
    ((continuousOn_const (c := affineGrad (w K))).inner (𝕜 := ℝ) (hq K))⟩
  let ψ₃ : brokenContinuous b ℝ := ⟨_, fun K => (continuousOn_const
    (c := d.ε K * ⟪affineGrad (g K), affineGrad (w K)⟫_ℝ)).fun_add
      (((((hβ K).inner (𝕜 := ℝ) (continuousOn_const (c := affineGrad (g K)))).fun_add
        ((hd.continuousOn K).fun_mul (hgc K))).fun_sub (hfc K)).fun_mul
          ((hwc K).fun_add ((continuousOn_const (c := d.δ K)).fun_mul ((hsw K).fun_add
            ((continuousOn_const (c := ρ)).fun_mul
              ((hd.continuousOn_reaction K).fun_mul (hwc K)))))))⟩
  rw [TransportData.form_eq μ hd _ _ (ψ₂ - (1 / 2 : ℝ) • ψ₁ - ψ₃) fun K x hx => ?_, map_sub,
    map_sub, map_smul]
  · have h4 : BrokenL2.integral μ ψ₁ = 0 := h1
    have h5 : BrokenL2.integral μ ψ₂ = 0 := h2
    have h6 : BrokenL2.integral μ ψ₃ = 0 := h3
    rw [h4, h5, h6, smul_zero, sub_zero, sub_zero]
  · have h4 := hu.eq K x hx
    have h5 := mul_inv_cancel₀ (hd.diffusion_pos K).ne'
    change (w K x * LinearMap.trace ℝ V (q' K x) + ⟪affineGrad (w K), q K x⟫_ℝ) - 1 / 2 *
      (d.skew K ((d.ε K)⁻¹ • q K x - affineGrad (g K)) (u x - g K x) x * w K x +
        (u x - g K x) * d.skew K (affineGrad (w K)) (w K x) x) -
      (d.ε K * ⟪affineGrad (g K), affineGrad (w K)⟫_ℝ +
        (⟪d.β x, affineGrad (g K)⟫_ℝ + d.σ K x * g K x - f K x) *
          (w K x + d.δ K * (d.skew K (affineGrad (w K)) (w K x) x +
            ρ * (d.reaction K x * w K x)))) = d.integrand ρ K x
      ((d.ε K)⁻¹ • q K x - affineGrad (g K), u x - g K x, -LinearMap.trace ℝ V (q' K x) - 0)
      (affineGrad (w K), w K x, 0)
    simp only [TransportData.integrand, TransportData.skew, TransportData.reaction, ← h4,
      inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm (q K x) (affineGrad (w K))]
    linear_combination (-⟪q K x, affineGrad (w K)⟫_ℝ) * h5

/-! ### Error estimate -/

omit [BorelSpace V] [μ.IsAddHaarMeasure] in
/-- The energy of a jet. -/
theorem norm_energyOp_sq (hd : d.IsAdmissible b ρ) (v : brokenContinuous b (Jet V)) :
    ‖TransportData.energyOp μ hd v‖ ^ 2 =
      transportEnergy μ b d (fun K x => (v.val K x).1) fun K x => (v.val K x).2.1 := by
  rw [BrokenL2.norm_sq_eq]
  refine sum_congr rfl fun K _ => congrArg _ (simplexAverage_congr fun x hx => ?_)
  change ‖d.energyL K x (v.val K x)‖ ^ 2 = _
  rw [← real_inner_self_eq_norm_sq, TransportData.inner_energyL hd hx, real_inner_self_eq_norm_sq]
  ring

omit [BorelSpace V] [μ.IsAddHaarMeasure] in
/-- The norm of the method is the abstract one. -/
theorem residualNorm_sq_eq (hd : d.IsAdmissible b ρ) (v : brokenContinuous b (Jet V)) :
    residualNorm (TransportData.energyOp μ hd) (TransportData.skewOp μ hd) v ^ 2 =
      supgNormSq μ b d (fun K x => (v.val K x).1) fun K x => (v.val K x).2.1 := by
  rw [residualNorm_sq, norm_energyOp_sq, supgNormSq, BrokenL2.norm_sq_eq]
  congr 1
  refine sum_congr rfl fun K _ => congrArg _ (simplexAverage_congr fun x hx => ?_)
  change ‖√(d.δ K) * d.skew K (v.val K x).1 (v.val K x).2.1 x‖ ^ 2 = _
  rw [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (hd.parameter_pos K).le]

omit [BorelSpace V] [μ.IsAddHaarMeasure] in
/-- For affine functions the symmetric part of the residual is the reaction only, and the hypothesis
on the parameter is enough: no inverse inequality. -/
theorem norm_symmOp_affineJet_le (hd : d.IsAdmissible b ρ) (w : 𝒯 → V →ᵃ[ℝ] ℝ) :
    (1 + ρ ^ 2) * ‖TransportData.symmOp μ hd (affineJet b w)‖ ^ 2 ≤
      ‖TransportData.energyOp μ hd (affineJet b w)‖ ^ 2 := by
  refine BrokenL2.norm_sq_le fun K x hx => ?_
  change (1 + ρ ^ 2) * ‖√(d.δ K) * (0 + d.reaction K x * w K x)‖ ^ 2 ≤
    ‖d.energyL K x (affineGrad (w K), w K x, 0)‖ ^ 2
  rw [← real_inner_self_eq_norm_sq (d.energyL K x _), TransportData.inner_energyL hd hx,
    Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (hd.parameter_pos K).le, zero_add,
    real_inner_self_eq_norm_sq]
  have h1 := mul_le_mul_of_nonneg_right (hd.parameter_le K x hx)
    (mul_nonneg (hd.reaction_nonneg K x hx) (sq_nonneg (w K x)))
  have h2 := mul_nonneg (hd.diffusion_pos K).le (sq_nonneg ‖affineGrad (w K)‖)
  nlinarith

omit [FiniteDimensional ℝ V] [BorelSpace V] [μ.IsAddHaarMeasure] in
/-- A norm with a weight, as an element of the space of piecewise continuous functions. -/
theorem norm_eq_brokenNorm {a : 𝒯 → ℝ} (ha : ∀ K, 0 ≤ a K) {φ : 𝒯 → V → ℝ} {v : BrokenL2 μ b ℝ}
    (h : ∀ K x, v.val K x ^ 2 = a K * φ K x ^ 2) : ‖v‖ = brokenNorm μ b a φ := by
  have h0 : 0 ≤ brokenNorm μ b a φ := Real.sqrt_nonneg _
  refine (sq_eq_sq₀ (norm_nonneg v) h0).1 ?_
  rw [brokenNorm_sq μ ha, BrokenL2.norm_sq_eq]
  refine sum_congr rfl fun K _ => congrArg _ ?_
  rw [← smul_eq_mul, ← simplexAverage_smul]
  refine simplexAverage_congr fun x _ => ?_
  rw [Real.norm_eq_abs, sq_abs, h, smul_eq_mul]

/-- **The stabilized solution is as good as any discrete function** `p`: the error `η = u - p` is
measured in the energy, with the residual of the whole operator with weight `δ`, and in `L²` with
weight `1 / δ`. The constants do not depend on the data nor on the shape of the mesh. -/
theorem supg_error (hd : d.IsAdmissible b ρ) (hb : IsConformingMesh b 𝓑)
    (hu : IsTransportSolution b 𝓑 d f u q q') (hg : IsSUPGSolution μ b 𝓑 d ρ f g)
    (hp : IsP1Family b 𝓑 p) :
    let η := fun K x => u x - p K x
    let η' := fun K x => (d.ε K)⁻¹ • q K x - affineGrad (p K)
    let E := √(transportEnergy μ b d η' η)
    let R := brokenNorm μ b d.δ fun K x =>
      d.operator K (η' K x) (η K x) (-LinearMap.trace ℝ V (q' K x)) x
    let Z := brokenNorm μ b (fun K => (d.δ K)⁻¹) η
    √(supgNormSq μ b d (fun K _ => affineGrad (p K - g K)) fun K x => (p K - g K) x) ≤
      2 * √((E + |ρ| * R) ^ 2 + (Z + R) ^ 2) := by
  intro η η' E R Z
  have hj := affineJet_sub (b := b) p g
  have hw := hp.sub hg.mem
  have hη : ∀ K x, (hu.jet - affineJet b p).val K x =
      (η' K x, η K x, -LinearMap.trace ℝ V (q' K x)) := fun K x => by
    change (η' K x, η K x, -LinearMap.trace ℝ V (q' K x) - 0) = _
    rw [sub_zero]
  have hδ := fun K => Real.sq_sqrt (hd.parameter_pos K).le
  have h1 := residual_error (G := TransportData.energyOp μ hd) (S := TransportData.symmOp μ hd)
    (A := TransportData.skewOp μ hd) (Z := TransportData.valueOp μ hd) (ρ := ρ) (u := hu.jet)
    (c := TransportData.skewForm μ hd) (uh := affineJet b g) (w := affineJet b p)
    (by rw [hj]; exact hg.orthogonality hd hb hu hw)
    (TransportData.skewForm_self μ hd _) (by rw [hj]; exact norm_symmOp_affineJet_le hd _) (by
      rw [hj]
      -- the transport is moved on the discrete function
      have h2 := sum_transport_eq_zero (μ := μ) hd hb (φ := η) (φ' := η')
        (fun K x hx => by
          rw [map_sub, map_smul]
          exact (hu.hasFDerivWithinAt K x hx).sub (hasFDerivWithinAt_affineMap (p K) _ x))
        (fun K => (ContinuousOn.fun_const_smul (fun x hx =>
          (hu.hasFDerivWithinAt_flux K x hx).continuousWithinAt) _).sub continuousOn_const)
        (fun K L i j h x hx => by simp only [η, hp.continuous K L i j h x hx]) hw
      let D := BrokenL2.mul μ d.skewL (TransportData.continuousOn_skewL hd)
      let W := BrokenL2.mul (b := b) μ (fun _ _ => TransportData.valueL V) fun _ =>
        continuousOn_const
      set v := affineJet b fun K => p K - g K
      set e := hu.jet - affineJet b p
      have h3 : ⟪D e, W v⟫_ℝ + ⟪W e, D v⟫_ℝ = 0 := by
        rw [BrokenL2.inner_eq_integral, BrokenL2.inner_eq_integral, ← map_add]
        refine Eq.trans ?_ h2
        refine sum_congr rfl fun K _ => congrArg _ (simplexAverage_congr fun x _ => ?_)
        change (p K - g K) x * d.skew K (e.val K x).1 (e.val K x).2.1 x +
          d.skew K (affineGrad (p K - g K)) ((p K - g K) x) x * (e.val K x).2.1 = _
        rw [hη]
        ring
      have h4 : ⟪TransportData.valueOp μ hd e, TransportData.skewOp μ hd v⟫_ℝ = ⟪W e, D v⟫_ℝ := by
        refine sum_congr rfl fun K _ => congrArg _ (simplexAverage_congr fun x _ => ?_)
        change √(d.δ K) * d.skewL K x (v.val K x) * ((√(d.δ K))⁻¹ * (e.val K x).2.1) =
          d.skewL K x (v.val K x) * (e.val K x).2.1
        have h5 : √(d.δ K) ≠ 0 := (Real.sqrt_pos.2 (hd.parameter_pos K)).ne'
        field_simp
      rw [h4]
      change (1 / 2 : ℝ) * (⟪D e, W v⟫_ℝ - ⟪W e, D v⟫_ℝ) = _
      linarith)
  have h2 : √(supgNormSq μ b d (fun K _ => affineGrad (p K - g K)) fun K x => (p K - g K) x) =
      residualNorm (TransportData.energyOp μ hd) (TransportData.skewOp μ hd)
        (affineJet b fun K => p K - g K) := by
    refine (congrArg Real.sqrt (residualNorm_sq_eq hd (affineJet b fun K => p K - g K)).symm).trans
      (Real.sqrt_sq (Real.sqrt_nonneg _))
  rw [h2, ← hj]
  refine h1.trans_eq ?_
  have hE : ‖TransportData.energyOp μ hd (hu.jet - affineJet b p)‖ = E := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_energyOp_sq]
    simp only [hη, E]
  have hR : ‖TransportData.symmOp μ hd (hu.jet - affineJet b p) +
      TransportData.skewOp μ hd (hu.jet - affineJet b p)‖ = R := by
    refine norm_eq_brokenNorm (fun K => (hd.parameter_pos K).le) fun K x => ?_
    change (√(d.δ K) * d.symmL K x ((hu.jet - affineJet b p).val K x) +
      √(d.δ K) * d.skewL K x ((hu.jet - affineJet b p).val K x)) ^ 2 = _
    rw [hη, ← mul_add, mul_pow, hδ, TransportData.symmL_apply, TransportData.skewL_apply]
    simp only [TransportData.operator, TransportData.skew, TransportData.reaction]
    ring
  have hZ : ‖TransportData.valueOp μ hd (hu.jet - affineJet b p)‖ = Z := by
    refine norm_eq_brokenNorm (fun K => (inv_pos.2 (hd.parameter_pos K)).le) fun K x => ?_
    change ((√(d.δ K))⁻¹ * ((hu.jet - affineJet b p).val K x).2.1) ^ 2 = _
    rw [hη, mul_pow, inv_pow, hδ]
  rw [hE, hR, hZ]

/-! ### Order of convergence -/

omit [MeasurableSpace V] [BorelSpace V] [Fintype 𝒯] [FiniteDimensional ℝ V] in
/-- **The nodal interpolant** is a discrete function. -/
theorem isP1Family_vertexAffine {c : V → ℝ}
    (hc : ∀ K i, meshFace b K i ∈ 𝓑 → ∀ a ∈ meshFace b K i, c a = 0) :
    IsP1Family b 𝓑 fun K => vertexAffine (b K) fun i => c (b K i) := by
  have h1 : ∀ K, ∀ a ∈ Set.range (b K), vertexAffine (b K) (fun i => c (b K i)) a = c a := by
    rintro K _ ⟨i, rfl⟩
    exact vertexAffine_vertex _ _ i
  refine ⟨fun K L i j h x hx => affine_eqOn_convexHull (fun a ha => ?_) hx, fun K i h x hx =>
    affine_eqOn_convexHull (g := 0) (fun a ha => ?_) hx⟩
  · rw [h1 K a (Set.range_comp_subset_range _ _ ha),
      h1 L a (Set.range_comp_subset_range _ _ (h ▸ ha : a ∈ meshFace b L j))]
  · rw [h1 K a (Set.range_comp_subset_range _ _ ha), hc K i h a ha]
    rfl

omit [MeasurableSpace V] [Fintype 𝒯] [BorelSpace V] in
/-- The trace is at most the dimension times the norm. -/
theorem abs_trace_le (L : V →L[ℝ] V) :
    |LinearMap.trace ℝ V L| ≤ Module.finrank ℝ V * ‖L‖ := by
  let e := stdOrthonormalBasis ℝ V
  rw [LinearMap.trace_eq_sum_inner _ e]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h1 : ∀ i ∈ univ, |⟪e i, L (e i)⟫_ℝ| ≤ ‖L‖ := fun i _ => by
    refine (abs_real_inner_le_norm _ _).trans ?_
    simpa [e.norm_eq_one] using L.le_opNorm (e i)
  exact (sum_le_card_nsmul _ _ _ h1).trans_eq (by simp)

omit [MeasurableSpace V] [BorelSpace V] [Fintype 𝒯] in
/-- **Error of the nodal interpolation** of the exact solution on a simplex: `M` bounds the second
derivatives and `s` is the shape constant. -/
theorem IsTransportSolution.interp_error (hd : d.IsAdmissible b ρ)
    (hu : IsTransportSolution b 𝓑 d f u q q') {K : 𝒯} {M h s : ℝ} (hh : ∀ i j, ‖b K i - b K j‖ ≤ h)
    (hs : ∀ v, h * ∑ i, |((b K).coord i).linear v| ≤ s * ‖v‖)
    (hM : ∀ x ∈ convexHull ℝ (Set.range (b K)), ‖q' K x‖ ≤ d.ε K * M) {x : V}
    (hx : x ∈ convexHull ℝ (Set.range (b K))) :
    |u x - vertexAffine (b K) (fun i => u (b K i)) x| ≤ M * h ^ 2 / 4 ∧
      ‖(d.ε K)⁻¹ • q K x - affineGrad (vertexAffine (b K) fun i => u (b K i))‖ ≤ M * h * s / 2 ∧
        |LinearMap.trace ℝ V (q' K x)| ≤ (n + 1) * d.ε K * M := by
  have hε := hd.diffusion_pos K
  have hM0 : 0 ≤ M := by
    have h1 := (norm_nonneg _).trans (hM x hx)
    exact nonneg_of_mul_nonneg_right h1 hε
  have hh0 : 0 ≤ h := (norm_nonneg _).trans (hh 0 0)
  have hL : ∀ x ∈ convexHull ℝ (Set.range (b K)), ∀ y ∈ convexHull ℝ (Set.range (b K)),
      ‖(d.ε K)⁻¹ • innerSL ℝ (q K y) - (d.ε K)⁻¹ • innerSL ℝ (q K x)‖ ≤ M * ‖y - x‖ :=
    fun x hx y hy => by
      have h1 := (convex_convexHull ℝ _).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (hu.hasFDerivWithinAt_flux K) hM hx hy
      rw [← smul_sub, ← map_sub, norm_smul, innerSL_apply_norm, norm_inv,
        Real.norm_of_nonneg hε.le, inv_mul_le_iff₀ hε, ← mul_assoc]
      exact h1
  refine ⟨?_, ?_, ?_⟩
  · have h1 := norm_sub_p1Interp_le hM0 (hu.hasFDerivWithinAt K) hL hh hx
    rw [p1Interp, ← vertexAffine_apply, ← norm_neg, neg_sub, Real.norm_eq_abs] at h1
    refine h1.trans ?_
    have h2 : (0 : ℝ) ≤ 1 / Fintype.card (Fin (n + 2)) := by positivity
    have h3 : 0 ≤ M * h ^ 2 / 4 := by positivity
    nlinarith
  · set z := (d.ε K)⁻¹ • q K x - affineGrad (vertexAffine (b K) fun i => u (b K i))
    have h1 := norm_fderiv_sub_p1Interp_le hM0 (hu.hasFDerivWithinAt K) hL hh hx z
    have h2 : ∑ i, ((b K).coord i).linear z • u (b K i) -
        ((d.ε K)⁻¹ • innerSL ℝ (q K x)) z = -⟪z, z⟫_ℝ := by
      have h3 : (vertexAffine (b K) fun i => u (b K i)).linear z =
          ∑ i, ((b K).coord i).linear z • u (b K i) := vertexAffine_linear _ _ _
      rw [← h3, ← inner_affineGrad]
      change _ - (d.ε K)⁻¹ * ⟪q K x, z⟫_ℝ = _
      rw [← real_inner_smul_left, ← inner_sub_left, ← inner_neg_left, neg_sub]
    rw [h2, norm_neg, real_inner_self_eq_norm_sq, Real.norm_of_nonneg (sq_nonneg _)] at h1
    have h4 : M / 2 * h ^ 2 * ∑ i, |((b K).coord i).linear z| ≤ M * h * s / 2 * ‖z‖ := by
      have h5 := mul_le_mul_of_nonneg_left (hs z) (by positivity : 0 ≤ M * h / 2)
      calc _ = M * h / 2 * (h * ∑ i, |((b K).coord i).linear z|) := by ring
        _ ≤ _ := h5
        _ = _ := by ring
    have h6 := h1.trans h4
    rcases (norm_nonneg z).eq_or_lt with h7 | h7
    · -- `s` is not negative, as one sees with the direction of an edge
      have h8 : 0 < ‖b K 0 - b K 1‖ := norm_pos_iff.2 (sub_ne_zero.2
        ((b K).ind.injective.ne zero_ne_one))
      have h9 : 0 ≤ s := nonneg_of_mul_nonneg_left
        ((mul_nonneg hh0 (sum_nonneg fun i _ => abs_nonneg _)).trans (hs _)) h8
      rw [← h7]
      positivity
    · rw [sq] at h6
      exact le_of_mul_le_mul_right h6 h7
  · have h1 := (abs_trace_le (q' K x)).trans
      (mul_le_mul_of_nonneg_left (hM x hx) (Nat.cast_nonneg _))
    rw [finrank_eq_of_affineBasis (b K)] at h1
    push_cast at h1
    linarith

omit [FiniteDimensional ℝ V] [BorelSpace V] [μ.IsAddHaarMeasure] in
/-- A sum of averages is bounded with the bounds at the points. -/
theorem sum_average_le {φ : 𝒯 → V → ℝ} {C : 𝒯 → ℝ}
    (hφ : ∀ K, ContinuousOn (φ K) (convexHull ℝ (Set.range (b K))))
    (h : ∀ K, ∀ x ∈ convexHull ℝ (Set.range (b K)), φ K x ≤ C K) :
    ∑ K, μ.real (convexHull ℝ (Set.range (b K))) * simplexAverage (b K) (φ K) ≤
      ∑ K, μ.real (convexHull ℝ (Set.range (b K))) * C K := by
  refine sum_le_sum fun K _ => mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
  exact (simplexAverage_mono (hφ K) continuousOn_const (h K)).trans_eq (simplexAverage_const _ _)

omit [FiniteDimensional ℝ V] [BorelSpace V] [μ.IsAddHaarMeasure] in
theorem brokenNorm_sq_le {a C : 𝒯 → ℝ} (ha : ∀ K, 0 ≤ a K) {φ : 𝒯 → V → ℝ}
    (hφ : ∀ K, ContinuousOn (φ K) (convexHull ℝ (Set.range (b K))))
    (h : ∀ K, ∀ x ∈ convexHull ℝ (Set.range (b K)), |φ K x| ≤ C K) :
    brokenNorm μ b a φ ^ 2 ≤ ∑ K, μ.real (convexHull ℝ (Set.range (b K))) * (a K * C K ^ 2) := by
  rw [brokenNorm_sq μ ha]
  refine sum_le_sum fun K _ => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (ha K))
    measureReal_nonneg
  exact (simplexAverage_mono ((hφ K).pow 2) continuousOn_const fun x hx =>
    sq_le_sq.2 ((h K x hx).trans (le_abs_self _))).trans_eq (simplexAverage_const _ _)

/-- **Convergence of the stabilized method**, for every parameter. On the simplex `K`: `M` bounds
the second derivatives of `u`, `h` the edges, `s` is the shape constant, `B` and `C` bound the
velocity and the reaction. -/
theorem supg_error_interp (hd : d.IsAdmissible b ρ) (hb : IsConformingMesh b 𝓑)
    (hu : IsTransportSolution b 𝓑 d f u q q') (hg : IsSUPGSolution μ b 𝓑 d ρ f g)
    {M h s B C : 𝒯 → ℝ} (hh : ∀ K i j, ‖b K i - b K j‖ ≤ h K)
    (hs : ∀ K v, h K * ∑ i, |((b K).coord i).linear v| ≤ s K * ‖v‖)
    (hM : ∀ K, ∀ x ∈ convexHull ℝ (Set.range (b K)), ‖q' K x‖ ≤ d.ε K * M K)
    (hB : ∀ K, ∀ x ∈ convexHull ℝ (Set.range (b K)), ‖d.β x‖ ≤ B K)
    (hC : ∀ K, ∀ x ∈ convexHull ℝ (Set.range (b K)), |d.σ K x| ≤ C K) :
    supgNormSq μ b d (fun K x => (d.ε K)⁻¹ • q K x - affineGrad (g K)) (fun K x => u x - g K x) ≤
      ∑ K, μ.real (convexHull ℝ (Set.range (b K))) * (M K ^ 2 *
        (5 * d.ε K * (h K * s K) ^ 2 + 3 * h K ^ 4 / d.δ K + 20 * (1 + ρ ^ 2) * d.δ K *
          ((n + 1) * d.ε K + B K * (h K * s K) / 2 + C K * h K ^ 2 / 4) ^ 2)) := by
  set p : 𝒯 → V →ᵃ[ℝ] ℝ := fun K => vertexAffine (b K) fun i => u (b K i)
  have hp : IsP1Family b 𝓑 p := isP1Family_vertexAffine fun K i h a ha =>
    hu.eq_zero K i h a (subset_convexHull ℝ _ ha)
  have hI := fun K x hx => hu.interp_error hd (hh K) (hs K) (hM K) (x := x) hx
  set ω : 𝒯 → ℝ := fun K => μ.real (convexHull ℝ (Set.range (b K)))
  set η : 𝒯 → V → ℝ := fun K x => u x - p K x
  set η' : 𝒯 → V → V := fun K x => (d.ε K)⁻¹ • q K x - affineGrad (p K)
  set r : 𝒯 → ℝ := fun K => (n + 1) * d.ε K + B K * (h K * s K) / 2 + C K * h K ^ 2 / 4
  have hδ := hd.parameter_pos
  have hε := hd.diffusion_pos
  have hmem : ∀ K, b K 0 ∈ convexHull ℝ (Set.range (b K)) := fun K =>
    subset_convexHull ℝ _ (Set.mem_range_self 0)
  have hM0 : ∀ K, 0 ≤ M K := fun K =>
    nonneg_of_mul_nonneg_right ((norm_nonneg _).trans (hM K _ (hmem K))) (hε K)
  have hh0 : ∀ K, 0 ≤ h K := fun K => (norm_nonneg _).trans (hh K 0 0)
  have hB0 : ∀ K, 0 ≤ B K := fun K => (norm_nonneg _).trans (hB K _ (hmem K))
  have hC0 : ∀ K, 0 ≤ C K := fun K => (abs_nonneg _).trans (hC K _ (hmem K))
  -- continuity
  have huc : ∀ K, ContinuousOn (η K) (convexHull ℝ (Set.range (b K))) := fun K =>
    ContinuousOn.fun_sub (fun x hx => (hu.hasFDerivWithinAt K x hx).continuousWithinAt)
      (p K).continuous_of_finiteDimensional.continuousOn
  have huc' : ∀ K, ContinuousOn (η' K) (convexHull ℝ (Set.range (b K))) := fun K =>
    ContinuousOn.fun_sub (ContinuousOn.fun_const_smul (fun x hx =>
      (hu.hasFDerivWithinAt_flux K x hx).continuousWithinAt) _) continuousOn_const
  have hop : ∀ K, ContinuousOn (fun x => d.operator K (η' K x) (η K x)
      (-LinearMap.trace ℝ V (q' K x)) x) (convexHull ℝ (Set.range (b K))) := fun K => by
    have h1 : Continuous fun L : V →L[ℝ] V => LinearMap.trace ℝ V L :=
      ((LinearMap.trace ℝ V).comp (ContinuousLinearMap.coeLM ℝ)).continuous_of_finiteDimensional
    exact ((h1.comp_continuousOn (hu.continuousOn K)).fun_neg.fun_add
      ((hd.continuousOn_velocity K).inner (𝕜 := ℝ) (huc' K))).fun_add
        ((hd.continuousOn K).fun_mul (huc K))
  -- the bounds at the points
  have hm : ∀ K, ∀ x ∈ convexHull ℝ (Set.range (b K)), d.reaction K x ≤ (d.δ K)⁻¹ :=
    fun K x hx => by
      have h1 := hd.parameter_le K x hx
      have h2 := mul_nonneg (mul_nonneg (sq_nonneg ρ) (hδ K).le) (hd.reaction_nonneg K x hx)
      rw [← one_div, le_div_iff₀ (hδ K)]
      linarith
  have hβη : ∀ K, ∀ x ∈ convexHull ℝ (Set.range (b K)),
      |⟪d.β x, η' K x⟫_ℝ| ≤ M K * (B K * (h K * s K) / 2) := fun K x hx => by
    refine (abs_real_inner_le_norm _ _).trans ?_
    refine (mul_le_mul (hB K x hx) (hI K x hx).2.1 (norm_nonneg _) (hB0 K)).trans_eq (by ring)
  have hση : ∀ K, ∀ x ∈ convexHull ℝ (Set.range (b K)),
      |d.σ K x * η K x| ≤ M K * (C K * h K ^ 2 / 4) := fun K x hx => by
    rw [abs_mul]
    exact (mul_le_mul (hC K x hx) (hI K x hx).1 (abs_nonneg _) (hC0 K)).trans_eq (by ring)
  have hR : ∀ K, ∀ x ∈ convexHull ℝ (Set.range (b K)), |d.operator K (η' K x) (η K x)
      (-LinearMap.trace ℝ V (q' K x)) x| ≤ M K * r K := fun K x hx => by
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_neg]
    have h1 := (hI K x hx).2.2
    have h2 := hβη K x hx
    have h3 := hση K x hx
    simp only [r]
    linarith
  have hS : ∀ K, ∀ x ∈ convexHull ℝ (Set.range (b K)),
      d.δ K * d.skew K (η' K x) (η K x) x ^ 2 ≤
        M K ^ 2 * (2 * (d.δ K * r K ^ 2) + h K ^ 4 / d.δ K / 8) := fun K x hx => by
    have h1 : |d.reaction K x * η K x| ≤ M K * h K ^ 2 / (4 * d.δ K) := by
      rw [abs_mul, abs_of_nonneg (hd.reaction_nonneg K x hx)]
      refine (mul_le_mul (hm K x hx) (hI K x hx).1 (abs_nonneg _)
        (inv_nonneg.2 (hδ K).le)).trans_eq ?_
      have := (hδ K).ne'
      field_simp
    have h2 : |d.skew K (η' K x) (η K x) x| ≤ M K * r K + M K * h K ^ 2 / (4 * d.δ K) := by
      have h3 : d.skew K (η' K x) (η K x) x =
          ⟪d.β x, η' K x⟫_ℝ + d.σ K x * η K x - d.reaction K x * η K x := by
        simp only [TransportData.skew, TransportData.reaction]
        ring
      have h4 : 0 ≤ M K * ((n + 1) * d.ε K) :=
        mul_nonneg (hM0 K) (mul_nonneg (by positivity) (hε K).le)
      have h5 := abs_add_le (⟪d.β x, η' K x⟫_ℝ) (d.σ K x * η K x)
      rw [h3]
      refine (abs_sub _ _).trans ?_
      have h6 := hβη K x hx
      have h7 := hση K x hx
      simp only [r]
      linarith
    have h3 := mul_le_mul_of_nonneg_left (sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2) (hδ K).le
    refine h3.trans ?_
    have h4 : M K ^ 2 * (2 * (d.δ K * r K ^ 2) + h K ^ 4 / d.δ K / 8) -
        d.δ K * (M K * r K + M K * h K ^ 2 / (4 * d.δ K)) ^ 2 =
          d.δ K * (M K * r K - M K * h K ^ 2 / (4 * d.δ K)) ^ 2 := by
      have := (hδ K).ne'
      field_simp
      ring
    have h5 := mul_nonneg (hδ K).le (sq_nonneg (M K * r K - M K * h K ^ 2 / (4 * d.δ K)))
    linarith
  have hE : ∀ K, ∀ x ∈ convexHull ℝ (Set.range (b K)),
      d.ε K * ‖η' K x‖ ^ 2 + d.reaction K x * η K x ^ 2 ≤
        M K ^ 2 * (d.ε K * (h K * s K) ^ 2 / 4 + h K ^ 4 / d.δ K / 16) := fun K x hx => by
    have h1 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hI K x hx).2.1 2) (hε K).le
    have h2 := mul_le_mul (hm K x hx) (pow_le_pow_left₀ (abs_nonneg _) (hI K x hx).1 2)
      (sq_nonneg _) (inv_nonneg.2 (hδ K).le)
    rw [sq_abs] at h2
    refine (add_le_add h1 h2).trans_eq ?_
    have := (hδ K).ne'
    field_simp
    ring
  -- the norms on the mesh
  set X := ∑ K, ω K * (M K ^ 2 * (d.ε K * (h K * s K) ^ 2))
  set Y := ∑ K, ω K * (M K ^ 2 * (h K ^ 4 / d.δ K))
  set W := ∑ K, ω K * (M K ^ 2 * (d.δ K * r K ^ 2))
  have h1 : transportEnergy μ b d η' η ≤ X / 4 + Y / 16 := by
    refine (sum_average_le (fun K => ((continuousOn_const (c := d.ε K)).fun_mul
      ((huc' K).norm.fun_pow 2)).fun_add ((hd.continuousOn_reaction K).fun_mul
        ((huc K).fun_pow 2))) hE).trans_eq ?_
    simp only [X, Y, sum_div, ← sum_add_distrib]
    exact sum_congr rfl fun K _ => by ring
  have h2 : supgNormSq μ b d η' η ≤ X / 4 + Y / 16 + (2 * W + Y / 8) := by
    refine add_le_add h1 ((sum_average_le (fun K => (continuousOn_const (c := d.δ K)).fun_mul
      ((hd.continuousOn_skew (huc' K) (huc K)).fun_pow 2)) hS).trans_eq ?_)
    simp only [W, Y, sum_div, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun K _ => by ring
  have h3 : brokenNorm μ b d.δ (fun K x => d.operator K (η' K x) (η K x)
      (-LinearMap.trace ℝ V (q' K x)) x) ^ 2 ≤ W := by
    refine (brokenNorm_sq_le (fun K => (hδ K).le) hop hR).trans_eq ?_
    exact sum_congr rfl fun K _ => by ring
  have h4 : brokenNorm μ b (fun K => (d.δ K)⁻¹) η ^ 2 ≤ Y / 16 := by
    refine (brokenNorm_sq_le (fun K => (inv_pos.2 (hδ K)).le) huc
      fun K x hx => (hI K x hx).1).trans_eq ?_
    simp only [Y, sum_div]
    exact sum_congr rfl fun K _ => by ring
  have hmain := supg_error hd hb hu hg hp
  have h5 : supgNormSq μ b d (fun K _ => affineGrad (p K - g K)) (fun K x => (p K - g K) x) ≤
      8 * (X / 4 + Y / 16 + Y / 16 + (1 + ρ ^ 2) * W) := by
    have hE0 : 0 ≤ transportEnergy μ b d η' η := by
      rw [show transportEnergy μ b d η' η = transportEnergy μ b d
        (fun K x => ((hu.jet - affineJet b p).val K x).1)
          (fun K x => ((hu.jet - affineJet b p).val K x).2.1) from rfl, ← norm_energyOp_sq hd]
      positivity
    have hN : 0 ≤ supgNormSq μ b d (fun K _ => affineGrad (p K - g K))
        fun K x => (p K - g K) x := by
      have h6 := residualNorm_sq_eq (μ := μ) hd (affineJet b fun K => p K - g K)
      exact (sq_nonneg _).trans_eq h6
    have h6 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hmain 2
    rw [Real.sq_sqrt hN, mul_pow, Real.sq_sqrt (by positivity)] at h6
    refine h6.trans ?_
    have h7 := Real.sq_sqrt hE0
    have h8 := mul_le_mul_of_nonneg_left h3 (sq_nonneg ρ)
    have h9 := sq_abs ρ
    set E := √(transportEnergy μ b d η' η)
    set R := brokenNorm μ b d.δ fun K x => d.operator K (η' K x) (η K x)
      (-LinearMap.trace ℝ V (q' K x)) x
    set Z := brokenNorm μ b (fun K => (d.δ K)⁻¹) η
    have h10 : (|ρ| * R) ^ 2 = ρ ^ 2 * R ^ 2 := by rw [mul_pow, h9]
    nlinarith [sq_nonneg (E - |ρ| * R), sq_nonneg (Z - R)]
  have h6 : supgNormSq μ b d (fun K x => (d.ε K)⁻¹ • q K x - affineGrad (g K))
      (fun K x => u x - g K x) ≤ 2 * supgNormSq μ b d η' η +
        2 * supgNormSq μ b d (fun K _ => affineGrad (p K - g K)) fun K x => (p K - g K) x := by
    have h6 := residualNorm_add_le (G := TransportData.energyOp μ hd)
      (A := TransportData.skewOp μ hd) (hu.jet - affineJet b p) (affineJet b fun K => p K - g K)
    have h7 : (hu.jet - affineJet b p) + (affineJet b fun K => p K - g K) =
        hu.jet - affineJet b g := by
      rw [← affineJet_sub, sub_add_sub_cancel]
    have h8 := residualNorm_sq_eq (μ := μ) hd (hu.jet - affineJet b g)
    have h9 := residualNorm_sq_eq (μ := μ) hd (hu.jet - affineJet b p)
    have h10 := residualNorm_sq_eq (μ := μ) hd (affineJet b fun K => p K - g K)
    rw [h7] at h6
    have h11 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h6 2
    refine h8.symm.trans_le (h11.trans ?_)
    refine (add_sq_le).trans_eq ?_
    rw [h9, h10, mul_add]
    rfl
  have h7 : 0 ≤ W := (sq_nonneg _).trans h3
  have h8 : ∑ K, ω K * (M K ^ 2 * (5 * d.ε K * (h K * s K) ^ 2 + 3 * h K ^ 4 / d.δ K +
      20 * (1 + ρ ^ 2) * d.δ K * r K ^ 2)) = 5 * X + 3 * Y + 20 * (1 + ρ ^ 2) * W := by
    simp only [X, Y, W, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun K _ => by ring
  rw [h8]
  have h9 : 0 ≤ X := sum_nonneg fun K _ => mul_nonneg measureReal_nonneg
    (mul_nonneg (sq_nonneg _) (mul_nonneg (hε K).le (sq_nonneg _)))
  have h10 : 0 ≤ Y := by linarith [(sq_nonneg _).trans h4]
  nlinarith [mul_nonneg (sq_nonneg ρ) h7]

/-- **Advection dominated problems**: with `δ = h / (2 B)`, if the local Péclet number
`B h / (2 ε)` is at least one and the reaction is not stiff, the square of the error is of order
`h ^ 3`, with constants that depend only on the dimension and on the shape. -/
theorem supg_error_advection (hd : d.IsAdmissible b ρ) (hb : IsConformingMesh b 𝓑)
    (hu : IsTransportSolution b 𝓑 d f u q q') (hg : IsSUPGSolution μ b 𝓑 d ρ f g)
    {M h s B C : 𝒯 → ℝ} (hh : ∀ K i j, ‖b K i - b K j‖ ≤ h K)
    (hs : ∀ K v, h K * ∑ i, |((b K).coord i).linear v| ≤ s K * ‖v‖)
    (hM : ∀ K, ∀ x ∈ convexHull ℝ (Set.range (b K)), ‖q' K x‖ ≤ d.ε K * M K)
    (hB : ∀ K, ∀ x ∈ convexHull ℝ (Set.range (b K)), ‖d.β x‖ ≤ B K)
    (hC : ∀ K, ∀ x ∈ convexHull ℝ (Set.range (b K)), |d.σ K x| ≤ C K)
    (hδ : ∀ K, d.δ K = h K / (2 * B K)) (hPe : ∀ K, 2 * d.ε K ≤ B K * h K)
    (hCB : ∀ K, C K * h K ≤ B K) :
    supgNormSq μ b d (fun K x => (d.ε K)⁻¹ • q K x - affineGrad (g K)) (fun K x => u x - g K x) ≤
      ∑ K, μ.real (convexHull ℝ (Set.range (b K))) * ((5 / 2 * s K ^ 2 + 6 +
        5 / 8 * (1 + ρ ^ 2) * (2 * (n + 1) + 2 * s K + 1) ^ 2) * (M K ^ 2 * B K * h K ^ 3)) := by
  refine (supg_error_interp hd hb hu hg hh hs hM hB hC).trans
    (sum_le_sum fun K _ => mul_le_mul_of_nonneg_left ?_ measureReal_nonneg)
  have hε := hd.diffusion_pos K
  have hx : b K 0 ∈ convexHull ℝ (Set.range (b K)) :=
    subset_convexHull ℝ _ (Set.mem_range_self 0)
  have h1 : 0 < ‖b K 0 - b K 1‖ := norm_pos_iff.2 (sub_ne_zero.2
    ((b K).ind.injective.ne zero_ne_one))
  have hh0 : 0 < h K := h1.trans_le (hh K 0 1)
  have hB0 : 0 < B K := pos_of_mul_pos_left ((mul_pos two_pos hε).trans_le (hPe K)) hh0.le
  have hC0 : 0 ≤ C K := (abs_nonneg _).trans (hC K _ hx)
  have hs0 : 0 ≤ s K := nonneg_of_mul_nonneg_left
    ((mul_nonneg hh0.le (sum_nonneg fun i _ => abs_nonneg _)).trans (hs K _)) h1
  have h2 : (n + 1) * d.ε K + B K * (h K * s K) / 2 + C K * h K ^ 2 / 4 ≤
      B K * h K * (2 * (n + 1) + 2 * s K + 1) / 4 := by
    have h3 := mul_le_mul_of_nonneg_left (hPe K) (by positivity : (0 : ℝ) ≤ n + 1)
    have h4 := mul_le_mul_of_nonneg_right (hCB K) hh0.le
    nlinarith
  have h3 : 0 ≤ (n + 1) * d.ε K + B K * (h K * s K) / 2 + C K * h K ^ 2 / 4 := by positivity
  have h4 := pow_le_pow_left₀ h3 h2 2
  have h5 : 5 * d.ε K * (h K * s K) ^ 2 ≤ 5 / 2 * s K ^ 2 * (B K * h K ^ 3) := by
    have h6 := mul_le_mul_of_nonneg_right (hPe K) (sq_nonneg (h K * s K))
    nlinarith
  have h6 : 3 * h K ^ 4 / d.δ K = 6 * (B K * h K ^ 3) := by
    rw [hδ]
    field_simp
    ring
  have h7 : 20 * (1 + ρ ^ 2) * d.δ K *
      ((n + 1) * d.ε K + B K * (h K * s K) / 2 + C K * h K ^ 2 / 4) ^ 2 ≤
        5 / 8 * (1 + ρ ^ 2) * (2 * (n + 1) + 2 * s K + 1) ^ 2 * (B K * h K ^ 3) := by
    have h8 : 0 ≤ 20 * (1 + ρ ^ 2) * d.δ K := mul_nonneg (by positivity) (hd.parameter_pos K).le
    refine (mul_le_mul_of_nonneg_left h4 h8).trans_eq ?_
    rw [hδ]
    field_simp
    ring
  calc _ ≤ M K ^ 2 * (5 / 2 * s K ^ 2 * (B K * h K ^ 3) + 6 * (B K * h K ^ 3) +
        5 / 8 * (1 + ρ ^ 2) * (2 * (n + 1) + 2 * s K + 1) ^ 2 * (B K * h K ^ 3)) := by
        rw [h6]
        gcongr
    _ = _ := by ring

/-! ### Existence and uniqueness -/

omit [MeasurableSpace V] [BorelSpace V] [Fintype 𝒯] [FiniteDimensional ℝ V] in
/-- A continuous affine function belongs to the Crouzeix-Raviart space. -/
theorem IsP1Family.isCRFamily (hg : IsP1Family b 𝓑 g) : IsCRFamily b 𝓑 g := by
  refine ⟨fun K L i j h => ?_, fun K i h => ?_⟩
  · refine (simplexAverage_congr fun x hx => hg.continuous K L i j h x hx).trans ?_
    exact simplexAverage_eq_of_range_eq ((b K).ind.injective.comp Fin.succAbove_right_injective)
      ((b L).ind.injective.comp Fin.succAbove_right_injective) h _
  · exact (simplexAverage_congr fun x hx => hg.eq_zero K i h x hx).trans (simplexAverage_const _ _)

/-- The right hand side of the method, on jets. -/
noncomputable def loadL (d : TransportData 𝒯 V) (ρ : ℝ) (f : 𝒯 → V → ℝ) (K : 𝒯) (x : V) :
    Jet V →L[ℝ] ℝ :=
  f K x • (TransportData.valueL V + d.δ K • (d.skewL K x + ρ • d.symmL K x))

omit [MeasurableSpace V] [BorelSpace V] [Fintype 𝒯] in
theorem continuousOn_loadL (hd : d.IsAdmissible b ρ)
    (hf : ∀ K, ContinuousOn (f K) (convexHull ℝ (Set.range (b K)))) (K : 𝒯) :
    ContinuousOn (loadL d ρ f K) (convexHull ℝ (Set.range (b K))) :=
  (hf K).smul (continuousOn_const.add (((TransportData.continuousOn_skewL hd K).add
    ((TransportData.continuousOn_symmL hd K).fun_const_smul ρ)).fun_const_smul (d.δ K)))

/-- The right hand side of the method, as a linear form. -/
noncomputable def loadForm (μ : Measure V) (hd : d.IsAdmissible b ρ)
    (hf : ∀ K, ContinuousOn (f K) (convexHull ℝ (Set.range (b K)))) :
    brokenContinuous b (Jet V) →ₗ[ℝ] ℝ where
  toFun v := BrokenL2.integral μ (BrokenL2.mul μ (loadL d ρ f) (continuousOn_loadL hd hf) v)
  map_add' v w := by rw [map_add]; exact map_add (BrokenL2.integral μ) _ _
  map_smul' r v := by rw [map_smul]; exact map_smul (BrokenL2.integral μ) _ _

/-- The form for two discrete functions is the right hand side plus the equation of the method. -/
theorem form_affineJet (hd : d.IsAdmissible b ρ) (hb : IsConformingMesh b 𝓑)
    (hf : ∀ K, ContinuousOn (f K) (convexHull ℝ (Set.range (b K))))
    (hg : IsP1Family b 𝓑 g) (hw : IsP1Family b 𝓑 w) :
    TransportData.form μ hd (affineJet b g) (affineJet b w) = loadForm μ hd hf (affineJet b w) +
      ∑ K, μ.real (convexHull ℝ (Set.range (b K))) *
        simplexAverage (b K) (fun x => d.ε K * ⟪affineGrad (g K), affineGrad (w K)⟫_ℝ +
          (⟪d.β x, affineGrad (g K)⟫_ℝ + d.σ K x * g K x - f K x) *
            (w K x + d.δ K * (d.skew K (affineGrad (w K)) (w K x) x +
              ρ * (d.reaction K x * w K x)))) := by
  have h1 := sum_transport_eq_zero (μ := μ) hd hb (φ := fun K => g K)
    (φ' := fun K _ => affineGrad (g K)) (fun K x _ => hasFDerivWithinAt_affineMap (g K) _ x)
    (fun K => continuousOn_const) hg.continuous hw
  have hgc : ∀ K, ContinuousOn (g K) (convexHull ℝ (Set.range (b K))) := fun K =>
    (g K).continuous_of_finiteDimensional.continuousOn
  have hwc : ∀ K, ContinuousOn (w K) (convexHull ℝ (Set.range (b K))) := fun K =>
    (w K).continuous_of_finiteDimensional.continuousOn
  have hβ := hd.continuousOn_velocity
  have hsw := fun K => hd.continuousOn_skew (K := K) (y := fun _ => affineGrad (w K))
    continuousOn_const (hwc K)
  have hsg := fun K => hd.continuousOn_skew (K := K) (y := fun _ => affineGrad (g K))
    continuousOn_const (hgc K)
  let ψ₁ : brokenContinuous b ℝ := ⟨_, fun K => ((hsg K).fun_mul (hwc K)).fun_add
    ((hgc K).fun_mul (hsw K))⟩
  let ψ₃ : brokenContinuous b ℝ := ⟨_, fun K => (continuousOn_const
    (c := d.ε K * ⟪affineGrad (g K), affineGrad (w K)⟫_ℝ)).fun_add
      (((((hβ K).inner (𝕜 := ℝ) (continuousOn_const (c := affineGrad (g K)))).fun_add
        ((hd.continuousOn K).fun_mul (hgc K))).fun_sub (hf K)).fun_mul
          ((hwc K).fun_add ((continuousOn_const (c := d.δ K)).fun_mul ((hsw K).fun_add
            ((continuousOn_const (c := ρ)).fun_mul
              ((hd.continuousOn_reaction K).fun_mul (hwc K)))))))⟩
  let ψ₄ : brokenContinuous b ℝ :=
    BrokenL2.mul μ (loadL d ρ f) (continuousOn_loadL hd hf) (affineJet b w)
  rw [TransportData.form_eq μ hd _ _ (ψ₄ + ψ₃ - (1 / 2 : ℝ) • ψ₁) fun K x hx => ?_, map_sub,
    map_add, map_smul]
  · have h4 : BrokenL2.integral μ ψ₁ = 0 := h1
    rw [h4, smul_zero, sub_zero]
    rfl
  · change f K x * (w K x + d.δ K * (d.skew K (affineGrad (w K)) (w K x) x +
        ρ * (0 + d.reaction K x * w K x))) +
      (d.ε K * ⟪affineGrad (g K), affineGrad (w K)⟫_ℝ +
        (⟪d.β x, affineGrad (g K)⟫_ℝ + d.σ K x * g K x - f K x) *
          (w K x + d.δ K * (d.skew K (affineGrad (w K)) (w K x) x +
            ρ * (d.reaction K x * w K x)))) - 1 / 2 *
      (d.skew K (affineGrad (g K)) (g K x) x * w K x +
        g K x * d.skew K (affineGrad (w K)) (w K x) x) =
      d.integrand ρ K x (affineGrad (g K), g K x, 0) (affineGrad (w K), w K x, 0)
    simp only [TransportData.integrand, TransportData.skew, TransportData.reaction]
    ring

omit [MeasurableSpace V] [BorelSpace V] [Fintype 𝒯] [FiniteDimensional ℝ V] in
theorem IsP1Family.smul_add (hg : IsP1Family b 𝓑 g) (hw : IsP1Family b 𝓑 w) (r : ℝ) :
    IsP1Family b 𝓑 (r • g + w) where
  continuous K L i j h x hx := by
    change r * g K x + w K x = r * g L x + w L x
    rw [hg.continuous K L i j h x hx, hw.continuous K L i j h x hx]
  eq_zero K i h x hx := by
    change r * g K x + w K x = 0
    rw [hg.eq_zero K i h x hx, hw.eq_zero K i h x hx, mul_zero, add_zero]

omit [MeasurableSpace V] [Fintype 𝒯] [BorelSpace V] in
theorem affineJet_smul_add (r : ℝ) (g w : 𝒯 → V →ᵃ[ℝ] ℝ) :
    affineJet b (r • g + w) = r • affineJet b g + affineJet b w := by
  refine Subtype.ext (funext fun K => funext fun x => ?_)
  change (affineGrad (r • g K + w K), r * g K x + w K x, (0 : ℝ)) =
    (r • affineGrad (g K) + affineGrad (w K), r * g K x + w K x, r * 0 + 0)
  have h : affineGrad (r • g K + w K) = r • affineGrad (g K) + affineGrad (w K) := by
    refine ext_inner_right ℝ fun v => ?_
    rw [inner_add_left, real_inner_smul_left, inner_affineGrad, inner_affineGrad, inner_affineGrad]
    rfl
  rw [h, mul_zero, zero_add]

omit [BorelSpace V] in
/-- **The energy is definite** on the discrete space. -/
theorem IsP1Family.eq_zero_of_energy (hd : d.IsAdmissible b ρ) (hg : IsP1Family b 𝓑 g)
    (hc : ∀ K, ∃ L i, (faceGraph b).Reachable K L ∧ meshFace b L i ∈ 𝓑)
    (h : transportEnergy μ b d (fun K _ => affineGrad (g K)) (fun K => g K) ≤ 0) : g = 0 := by
  have hω : ∀ K, 0 < μ.real (convexHull ℝ (Set.range (b K))) := fun K => by
    have h1 : IsCompact (convexHull ℝ (Set.range (b K))) :=
      (Set.finite_range (b K)).isCompact_convexHull (𝕜 := ℝ)
    exact ENNReal.toReal_pos (Measure.measure_pos_of_nonempty_interior _
      ⟨_, (b K).centroid_mem_interior_convexHull⟩).ne' h1.measure_lt_top.ne
  have h1 : ∑ K, μ.real (convexHull ℝ (Set.range (b K))) *
      (d.ε K * ‖affineGrad (g K)‖ ^ 2) ≤ 0 := by
    refine le_trans (sum_le_sum fun K _ => mul_le_mul_of_nonneg_left ?_ (hω K).le) h
    rw [← simplexAverage_const (b K) (d.ε K * ‖affineGrad (g K)‖ ^ 2)]
    refine simplexAverage_mono continuousOn_const (continuousOn_const.fun_add
      ((hd.continuousOn_reaction K).fun_mul
        ((g K).continuous_of_finiteDimensional.continuousOn.fun_pow 2))) fun x hx => ?_
    exact le_add_of_nonneg_right (mul_nonneg (hd.reaction_nonneg K x hx) (sq_nonneg _))
  have h2 : ∀ K, 0 ≤ μ.real (convexHull ℝ (Set.range (b K))) *
      (d.ε K * ‖affineGrad (g K)‖ ^ 2) := fun K =>
    mul_nonneg (hω K).le (mul_nonneg (hd.diffusion_pos K).le (sq_nonneg _))
  refine hg.isCRFamily.eq_zero (fun K => ?_) hc
  have h3 := (sum_eq_zero_iff_of_nonneg fun K _ => h2 K).1
    (le_antisymm h1 (sum_nonneg fun K _ => h2 K)) K (mem_univ K)
  have h4 : affineGrad (g K) = 0 := by
    simpa [(hω K).ne', (hd.diffusion_pos K).ne'] using h3
  ext v
  rw [← inner_affineGrad, h4, inner_zero_left]
  rfl

/-- **Existence and uniqueness** of the discrete solution, if every simplex is connected to the
boundary through the faces. -/
theorem existsUnique_supg (hd : d.IsAdmissible b ρ) (hb : IsConformingMesh b 𝓑)
    (hf : ∀ K, ContinuousOn (f K) (convexHull ℝ (Set.range (b K))))
    (hc : ∀ K, ∃ L i, (faceGraph b).Reachable K L ∧ meshFace b L i ∈ 𝓑) :
    ∃! g, IsSUPGSolution μ b 𝓑 d ρ f g := by
  -- the values at the vertices are the coordinates
  let P : (𝒯 → Fin (n + 2) → ℝ) →ₗ[ℝ] 𝒯 → V →ᵃ[ℝ] ℝ :=
    { toFun := fun c K => vertexAffine (b K) (c K)
      map_add' := fun c c' => funext fun K => by
        ext x; simp [vertexAffine_apply, mul_add, sum_add_distrib]
      map_smul' := fun r c => funext fun K => by
        ext x; simp [vertexAffine_apply, mul_sum, mul_left_comm] }
  have hP : ∀ g : 𝒯 → V →ᵃ[ℝ] ℝ, P (fun K i => g K (b K i)) = g := fun g => funext fun K => by
    ext x
    exact (vertexAffine_apply _ _ x).trans (affine_apply_eq_sum (b K) (g K) x).symm
  have hP' : ∀ c, (fun K i => P c K (b K i)) = c := fun c => funext fun K => funext fun i =>
    vertexAffine_vertex _ _ i
  have hj : affineJet b (0 : 𝒯 → V →ᵃ[ℝ] ℝ) = 0 := by
    have h := affineJet_smul_add (b := b) 1 (0 : 𝒯 → V →ᵃ[ℝ] ℝ) 0
    rw [smul_zero, zero_add, one_smul] at h
    exact (add_eq_left.1 h.symm)
  let J : (𝒯 → V →ᵃ[ℝ] ℝ) →ₗ[ℝ] brokenContinuous b (Jet V) :=
    { toFun := affineJet b
      map_add' := fun g w => by
        have h := affineJet_smul_add (b := b) 1 g w
        rwa [one_smul, one_smul] at h
      map_smul' := fun r g => by
        have h := affineJet_smul_add (b := b) r g 0
        rwa [add_zero, hj, add_zero] at h }
  let S : Submodule ℝ (𝒯 → Fin (n + 2) → ℝ) :=
    { carrier := {c | IsP1Family b 𝓑 (P c)}
      add_mem' := fun {c c'} h h' => by
        have h1 := h.smul_add h' 1
        rw [one_smul, ← map_add] at h1
        exact h1
      zero_mem' := by
        change IsP1Family b 𝓑 (P 0)
        rw [map_zero]
        exact ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
      smul_mem' := fun r c h => by
        have h1 := h.smul_add h (r - 1)
        change IsP1Family b 𝓑 (P (r • c))
        rw [map_smul]
        convert h1 using 1
        module }
  have hS : ∀ c, IsSUPGSolution μ b 𝓑 d ρ f (P c) ↔ c ∈ S ∧ ∀ w ∈ S,
      (TransportData.form μ hd).compl₁₂ (J ∘ₗ P) (J ∘ₗ P) c w =
        (loadForm μ hd hf ∘ₗ J ∘ₗ P) w := fun c => by
    constructor
    · refine fun h => ⟨h.mem, fun w hw => ?_⟩
      have h1 := form_affineJet (μ := μ) hd hb hf h.mem hw
      rw [h.eq _ hw, add_zero] at h1
      exact h1
    · refine fun h => ⟨h.1, fun w hw => ?_⟩
      have h1 := h.2 (fun K i => w K (b K i)) (by change IsP1Family b 𝓑 (P _); rwa [hP])
      have h2 := form_affineJet (μ := μ) hd hb hf h.1 hw
      simp only [LinearMap.compl₁₂_apply, LinearMap.comp_apply, hP] at h1
      exact add_eq_left.1 (h2.symm.trans h1)
  have h1 := existsUnique_of_forall_self_eq_zero
    ((TransportData.form μ hd).compl₁₂ (J ∘ₗ P) (J ∘ₗ P)) S (fun c h h2 => by
      have h3 := residualForm_coercive (A := TransportData.skewOp μ hd)
        (TransportData.skewForm_self μ hd (affineJet b (P c)))
        (norm_symmOp_affineJet_le (μ := μ) hd (P c))
      have h4 : residualForm (TransportData.energyOp μ hd) (TransportData.skewForm μ hd)
        (TransportData.symmOp μ hd) (TransportData.skewOp μ hd) ρ (affineJet b (P c))
          (affineJet b (P c)) = 0 := h2
      rw [h4, residualNorm_sq, norm_energyOp_sq] at h3
      have h5 := IsP1Family.eq_zero_of_energy (μ := μ) hd h hc
        (by
          have h6 := sq_nonneg ‖TransportData.skewOp μ hd (affineJet b (P c))‖
          change transportEnergy μ b d (fun K x => ((affineJet b (P c)).val K x).1)
            (fun K x => ((affineJet b (P c)).val K x).2.1) ≤ 0
          linarith)
      rw [← hP' c, h5]
      rfl) (loadForm μ hd hf ∘ₗ J ∘ₗ P)
  obtain ⟨c, h2, h3⟩ := h1
  refine ⟨P c, (hS c).2 h2, fun g hg => ?_⟩
  rw [← hP g] at hg ⊢
  rw [h3 _ ((hS _).1 hg)]

end Mesh

end NumericalAnalysis
