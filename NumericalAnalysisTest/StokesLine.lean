/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FiniteElement.BrezziPitkaranta
public import NumericalAnalysisTest.MeshInfSup
public import NumericalAnalysisTest.PoissonMesh

/-!
# The problem of Stokes with a solution by hand

If the force is a gradient the fluid is at rest and the pressure is its potential, in any dimension.
On the interval `(0, 2)` with two elements and force one, the method of Brezzi and Pitkäranta has
the solution `v = 2 δ hat / (1 + 4 ν δ)`, `q = (x - 1) / (1 + 4 ν δ)`: the stabilization perturbs
the velocity and the pressure, and the error is proportional to `δ`.
-/

@[expose] public section

open Finset MeasureTheory
open scoped InnerProductSpace

namespace NumericalAnalysis.Test

attribute [-simp] AffineBasis.linear_eq_sumCoords

/-! ## The fluid at rest -/

section Rest

variable {n : ℕ} {𝒯 κ V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Fintype κ] {b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V} {𝓑 : Set (Set V)}

/-- The gradient of the potential. -/
noncomputable def gradient (p : V → ℝ) (x : V) : V :=
  (InnerProductSpace.toDual ℝ V).symm (fderiv ℝ p x)

/-- **The fluid at rest** in a field of forces with potential `p`. -/
theorem isStokesSolution_rest (o : OrthonormalBasis κ ℝ V) (ν : ℝ) {p : V → ℝ}
    (hp : ContDiff ℝ 1 p) :
    IsStokesSolution b 𝓑 o ν (fun _ => gradient p) 0 (fun _ _ => 0) (fun _ => p)
      (fun i _ x => -p x • o i) fun i _ x => -(fderiv ℝ p x).smulRight (o i) where
  velocity := ⟨fun _ _ _ => hasFDerivWithinAt_const _ _ _, fun _ => continuousOn_const⟩
  eq_zero _ _ _ _ := rfl
  divergence _ _ _ := map_zero _
  pressure _ := hp.continuous.continuousOn
  stress i _ x _ w := by
    rw [real_inner_smul_left, zero_apply, inner_zero_right]
    ring
  hasFDerivWithinAt i _ x _ := by
    have h := ((hp.differentiable one_ne_zero x).hasFDerivAt.smul_const (o i)).neg
    refine (h.congr_of_eventuallyEq (.of_forall fun y => ?_)).hasFDerivWithinAt
    exact neg_smul _ _
  continuousOn i _ := ((StrongDual.smulRightL ℝ V V).flip (o i) |>.continuous.comp
    (hp.continuous_fderiv one_ne_zero)).neg.continuousOn
  normal _ _ _ _ _ _ _ _ := rfl
  eq i _ x _ := by
    change -LinearMap.trace ℝ V (-((fderiv ℝ p x : V →ₗ[ℝ] ℝ).smulRight (o i))) = _
    rw [map_neg, neg_neg, LinearMap.trace_smulRight, real_inner_comm, gradient,
      InnerProductSpace.toDual_symm_apply]
    rfl

end Rest

/-! ## The discrete spaces on the interval `(0, 2)` -/

/-- The hat with value `s` in the middle. -/
def hatV (s : ℝ) (K : Bool) (x : ℝ) : ℝ := if K then s * (2 - x) else s * x

theorem fderiv_hatV (s : ℝ) (K : Bool) (x : ℝ) :
    fderiv ℝ (hatV s K) x = toMap (if K then -s else s) := by
  cases K
  · have h : HasDerivAt (hatV s false) (s * 1) x := (hasDerivAt_id x).const_mul s
    rw [mul_one] at h
    exact h.hasFDerivAt.fderiv
  · have h : HasDerivAt (hatV s true) (s * -1) x := ((hasDerivAt_id x).const_sub 2).const_mul s
    rw [mul_neg_one] at h
    exact h.hasFDerivAt.fderiv

theorem trace_toMap (c : ℝ) : LinearMap.trace ℝ ℝ (toMap c) = c := by
  rw [show toMap c = c • ContinuousLinearMap.id ℝ ℝ by ext; simp]
  simp

theorem nodes_two (K : Bool) :
    twoMesh unitSeg K 0 = (if K then 2 else 0) ∧ twoMesh unitSeg K 1 = 1 := by
  cases K
  · simp [twoMesh]
  · exact mirror_unitSeg

/-- **The velocities**: one number, the value in the middle. -/
theorem mem_velocity_two {w : Bool → ℝ → ℝ} :
    w ∈ lagrangeVelocity (twoMesh unitSeg) (twoBoundary unitSeg) 1 ↔ ∃ s, w = hatV s := by
  constructor
  · intro hw
    have h0 : ∀ K, w K (twoMesh unitSeg K 0) = 0 := fun K =>
      hw.trace_eq_zero K 1 ⟨K, 1, one_ne_zero, rfl⟩ _ (subset_convexHull ℝ _ ⟨0, rfl⟩)
    have h1 : w true 1 = w false 1 :=
      hw.trace_eq true false 0 0 (meshFace_zero unitSeg true false) _
        (subset_convexHull ℝ _ ⟨0, (nodes_two true).2⟩)
    refine ⟨w false 1, funext fun K => funext fun x => ?_⟩
    rw [eq_vertexAffine_of_mem_lagrange hw K, vertexAffine_apply, Fin.sum_univ_two, h0, smul_zero,
      zero_add, (nodes_two K).2]
    have h2 := (twoMesh unitSeg K).sum_coord_apply_eq_one x
    rw [Fin.sum_univ_two] at h2
    cases K
    · simp [twoMesh, hatV, mul_comm]
    · have h3 : (twoMesh unitSeg true).coord 0 x = -(1 - x) := by
        change (mirror unitSeg).coord 0 x = _
        rw [coord_mirror_zero, coord_unitSeg_zero]
      rw [h3] at h2
      rw [h1, smul_eq_mul, show (twoMesh unitSeg true).coord 1 x = 2 - x by linarith]
      exact mul_comm _ _
  · rintro ⟨s, rfl⟩
    have h := vertexAffine_mem_lagrange (b := twoMesh unitSeg) (𝓑 := twoBoundary unitSeg)
      (u := fun x => if x = 1 then s else 0) fun F hF x hx => by
        have h1 := zero_on_twoBoundary F hF x hx
        rw [ite_eq_right]
        rintro rfl
        norm_num at h1
    refine (congrArg (· ∈ lagrangeVelocity (twoMesh unitSeg) (twoBoundary unitSeg) 1)
      (funext fun K => funext fun x => ?_)).mpr h
    rw [vertexAffine_apply, Fin.sum_univ_two, (nodes_two K).1, (nodes_two K).2]
    have h2 := (twoMesh unitSeg K).sum_coord_apply_eq_one x
    rw [Fin.sum_univ_two] at h2
    cases K
    · simp [twoMesh, hatV, mul_comm]
    · have h3 : (twoMesh unitSeg true).coord 0 x = -(1 - x) := by
        change (mirror unitSeg).coord 0 x = _
        rw [coord_mirror_zero, coord_unitSeg_zero]
      rw [h3] at h2
      rw [show (twoMesh unitSeg true).coord 1 x = 2 - x by linarith]
      simp [hatV, mul_comm]

/-- An affine function with its value in the middle and its slope. -/
theorem affine_line (g : ℝ →ᵃ[ℝ] ℝ) (x : ℝ) : g x = g 1 + g.linear 1 * (x - 1) := by
  have h := g.map_vadd 1 (x - 1)
  rw [vadd_eq_add, vadd_eq_add, sub_add_cancel] at h
  have h1 : g.linear (x - 1) = (x - 1) * g.linear 1 := by
    conv_lhs => rw [← mul_one (x - 1), ← smul_eq_mul, map_smul, smul_eq_mul]
  rw [h, h1]
  ring

theorem average_affine_two (g : ℝ →ᵃ[ℝ] ℝ) :
    simplexAverage (twoMesh unitSeg false) g = g 1 - g.linear 1 / 2 ∧
      simplexAverage (twoMesh unitSeg true) g = g 1 + g.linear 1 / 2 := by
  have h (b : AffineBasis (Fin 2) ℝ ℝ) : simplexAverage b g = (g (b 0) + g (b 1)) / 2 := by
    rw [simplexAverage_affine, Fin.sum_univ_two]
    norm_num
    ring
  rw [h, h, (nodes_two false).1, (nodes_two false).2, (nodes_two true).1, (nodes_two true).2,
    affine_line g (if false = true then 2 else 0), affine_line g (if true = true then 2 else 0)]
  norm_num
  constructor <;> ring

/-- **The pressures**: one value in the middle and two slopes, with mean zero. -/
theorem mem_pressure_two {q : Bool → ℝ →ᵃ[ℝ] ℝ} :
    q ∈ p1Pressure volume (twoMesh unitSeg) ↔ q true 1 = q false 1 ∧
      2 * q false 1 + ((q true).linear 1 - (q false).linear 1) / 2 = 0 := by
  have h : ∑ K, volume.real (convexHull ℝ (Set.range (twoMesh unitSeg K))) *
      simplexAverage (twoMesh unitSeg K) (q K) =
        q true 1 + (q true).linear 1 / 2 + (q false 1 - (q false).linear 1 / 2) := by
    rw [Fintype.sum_bool, volume_two, volume_two, one_mul, one_mul, (average_affine_two _).1,
      (average_affine_two _).2]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : q true 1 = q false 1 := h1 true false 0 0 (meshFace_zero unitSeg true false) _
      (subset_convexHull ℝ _ ⟨0, (nodes_two true).2⟩)
    rw [h] at h2
    exact ⟨h3, by linarith⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun K L i j hf x hx => ?_, by rw [h]; linarith⟩
    by_cases hKL : K = L
    · rw [hKL]
    · obtain rfl := eq_zero_of_meshFace_eq unitSeg hKL hf
      have h3 : x = 1 := by
        have h4 : meshFace (twoMesh unitSeg) K 0 = {1} := by
          change Set.range (twoMesh unitSeg K ∘ Fin.succAbove 0) = _
          rw [Set.range_unique]
          exact congrArg _ (nodes_two K).2
        rw [h4, convexHull_singleton] at hx
        exact hx
      subst h3
      revert hKL
      cases K <;> cases L <;> simp [h1]

/-! ## The discrete solution of Brezzi and Pitkäranta -/

/-- The affine function with value `a` in the middle and slope `m`. -/
noncomputable def lin (a m : ℝ) : ℝ →ᵃ[ℝ] ℝ :=
  AffineMap.const ℝ ℝ a + m • (AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ 1)

theorem lin_apply (a m x : ℝ) : lin a m x = a + m * (x - 1) := by simp [lin]

theorem lin_linear (a m : ℝ) : (lin a m).linear 1 = m := by simp [lin]

theorem average_line (c₀ c₁ : ℝ) :
    simplexAverage (twoMesh unitSeg false) (fun x => c₀ + c₁ * x) = c₀ + c₁ / 2 ∧
      simplexAverage (twoMesh unitSeg true) (fun x => c₀ + c₁ * x) = c₀ + c₁ * (3 / 2) := by
  have h (x : ℝ) : c₀ + c₁ * x = lin (c₀ + c₁) c₁ x := by
    rw [lin_apply]
    ring
  rw [show (fun x => c₀ + c₁ * x) = lin (c₀ + c₁) c₁ from funext h, (average_affine_two _).1,
    (average_affine_two _).2, lin_apply, lin_linear]
  constructor <;> ring

variable {J : Type*} [Fintype J] (e : OrthonormalBasis J ℝ ℝ)

theorem sum_toMap (a c : ℝ) : ∑ k, ⟪toMap a (e k), toMap c (e k)⟫_ℝ = a * c := by
  have h := sum_basis e (AffineMap.id ℝ ℝ) (AffineMap.id ℝ ℝ)
  simp only [AffineMap.id_linear, LinearMap.id_apply, mul_one] at h
  calc _ = ∑ k, c * a * (e k * e k) := sum_congr rfl fun k _ => by
        simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
        change e k * c * (e k * a) = _
        ring
    _ = _ := by rw [← mul_sum, h]; ring

theorem inner_affineGrad_line (g r : ℝ →ᵃ[ℝ] ℝ) :
    ⟪affineGrad g, affineGrad r⟫_ℝ = g.linear 1 * r.linear 1 := by
  have h (g : ℝ →ᵃ[ℝ] ℝ) : affineGrad g = g.linear 1 := by
    rw [← inner_affineGrad g 1]
    change _ = 1 * affineGrad g
    rw [one_mul]
  rw [h, h]
  exact mul_comm _ _

/-- The equation of the momentum on the two intervals. -/
theorem momentum_two (ν t s : ℝ) (q : Bool → ℝ →ᵃ[ℝ] ℝ) :
    ∑ K, volume.real (convexHull ℝ (Set.range (twoMesh unitSeg K))) *
      simplexAverage (twoMesh unitSeg K) (fun x => ν * ∑ k, ⟪fderiv ℝ (hatV t K) x (e k),
        fderiv ℝ (hatV s K) x (e k)⟫_ℝ - q K x * LinearMap.trace ℝ ℝ (fderiv ℝ (hatV s K) x) -
          ⟪(1 : ℝ), hatV s K x⟫_ℝ) =
      s * (2 * ν * t + (q true 1 - q false 1) + ((q true).linear 1 + (q false).linear 1) / 2 -
        1) := by
  rw [Fintype.sum_bool, volume_two, volume_two, one_mul, one_mul]
  simp only [fderiv_hatV, sum_toMap, trace_toMap, ite_true, Bool.false_eq_true, ite_false]
  have h1 (x : ℝ) : ν * (-t * -s) -
      (q true x * -s) - ⟪(1 : ℝ), hatV s true x⟫_ℝ =
        (ν * t * s + s * (q true 1 - (q true).linear 1) - 2 * s) +
          (s * (q true).linear 1 + s) * x := by
    rw [affine_line (q true) x, show ⟪(1 : ℝ), hatV s true x⟫_ℝ = hatV s true x * 1 from rfl]
    simp only [hatV, ite_true]
    ring
  have h2 (x : ℝ) : ν * (t * s) -
      (q false x * s) - ⟪(1 : ℝ), hatV s false x⟫_ℝ =
        (ν * t * s - s * (q false 1 - (q false).linear 1)) +
          -(s * (q false).linear 1 + s) * x := by
    rw [affine_line (q false) x, show ⟪(1 : ℝ), hatV s false x⟫_ℝ = hatV s false x * 1 from rfl]
    simp only [hatV, Bool.false_eq_true, ite_false]
    ring
  simp only [h1, h2]
  rw [(average_line _ _).1, (average_line _ _).2]
  ring

/-- The equation of the mass, with the stabilization. -/
theorem mass_two (δ t : ℝ) (q r : Bool → ℝ →ᵃ[ℝ] ℝ) :
    ∑ K, volume.real (convexHull ℝ (Set.range (twoMesh unitSeg K))) *
      simplexAverage (twoMesh unitSeg K) (fun x => r K x *
        LinearMap.trace ℝ ℝ (fderiv ℝ (hatV t K) x) + δ * ⟪affineGrad (q K), affineGrad (r K)⟫_ℝ) =
      -t * (r true 1 - r false 1 + ((r true).linear 1 + (r false).linear 1) / 2) +
        δ * ((q true).linear 1 * (r true).linear 1 + (q false).linear 1 * (r false).linear 1) := by
  rw [Fintype.sum_bool, volume_two, volume_two, one_mul, one_mul]
  simp only [fderiv_hatV, trace_toMap, inner_affineGrad_line, ite_true, Bool.false_eq_true,
    ite_false]
  have h1 (x : ℝ) : (r true x * -t) +
      δ * ((q true).linear 1 * (r true).linear 1) =
        (-t * (r true 1 - (r true).linear 1) + δ * ((q true).linear 1 * (r true).linear 1)) +
          -t * (r true).linear 1 * x := by
    rw [affine_line (r true) x]
    ring
  have h2 (x : ℝ) : (r false x * t) +
      δ * ((q false).linear 1 * (r false).linear 1) =
        (t * (r false 1 - (r false).linear 1) + δ * ((q false).linear 1 * (r false).linear 1)) +
          t * (r false).linear 1 * x := by
    rw [affine_line (r false) x]
    ring
  simp only [h1, h2]
  rw [(average_line _ _).1, (average_line _ _).2]
  ring

/-- **The discrete solution** for the force one. -/
theorem isStokesFEM_two_iff {ν δ : ℝ} (hν : 0 < ν) (hδ : 0 < δ) {v : Bool → ℝ → ℝ}
    {q : Bool → ℝ →ᵃ[ℝ] ℝ} :
    IsStokesFEM volume (twoMesh unitSeg) e ν (fun _ => δ) (fun _ _ => 1)
        (lagrangeVelocity (twoMesh unitSeg) (twoBoundary unitSeg) 1)
        (p1Pressure volume (twoMesh unitSeg)) v q ↔
      v = hatV (2 * δ / (1 + 4 * ν * δ)) ∧ ∀ K x, q K x = (x - 1) / (1 + 4 * ν * δ) := by
  have hD : 0 < 1 + 4 * ν * δ := by positivity
  constructor
  · intro h
    obtain ⟨t, rfl⟩ := mem_velocity_two.1 h.velocity_mem
    obtain ⟨h1, h2⟩ := mem_pressure_two.1 h.pressure_mem
    have h3 := h.momentum _ (mem_velocity_two.2 ⟨1, rfl⟩)
    rw [momentum_two, h1] at h3
    have h4 (μ₀ μ₁ : ℝ) := h.mass (fun K => if K then lin ((μ₀ - μ₁) / 4) μ₁ else
      lin ((μ₀ - μ₁) / 4) μ₀) (mem_pressure_two.2 (by simp [lin_apply, lin_linear]; ring))
    have h5 := h4 1 0
    have h6 := h4 0 1
    rw [mass_two] at h5 h6
    simp only [ite_true, Bool.false_eq_true, ite_false, lin_apply, lin_linear] at h5 h6
    have h7 : (q true).linear 1 = (q false).linear 1 :=
      mul_left_cancel₀ hδ.ne' (by linarith)
    have h8 : q false 1 = 0 := by
      rw [h7, sub_self, zero_div, add_zero] at h2
      linarith
    have h9 : t = 2 * δ * (q false).linear 1 := by linarith
    have h10 : (q false).linear 1 = 1 / (1 + 4 * ν * δ) := by
      rw [eq_div_iff hD.ne']
      rw [h7, h9] at h3
      linarith
    refine ⟨?_, fun K x => ?_⟩
    · rw [h9, h10, mul_one_div]
    · rw [affine_line (q K) x]
      cases K
      · rw [h8, h10]
        ring
      · rw [h1, h7, h8, h10]
        ring
  · rintro ⟨rfl, hq⟩
    have h1 (K : Bool) : q K 1 = 0 := by rw [hq, sub_self, zero_div]
    have h2 (K : Bool) : (q K).linear 1 = 1 / (1 + 4 * ν * δ) := by
      have h3 := affine_line (q K) 2
      rw [hq, h1] at h3
      linarith
    refine ⟨mem_velocity_two.2 ⟨_, rfl⟩, mem_pressure_two.2 (by rw [h1, h1, h2, h2]; simp), ?_, ?_⟩
    · intro w hw
      obtain ⟨s, rfl⟩ := mem_velocity_two.1 hw
      rw [momentum_two, h1, h1, h2, h2]
      field_simp
      ring
    · intro r hr
      obtain ⟨h3, h4⟩ := mem_pressure_two.1 hr
      rw [mass_two, h2, h2, h3]
      field_simp
      ring

end NumericalAnalysis.Test
