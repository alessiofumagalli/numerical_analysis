/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FiniteElement.JohnsonMercier
public import NumericalAnalysis.FiniteElement.PolynomialStress
public import NumericalAnalysisTest.MeshInfSup
public import NumericalAnalysisTest.MeshOperators
public import NumericalAnalysisTest.PoissonMesh
public import NumericalAnalysisTest.Streamline

/-!
# The operators of the mixed problems: values by hand

Gradient, divergence, strain, pressure and stabilization as operators in the space of the functions
on a mesh: their norms for the identity and for the skew-symmetric maps on every mesh, for the
piecewise linear functions on two intervals. The gradients, the pressures and the rotations of the
exact solutions.
-/

@[expose] public section

open Finset MeasureTheory
open scoped InnerProductSpace

namespace NumericalAnalysis.Test

attribute [-simp] AffineBasis.linear_eq_sumCoords

/-! ## Every mesh -/

section Any

variable {n : ℕ} {𝒯 κ V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Fintype κ]

/-- A field that does not depend on the point. -/
def constField {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) (A : 𝒯 → E) :
    brokenContinuous b E := ⟨fun K _ => A K, fun _ => continuousOn_const⟩

section Fields

variable {b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V} {o : OrthonormalBasis κ ℝ V}

/-! ### The affine fields -/

theorem affineFamily_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : 𝒯 → V →ᵃ[ℝ] E) (K : 𝒯) (x : V) : (affineFamily b E A).val K x = A K x := rfl

theorem affineFamily_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (A : 𝒯 → E) :
    affineFamily b E (fun K => AffineMap.const ℝ V (A K)) = constField b A := rfl

/-- **The pressures with their gradients** determine the pressures. -/
theorem pressureJetL_injective (𝓠 : Submodule ℝ (𝒯 → V →ᵃ[ℝ] ℝ)) :
    Function.Injective (pressureJetL b 𝓠) := fun _ _ h =>
  Subtype.ext (funext fun K => AffineMap.ext fun x =>
    congrArg Prod.fst (congrFun (congrFun (congrArg Subtype.val h) K) x))

theorem pressureJetL_apply {𝓠 : Submodule ℝ (𝒯 → V →ᵃ[ℝ] ℝ)} (q : 𝓠) (K : 𝒯) (x : V) :
    (pressureJetL b 𝓠 q).val K x = (q.val K x, affineGrad (q.val K)) := rfl

/-! ### The exact solutions of the Stokes problem -/

variable {𝓑 : Set (Set V)} {ν : ℝ} {p : V → ℝ}

/-- **The fluid at rest**: the gradient is zero, the pressure is that of the force. -/
theorem rest_grad (hp : ContDiff ℝ 1 p) :
    (isStokesSolution_rest (b := b) (𝓑 := 𝓑) o ν hp).grad = 0 := rfl

/-! ### The exact solutions of linear elasticity -/

/-- **Without divergence** the pressure is zero for every `l`. -/
theorem IsDivFree.jet_eq_zero {G l : ℝ} {f : 𝒯 → V → V} {u : V → V} {s : κ → 𝒯 → V → V}
    {s' : κ → 𝒯 → V → V →L[ℝ] V} (h : IsDivFree 𝓑 u)
    (hu : IsElasticSolution b 𝓑 ∅ o G l f u (fun _ => fderiv ℝ u) s s') : hu.jet = 0 :=
  Subtype.ext (funext fun K => funext fun x => Prod.ext (by
    change -l * LinearMap.trace ℝ V (fderiv ℝ u x) = 0
    rw [h.trace_eq, mul_zero]) rfl)

/-- **The gradient is the strain plus the rotation**, that is skew-symmetric. -/
theorem IsElasticSolution.grad_eq {𝓓 𝓝 : Set (Set V)} {G l : ℝ} {f : 𝒯 → V → V} {u : V → V}
    {u' : 𝒯 → V → V →L[ℝ] V} {s : κ → 𝒯 → V → V} {s' : κ → 𝒯 → V → V →L[ℝ] V}
    (hu : IsElasticSolution b 𝓓 𝓝 o G l f u u' s s') (K : 𝒯) (x : V) :
    hu.grad.val K x = symPart (u' K x) + hu.rotation.val K x ∧
      ContinuousLinearMap.adjoint (hu.rotation.val K x) = -hu.rotation.val K x := by
  constructor
  · change u' K x = symPart (u' K x) + (u' K x - symPart (u' K x))
    abel
  · change ContinuousLinearMap.adjoint (u' K x - symPart (u' K x)) = -(u' K x - symPart (u' K x))
    rw [map_sub, symPart, map_smul, map_add, ContinuousLinearMap.adjoint_adjoint]
    module

end Fields

/-! ### The norms -/

variable [Fintype 𝒯] [MeasurableSpace V] (μ : Measure V)
  (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) (o : OrthonormalBasis κ ℝ V)

/-- The measure of the domain. -/
noncomputable def size : ℝ := ∑ K, μ.real (convexHull ℝ (Set.range (b K)))

omit [FiniteDimensional ℝ V] in
/-- **The gradient**: `ν |Ω| |A|²`, where `|A|` is the norm of Frobenius. -/
theorem norm_gradOp_const {ν : ℝ} (hν : 0 ≤ ν) (A : V →L[ℝ] V) :
    ‖gradOp μ b o ν (constField b fun _ => A)‖ ^ 2 = size μ b * (ν * frob o A A) := by
  rw [BrokenL2.norm_sq_eq, size, sum_mul]
  refine sum_congr rfl fun K _ => congrArg _ ?_
  have h (x : V) : ‖(gradOp μ b o ν (constField b fun _ => A)).val K x‖ ^ 2 = ν * frob o A A := by
    change ‖gradL o ν A‖ ^ 2 = _
    rw [← real_inner_self_eq_norm_sq, inner_gradL hν]
    rfl
  simp only [h]
  exact simplexAverage_const _ _

/-- **The strain** does not see the rotations. -/
theorem norm_strainOp_const (A : V →L[ℝ] V) :
    ‖strainOp μ b o (constField b fun _ => A)‖ ^ 2 =
      size μ b * frob o (symPart A) (symPart A) := by
  rw [BrokenL2.norm_sq_eq, size, sum_mul]
  refine sum_congr rfl fun K _ => congrArg _ ?_
  have h (x : V) : ‖(strainOp μ b o (constField b fun _ => A)).val K x‖ ^ 2 =
      frob o (symPart A) (symPart A) := by
    change ‖(gradL o 1 ∘L symPartL V) A‖ ^ 2 = _
    rw [← real_inner_self_eq_norm_sq]
    exact inner_strain A A
  simp only [h]
  exact simplexAverage_const _ _

theorem strainOp_skew {A : V →L[ℝ] V} (hA : ContinuousLinearMap.adjoint A = -A) :
    ‖strainOp μ b o (constField b fun _ => A)‖ = 0 := by
  refine (pow_eq_zero_iff two_ne_zero).1 ((norm_strainOp_const μ b o A).trans ?_)
  rw [symPart, hA, add_neg_cancel, smul_zero]
  simp [frob]

/-- **The divergence** of `A x` is the trace of `A`. -/
theorem norm_divOp_const (A : V →L[ℝ] V) : ‖divOp μ b (constField b fun _ => A)‖ ^ 2 =
    size μ b * LinearMap.trace ℝ V A ^ 2 := by
  rw [BrokenL2.norm_sq_eq, size, sum_mul]
  refine sum_congr rfl fun K _ => congrArg _ ?_
  have h (x : V) : ‖(divOp μ b (constField b fun _ => A)).val K x‖ ^ 2 =
      LinearMap.trace ℝ V A ^ 2 := by
    change ‖traceL V A‖ ^ 2 = _
    rw [Real.norm_eq_abs, sq_abs]
    rfl
  simp only [h]
  exact simplexAverage_const _ _

/-- **The identity in dimension `d`**: the norms are `ν d |Ω|`, `d |Ω|` and `d² |Ω|`. -/
theorem norms_id {ν : ℝ} (hν : 0 ≤ ν) :
    ‖gradOp μ b o ν (constField b fun _ => .id ℝ V)‖ ^ 2 = size μ b * (ν * Fintype.card κ) ∧
      ‖strainOp μ b o (constField b fun _ => .id ℝ V)‖ ^ 2 = size μ b * Fintype.card κ ∧
        ‖divOp μ b (constField b fun _ => .id ℝ V)‖ ^ 2 = size μ b * Fintype.card κ ^ 2 := by
  have h : LinearMap.trace ℝ V (ContinuousLinearMap.id ℝ V : V →L[ℝ] V) = Fintype.card κ := by
    rw [ContinuousLinearMap.coe_id, LinearMap.trace_id, Module.finrank_eq_card_basis o.toBasis]
  have h1 : symPart (ContinuousLinearMap.id ℝ V) = ContinuousLinearMap.id ℝ V := by
    ext x
    rw [symPart, ContinuousLinearMap.adjoint_id, ← two_smul ℝ, smul_smul]
    norm_num
  rw [norm_gradOp_const μ b o hν, norm_strainOp_const, norm_divOp_const, h1, frob_id_left, h]
  exact ⟨rfl, rfl, rfl⟩

/-- **The pressures**: a constant has norm `t² |Ω|`, and the stabilization does not see it. -/
theorem pressure_const (δ : 𝒯 → ℝ) (t : ℝ) :
    ‖pressureOp μ b (pressureJet b fun _ => AffineMap.const ℝ V t)‖ ^ 2 = size μ b * t ^ 2 ∧
      ‖stabilizationOp μ b δ (pressureJet b fun _ => AffineMap.const ℝ V t)‖ = 0 := by
  constructor
  · rw [BrokenL2.norm_sq_eq, size, sum_mul]
    refine sum_congr rfl fun K _ => congrArg _ ?_
    have h (x : V) : ‖(pressureOp μ b (pressureJet b fun _ => AffineMap.const ℝ V t)).val K x‖ ^ 2 =
        t ^ 2 := by
      change ‖t‖ ^ 2 = _
      rw [Real.norm_eq_abs, sq_abs]
    simp only [h]
    exact simplexAverage_const _ _
  · refine (pow_eq_zero_iff two_ne_zero).1 ((BrokenL2.norm_sq_eq _).trans
      (sum_eq_zero fun K _ => ?_))
    have h1 : affineGrad (AffineMap.const ℝ V t) = 0 :=
      ext_inner_right ℝ fun w => by
        rw [inner_affineGrad, inner_zero_left, AffineMap.const_linear, LinearMap.zero_apply]
    have h (x : V) : ‖(stabilizationOp μ b δ (pressureJet b fun _ =>
        AffineMap.const ℝ V t)).val K x‖ ^ 2 = 0 := by
      change ‖√(δ K) • affineGrad (AffineMap.const ℝ V t)‖ ^ 2 = 0
      rw [h1, smul_zero, norm_zero, zero_pow two_ne_zero]
    simp only [h]
    rw [simplexAverage_const, mul_zero]

/-! ### The fields of a mesh on its split -/

omit [FiniteDimensional ℝ V] in
variable {b} in
/-- **A field on the split mesh** has the values of the coarse one: the norm of the gradient does
not change. -/
theorem toSplit_const [BorelSpace V] [μ.IsAddHaarMeasure] (A : V →L[ℝ] V) :
    toSplit b _ (constField b fun _ => A) = constField (splitMesh b) (fun _ => A) ∧
      ‖gradOp μ (splitMesh b) o 1 (toSplit b _ (constField b fun _ => A))‖ ^ 2 =
        size μ b * (1 * frob o A A) :=
  ⟨rfl, by rw [norm_gradOp_toSplit, norm_gradOp_const μ b o zero_le_one]⟩

omit [FiniteDimensional ℝ V] in
/-- The measure of the domain is the sum of the measures of the parts. -/
theorem size_split [BorelSpace V] [μ.IsAddHaarMeasure] : size μ (splitMesh b) = size μ b := by
  have h := sum_splitMesh (μ := μ) (b := b) (f := fun _ _ => (1 : ℝ)) fun _ => continuousOn_const
  simp only [simplexAverage_const, mul_one] at h
  exact h

variable {μ b o} {𝓑 : Set (Set V)} {ν : ℝ} {p : V → ℝ}

omit [Fintype 𝒯] in
/-- Its pressure is that of the force, and the stabilization does not see it. -/
theorem rest_jet (hp : ContDiff ℝ 1 p) (δ : 𝒯 → ℝ) :
    (∀ K x, ((isStokesSolution_rest (b := b) (𝓑 := 𝓑) o ν hp).jet.val K x).1 = p x) ∧
      stabilizationOp μ b δ (isStokesSolution_rest (b := b) (𝓑 := 𝓑) o ν hp).jet = 0 := by
  refine ⟨fun _ _ => rfl, Subtype.ext (funext fun K => funext fun x => ?_)⟩
  exact smul_zero (√(δ K))

/-- For every solution the norm of the divergence is zero, and the jet of the pressure is not seen
by the stabilization. -/
theorem IsStokesSolution.divOp_grad {f : 𝒯 → V → V} {u : V → V} {u' : 𝒯 → V → V →L[ℝ] V}
    {p : 𝒯 → V → ℝ} {s : κ → 𝒯 → V → V} {s' : κ → 𝒯 → V → V →L[ℝ] V}
    (hu : IsStokesSolution b 𝓑 o ν f u u' p s s') (δ : 𝒯 → ℝ) :
    ‖divOp μ b hu.grad‖ = 0 ∧ ‖stabilizationOp μ b δ hu.jet‖ = 0 := by
  constructor <;> refine (pow_eq_zero_iff two_ne_zero).1 ((BrokenL2.norm_sq_eq _).trans
    (sum_eq_zero fun K _ => ?_))
  · rw [simplexAverage_congr (g := fun _ => (0 : ℝ)) fun x hx => ?_, simplexAverage_const, mul_zero]
    change ‖LinearMap.trace ℝ V (u' K x)‖ ^ 2 = 0
    rw [hu.divergence K x hx, norm_zero, zero_pow two_ne_zero]
  · rw [simplexAverage_congr (g := fun _ => (0 : ℝ)) fun x _ => ?_, simplexAverage_const, mul_zero]
    change ‖√(δ K) • (0 : V)‖ ^ 2 = 0
    rw [smul_zero, norm_zero, zero_pow two_ne_zero]

end Any

/-! ## Two intervals -/

section Line

variable {J : Type*} [Fintype J] (o : OrthonormalBasis J ℝ ℝ)

theorem norm_sq_two {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : BrokenL2 volume (twoMesh unitSeg) E) : ‖f‖ ^ 2 =
      simplexAverage (twoMesh unitSeg true) (fun x => ‖f.val true x‖ ^ 2) +
        simplexAverage (twoMesh unitSeg false) fun x => ‖f.val false x‖ ^ 2 := by
  rw [BrokenL2.norm_sq_eq, Fintype.sum_bool, volume_two, volume_two, one_mul, one_mul]

theorem isVelocity_hatV (s : ℝ) :
    IsVelocity (n := 0) (twoMesh unitSeg) (twoBoundary unitSeg) (hatV s) := by
  refine isVelocity_two_iff.2 ⟨fun K => ?_, ?_, ?_, ?_⟩
  · cases K
    · exact (by fun_prop : ContDiff ℝ 1 fun x : ℝ => s * x)
    · exact (by fun_prop : ContDiff ℝ 1 fun x : ℝ => s * (2 - x))
  all_goals norm_num [hatV]

/-- **The gradient of the hat** with height `s`: the slopes are `s` and `-s`. -/
theorem grad_hatV (s : ℝ) (K : Bool) (x : ℝ) :
    (isVelocity_hatV s).grad.val K x = toMap (if K then -s else s) := fderiv_hatV s K x

/-- Its norms: `2 ν s²` and `2 s²`. -/
theorem norms_hatV {ν : ℝ} (hν : 0 ≤ ν) (s : ℝ) :
    ‖gradOp volume (twoMesh unitSeg) o ν (isVelocity_hatV s).grad‖ ^ 2 = 2 * ν * s ^ 2 ∧
      ‖divOp volume (twoMesh unitSeg) (isVelocity_hatV s).grad‖ ^ 2 = 2 * s ^ 2 ∧
        ‖strainOp volume (twoMesh unitSeg) o (isVelocity_hatV s).grad‖ ^ 2 = 2 * s ^ 2 := by
  have h0 (K : Bool) : (if K then -s else s) * (if K then -s else s) = s ^ 2 := by
    cases K <;> simp [sq]
  have h1 (ν : ℝ) (hν : 0 ≤ ν) (K : Bool) (x : ℝ) :
      ‖(gradOp volume (twoMesh unitSeg) o ν (isVelocity_hatV s).grad).val K x‖ ^ 2 =
        ν * s ^ 2 := by
    change ‖gradL o ν ((isVelocity_hatV s).grad.val K x)‖ ^ 2 = _
    rw [← real_inner_self_eq_norm_sq, inner_gradL hν, grad_hatV, sum_toMap, h0]
  have h2 (K : Bool) (x : ℝ) :
      ‖(divOp volume (twoMesh unitSeg) (isVelocity_hatV s).grad).val K x‖ ^ 2 = s ^ 2 := by
    change ‖traceL ℝ ((isVelocity_hatV s).grad.val K x)‖ ^ 2 = _
    rw [grad_hatV, traceL_line, Real.norm_eq_abs, sq_abs]
    cases K <;> simp
  have h3 (K : Bool) (x : ℝ) :
      ‖(strainOp volume (twoMesh unitSeg) o (isVelocity_hatV s).grad).val K x‖ ^ 2 = s ^ 2 := by
    change ‖gradL o 1 (symPartL ℝ ((isVelocity_hatV s).grad.val K x))‖ ^ 2 = _
    rw [grad_hatV, symPartL_line, ← real_inner_self_eq_norm_sq, inner_gradL zero_le_one, sum_toMap,
      h0, one_mul]
  refine ⟨?_, ?_, ?_⟩ <;> rw [norm_sq_two]
  · simp only [h1 ν hν, simplexAverage_const]
    ring
  · simp only [h2, simplexAverage_const]
    ring
  · simp only [h3, simplexAverage_const]
    ring

/-- The velocities of degree one, as conforming velocities. -/
theorem isVelocity_two : ∀ v ∈ lagrangeVelocity (twoMesh unitSeg) (twoBoundary unitSeg) 1,
    IsVelocity (n := 0) (twoMesh unitSeg) (twoBoundary unitSeg) v := fun v hv => by
  obtain ⟨s, rfl⟩ := mem_velocity_two.1 hv
  exact isVelocity_hatV s

/-- **The gradients of a space of velocities**: only zero has gradient zero. -/
theorem velocityGrad_two (v : lagrangeVelocity (twoMesh unitSeg) (twoBoundary unitSeg) 1) :
    velocityGrad isVelocity_two v = 0 ↔ v = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, map_zero]⟩
  obtain ⟨v, hv⟩ := v
  obtain ⟨s, rfl⟩ := mem_velocity_two.1 hv
  have h1 : fderiv ℝ (hatV s false) 0 = 0 :=
    congrFun (congrFun (congrArg Subtype.val h) false) (0 : ℝ)
  rw [fderiv_hatV] at h1
  have h2 : s = 0 := by simpa using congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) h1
  subst h2
  refine Subtype.ext (funext fun K => funext fun x => ?_)
  change hatV 0 K x = 0
  cases K <;> simp [hatV]

theorem velocityGrad_apply (s : ℝ) (K : Bool) (x : ℝ) :
    (velocityGrad isVelocity_two ⟨hatV s, mem_velocity_two.2 ⟨s, rfl⟩⟩).val K x =
      toMap (if K then -s else s) := fderiv_hatV s K x

/-- **The work of a constant force** `a` on the hat is `a s`. -/
theorem velocityLoad_const (a s : ℝ) :
    velocityLoad (f := fun _ _ => a) volume isVelocity_two (fun _ => continuousOn_const)
      ⟨hatV s, mem_velocity_two.2 ⟨s, rfl⟩⟩ = a * s := by
  change ∑ K : Bool, volume.real (convexHull ℝ (Set.range (twoMesh unitSeg K))) *
    simplexAverage (twoMesh unitSeg K) (fun x => ⟪a, hatV s K x⟫_ℝ) = _
  rw [Fintype.sum_bool, volume_two, volume_two]
  rw [show (fun x => ⟪a, hatV s true x⟫_ℝ) = fun x => 2 * a * s + -(a * s) * x from
      funext fun x => by
        simp [hatV]
        ring, show (fun x => ⟪a, hatV s false x⟫_ℝ) = fun x => 0 + a * s * x from funext fun x => by
      simp [hatV]
      ring, (average_line _ _).1, (average_line _ _).2]
  ring

/-- **A force on one interval only** has half of the work. -/
theorem velocityLoad_half (a s : ℝ) :
    velocityLoad (f := fun K _ => if K then a else 0) volume isVelocity_two
      (fun _ => continuousOn_const) ⟨hatV s, mem_velocity_two.2 ⟨s, rfl⟩⟩ = a * s / 2 := by
  change ∑ K : Bool, volume.real (convexHull ℝ (Set.range (twoMesh unitSeg K))) *
    simplexAverage (twoMesh unitSeg K) (fun x => ⟪if K then a else 0, hatV s K x⟫_ℝ) = _
  rw [Fintype.sum_bool, volume_two, volume_two]
  rw [show (fun x => ⟪if true then a else 0, hatV s true x⟫_ℝ) =
      fun x => 2 * a * s + -(a * s) * x from funext fun x => by
      simp [hatV]
      ring, show (fun x => ⟪if false then a else 0, hatV s false x⟫_ℝ) = fun _ => 0 from
      funext fun x => by simp, (average_line _ _).2, simplexAverage_const]
  ring

/-- **The pressure `x`**: norm `√(8 / 3)`, and the stabilization is the sum of the weights. -/
theorem pressure_id {δ : Bool → ℝ} (hδ : ∀ K, 0 ≤ δ K) :
    ‖pressureOp volume (twoMesh unitSeg) (pressureJet (twoMesh unitSeg) fun _ => .id ℝ ℝ)‖ ^ 2 =
        8 / 3 ∧
      ‖stabilizationOp volume (twoMesh unitSeg) δ
        (pressureJet (twoMesh unitSeg) fun _ => .id ℝ ℝ)‖ ^ 2 = δ true + δ false := by
  constructor <;> rw [norm_sq_two]
  · have h (K : Bool) : (fun x => ‖(pressureOp volume (twoMesh unitSeg)
        (pressureJet (twoMesh unitSeg) fun _ => .id ℝ ℝ)).val K x‖ ^ 2) = fun x : ℝ => x ^ 2 :=
      funext fun x => sq_abs x
    rw [h, h, average_two_true (by fun_prop), average_two_false (by fun_prop), integral_pow,
      integral_pow]
    norm_num
  · have h1 : ‖affineGrad (AffineMap.id ℝ ℝ)‖ = 1 := by
      have h2 := inner_affineGrad (AffineMap.id ℝ ℝ) (1 : ℝ)
      rw [RCLike.inner_apply, conj_trivial, one_mul] at h2
      rw [h2]
      simp
    have h (K : Bool) : (fun x => ‖(stabilizationOp volume (twoMesh unitSeg) δ
        (pressureJet (twoMesh unitSeg) fun _ => .id ℝ ℝ)).val K x‖ ^ 2) = fun _ : ℝ => δ K :=
      funext fun x => by
        change ‖√(δ K) • affineGrad (AffineMap.id ℝ ℝ)‖ ^ 2 = _
        rw [norm_smul, mul_pow, h1, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hδ K), one_pow, mul_one]
    rw [h, h, simplexAverage_const, simplexAverage_const]

/-! ### The velocities with given divergence -/

/-- **The pressure `1` and `-1`** is the divergence of the hat. -/
theorem hasVelocityLift_two : HasVelocityLift volume (twoMesh unitSeg) (twoBoundary unitSeg)
    (fun K _ => if K then -1 else 1) 1 := by
  refine hasInfSup_two (constField (twoMesh unitSeg) fun K => if K then -1 else 1)
    Submodule.mem_top ?_
  change ∑ K : Bool, volume.real (convexHull ℝ (Set.range (twoMesh unitSeg K))) *
    simplexAverage (twoMesh unitSeg K) (fun _ => if K then (-1 : ℝ) else 1) = 0
  rw [Fintype.sum_bool, volume_two, volume_two, simplexAverage_const, simplexAverage_const]
  norm_num

/-- **The constant one is not a divergence**, for any constant `β`. -/
theorem not_hasVelocityLift_two (β : ℝ) :
    ¬HasVelocityLift volume (twoMesh unitSeg) (twoBoundary unitSeg) (fun _ _ => 1) β := by
  rintro ⟨u, u', hu, h0, h1, -⟩
  have h := isOrthogonalToDivergence_const volume (isConformingMesh_twoMesh unitSeg)
    (q := fun _ _ => 1) (c := 1) (fun _ _ _ => rfl) u u' hu h0
  rw [h] at h1
  simp only [one_pow, simplexAverage_const, mul_one] at h1
  rw [Fintype.sum_bool, volume_two, volume_two] at h1
  norm_num at h1

/-! ### The exact solutions -/

theorem contDiff_para {k : WithTop ℕ∞} : ContDiff ℝ k para := by
  unfold para
  fun_prop

theorem para_eq_zero : ∀ F ∈ twoBoundary unitSeg, ∀ x ∈ convexHull ℝ F, para x = 0 :=
  zero_on_twoBoundary

theorem fderiv_para (x : ℝ) : fderiv ℝ para x = toMap (2 - 2 * x) := by
  have h : HasDerivAt para (1 * (2 - x) + x * -1) x :=
    (hasDerivAt_id x).mul ((hasDerivAt_id x).const_sub 2)
  rw [h.hasFDerivAt.fderiv]
  ext
  simp
  ring

/-- **The parabola as a displacement**: gradient `2 - 2 x`, pressure `-l (2 - 2 x)`, no
rotation. -/
theorem elastic_para (G l : ℝ) : ∃ f s s', ∃ hu : IsElasticSolution (twoMesh unitSeg)
    (twoBoundary unitSeg) ∅ o G l f para (fun _ => fderiv ℝ para) s s', ∀ K x,
      hu.grad.val K x = toMap (2 - 2 * x) ∧ hu.jet.val K x = (-l * (2 - 2 * x), 0) ∧
        hu.rotation.val K x = 0 := by
  obtain ⟨f, s, s', hu⟩ := exists_isElasticSolution (twoMesh unitSeg) o G l contDiff_para
    para_eq_zero
  refine ⟨f, s, s', hu, fun K x => ⟨fderiv_para x, ?_, ?_⟩⟩
  · change (-l * LinearMap.trace ℝ ℝ (fderiv ℝ para x), (0 : ℝ)) = _
    rw [fderiv_para, trace_toMap]
  · change fderiv ℝ para x - symPart (fderiv ℝ para x) = 0
    rw [fderiv_para]
    exact sub_eq_zero.2 (symPartL_line _).symm

/-- **The parabola as the solution of the Poisson problem** with force `2`, and it is not the one
with force `1`. -/
theorem isPoissonSolution_para :
    IsPoissonSolution (twoMesh unitSeg) (twoBoundary unitSeg) (fun _ => 1) (fun _ _ => 2)
      (fun x => 2 / 2 * (x * (2 - x))) (fun _ x => 2 / 2 * (2 - 2 * x))
        fun _ _ => -(2 : ℝ) • ContinuousLinearMap.id ℝ ℝ :=
  isPoissonSolution_line 2 2 zero_on_twoBoundary

theorem not_isPoissonSolution_para :
    ¬IsPoissonSolution (twoMesh unitSeg) (twoBoundary unitSeg) (fun _ => 1) (fun _ _ => 1)
      (fun x => 2 / 2 * (x * (2 - x))) (fun _ x => 2 / 2 * (2 - 2 * x))
        fun _ _ => -(2 : ℝ) • ContinuousLinearMap.id ℝ ℝ := fun h => by
  have h1 := h.divergence false (twoMesh unitSeg false 0) (subset_convexHull ℝ _ ⟨0, rfl⟩)
  simp at h1

end Line

end NumericalAnalysis.Test
