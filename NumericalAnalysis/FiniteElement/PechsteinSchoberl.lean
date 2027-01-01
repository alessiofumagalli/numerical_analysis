/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FiniteElement.TangentialNormal
public import NumericalAnalysis.FiniteElement.StokesConvergence

/-!
# The element of Pechstein and Schöberl for linear elasticity

The stress is symmetric with continuous normal-normal component, the displacement has continuous
tangential components, and both are affine on each simplex, in any dimension `d ≥ 2`. The two
unknowns are coupled by `normalWork`, where the derivatives of the displacement have terms on the
faces.

## Main results

* `IsNormalStressSolution`: the discrete problem.
* `isNormalStressStable`: the stability, with an explicit constant.
* `existsUnique_normalStressSolution`: **existence and uniqueness**.
* `IsElasticSolution.normalStress_constitutive`: consistency of the first equation. For the second
  one see `IsEquilibrated.normalWork_eq`.
* `normalStress_error`: the error against any discrete stress and any continuous displacement.
* `normalStress_fem_error`: **convergence of order one**.
-/

@[expose] public section

open Finset MeasureTheory
open scoped InnerProductSpace

namespace NumericalAnalysis

variable {n : ℕ} {𝒯 κ V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Fintype κ] {o : OrthonormalBasis κ ℝ V} {𝓓 𝓝 : Set (Set V)}

/-! ### The work as a bilinear form -/

section Form

variable [Fintype 𝒯] [MeasurableSpace V] {μ : Measure V}
  {b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V}

/-- The work is a sum, if the functions under its integrals are. -/
theorem normalWork_congr_add {S S₁ S₂ : 𝒯 → V → V →L[ℝ] V} {v v₁ v₂ : 𝒯 → V → V}
    {v' v₁' v₂' : 𝒯 → V → V →L[ℝ] V}
    (hS₁ : ∀ K, ContinuousOn (S₁ K) (convexHull ℝ (Set.range (b K))))
    (hS₂ : ∀ K, ContinuousOn (S₂ K) (convexHull ℝ (Set.range (b K))))
    (hv₁ : ∀ K, ContinuousOn (v₁ K) (convexHull ℝ (Set.range (b K))))
    (hv₂ : ∀ K, ContinuousOn (v₂ K) (convexHull ℝ (Set.range (b K))))
    (hv₁' : ∀ K, ContinuousOn (v₁' K) (convexHull ℝ (Set.range (b K))))
    (hv₂' : ∀ K, ContinuousOn (v₂' K) (convexHull ℝ (Set.range (b K))))
    (h : ∀ K x, frob o (S K x) (v' K x) = frob o (S₁ K x) (v₁' K x) + frob o (S₂ K x) (v₂' K x))
    (h' : ∀ K x g, ⟪g, S K x g⟫_ℝ * ⟪g, v K x⟫_ℝ =
      ⟪g, S₁ K x g⟫_ℝ * ⟪g, v₁ K x⟫_ℝ + ⟪g, S₂ K x g⟫_ℝ * ⟪g, v₂ K x⟫_ℝ) :
    normalWork μ b o S v v' = normalWork μ b o S₁ v₁ v₁' + normalWork μ b o S₂ v₂ v₂' := by
  have h1 : ∀ {S : 𝒯 → V → V →L[ℝ] V} {v' : 𝒯 → V → V →L[ℝ] V}
      (_ : ∀ K, ContinuousOn (S K) (convexHull ℝ (Set.range (b K))))
      (_ : ∀ K, ContinuousOn (v' K) (convexHull ℝ (Set.range (b K)))) (K : 𝒯),
      ContinuousOn (fun x => frob o (S K x) (v' K x)) (convexHull ℝ (Set.range (b K))) :=
    fun hS hv K => continuousOn_finsetSum _ fun k _ => ((hS K).clm_apply
      continuousOn_const).inner (𝕜 := ℝ) ((hv K).clm_apply continuousOn_const)
  have h2 : ∀ {S : 𝒯 → V → V →L[ℝ] V} {v : 𝒯 → V → V}
      (_ : ∀ K, ContinuousOn (S K) (convexHull ℝ (Set.range (b K))))
      (_ : ∀ K, ContinuousOn (v K) (convexHull ℝ (Set.range (b K)))) (K : 𝒯) (i : Fin (n + 2))
      (c : ℝ) (g : V), ContinuousOn (fun x => c * (⟪g, S K x g⟫_ℝ * ⟪g, v K x⟫_ℝ))
        (convexHull ℝ (Set.range (b K ∘ i.succAbove))) := fun hS hv K i c g => by
    have hF : convexHull ℝ (Set.range (b K ∘ i.succAbove)) ⊆ convexHull ℝ (Set.range (b K)) :=
      convexHull_mono (Set.range_comp_subset_range _ _)
    exact continuousOn_const.mul ((continuousOn_const.inner (𝕜 := ℝ) (((hS K).mono hF).clm_apply
      continuousOn_const)).mul (continuousOn_const.inner (𝕜 := ℝ) ((hv K).mono hF)))
  simp only [normalWork]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun K _ => ?_
  simp only [h, h', mul_add]
  rw [simplexAverage_add (h1 hS₁ hv₁' K) (h1 hS₂ hv₂' K)]
  rw [sum_congr rfl fun i _ => simplexAverage_add (h2 hS₁ hv₁ K i _ _) (h2 hS₂ hv₂ K i _ _),
    sum_add_distrib]
  ring

/-- The work is multiplied by `c`, if the functions under its integrals are. -/
theorem normalWork_congr_smul {S S₁ : 𝒯 → V → V →L[ℝ] V} {v v₁ : 𝒯 → V → V}
    {v' v₁' : 𝒯 → V → V →L[ℝ] V} {c : ℝ}
    (h : ∀ K x, frob o (S K x) (v' K x) = c * frob o (S₁ K x) (v₁' K x))
    (h' : ∀ K x g, ⟪g, S K x g⟫_ℝ * ⟪g, v K x⟫_ℝ = c * (⟪g, S₁ K x g⟫_ℝ * ⟪g, v₁ K x⟫_ℝ)) :
    normalWork μ b o S v v' = c * normalWork μ b o S₁ v₁ v₁' := by
  simp only [normalWork, mul_sum]
  refine sum_congr rfl fun K _ => ?_
  have h1 : simplexAverage (b K) (fun x => frob o (S K x) (v' K x)) =
      c * simplexAverage (b K) fun x => frob o (S₁ K x) (v₁' K x) := by
    rw [← smul_eq_mul, ← simplexAverage_smul]
    exact simplexAverage_congr fun x _ => h K x
  have h2 : ∀ i : Fin (n + 2), simplexAverage (b K ∘ i.succAbove) (fun x =>
      (‖affineGrad ((b K).coord i)‖ ^ 2)⁻¹ * (⟪affineGrad ((b K).coord i),
        S K x (affineGrad ((b K).coord i))⟫_ℝ * ⟪affineGrad ((b K).coord i), v K x⟫_ℝ)) =
      c * simplexAverage (b K ∘ i.succAbove) fun x =>
        (‖affineGrad ((b K).coord i)‖ ^ 2)⁻¹ * (⟪affineGrad ((b K).coord i),
          S₁ K x (affineGrad ((b K).coord i))⟫_ℝ * ⟪affineGrad ((b K).coord i), v₁ K x⟫_ℝ) :=
    fun i => by
      rw [← smul_eq_mul, ← simplexAverage_smul]
      exact simplexAverage_congr fun x _ => by rw [h', smul_eq_mul]; ring
  simp only [h1, h2, ← mul_sum]
  ring

/-- **The work as a bilinear form** of a displacement, given with its derivatives, and of a stress,
given with its divergence, that is not used. -/
noncomputable def normalWorkForm (μ : Measure V) (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V)
    (o : OrthonormalBasis κ ℝ V) : brokenContinuous b V × brokenContinuous b (V →L[ℝ] V) →ₗ[ℝ]
      brokenContinuous b (V →L[ℝ] V) × brokenContinuous b V →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun q τ => normalWork μ b o τ.1.val q.1.val q.2.val)
    (fun q₁ q₂ τ => normalWork_congr_add τ.1.property τ.1.property q₁.1.property q₂.1.property
      q₁.2.property q₂.2.property (fun _ _ => frob_add_right _ _ _ _)
      fun _ _ g => (congrArg _ (inner_add_right g _ _)).trans (mul_add _ _ _))
    (fun c _ _ => normalWork_congr_smul (fun _ _ => frob_smul_right _ _ _ _)
      fun _ _ g => (congrArg _ (real_inner_smul_right g _ c)).trans (mul_left_comm _ _ _))
    (fun q τ₁ τ₂ => normalWork_congr_add τ₁.1.property τ₂.1.property q.1.property q.1.property
      q.2.property q.2.property (fun _ _ => frob_add_left _ _ _ _)
      fun _ _ g => (congrArg (· * _) (inner_add_right g _ _)).trans (add_mul _ _ _))
    (fun c _ _ => normalWork_congr_smul (fun _ _ => frob_smul_left _ _ _ _)
      fun _ _ g => (congrArg (· * _) (real_inner_smul_right g _ c)).trans (mul_assoc _ _ _))

end Form

/-! ### The discrete problem -/

section Problem

/-- **The displacements**: affine on each simplex, with continuous tangential components, zero on
the faces in `𝓓`. -/
def tangentialSpace (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) (𝓓 : Set (Set V)) :
    Submodule ℝ (𝒯 → V →ᵃ[ℝ] V) where
  carrier := {v | IsTangential b 𝓓 (fun K => v K) (affineGradient v)}
  add_mem' {v w} hv hw := by
    refine ⟨fun K x _ => (hasFDerivAt_affineMap ((v + w) K) x).hasFDerivWithinAt,
      fun K => continuousOn_const, fun K L i j hf x hx z hz => ?_, fun K i hf x hx z hz => ?_⟩
    · exact (inner_add_left _ _ _).trans ((congrArg₂ (· + ·) (hv.trace_eq K L i j hf x hx z hz)
        (hw.trace_eq K L i j hf x hx z hz)).trans (inner_add_left _ _ _).symm)
    · exact (inner_add_left _ _ _).trans ((congrArg₂ (· + ·) (hv.trace_eq_zero K i hf x hx z hz)
        (hw.trace_eq_zero K i hf x hx z hz)).trans (add_zero _))
  zero_mem' := ⟨fun K x _ => (hasFDerivAt_affineMap (0 : V →ᵃ[ℝ] V) x).hasFDerivWithinAt,
    fun K => continuousOn_const, fun K L i j _ x _ z _ => rfl, fun K i _ x _ z _ =>
      inner_zero_left _⟩
  smul_mem' c v hv := by
    refine ⟨fun K x _ => (hasFDerivAt_affineMap ((c • v) K) x).hasFDerivWithinAt,
      fun K => continuousOn_const, fun K L i j hf x hx z hz => ?_, fun K i hf x hx z hz => ?_⟩
    · exact (real_inner_smul_left _ _ _).trans ((congrArg (c * ·)
        (hv.trace_eq K L i j hf x hx z hz)).trans (real_inner_smul_left _ _ _).symm)
    · exact (real_inner_smul_left _ _ _).trans ((congrArg (c * ·)
        (hv.trace_eq_zero K i hf x hx z hz)).trans (mul_zero _))

variable (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V)

/-- A piecewise affine stress as an element of the space of the stresses with their divergence. -/
noncomputable def stressField : (𝒯 → V →ᵃ[ℝ] V →L[ℝ] V) →ₗ[ℝ]
    brokenContinuous b (V →L[ℝ] V) × brokenContinuous b V :=
  LinearMap.inl ℝ _ _ ∘ₗ affineFamily b (V →L[ℝ] V)

/-- A piecewise affine displacement with its gradient. -/
noncomputable def displacementJet :
    (𝒯 → V →ᵃ[ℝ] V) →ₗ[ℝ] brokenContinuous b V × brokenContinuous b (V →L[ℝ] V) :=
  (affineFamily b V).prod
    { toFun v := ⟨affineGradient v, fun _ => continuousOn_const⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }

variable {b}

variable [Fintype 𝒯] [MeasurableSpace V] (μ : Measure V)

/-- **The discrete problem** of Pechstein and Schöberl, with the constants of Lamé `G` and `l` and
the force `f`. -/
structure IsNormalStressSolution (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) (𝓓 𝓝 : Set (Set V))
    (o : OrthonormalBasis κ ℝ V) (G l : ℝ) (f : 𝒯 → V → V) (S : 𝒯 → V →ᵃ[ℝ] V →L[ℝ] V)
    (v : 𝒯 → V →ᵃ[ℝ] V) : Prop where
  stress_mem : S ∈ normalStressSpace b 𝓝
  displacement_mem : v ∈ tangentialSpace b 𝓓
  constitutive : ∀ T ∈ normalStressSpace b 𝓝,
    complianceForm (devOp μ b o) (traceOp μ b) G l (Fintype.card κ) (stressField b S)
      (stressField b T) = normalWork μ b o (fun K => T K) (fun K => v K) (affineGradient v)
  equilibrium : ∀ w ∈ tangentialSpace b 𝓓,
    normalWork μ b o (fun K => S K) (fun K => w K) (affineGradient w) =
      ∑ K, μ.real (convexHull ℝ (Set.range (b K))) * simplexAverage (b K) fun x => ⟪f K x, w K x⟫_ℝ

variable {μ} {G l C : ℝ} {f : 𝒯 → V → V} {u : V → V} {u' : 𝒯 → V → V →L[ℝ] V}
  {s : κ → 𝒯 → V → V} {s' : κ → 𝒯 → V → V →L[ℝ] V} {S Sh : 𝒯 → V →ᵃ[ℝ] V →L[ℝ] V}
  {v w uh : 𝒯 → V →ᵃ[ℝ] V}

theorem normalWorkForm_apply (q : brokenContinuous b V × brokenContinuous b (V →L[ℝ] V))
    (τ : brokenContinuous b (V →L[ℝ] V) × brokenContinuous b V) :
    normalWorkForm μ b o q τ = normalWork μ b o τ.1.val q.1.val q.2.val := rfl

/-- The product of a symmetric stress with a gradient. -/
theorem inner_strainOp_of_symm {τ A : brokenContinuous b (V →L[ℝ] V)}
    (hτ : ∀ K, ∀ x ∈ convexHull ℝ (Set.range (b K)),
      ContinuousLinearMap.adjoint (τ.val K x) = τ.val K x) :
    ⟪gradOp μ b o 1 τ, strainOp μ b o A⟫_ℝ = ∑ K, μ.real (convexHull ℝ (Set.range (b K))) *
      simplexAverage (b K) fun x => frob o (τ.val K x) (A.val K x) :=
  sum_congr rfl fun K _ => congrArg _ (simplexAverage_congr fun x hx =>
    (inner_gradL_one (o := o) (τ.val K x) (symPart (A.val K x))).trans
      (frob_of_symm o _ _ (hτ K x hx)).symm)

variable [BorelSpace V] [μ.IsAddHaarMeasure]

/-- **Consistency** of the first equation. -/
theorem IsElasticSolution.normalStress_constitutive
    (hu : IsElasticSolution b 𝓓 𝓝 o G l f u u' s s') (hb : IsConformingMesh b (𝓓 ∪ 𝓝))
    (hG : 0 < G) (hl : 0 ≤ l) (hS : S ∈ normalStressSpace b 𝓝) :
    complianceForm (devOp μ b o) (traceOp μ b) G l (Fintype.card κ) hu.stress (stressField b S) =
      normalWork μ b o (fun K => S K) (fun _ => u) u' := by
  rw [complianceForm_hooke hG hl (A := ⟨u', hu.displacement.continuousOn⟩) fun _ _ => rfl,
    hS.2.work_eq μ (hu.displacement.isDisplacement hu.eq_zero) hb]
  exact inner_strainOp_of_symm fun K x _ => hS.1 K x

/-- **Stability** with constant `C`: for every piecewise affine displacement there is a stress with
work equal to the square of the norm. -/
def IsNormalStressStable (μ : Measure V) (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V)
    (o : OrthonormalBasis κ ℝ V) (𝓝 : Set (Set V)) (C : ℝ) : Prop :=
  ∀ v : 𝒯 → V →ᵃ[ℝ] V, ∃ S ∈ normalStressSpace b 𝓝,
    normalWork μ b o (fun K => S K) (fun K => v K) (affineGradient v) =
      jumpNorm μ b o 𝓝 (fun K => v K) (affineGradient v) ^ 2 ∧
    gradNorm μ b o (fun K => S K) ≤ C * jumpNorm μ b o 𝓝 (fun K => v K) (affineGradient v)

/-- **The stability on a mesh**, with the constant `normalStressStability n γ` that depends only on
the dimension `n + 2` and on the shape of the simplices. -/
theorem isNormalStressStable {b : 𝒯 → AffineBasis (Fin (n + 3)) ℝ V} {𝓑 : Set (Set V)}
    (hb : IsConformingMesh b 𝓑)
    (hbd : ∀ K L i j, (K, i) ≠ (L, j) → meshFace b K i = meshFace b L j → meshFace b K i ∉ 𝓑)
    {h : 𝒯 → ℝ} {γ : ℝ} (hh : ∀ K i j, ‖b K i - b K j‖ ≤ h K)
    (hγ : ∀ K, (∑ k, ∑ i, ((b K).coord i).linear (o k) ^ 2) * h K ^ 2 ≤ γ) (hγ0 : 0 ≤ γ) :
    IsNormalStressStable μ b o 𝓝 (normalStressStability n γ) :=
  exists_normalStress_of_jumps hb hbd hh hγ hγ0

omit [BorelSpace V] [μ.IsAddHaarMeasure] in
/-- The energy of a stress against its norm. -/
theorem formNorm_stressField_le [Nonempty κ] (hG : 0 < G) (hl : 0 ≤ l)
    (τ : brokenContinuous b (V →L[ℝ] V) × brokenContinuous b V) :
    formNorm (complianceForm (devOp μ b o) (traceOp μ b) G l (Fintype.card κ)) τ ≤
      gradNorm μ b o τ.1.val / √(2 * G) := by
  have h1 := sqrt_mul_formNorm_le (N := devOp μ b o) (T := traceOp μ b) (d := Fintype.card κ) hG hl
    (Nat.cast_pos.2 Fintype.card_pos) τ
  rw [stressNorm_devOp, norm_gradOp zero_le_one, Real.sqrt_one, one_mul] at h1
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact h1

/-- **The error of the element of Pechstein and Schöberl** against any discrete stress `S` and any
continuous discrete displacement `w`. -/
theorem normalStress_error [Nonempty κ] (hst : IsNormalStressStable μ b o 𝓝 C) (hC : 0 ≤ C)
    (hG : 0 < G) (hl : 0 ≤ l) (hb : IsConformingMesh b (𝓓 ∪ 𝓝))
    (hu : IsElasticSolution b 𝓓 𝓝 o G l f u u' s s')
    (hh : IsNormalStressSolution μ b 𝓓 𝓝 o G l f Sh uh) (hS : S ∈ normalStressSpace b 𝓝)
    (hw : IsDisplacement b 𝓓 (fun K => w K) (affineGradient w)) :
    let a := formNorm (complianceForm (devOp μ b o) (traceOp μ b) G l (Fintype.card κ))
    let E := a (hu.stress - stressField b S)
    let δ := formNorm (elasticForm (strainOp μ b o) (divOp μ b) G l)
      (⟨u', hu.displacement.continuousOn⟩ - (displacementJet b w).2)
    let θ := normalStressNorm μ b o fun K x => hooke G l (u' K x) - S K x
    let c := C / √(2 * G)
    a (stressField b (S - Sh)) ≤ 5 / 4 * (E + δ + c * θ) ∧
      jumpNorm μ b o 𝓝 (fun K => (w - uh) K) (affineGradient (w - uh)) ≤
        c * (E + a (stressField b (S - Sh)) + δ) := by
  intro a E δ θ c
  have hκ : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.2 Fintype.card_pos
  have hc : 0 ≤ c := div_nonneg hC (Real.sqrt_nonneg _)
  have hwt : w ∈ tangentialSpace b 𝓓 := hw.isTangential
  have hSS := (normalStressSpace b 𝓝).sub_mem hS hh.stress_mem
  have hwu := (tangentialSpace b 𝓓).sub_mem hwt hh.displacement_mem
  have hud := hu.displacement.isDisplacement hu.eq_zero
  obtain ⟨T, hT, hT1, hT2⟩ := hst (w - uh)
  let p : brokenContinuous b V × brokenContinuous b (V →L[ℝ] V) :=
    (⟨fun _ => u, fun K x hx => (hu.displacement.hasFDerivWithinAt K x hx).continuousWithinAt⟩,
      ⟨u', hu.displacement.continuousOn⟩)
  -- the work on the error of a continuous displacement
  have h1 : ∀ T ∈ normalStressSpace b 𝓝,
      |normalWorkForm μ b o (p - displacementJet b w) (stressField b T)| ≤
        δ * a (stressField b T) := fun T hT => by
    have h3 := (hT.2.work_eq (o := o) μ (hud.sub hw) hb).trans (inner_strainOp_of_symm
      (μ := μ) (o := o) (τ := (stressField b T).1) (A := p.2 - (displacementJet b w).2)
        fun K x _ => hT.1 K x).symm
    exact (congrArg abs h3).trans_le (abs_inner_strainOp_le hG hl (stressField b T) _)
  -- the equations of the error
  have h4 : ∀ T ∈ normalStressSpace b 𝓝,
      complianceForm (devOp μ b o) (traceOp μ b) G l (Fintype.card κ)
        (hu.stress - stressField b Sh) (stressField b T) =
        normalWorkForm μ b o (p - displacementJet b uh) (stressField b T) := fun T hT => by
    rw [map_sub, LinearMap.sub_apply, map_sub, LinearMap.sub_apply,
      hu.normalStress_constitutive hb hG hl hT, hh.constitutive T hT]
    rfl
  have h5 : normalWorkForm μ b o (displacementJet b w - displacementJet b uh)
      (hu.stress - stressField b Sh) = 0 := by
    rw [← map_sub (displacementJet b), map_sub, sub_eq_zero]
    exact (hu.equilibrium.normalWork_eq μ hb hwu).trans (hh.equilibrium _ hwu).symm
  have h6 : |normalWorkForm μ b o (displacementJet b w - displacementJet b uh)
      (hu.stress - stressField b S)| ≤
        θ * jumpNorm μ b o 𝓝 (fun K => (w - uh) K) (affineGradient (w - uh)) := by
    have h7 : IsNormalNormal b 𝓝 fun K x => hooke G l (u' K x) - S K x := by
      have h8 := hu.equilibrium.isNormalNormal
      refine ⟨fun K L i j hf x hx => ?_, fun K i hf x hx => ?_⟩
      · simp only [_root_.sub_apply, inner_sub_right, h8.normal K L i j hf x hx,
          hS.2.normal K L i j hf x hx]
      · simp only [_root_.sub_apply, inner_sub_right, h8.normal_eq_zero K i hf x hx,
          hS.2.normal_eq_zero K i hf x hx, sub_zero]
    exact h7.abs_normalWork_le (μ := μ) (o := o) (v := fun K => (w - uh) K)
      (v' := affineGradient (w - uh)) (fun K x _ => by rw [map_sub, adjoint_hooke, hS.1])
      (hu.stress - stressField b S).1.property
      (fun K => ((w - uh) K).continuous_of_finiteDimensional.continuousOn)
      fun K => continuousOn_const
  have h := stabilized_mixed_error_form
    (a := complianceForm (devOp μ b o) (traceOp μ b) G l (Fintype.card κ))
    (B := normalWorkForm μ b o) (T := (0 : _ →ₗ[ℝ] ℝ)) (u := hu.stress) (w := stressField b S)
    (uh := stressField b Sh) (v := stressField b T) (p := p) (r := displacementJet b w)
    (ph := displacementJet b uh) (δ := δ) (θ := θ)
    (ν := jumpNorm μ b o 𝓝 (fun K => (w - uh) K) (affineGradient (w - uh))) (C₁ := 0) (C₂ := c)
    complianceForm_isSymm (complianceForm_self_nonneg hG hl hκ) (formNorm_nonneg _)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) le_rfl hc
    (by rw [← map_sub (stressField b)]; exact le_of_abs_le (h1 _ hSS))
    (neg_le_of_abs_le (h1 T hT)) (neg_le_of_abs_le h6)
    (by rw [← map_sub (stressField b)]; exact h4 _ hSS) (h4 T hT)
    (h5.trans (inner_zero_left _).symm)
    (by rw [← map_sub (displacementJet b), zero_mul, zero_mul, add_zero]; exact hT1.ge)
    ((formNorm_stressField_le hG hl _).trans
      ((div_le_div_of_nonneg_right hT2 (Real.sqrt_nonneg _)).trans_eq (by ring)))
  simp only [LinearMap.zero_apply, norm_zero, zero_mul, mul_zero, add_zero,
    zero_pow two_ne_zero, ← map_sub (stressField b), Real.sqrt_sq (formNorm_nonneg _)] at h
  have h0 : 0 ≤ E + δ + c * θ := add_nonneg (add_nonneg (formNorm_nonneg _) (formNorm_nonneg _))
    (mul_nonneg hc (Real.sqrt_nonneg _))
  exact ⟨h.1.trans_eq (congrArg (5 / 4 * ·) (Real.sqrt_sq h0)), h.2⟩

omit [BorelSpace V] in
/-- **Existence and uniqueness** of the discrete solution, with the displacement given on some
faces, for any continuous force. -/
theorem existsUnique_normalStressSolution [Nonempty κ] (hst : IsNormalStressStable μ b o 𝓝 C)
    (hG : 0 < G) (hl : 0 ≤ l) (hb : IsConformingMesh b (𝓓 ∪ 𝓝))
    (hbd : ∀ K L i j, (K, i) ≠ (L, j) → meshFace b K i = meshFace b L j →
      meshFace b K i ∉ 𝓓 ∪ 𝓝)
    (h𝓓 : ∀ K, ∃ L i, meshFace b L i ∈ 𝓓 \ 𝓝 ∧ (faceGraph b).Reachable K L)
    (hf : ∀ K, ContinuousOn (f K) (convexHull ℝ (Set.range (b K)))) :
    ∃! z : (𝒯 → V →ᵃ[ℝ] V →L[ℝ] V) × (𝒯 → V →ᵃ[ℝ] V),
      IsNormalStressSolution μ b 𝓓 𝓝 o G l f z.1 z.2 := by
  have hκ : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.2 Fintype.card_pos
  let ι : normalStressSpace b 𝓝 →ₗ[ℝ] _ := stressField b ∘ₗ Submodule.subtype _
  let j : tangentialSpace b 𝓓 →ₗ[ℝ] _ := displacementJet b ∘ₗ Submodule.subtype _
  let F : BrokenL2 μ b V := ⟨f, hf⟩
  let φ : tangentialSpace b 𝓓 →ₗ[ℝ] BrokenL2 μ b V := affineFamily b V ∘ₗ Submodule.subtype _
  have h := existsUnique_mixed_form
    (a := (complianceForm (devOp μ b o) (traceOp μ b) G l (Fintype.card κ)).compl₁₂ ι ι)
    (B := (normalWorkForm μ b o).compl₁₂ j ι) (t := 0)
    (fun S => complianceForm_self_nonneg hG hl hκ (ι S)) (fun S hS => ?_) (fun _ => le_rfl)
    (fun v hv _ => ?_) 0 ((innerₗ (BrokenL2 μ b V) F).comp φ)
  · obtain ⟨⟨S, v⟩, ⟨h1, h2⟩, h3⟩ := h
    refine ⟨(S, v), ⟨S.property, v.property, fun T hT => sub_eq_zero.1 (h1 ⟨T, hT⟩), fun w hw =>
      (add_zero _).symm.trans (h2 ⟨w, hw⟩)⟩, fun ⟨S', v'⟩ h => ?_⟩
    have h4 := h3 (⟨S', h.stress_mem⟩, ⟨v', h.displacement_mem⟩)
      ⟨fun T => sub_eq_zero.2 (h.constitutive T T.property), fun w =>
        (add_zero _).trans (h.equilibrium w w.property)⟩
    exact Prod.ext (congrArg (fun z => (z.1 : 𝒯 → V →ᵃ[ℝ] V →L[ℝ] V)) h4)
      (congrArg (fun z => (z.2 : 𝒯 → V →ᵃ[ℝ] V)) h4)
  · -- the energy is definite
    have h1 : complianceForm (devOp μ b o) (traceOp μ b) G l (Fintype.card κ) (ι S) (ι S) = 0 := hS
    rw [complianceForm_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      add_eq_zero_iff_of_nonneg (by positivity) (by positivity)] at h1
    have h2 : ‖devOp μ b o (ι S)‖ ^ 2 = 0 := (mul_eq_zero.1 h1.1).resolve_left (by positivity)
    have h3 : ‖traceOp μ b (ι S)‖ ^ 2 = 0 := (mul_eq_zero.1 h1.2).resolve_left (by positivity)
    have h4 := stressNorm_devOp (μ := μ) (o := o) (ι S)
    rw [stressNorm, h2, h3, zero_div, add_zero, Real.sqrt_zero] at h4
    refine Subtype.ext (funext fun K => affine_ext (b K) fun i => ?_)
    exact eq_zero_of_gradL_eq_zero (o := o) (BrokenL2.eq_zero_of_norm_eq_zero
      (fun K => measureReal_convexHull_pos μ (b K)) h4.symm K (subset_convexHull ℝ _ ⟨i, rfl⟩))
  · obtain ⟨T, hT, h1, -⟩ := hst v
    have h2 : jumpNorm μ b o 𝓝 (fun K => v.val K) (affineGradient v.val) ^ 2 = 0 :=
      h1.symm.trans (hv ⟨T, hT⟩)
    exact Subtype.ext (eq_zero_of_jumpNorm_eq_zero (o := o) (μ := μ) hb hbd h𝓓 v.property
      (pow_eq_zero_iff two_ne_zero |>.1 h2))

/-! ### First order convergence -/

omit [Fintype κ] [Fintype 𝒯] [MeasurableSpace V] [BorelSpace V] in
/-- The interpolant of a displacement is continuous. -/
theorem IsDisplacement.p1Interp {v : 𝒯 → V → V} {v' : 𝒯 → V → V →L[ℝ] V}
    (hv : IsDisplacement b 𝓓 v v') :
    IsDisplacement b 𝓓 (fun K => p1Interp (b K) (v K))
      (affineGradient fun K => p1Interp (b K) (v K)) := by
  refine ⟨fun K x _ => (hasFDerivAt_affineMap _ x).hasFDerivWithinAt,
    fun K => continuousOn_const, fun K L i j hf x hx => affine_eqOn_convexHull (fun a ha => ?_) hx,
    fun K i hf x hx => affine_eqOn_convexHull (g := 0) (fun a ha => ?_) hx⟩
  · rw [p1Interp_of_mem_meshFace _ ha, p1Interp_of_mem_meshFace _ (hf ▸ ha),
      hv.trace_eq K L i j hf a (subset_convexHull ℝ _ ha)]
  · exact (p1Interp_of_mem_meshFace _ ha).trans
      (hv.trace_eq_zero K i hf a (subset_convexHull ℝ _ ha))

omit [Fintype κ] [Fintype 𝒯] [MeasurableSpace V] [BorelSpace V] in
/-- The interpolant of a symmetric stress with continuous normal-normal component. -/
theorem IsNormalNormal.p1Interp_mem {σ : 𝒯 → V → V →L[ℝ] V} (hσ : IsNormalNormal b 𝓝 σ)
    (hs : ∀ K x, ContinuousLinearMap.adjoint (σ K x) = σ K x) :
    (fun K => p1Interp (b K) (σ K)) ∈ normalStressSpace b 𝓝 := by
  let φ : V → (V →L[ℝ] V) →ₗ[ℝ] ℝ := fun g => (innerₗ V g).comp
    (ContinuousLinearMap.apply ℝ V g).toLinearMap
  refine ⟨fun K x => ?_, ⟨fun K L i j hf x hx => ?_, fun K i hf x hx => ?_⟩⟩
  · rw [p1Interp_apply, map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_smulₛₗ, hs]
    rfl
  · refine affine_eqOn_convexHull (f := (φ (affineGrad ((b K).coord i))).toAffineMap.comp
      (p1Interp (b K) (σ K))) (g := (φ (affineGrad ((b K).coord i))).toAffineMap.comp
        (p1Interp (b L) (σ L))) (fun a ha => ?_) hx
    change ⟪_, p1Interp (b K) (σ K) a _⟫_ℝ = ⟪_, p1Interp (b L) (σ L) a _⟫_ℝ
    rw [p1Interp_of_mem_meshFace _ ha, p1Interp_of_mem_meshFace _ (hf ▸ ha)]
    exact hσ.normal K L i j hf a (subset_convexHull ℝ _ ha)
  · refine affine_eqOn_convexHull (f := (φ (affineGrad ((b K).coord i))).toAffineMap.comp
      (p1Interp (b K) (σ K))) (g := 0) (fun a ha => ?_) hx
    change ⟪_, p1Interp (b K) (σ K) a _⟫_ℝ = 0
    rw [p1Interp_of_mem_meshFace _ ha]
    exact hσ.normal_eq_zero K i hf a (subset_convexHull ℝ _ ha)

omit [Fintype 𝒯] [MeasurableSpace V] [BorelSpace V] in
/-- **The interpolation error of a stress** in equilibrium, from bounds of the derivatives of its
rows. -/
theorem IsEquilibrated.norm_gradL_sub_p1Interp_sq_le {σ : 𝒯 → V → V →L[ℝ] V}
    (hσ : IsEquilibrated b 𝓝 o f σ s s') {M : κ → 𝒯 → ℝ} {h : 𝒯 → ℝ}
    (hM : ∀ i K, ∀ x ∈ convexHull ℝ (Set.range (b K)), ‖s' i K x‖ ≤ M i K)
    (hh : ∀ K i j, ‖b K i - b K j‖ ≤ h K) (K : 𝒯) {x : V}
    (hx : x ∈ convexHull ℝ (Set.range (b K))) :
    ‖gradL o 1 (σ K x - p1Interp (b K) (σ K) x)‖ ^ 2 ≤ ∑ i, (M i K * h K) ^ 2 := by
  refine (Real.le_sqrt (norm_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)).1
    (norm_map_sub_vertexAffine_le (gradL o 1).toLinearMap (fun j => ?_) hx)
  have hy := subset_convexHull ℝ _ (Set.mem_range_self (f := b K) j)
  refine Real.le_sqrt_of_sq_le ?_
  change ‖gradL o 1 (σ K x - σ K (b K j))‖ ^ 2 ≤ _
  rw [← real_inner_self_eq_norm_sq, inner_gradL_one, ← frob_adjoint_adjoint, frob_self]
  refine sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  have h2 : ContinuousLinearMap.adjoint (σ K x - σ K (b K j)) (o i) = s i K x - s i K (b K j) :=
    ext_inner_right ℝ fun w => by
      rw [ContinuousLinearMap.adjoint_inner_left, _root_.sub_apply, inner_sub_right,
        ← hσ.row i K x hx, ← hσ.row i K _ hy, inner_sub_left]
  rw [h2]
  exact ((convex_convexHull ℝ _).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (hσ.hasFDerivWithinAt i K) (hM i K) hy hx).trans (mul_le_mul_of_nonneg_left
      (norm_sub_le_of_mem_convexHull (hh K) hx hy) ((norm_nonneg _).trans (hM i K x hx)))

omit [BorelSpace V] [μ.IsAddHaarMeasure] in
/-- The norm of the stresses for which the work is continuous, from a bound on each simplex. -/
theorem normalStressNorm_sq_le {A : 𝒯 → V → V →L[ℝ] V} {Q : 𝒯 → ℝ}
    (hA : ∀ K, ContinuousOn (A K) (convexHull ℝ (Set.range (b K))))
    (hQ : ∀ K, ∀ x ∈ convexHull ℝ (Set.range (b K)), ‖gradL o 1 (A K x)‖ ^ 2 ≤ Q K) :
    gradNorm μ b o A ^ 2 ≤ ∑ K, μ.real (convexHull ℝ (Set.range (b K))) * Q K ∧
      normalStressNorm μ b o A ^ 2 ≤ (1 + (n + 1) * (n + 2)) *
        ∑ K, μ.real (convexHull ℝ (Set.range (b K))) * Q K := by
  have h1 : gradNorm μ b o A ^ 2 ≤ ∑ K, μ.real (convexHull ℝ (Set.range (b K))) * Q K :=
    gradNorm_sq_le hA fun K x hx => by
      rw [← frob_self, ← inner_gradL_one, real_inner_self_eq_norm_sq]
      exact hQ K x hx
  refine ⟨h1, ?_⟩
  have h2 : ∀ p, ∀ x ∈ convexHull ℝ (meshFace b p.1 p.2), normalNormal b A p x ^ 2 ≤ Q p.1 :=
    fun p x hx => by
      refine le_trans ?_ (hQ p.1 x (convexHull_mono (Set.range_comp_subset_range _ _) hx))
      rw [← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      have h3 := pow_pos (norm_faceGrad_pos b p) 2
      rw [normalNormal, abs_mul, abs_of_pos (inv_pos.2 h3), inv_mul_le_iff₀ h3, mul_comm, sq]
      exact abs_inner_apply_le _ _ _
  have h3 : faceNorm μ b (normalNormal b A) ^ 2 ≤ (n + 1) * (n + 2) *
      ∑ K, μ.real (convexHull ℝ (Set.range (b K))) * Q K := by
    rw [faceNorm_sq, Fintype.sum_prod_type, mul_sum]
    refine sum_le_sum fun K _ => ?_
    refine (sum_le_card_nsmul _ _ (μ.real (convexHull ℝ (Set.range (b K))) * ((n + 1) * Q K))
      fun i _ => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
        measureReal_nonneg).trans_eq ?_
    · exact (simplexAverage_mono ((continuousOn_normalNormal hA (K, i)).pow 2) continuousOn_const
        (h2 (K, i))).trans_eq (simplexAverage_const _ _)
    · rw [card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
  rw [normalStressNorm, Real.sq_sqrt (by positivity)]
  linarith

omit [BorelSpace V] [μ.IsAddHaarMeasure] in
/-- **The triangle inequality**, for functions that differ by a continuous displacement: the
difference has no jumps. -/
theorem IsDisplacement.jumpNorm_le {v z : 𝒯 → V → V} {A B : brokenContinuous b (V →L[ℝ] V)}
    (h : IsDisplacement b 𝓓 (v - z) (A - B).val) (hb : IsConformingMesh b (𝓓 ∪ 𝓝)) :
    jumpNorm μ b o 𝓝 v A.val ≤ strainNorm μ b o (A - B).val + jumpNorm μ b o 𝓝 z B.val := by
  have h1 : strainNorm μ b o A.val ≤ strainNorm μ b o (A - B).val + strainNorm μ b o B.val := by
    rw [← norm_strainOp, ← norm_strainOp, ← norm_strainOp, map_sub]
    exact norm_le_norm_sub_add _ _
  have h2 : faceNorm μ b (fun p x => ‖faceGrad b p‖ * normalJump b 𝓝 v p x) =
      faceNorm μ b fun p x => ‖faceGrad b p‖ * normalJump b 𝓝 z p x :=
    congrArg Real.sqrt (sum_congr rfl fun p _ => congrArg _ (congrArg _
      (simplexAverage_congr fun x hx => congrArg (fun t => (‖faceGrad b p‖ * t) ^ 2)
        (sub_eq_zero.1 ((normalJump_sub v z p x).symm.trans (h.normalJump_eq_zero hb hx))))))
  have h3 : 0 ≤ strainNorm μ b o (A - B).val := Real.sqrt_nonneg _
  have h5 : strainNorm μ b o B.val ≤ jumpNorm μ b o 𝓝 z B.val :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  refine Real.sqrt_le_iff.2 ⟨add_nonneg h3 (Real.sqrt_nonneg _), ?_⟩
  have h6 := jumpNorm_sq (μ := μ) (b := b) (o := o) (𝓝 := 𝓝) z B.val
  have h4 : 0 ≤ strainNorm μ b o A.val := Real.sqrt_nonneg _
  have h7 := pow_le_pow_left₀ h4 h1 2
  have h8 := mul_le_mul_of_nonneg_left h5 h3
  rw [h2]
  nlinarith

/-- **The element of Pechstein and Schöberl converges with order one**, in the norm of the stresses
and in the norm of the displacements with jumps. `M i K` bounds the derivative of the row `i` of the
stress, `N K` is a Lipschitz constant of the gradient of the displacement. -/
theorem normalStress_fem_error [Nonempty κ] (hst : IsNormalStressStable μ b o 𝓝 C) (hC : 0 ≤ C)
    (hG : 0 < G) (hl : 0 ≤ l) (hb : IsConformingMesh b (𝓓 ∪ 𝓝))
    (hu : IsElasticSolution b 𝓓 𝓝 o G l f u u' s s')
    (hsol : IsNormalStressSolution μ b 𝓓 𝓝 o G l f Sh uh) {M : κ → 𝒯 → ℝ} {N h : 𝒯 → ℝ} {γ : ℝ}
    (hM : ∀ i K, ∀ x ∈ convexHull ℝ (Set.range (b K)), ‖s' i K x‖ ≤ M i K) (hN : ∀ K, 0 ≤ N K)
    (hL : ∀ K, ∀ x ∈ convexHull ℝ (Set.range (b K)), ∀ y ∈ convexHull ℝ (Set.range (b K)),
      ‖u' K y - u' K x‖ ≤ N K * ‖y - x‖) (hh : ∀ K i j, ‖b K i - b K j‖ ≤ h K)
    (hγ : ∀ K, (∑ k, ∑ i, ((b K).coord i).linear (o k) ^ 2) * h K ^ 2 ≤ γ) {E₁ E₂ R : ℝ}
    (hE₁ : E₁ = √(∑ K, μ.real (convexHull ℝ (Set.range (b K))) * ∑ i, (M i K * h K) ^ 2))
    (hE₂ : E₂ = √(Fintype.card κ) * √((n + 2) * γ) / 2 *
      √(∑ K, μ.real (convexHull ℝ (Set.range (b K))) * (N K * h K) ^ 2))
    (hR : R = (1 + C * √(1 + (n + 1) * (n + 2))) / √(2 * G) * E₁ +
      √(2 * G + Fintype.card κ * l) * E₂) :
    gradNorm μ b o (fun K x => hooke G l (u' K x) - Sh K x) ≤
        9 / 4 * √(2 * G + Fintype.card κ * l) * R ∧
      jumpNorm μ b o 𝓝 (fun K x => u x - uh K x) (fun K x => u' K x - affineGradient uh K x) ≤
        E₂ + 9 / 4 * (C / √(2 * G)) * R := by
  have hκ : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.2 Fintype.card_pos
  have hud := hu.displacement.isDisplacement hu.eq_zero
  have hw := hud.p1Interp
  have hS : (fun K => p1Interp (b K) fun x => hooke G l (u' K x)) ∈ normalStressSpace b 𝓝 :=
    hu.equilibrium.isNormalNormal.p1Interp_mem fun _ _ => adjoint_hooke _ _ _
  set w : 𝒯 → V →ᵃ[ℝ] V := fun K => p1Interp (b K) u
  set S : 𝒯 → V →ᵃ[ℝ] V →L[ℝ] V := fun K => p1Interp (b K) fun x => hooke G l (u' K x)
  obtain ⟨h1, h2⟩ := normalStress_error hst hC hG hl hb hu hsol hS hw
  -- the interpolation errors
  obtain ⟨h3, h4⟩ := normalStressNorm_sq_le (μ := μ) (o := o)
    (A := (hu.stress - stressField b S).1.val) (hu.stress - stressField b S).1.property
    fun K x hx => hu.equilibrium.norm_gradL_sub_p1Interp_sq_le hM hh K hx
  have h5 := Real.le_sqrt_of_sq_le h3
  have h6 := Real.le_sqrt_of_sq_le h4
  rw [← hE₁] at h5
  rw [Real.sqrt_mul (by positivity), ← hE₁] at h6
  let A : brokenContinuous b (V →L[ℝ] V) :=
    ⟨u', hu.displacement.continuousOn⟩ - (displacementJet b w).2
  have h7 : strainNorm μ b o A.val ≤ E₂ := by
    refine (strainNorm_le A).trans ?_
    have h8 := gradNorm_sub_interp_le (μ := μ) (o := o) hu.displacement hN hL hh fun K =>
      mul_sum_abs_coord_linear_le (b K) (hγ K)
    rw [← hE₂] at h8
    refine le_of_eq_of_le ?_ h8
    exact congrArg (gradNorm μ b o) (funext fun K => funext fun x => congrArg (u' K x - ·)
      (ContinuousLinearMap.ext fun z => (fderiv_affineMap (w K) x z).symm))
  -- the terms of the general estimate
  have hq : 0 < √(2 * G) := Real.sqrt_pos.2 (by positivity)
  have h8 := (formNorm_stressField_le (μ := μ) (b := b) (o := o) hG hl
    (hu.stress - stressField b S)).trans (div_le_div_of_nonneg_right h5 hq.le)
  have h9 : formNorm (elasticForm (strainOp μ b o) (divOp μ b) G l) A ≤
      √(2 * G + Fintype.card κ * l) * E₂ := by
    have h0 : 0 ≤ strainNorm μ b o A.val := Real.sqrt_nonneg _
    have h10 := (elasticForm_self_bounds (μ := G) hl (norm_divOp_le_strain (μ := μ) (o := o) A)).2
    rw [Real.sq_sqrt hκ.le, norm_strainOp] at h10
    refine (Real.sqrt_le_sqrt h10).trans ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq h0]
    exact mul_le_mul_of_nonneg_left h7 (Real.sqrt_nonneg _)
  have h10 := mul_le_mul_of_nonneg_left h6 (div_nonneg hC hq.le)
  have h11 : E₁ / √(2 * G) + √(2 * G + Fintype.card κ * l) * E₂ +
      C / √(2 * G) * (√(1 + (n + 1) * (n + 2)) * E₁) = R := by rw [hR]; ring
  have h12 : formNorm (complianceForm (devOp μ b o) (traceOp μ b) G l (Fintype.card κ))
      (stressField b (S - Sh)) ≤ 5 / 4 * R :=
    h1.trans (mul_le_mul_of_nonneg_left ((add_le_add (add_le_add h8 h9) h10).trans_eq h11)
      (by norm_num))
  have hE₁0 : 0 ≤ E₁ := hE₁ ▸ Real.sqrt_nonneg _
  have hE₂0 : 0 ≤ E₂ := (Real.sqrt_nonneg _).trans h7
  have h13 : E₁ / √(2 * G) + √(2 * G + Fintype.card κ * l) * E₂ ≤ R := by
    rw [← h11]
    exact le_add_of_nonneg_right (by positivity)
  refine ⟨?_, ?_⟩
  · have h14 := stressNorm_le_sqrt_mul_formNorm (N := devOp μ b o) (T := traceOp μ b)
      (d := Fintype.card κ) hG hl hκ (hu.stress - stressField b Sh)
    rw [stressNorm_devOp, norm_gradOp zero_le_one, Real.sqrt_one, one_mul] at h14
    refine h14.trans ?_
    have h15 := formNorm_sub_le complianceForm_isSymm (complianceForm_self_nonneg
      (N := devOp μ b o) (T := traceOp μ b) hG hl hκ) hu.stress (stressField b S) (stressField b Sh)
    rw [← map_sub (stressField b)] at h15
    have h16 : 0 ≤ √(2 * G + Fintype.card κ * l) * E₂ := by positivity
    exact (mul_le_mul_of_nonneg_left (b := _) (c := 9 / 4 * R) (by linarith)
      (Real.sqrt_nonneg _)).trans_eq (by ring)
  · let A' : brokenContinuous b (V →L[ℝ] V) :=
      ⟨u', hu.displacement.continuousOn⟩ - (displacementJet b uh).2
    let B' : brokenContinuous b (V →L[ℝ] V) := (displacementJet b (w - uh)).2
    have h14 : A' - B' = A := by
      simp only [A', B', A, map_sub, Prod.snd_sub, sub_sub_sub_cancel_right]
    have h15 : ((fun K x => u x - uh K x) - fun K => ⇑((w - uh) K) : 𝒯 → V → V) =
        (fun _ => u) - fun K => ⇑(w K) :=
      funext fun K => funext fun x => sub_sub_sub_cancel_right (u x) (w K x) (uh K x)
    have h16 := IsDisplacement.jumpNorm_le (μ := μ) (o := o) (𝓝 := 𝓝) (A := A') (B := B')
      (by rw [h15, h14]; exact hud.sub hw) hb
    rw [h14] at h16
    refine h16.trans (add_le_add h7 (h2.trans ((mul_le_mul_of_nonneg_left (c := 9 / 4 * R) ?_
      (div_nonneg hC hq.le)).trans_eq (by ring))))
    linarith

end Problem

end NumericalAnalysis
