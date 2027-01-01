/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FiniteElement.StokesConvergence

/-!
# The method of Brezzi and Pitkaranta for the Stokes problem

Continuous linear elements for the velocity and for the pressure, on a regular mesh of any
dimension, with the stabilization `∑ α h_K² / ν ∫_K ∇ p · ∇ q`. The constants depend only on the
dimension, on the regularity of the mesh, on `α` and on the inf-sup constant `β` of the continuous
problem, not on the viscosity.

## Main results

* `brezziPitkaranta_existsUnique`: existence and uniqueness of the discrete solution.
* `brezziPitkaranta_error`: errors of first order for the velocity and for the pressure.
-/

@[expose] public section

open Finset MeasureTheory
open scoped InnerProductSpace

namespace NumericalAnalysis

variable {n : ℕ} {𝒯 κ V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V} {𝓑 : Set (Set V)}

/-! ### The discrete spaces -/

/-- **A field of degree one** is the affine interpolant of its values at the vertices. -/
theorem eq_vertexAffine_of_mem_lagrange {v : 𝒯 → V → V} (hv : v ∈ lagrangeVelocity b 𝓑 1)
    (K : 𝒯) : v K = vertexAffine (b K) fun i => v K (b K i) := by
  have h1 : ∀ f ∈ polySimplex (b K) 1, ∀ x, f x = ∑ i, (b K).coord i x * f (b K i) := by
    intro f hf x
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨α, rfl⟩ := hf
      obtain ⟨j, hj⟩ : ∃ j, α.val = Pi.single j 1 := by
        obtain ⟨j, -, hj⟩ := exists_ne_zero_of_sum_ne_zero
          (by rw [α.property]; exact one_ne_zero : ∑ i, α.val i ≠ 0)
        refine ⟨j, funext fun i => ?_⟩
        have h2 := α.property
        rw [← add_sum_erase _ _ (mem_univ j)] at h2
        rcases eq_or_ne i j with rfl | h3
        · rw [Pi.single_eq_same]
          omega
        · have h4 := single_le_sum (f := α.val) (fun _ _ => Nat.zero_le _)
            (mem_erase.2 ⟨h3, mem_univ i⟩)
          rw [Pi.single_eq_of_ne h3]
          omega
      have h2 : ∀ y, baryMonomial (b K) α.val y = (b K).coord j y := fun y => by
        rw [baryMonomial, hj, prod_eq_single j (fun i _ h3 => by rw [Pi.single_eq_of_ne h3,
          pow_zero]) fun h3 => (h3 (mem_univ j)).elim, Pi.single_eq_same, pow_one]
      simp only [h2, (b K).coord_apply, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true]
    | zero => simp
    | add f g _ _ h h' =>
      simp only [Pi.add_apply, mul_add, sum_add_distrib]
      rw [← h, ← h']
    | smul r f _ h =>
      simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ r]
      rw [← mul_sum, ← h]
  funext x
  refine ext_inner_left ℝ fun w => ?_
  have h2 := h1 _ (hv.mem K (innerSL ℝ w : V →ₗ[ℝ] ℝ)) x
  rw [vertexAffine_apply, inner_sum]
  simp only [real_inner_smul_right]
  exact h2

/-- **The nodal interpolant** of a field that is zero on the boundary faces. -/
theorem vertexAffine_mem_lagrange {u : V → V} (hu : ∀ F ∈ 𝓑, ∀ x ∈ convexHull ℝ F, u x = 0) :
    (fun K => ⇑(vertexAffine (b K) fun i => u (b K i))) ∈ lagrangeVelocity b 𝓑 1 := by
  have h1 : ∀ K, ∀ a ∈ Set.range (b K), vertexAffine (b K) (fun i => u (b K i)) a = u a := by
    rintro K _ ⟨i, rfl⟩
    exact vertexAffine_vertex _ _ i
  refine ⟨fun K φ => ?_, fun K L i j h x hx => affine_eqOn_convexHull (fun a ha => ?_) hx,
    fun K i h x hx => affine_eqOn_convexHull (g := 0) (fun a ha => ?_) hx⟩
  · have h := sum_coord_mem_polySimplex (b := b K) fun i => φ (u (b K i))
    refine (congrArg (· ∈ polySimplex (b K) 1) (funext fun x => ?_)).mpr h
    simp only [vertexAffine_apply, map_sum, map_smul, smul_eq_mul, mul_comm]
  · rw [h1 K a (Set.range_comp_subset_range _ _ ha),
      h1 L a (Set.range_comp_subset_range _ _ (h ▸ ha : a ∈ meshFace b L j))]
  · rw [h1 K a (Set.range_comp_subset_range _ _ ha), hu _ h a (subset_convexHull ℝ _ ha)]
    rfl

instance finiteDimensional_lagrangeVelocity [FiniteDimensional ℝ V] [Finite 𝒯] :
    FiniteDimensional ℝ (lagrangeVelocity b 𝓑 1) := by
  let P : lagrangeVelocity b 𝓑 1 →ₗ[ℝ] 𝒯 → Fin (n + 2) → V :=
    { toFun := fun v K i => v.val K (b K i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine FiniteDimensional.of_injective P fun v w h => Subtype.ext (funext fun K => ?_)
  rw [eq_vertexAffine_of_mem_lagrange v.property, eq_vertexAffine_of_mem_lagrange w.property]
  exact congrArg (fun c => ⇑(vertexAffine (b K) c)) (congrFun h K)

variable [Fintype 𝒯] [MeasurableSpace V] (μ : Measure V)

/-- **The continuous linear pressures** with average zero. -/
def p1Pressure (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) : Submodule ℝ (𝒯 → V →ᵃ[ℝ] ℝ) where
  carrier := {q | IsContinuousFamily b q ∧ ∑ K, μ.real (convexHull ℝ (Set.range (b K))) *
    simplexAverage (b K) (q K) = 0}
  add_mem' {q r} hq hr := by
    refine ⟨fun K L i j h x hx => congrArg₂ (· + ·) (hq.1 K L i j h x hx) (hr.1 K L i j h x hx),
      ?_⟩
    have h := (congrArg₂ (· + ·) hq.2 hr.2).trans (add_zero (0 : ℝ))
    rw [← sum_add_distrib] at h
    refine (sum_congr rfl fun K _ => ?_).trans h
    have := (b K).finiteDimensional
    rw [← mul_add, ← simplexAverage_add (q K).continuous_of_finiteDimensional.continuousOn
      (r K).continuous_of_finiteDimensional.continuousOn]
    rfl
  zero_mem' := ⟨fun _ _ _ _ _ _ _ => rfl, sum_eq_zero fun K _ =>
    mul_eq_zero_of_right _ (simplexAverage_const (b K) (0 : ℝ))⟩
  smul_mem' r q hq := by
    refine ⟨fun K L i j h x hx => congrArg (r * ·) (hq.1 K L i j h x hx), ?_⟩
    rw [← mul_zero r, ← hq.2, mul_sum]
    refine sum_congr rfl fun K _ => ?_
    rw [mul_left_comm, ← smul_eq_mul r, ← simplexAverage_smul]
    rfl

instance finiteDimensional_p1Pressure [FiniteDimensional ℝ V] :
    FiniteDimensional ℝ (p1Pressure μ b) := by
  let P : p1Pressure μ b →ₗ[ℝ] 𝒯 → Fin (n + 2) → ℝ :=
    { toFun := fun q K i => q.val K (b K i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine FiniteDimensional.of_injective P fun q r h => Subtype.ext (funext fun K => ?_)
  ext x
  rw [affine_apply_eq_sum (b K) (q.val K), affine_apply_eq_sum (b K) (r.val K)]
  exact sum_congr rfl fun i _ => congrArg _ (congrFun (congrFun h K) i)

variable {μ}

/-- The interpolant of a continuous function, minus a constant, is a discrete pressure. -/
theorem exists_sub_const_mem_p1Pressure [FiniteDimensional ℝ V] [μ.IsAddHaarMeasure] (p : V → ℝ) :
    ∃ c, (fun K => vertexAffine (b K) (fun i => p (b K i)) - AffineMap.const ℝ V c) ∈
      p1Pressure μ b := by
  set I : 𝒯 → V →ᵃ[ℝ] ℝ := fun K => vertexAffine (b K) fun i => p (b K i)
  set ω : 𝒯 → ℝ := fun K => μ.real (convexHull ℝ (Set.range (b K)))
  refine ⟨(∑ K, ω K * simplexAverage (b K) (I K)) / ∑ K, ω K, fun K L i j h x hx => ?_, ?_⟩
  · refine congrArg (· - _) (affine_eqOn_convexHull (f := I K) (g := I L) (fun a ha => ?_) hx)
    have h1 : ∀ K, ∀ a ∈ Set.range (b K), I K a = p a := by
      rintro K _ ⟨i, rfl⟩
      exact vertexAffine_vertex _ _ i
    rw [h1 K a (Set.range_comp_subset_range _ _ ha),
      h1 L a (Set.range_comp_subset_range _ _ (h ▸ ha : a ∈ meshFace b L j))]
  set c := (∑ K, ω K * simplexAverage (b K) (I K)) / ∑ K, ω K
  rcases isEmpty_or_nonempty 𝒯 with h𝒯 | h𝒯
  · simp
  have h1 : 0 < ∑ K, ω K := sum_pos (fun K _ => measureReal_convexHull_pos μ (b K)) univ_nonempty
  have h2 : ∀ K, simplexAverage (b K) (I K - AffineMap.const ℝ V c : V →ᵃ[ℝ] ℝ) =
      simplexAverage (b K) (I K) - c := fun K => by
    have h3 := simplexAverage_sub (p := b K) (I K).continuous_of_finiteDimensional.continuousOn
      (continuousOn_const (c := c))
    rw [simplexAverage_const] at h3
    exact h3
  refine (sum_congr rfl fun K _ => congrArg _ (h2 K)).trans ?_
  simp only [mul_sub, sum_sub_distrib]
  rw [← sum_mul, mul_div_cancel₀ _ h1.ne', sub_self]

/-- **The average zero is the best constant** in the norm of `L²`. -/
theorem meshNorm_le_sub_const {g : 𝒯 → V → ℝ}
    (hg : ∀ K, ContinuousOn (g K) (convexHull ℝ (Set.range (b K))))
    (h0 : ∑ K, μ.real (convexHull ℝ (Set.range (b K))) * simplexAverage (b K) (g K) = 0) (c : ℝ) :
    meshNorm μ b g ≤ meshNorm μ b fun K x => g K x - c := by
  refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
  rw [meshNorm_sq, meshNorm_sq, ← sub_nonneg, ← sum_sub_distrib]
  have h1 : ∀ K, μ.real (convexHull ℝ (Set.range (b K))) *
        simplexAverage (b K) (fun x => (g K x - c) ^ 2) -
      μ.real (convexHull ℝ (Set.range (b K))) * simplexAverage (b K) (fun x => g K x ^ 2) =
        -2 * c * (μ.real (convexHull ℝ (Set.range (b K))) * simplexAverage (b K) (g K)) +
          μ.real (convexHull ℝ (Set.range (b K))) * c ^ 2 := fun K => by
    have h2 : simplexAverage (b K) (fun x => (g K x - c) ^ 2) =
        simplexAverage (b K) (fun x => g K x ^ 2) + (-2 * c) * simplexAverage (b K) (g K) +
          c ^ 2 := by
      refine (simplexAverage_congr (g := fun x => g K x ^ 2 + (-2 * c) • g K x + c ^ 2)
        fun x _ => by rw [smul_eq_mul]; ring).trans ?_
      rw [simplexAverage_add (((hg K).fun_pow 2).fun_add ((hg K).fun_const_smul _))
        continuousOn_const, simplexAverage_add ((hg K).fun_pow 2) ((hg K).fun_const_smul _),
        simplexAverage_smul, simplexAverage_const, smul_eq_mul]
    rw [h2]
    ring
  rw [sum_congr rfl fun K _ => h1 K, sum_add_distrib, ← mul_sum, h0, mul_zero, zero_add]
  exact sum_nonneg fun K _ => mul_nonneg measureReal_nonneg (sq_nonneg _)

/-! ### Existence and uniqueness -/

/-- The norm of the discrete pressures is definite. -/
theorem eq_zero_of_meshNorm_eq_zero [FiniteDimensional ℝ V] [μ.IsAddHaarMeasure]
    {q : 𝒯 → V →ᵃ[ℝ] ℝ} (h : meshNorm μ b (fun K => q K) = 0) : q = 0 := by
  have h1 : ∀ K, simplexAverage (b K) (fun x => q K x ^ 2) = ((n + 1 + 1) * (n + 1 + 2) : ℝ)⁻¹ *
      ((∑ i, q K (b K i)) ^ 2 + ∑ i, q K (b K i) ^ 2) := fun K => by
    have h2 := simplexAverage_sum_mul_sq (p := b K) (P := fun i => (b K).coord i)
      (fun i => ((b K).coord i).continuous_of_finiteDimensional)
      (simplexAverage_coord_mul_coord (b K)) fun i => q K (b K i)
    push_cast at h2
    rw [← h2]
    refine simplexAverage_congr fun x _ => ?_
    rw [affine_apply_eq_sum (b K) (q K) x]
    simp only [smul_eq_mul, mul_comm]
  have h2 := meshNorm_sq (μ := μ) (b := b) fun K => q K
  rw [h, zero_pow two_ne_zero] at h2
  have h3 := (sum_eq_zero_iff_of_nonneg fun K _ => mul_nonneg measureReal_nonneg
    (by rw [h1]; positivity)).1 h2.symm
  funext K
  have h4 := (mul_eq_zero.1 (h3 K (mem_univ K))).resolve_left
    (measureReal_convexHull_pos μ (b K)).ne'
  rw [h1] at h4
  have h5 : ∑ i, q K (b K i) ^ 2 = 0 := by
    have h6 := (mul_eq_zero.1 h4).resolve_left (by positivity)
    nlinarith [sq_nonneg (∑ i, q K (b K i)), sum_nonneg fun i (_ : i ∈ univ) =>
      sq_nonneg (q K (b K i))]
  ext x
  rw [affine_apply_eq_sum (b K) (q K) x]
  refine sum_eq_zero fun i _ => ?_
  rw [pow_eq_zero_iff two_ne_zero |>.1 ((sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 h5 i
    (mem_univ i)), smul_zero]

variable [Fintype κ] {o : OrthonormalBasis κ ℝ V}

/-- The norm of the gradient is definite on the discrete velocities, if every simplex is connected
to the boundary through the faces. -/
theorem eq_zero_of_gradNorm_eq_zero [FiniteDimensional ℝ V] [BorelSpace V] [μ.IsAddHaarMeasure]
    {v : 𝒯 → V → V} (hv : v ∈ lagrangeVelocity b 𝓑 1)
    (hc : ∀ K, ∃ L i, (faceGraph b).Reachable K L ∧ meshFace b L i ∈ 𝓑)
    (h : gradNorm μ b o (fun K => fderiv ℝ (v K)) = 0) : v = 0 := by
  choose g hg using fun K => (⟨_, eq_vertexAffine_of_mem_lagrange hv K⟩ :
    ∃ g : V →ᵃ[ℝ] V, v K = g)
  have h1 : ∀ K, (g K).linear = 0 := fun K => by
    have h2 := gradNorm_sq (μ := μ) (b := b) (o := o) fun K => fderiv ℝ (v K)
    rw [h, zero_pow two_ne_zero] at h2
    simp only [hg, fderiv_affineMap, simplexAverage_const] at h2
    have h3 := (sum_eq_zero_iff_of_nonneg fun K _ => mul_nonneg measureReal_nonneg
      (sum_nonneg fun k _ => sq_nonneg _)).1 h2.symm K (mem_univ K)
    have h4 := (mul_eq_zero.1 h3).resolve_left (measureReal_convexHull_pos μ (b K)).ne'
    refine o.toBasis.ext fun k => ?_
    have h5 := (sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg _).1 h4 k (mem_univ k)
    rw [o.coe_toBasis, norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h5)]
    rfl
  funext K x
  refine ext_inner_left ℝ fun w => ?_
  let φ : V →ᵃ[ℝ] ℝ := (innerSL ℝ w : V →ₗ[ℝ] ℝ).toAffineMap
  have h2 : IsP1Family b 𝓑 fun K => φ.comp (g K) := by
    refine ⟨fun K L i j hf x hx => ?_, fun K i hf x hx => ?_⟩
    · change ⟪w, g K x⟫_ℝ = ⟪w, g L x⟫_ℝ
      rw [← hg, ← hg, hv.trace_eq K L i j hf x hx]
    · change ⟪w, g K x⟫_ℝ = 0
      rw [← hg, hv.trace_eq_zero K i hf x hx, inner_zero_right]
  have h3 := h2.isCRFamily.eq_zero (fun K => by
    rw [AffineMap.comp_linear, h1, LinearMap.comp_zero]) hc
  have h4 : ⟪w, g K x⟫_ℝ = 0 := congrArg (fun r : V →ᵃ[ℝ] ℝ => r x) (congrFun h3 K)
  rw [hg, h4]
  exact (inner_zero_right w).symm

variable [FiniteDimensional ℝ V] {ν α β : ℝ} {δ : 𝒯 → ℝ} {f : 𝒯 → V → V}
  {𝓥 : Submodule ℝ (𝒯 → V → V)} {𝓠 : Submodule ℝ (𝒯 → V →ᵃ[ℝ] ℝ)} {C₁ C₂ : ℝ}

/-- **Existence and uniqueness** of the discrete solution, for every weakly stable pair of spaces of
finite dimension where the norms are definite. -/
theorem existsUnique_stokesFEM [FiniteDimensional ℝ 𝓥] [FiniteDimensional ℝ 𝓠] (hν : 0 < ν)
    (hδ : ∀ K, 0 ≤ δ K) (h𝓥 : ∀ v ∈ 𝓥, IsVelocity b 𝓑 v)
    (hst : IsWeaklyStable μ b o ν δ 𝓥 𝓠 C₁ C₂)
    (hf : ∀ K, ContinuousOn (f K) (convexHull ℝ (Set.range (b K))))
    (hv0 : ∀ v ∈ 𝓥, gradNorm μ b o (fun K => fderiv ℝ (v K)) = 0 → v = 0)
    (hq0 : ∀ q ∈ 𝓠, meshNorm μ b (fun K => q K) = 0 → q = 0) :
    ∃! z : (𝒯 → V → V) × (𝒯 → V →ᵃ[ℝ] ℝ), IsStokesFEM μ b o ν δ f 𝓥 𝓠 z.1 z.2 := by
  have hd : ∀ v ∈ 𝓥, ∀ K, Differentiable ℝ (v K) := fun v hv K =>
    ((h𝓥 v hv).contDiff K).differentiable one_ne_zero
  let J₁ : 𝓥 →ₗ[ℝ] brokenContinuous b (V →L[ℝ] V) :=
    { toFun := fun v => (h𝓥 v v.property).grad
      map_add' := fun v w => Subtype.ext (funext fun K => funext fun x =>
        fderiv_add (hd v v.property K x) (hd w w.property K x))
      map_smul' := fun r v => Subtype.ext (funext fun K => funext fun x =>
        fderiv_const_smul (hd v v.property K x) r) }
  let J₂ : 𝓠 →ₗ[ℝ] brokenContinuous b (ℝ × V) :=
    { toFun := fun q => pressureJet b q
      map_add' := fun q r => Subtype.ext (funext fun K => funext fun x => Prod.ext rfl
        (ext_inner_right ℝ fun w => by
          change ⟪affineGrad (q.val K + r.val K), w⟫_ℝ =
            ⟪affineGrad (q.val K) + affineGrad (r.val K), w⟫_ℝ
          rw [inner_add_left, inner_affineGrad, inner_affineGrad, inner_affineGrad]
          rfl))
      map_smul' := fun t q => Subtype.ext (funext fun K => funext fun x => Prod.ext rfl
        (ext_inner_right ℝ fun w => by
          change ⟪affineGrad (t • q.val K), w⟫_ℝ = ⟪t • affineGrad (q.val K), w⟫_ℝ
          rw [real_inner_smul_left, inner_affineGrad, inner_affineGrad]
          rfl)) }
  let ψ : 𝓥 → brokenContinuous b ℝ := fun v => ⟨fun K x => ⟪f K x, v.val K x⟫_ℝ, fun K =>
    (hf K).inner (𝕜 := ℝ) ((h𝓥 v v.property).contDiff K).continuous.continuousOn⟩
  let F : 𝓥 →ₗ[ℝ] ℝ :=
    { toFun := fun v => BrokenL2.integral μ (ψ v)
      map_add' := fun v w => by
        rw [← map_add]
        exact BrokenL2.integral_congr fun K x _ => inner_add_right _ _ _
      map_smul' := fun r v => by
        rw [← map_smul]
        exact BrokenL2.integral_congr fun K x _ => real_inner_smul_right _ _ _ }
  have h1 := existsUnique_stabilized_mixed (G := gradOp μ b o ν ∘ₗ J₁) (D := divOp μ b ∘ₗ J₁)
    (P := pressureOp μ b ∘ₗ J₂) (T := stabilizationOp μ b δ ∘ₗ J₂) (C₁ := C₁)
    (fun v h => by
      rw [LinearMap.comp_apply, norm_gradOp hν.le] at h
      exact Subtype.ext (hv0 v v.property
        ((mul_eq_zero.1 h).resolve_left (Real.sqrt_pos.2 hν).ne')))
    (fun q h => by
      rw [LinearMap.comp_apply, norm_pressureOp] at h
      exact Subtype.ext (hq0 q q.property h))
    (fun q => by
      obtain ⟨v, hv, h2, -⟩ := hst.exists_velocity q q.property
      refine ⟨⟨v, hv⟩, ?_⟩
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, norm_pressureOp,
        norm_stabilizationOp hδ]
      exact h2.trans_eq (congrArg (· + _) (sum_congr rfl fun K _ => congrArg _
        (simplexAverage_congr fun x _ => mul_comm _ _)))) F 0
  have h2 : ∀ (v w : 𝓥) (q : 𝓠), ∑ K, μ.real (convexHull ℝ (Set.range (b K))) *
      simplexAverage (b K) (fun x => ν * ∑ k, ⟪fderiv ℝ (v.val K) x (o k),
        fderiv ℝ (w.val K) x (o k)⟫_ℝ - q.val K x * LinearMap.trace ℝ V (fderiv ℝ (w.val K) x) -
          ⟪f K x, w.val K x⟫_ℝ) = ⟪gradOp μ b o ν (J₁ v), gradOp μ b o ν (J₁ w)⟫_ℝ -
            ⟪pressureOp μ b (J₂ q), divOp μ b (J₁ w)⟫_ℝ - F w := fun v w q => by
    change _ = _ - _ - BrokenL2.integral μ (ψ w)
    rw [BrokenL2.inner_eq_integral, BrokenL2.inner_eq_integral, ← map_sub, ← map_sub]
    refine sum_congr rfl fun K _ => congrArg _ (simplexAverage_congr fun x _ => ?_)
    change _ = ⟪gradL o ν (fderiv ℝ (v.val K) x), gradL o ν (fderiv ℝ (w.val K) x)⟫_ℝ -
      LinearMap.trace ℝ V (fderiv ℝ (w.val K) x) * q.val K x - ⟪f K x, w.val K x⟫_ℝ
    rw [inner_gradL hν.le, mul_comm (q.val K x)]
  have h3 : ∀ (v : 𝓥) (q r : 𝓠), ∑ K, μ.real (convexHull ℝ (Set.range (b K))) *
      simplexAverage (b K) (fun x => r.val K x * LinearMap.trace ℝ V (fderiv ℝ (v.val K) x) +
        δ K * ⟪affineGrad (q.val K), affineGrad (r.val K)⟫_ℝ) =
          ⟪pressureOp μ b (J₂ r), divOp μ b (J₁ v)⟫_ℝ +
            ⟪stabilizationOp μ b δ (J₂ q), stabilizationOp μ b δ (J₂ r)⟫_ℝ := fun v q r => by
    rw [BrokenL2.inner_eq_integral, BrokenL2.inner_eq_integral, ← map_add]
    refine sum_congr rfl fun K _ => congrArg _ (simplexAverage_congr fun x _ => ?_)
    change _ = LinearMap.trace ℝ V (fderiv ℝ (v.val K) x) * r.val K x +
      ⟪√(δ K) • affineGrad (q.val K), √(δ K) • affineGrad (r.val K)⟫_ℝ
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc (√(δ K)),
      Real.mul_self_sqrt (hδ K), mul_comm (r.val K x)]
  obtain ⟨⟨v, q⟩, ⟨h4, h5⟩, h6⟩ := h1
  refine ⟨(v, q), ⟨v.property, q.property, fun w hw => ?_, fun r hr => ?_⟩, fun ⟨v', q'⟩ hz => ?_⟩
  · exact (h2 v ⟨w, hw⟩ q).trans (sub_eq_zero.2 (h4 ⟨w, hw⟩))
  · exact (h3 v q ⟨r, hr⟩).trans (h5 ⟨r, hr⟩)
  · have h7 := h6 (⟨v', hz.velocity_mem⟩, ⟨q', hz.pressure_mem⟩)
      ⟨fun w => sub_eq_zero.1 ((h2 ⟨v', _⟩ w ⟨q', _⟩).symm.trans (hz.momentum w w.property)),
        fun r => (h3 ⟨v', _⟩ ⟨q', _⟩ r).symm.trans (hz.mass r r.property)⟩
    exact Prod.ext (congrArg (fun z => z.1.val) h7) (congrArg (fun z => z.2.val) h7)

variable [BorelSpace V] [μ.IsAddHaarMeasure] {h M R : 𝒯 → ℝ} {N : ℕ} {ρ γ : ℝ} {u : V → V}
  {u' : 𝒯 → V → V →L[ℝ] V} {p : V → ℝ} {s : κ → 𝒯 → V → V} {s' : κ → 𝒯 → V → V →L[ℝ] V}
  {v : 𝒯 → V → V} {q : 𝒯 → V →ᵃ[ℝ] ℝ}

/-- The pair is weakly stable, with constants proportional to `√ν`. -/
theorem brezziPitkaranta_stable_sq (hν : 0 < ν) (hα : 0 < α) (hb : IsConformingMesh b 𝓑)
    (hr : IsRegularMesh b o (fun K => μ.real (convexHull ℝ (Set.range (b K)))) h N ρ γ)
    (hc : ∀ K i, ((faceGraph b).induce {L | b K i ∈ Set.range (b L)}).Preconnected)
    (h𝓑 : ∀ F ∈ 𝓑, ∃ K i, F = meshFace b K i) (hβ : 0 < β)
    (hl : HasVelocityLifting μ b 𝓑 (p1Pressure μ b) β) :
    IsWeaklyStable μ b o ν (fun K => α * h K ^ 2 / ν) (lagrangeVelocity b 𝓑 1) (p1Pressure μ b)
      (√ν * (√(quasiInterpError n N ρ γ / (α * (n + 2))) / β))
      (√ν * (√(quasiInterpStability n N ρ γ) / β)) := by
  have h1 := brezziPitkaranta_stable (μ := μ) (o := o) (δ := fun K => α * h K ^ 2 / ν)
    (𝓠 := p1Pressure μ b) hν (α := α * (n + 2)) (by positivity) (fun K => by positivity)
    (fun K => by
      have h2 := mul_le_mul_of_nonneg_left (le_sum_coord_mul_sq o (b K)
        (hr.edge_le K 0 K (mem_meshStar.2 ⟨0, rfl⟩))) hα.le
      rw [mul_div_cancel₀ _ hν.ne']
      linarith) hb hr hc h𝓑 (fun q hq => hq.1) hβ hl
  rwa [mul_div_assoc ν, Real.sqrt_mul hν.le, Real.sqrt_mul hν.le, mul_div_assoc, mul_div_assoc]
    at h1

/-- **Existence and uniqueness** for the method of Brezzi and Pitkaranta, if every simplex is
connected to the boundary through the faces. -/
theorem brezziPitkaranta_existsUnique (hν : 0 < ν) (hα : 0 < α) (hb : IsConformingMesh b 𝓑)
    (hr : IsRegularMesh b o (fun K => μ.real (convexHull ℝ (Set.range (b K)))) h N ρ γ)
    (hc : ∀ K i, ((faceGraph b).induce {L | b K i ∈ Set.range (b L)}).Preconnected)
    (hc' : ∀ K, ∃ L i, (faceGraph b).Reachable K L ∧ meshFace b L i ∈ 𝓑)
    (h𝓑 : ∀ F ∈ 𝓑, ∃ K i, F = meshFace b K i) (hβ : 0 < β)
    (hl : HasVelocityLifting μ b 𝓑 (p1Pressure μ b) β)
    (hf : ∀ K, ContinuousOn (f K) (convexHull ℝ (Set.range (b K)))) :
    ∃! z : (𝒯 → V → V) × (𝒯 → V →ᵃ[ℝ] ℝ), IsStokesFEM μ b o ν (fun K => α * h K ^ 2 / ν) f
      (lagrangeVelocity b 𝓑 1) (p1Pressure μ b) z.1 z.2 :=
  existsUnique_stokesFEM hν (fun K => by positivity) (fun _ hv => isVelocity_of_mem_lagrange hv)
    (brezziPitkaranta_stable_sq hν hα hb hr hc h𝓑 hβ hl) hf
    (fun _ hv h => eq_zero_of_gradNorm_eq_zero hv hc' h) fun _ _ h => eq_zero_of_meshNorm_eq_zero h

/-! ### The errors -/

/-- **Error of the method of Brezzi and Pitkaranta**, of first order for the gradient of the
velocity and for the pressure: `M K` is a Lipschitz constant of the derivative of the velocity and
`R K` of the pressure, on each simplex. The constants do not depend on the viscosity. -/
theorem brezziPitkaranta_error (hν : 0 < ν) (hα : 0 < α) (hb : IsConformingMesh b 𝓑)
    (hr : IsRegularMesh b o (fun K => μ.real (convexHull ℝ (Set.range (b K)))) h N ρ γ)
    (hc : ∀ K i, ((faceGraph b).induce {L | b K i ∈ Set.range (b L)}).Preconnected)
    (h𝓑 : ∀ F ∈ 𝓑, ∃ K i, F = meshFace b K i) (hβ : 0 < β)
    (hl : HasVelocityLifting μ b 𝓑 (p1Pressure μ b) β)
    (hu : IsStokesSolution b 𝓑 o ν f u u' (fun _ => p) s s')
    (hp : ∑ K, μ.real (convexHull ℝ (Set.range (b K))) * simplexAverage (b K) p = 0)
    (hh : IsStokesFEM μ b o ν (fun K => α * h K ^ 2 / ν) f (lagrangeVelocity b 𝓑 1)
      (p1Pressure μ b) v q)
    (hM : ∀ K, 0 ≤ M K)
    (hML : ∀ K, ∀ x ∈ convexHull ℝ (Set.range (b K)), ∀ y ∈ convexHull ℝ (Set.range (b K)),
      ‖u' K y - u' K x‖ ≤ M K * ‖y - x‖) (hR : ∀ K, 0 ≤ R K)
    (hRL : ∀ K, ∀ x ∈ convexHull ℝ (Set.range (b K)), ∀ y ∈ convexHull ℝ (Set.range (b K)),
      |p y - p x| ≤ R K * ‖y - x‖) :
    let d : ℝ := Fintype.card κ
    let t := √((n + 2) * γ)
    let A₁ := √(quasiInterpError n N ρ γ / (α * (n + 2))) / β
    let A₂ := √(quasiInterpStability n N ρ γ) / β
    let Eu := √(∑ K, μ.real (convexHull ℝ (Set.range (b K))) * (M K * h K) ^ 2)
    let Ep := √(∑ K, μ.real (convexHull ℝ (Set.range (b K))) * (R K * h K) ^ 2)
    let B := (1 + √d * (A₁ + A₂)) * (√d * t / 2) * (ν * Eu) + (√d + √α * t) * Ep
    ν * gradNorm μ b o (fun K x => u' K x - fderiv ℝ (v K) x) ≤ 9 / 4 * B ∧
      meshNorm μ b (fun K x => p x - q K x) ≤ Ep + (A₂ + 5 / 4 * (A₁ + A₂)) * B := by
  intro d t A₁ A₂ Eu Ep B
  obtain ⟨c, hpI⟩ := exists_sub_const_mem_p1Pressure (μ := μ) (b := b) p
  obtain ⟨h1, h2⟩ := stokes_error_interp (s := t) hν (fun K => by positivity) hα.le
    (fun K => (mul_div_cancel₀ _ hν.ne').le) hb hu (fun _ hv => isVelocity_of_mem_lagrange hv)
    (brezziPitkaranta_stable_sq hν hα hb hr hc h𝓑 hβ hl) hh (vertexAffine_mem_lagrange hu.eq_zero)
    hpI hM hML hR hRL (fun K => hr.edge_le K 0 K (mem_meshStar.2 ⟨0, rfl⟩)) (Real.sqrt_nonneg _)
    hr.shape_le
  have hs := Real.mul_self_sqrt hν.le
  have hs0 := Real.sqrt_pos.2 hν
  have hd : √(d / ν) * √ν = √d := by
    rw [← Real.sqrt_mul (by positivity), div_mul_cancel₀ _ hν.ne']
  have ha : √(α / ν) * √ν = √α := by
    rw [← Real.sqrt_mul (by positivity), div_mul_cancel₀ _ hν.ne']
  set B₀ := (1 + √(d / ν) * (√ν * A₁ + √ν * A₂)) * (√ν * (√d * t / 2 * Eu)) + √(d / ν) * Ep +
    √(α / ν) * t * Ep
  have hB : √ν * B₀ = B := by
    simp only [B₀, B]
    linear_combination ((A₁ + A₂) * (√d * t / 2 * Eu) * √ν * √ν + Ep) * hd + t * Ep * ha +
      (1 + √d * (A₁ + A₂)) * (√d * t / 2 * Eu) * hs
  constructor
  · have h5 := mul_le_mul_of_nonneg_left h1 hs0.le
    rw [← mul_assoc, hs, mul_left_comm, hB] at h5
    exact h5
  · have h3 := meshNorm_le_sub_const (μ := μ) (b := b) (g := fun K x => p x - q K x)
      (fun K => (hu.pressure K).sub (q K).continuous_of_finiteDimensional.continuousOn) (by
        have h4 : ∀ K, simplexAverage (b K) (fun x => p x - q K x) =
            simplexAverage (b K) p - simplexAverage (b K) (q K) := fun K =>
          simplexAverage_sub (hu.pressure K) (q K).continuous_of_finiteDimensional.continuousOn
        simp only [h4, mul_sub, sum_sub_distrib]
        rw [hp, hh.pressure_mem.2, sub_zero]) c
    refine h3.trans ((congrArg (meshNorm μ b) (funext fun K => funext fun x =>
      sub_right_comm _ _ _)).trans_le (h2.trans_eq ?_))
    rw [← hB]
    ring

end NumericalAnalysis
