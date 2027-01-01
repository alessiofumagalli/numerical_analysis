/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FiniteElement.Korn
public import NumericalAnalysis.FiniteElement.StressTrace
public import NumericalAnalysis.LinearAlgebra.VelocityStress

/-!
# Stresses with weak symmetry on a mesh, from the velocities of the Stokes problem

## Main results

* `isEquilibrated_velocityStress`: the stress of a continuous velocity, smooth on each simplex, has
  continuous normal components and no divergence.
* `exists_stress_of_entries`: the inf-sup condition for the rotations, from stresses for each entry.
* `exists_divFree_stress`: the same from the inf-sup condition of the Stokes problem.
-/

@[expose] public section

open Finset MeasureTheory
open scoped InnerProductSpace

namespace NumericalAnalysis

variable {n : ℕ} {𝒯 κ V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Fintype κ] {o : OrthonormalBasis κ ℝ V}
  {b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V} {φ : 𝒯 → V → V} {Ω : V →L[ℝ] V}

omit [FiniteDimensional ℝ V] in
theorem inner_gradL_one (A B : V →L[ℝ] V) : ⟪gradL o 1 A, gradL o 1 B⟫_ℝ = frob o A B :=
  (inner_gradL zero_le_one A B).trans (one_mul _)

omit [FiniteDimensional ℝ V] in
theorem eq_zero_of_gradL_eq_zero {A : V →L[ℝ] V} (h : gradL o 1 A = 0) : A = 0 := by
  have h1 := inner_gradL_one (o := o) A A
  rw [h, inner_zero_left, frob_self, eq_comm,
    sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _] at h1
  exact ContinuousLinearMap.coe_injective (o.toBasis.ext fun k => by
    simpa using h1 k (mem_univ k))

/-- **The stress of a continuous velocity**, of class `C²` on each simplex, is in equilibrium
without forces. -/
theorem isEquilibrated_velocityStress (hΩ : ContinuousLinearMap.adjoint Ω = -Ω)
    (hφ : ∀ K, ContDiff ℝ 2 (φ K))
    (htr : ∀ K L i j, meshFace b K i = meshFace b L j → ∀ x ∈ convexHull ℝ (meshFace b K i),
      φ K x = φ L x) :
    IsEquilibrated b ∅ o 0 (fun K x => velocityStress Ω (fderiv ℝ (φ K) x))
      (fun i K x => velocityStressRow Ω (o i) (fderiv ℝ (φ K) x))
      fun i K x => velocityStressRow Ω (o i) ∘L fderiv ℝ (fderiv ℝ (φ K)) x where
  row i K x _ w := inner_velocityStressRow _ _
  hasFDerivWithinAt i K x _ := ((velocityStressRow Ω (o i)).hasFDerivAt.comp x
    (((hφ K).fderiv_right (m := 1) le_rfl).differentiable one_ne_zero x).hasFDerivAt)
      |>.hasFDerivWithinAt
  continuousOn i K := (continuous_const.clm_comp
    (((hφ K).fderiv_right (m := 1) le_rfl).continuous_fderiv one_ne_zero)).continuousOn
  normal i K L k l h x hx := by
    have h1 := fderiv_eq_of_eq_zero_on_face (b K) k
      (((hφ K).differentiable two_ne_zero x).hasFDerivAt.sub
        ((hφ L).differentiable two_ne_zero x).hasFDerivAt) hx
      fun y hy => sub_eq_zero.2 (htr K L k l h y hy)
    have h2 := velocityStress_normal hΩ ((b K).coord k).linear h1 (o i)
    rwa [map_sub, map_sub, sub_eq_zero] at h2
  normal_eq_zero _ _ _ h := h.elim
  eq i K x _ := by
    have h1 := trace_velocityStressRow hΩ (D := fderiv ℝ (fderiv ℝ (φ K)) x)
      (fun v w => (hφ K).contDiffAt.isSymmSndFDerivAt (by simp) v w) (o i)
    rw [h1, neg_zero]
    exact (inner_zero_right (o i)).symm

section Rotations

variable (b) in
/-- The affine families as functions on the mesh. -/
def affineFamily (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (𝒯 → V →ᵃ[ℝ] E) →ₗ[ℝ] brokenContinuous b E where
  toFun A := ⟨fun K => A K, fun K => (A K).continuous_of_finiteDimensional.continuousOn⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem affineFamily_mem_brokenPoly (q : 𝒯 → V →ᵃ[ℝ] ℝ) : affineFamily b ℝ q ∈ brokenPoly b 1 :=
  fun K => affineMap_mem_polySimplex (q K)

/-- **The rotations of the pressures `𝓠`**: affine families of skew-symmetric maps whose entries are
the pressures plus a constant. -/
def skewFamily (𝓠 : Submodule ℝ (𝒯 → V →ᵃ[ℝ] ℝ)) : Submodule ℝ (𝒯 → V →ᵃ[ℝ] V →L[ℝ] V) where
  carrier := {A | (∀ K x, ContinuousLinearMap.adjoint (A K x) = -A K x) ∧
    ∀ v w, ∃ c : ℝ, ∃ q ∈ 𝓠, ∀ K x, ⟪v, A K x w⟫_ℝ = q K x + c}
  add_mem' {A B} hA hB := ⟨fun K x => by
    change ContinuousLinearMap.adjoint (A K x + B K x) = -(A K x + B K x)
    rw [map_add, hA.1, hB.1, neg_add], fun v w => by
    obtain ⟨c, q, hq, h⟩ := hA.2 v w
    obtain ⟨c', q', hq', h'⟩ := hB.2 v w
    refine ⟨c + c', q + q', 𝓠.add_mem hq hq', fun K x => ?_⟩
    change ⟪v, A K x w + B K x w⟫_ℝ = q K x + q' K x + (c + c')
    rw [inner_add_right, h, h']
    ring⟩
  zero_mem' := ⟨fun K x => (map_zero _).trans neg_zero.symm, fun v w => ⟨0, 0, 𝓠.zero_mem,
    fun K x => (inner_zero_right v).trans (add_zero (0 : ℝ)).symm⟩⟩
  smul_mem' r A hA := ⟨fun K x => by
    change ContinuousLinearMap.adjoint (r • A K x) = -(r • A K x)
    rw [map_smulₛₗ, conj_trivial, hA.1, smul_neg], fun v w => by
    obtain ⟨c, q, hq, h⟩ := hA.2 v w
    refine ⟨r * c, r • q, 𝓠.smul_mem r hq, fun K x => ?_⟩
    change ⟪v, r • A K x w⟫_ℝ = r * q K x + r * c
    rw [real_inner_smul_right, h]
    ring⟩

variable [Fintype 𝒯] [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]
  {𝓑 : Set (Set V)} {𝓥 : Submodule ℝ (𝒯 → V → V)} {𝓠 : Submodule ℝ (𝒯 → V →ᵃ[ℝ] ℝ)} {δ : 𝒯 → ℝ}
  {C : ℝ}

omit [BorelSpace V] [μ.IsAddHaarMeasure] in
/-- **The rotations are tested by stresses without divergence**, if for each pressure `q` and each
pair of vectors of the basis there is a stress that gives at least `2 ‖q‖²` with all the rotations
that have the entry `q` plus a constant. The constant skew-symmetric stresses give the constants. -/
theorem exists_stress_of_entries [Nonempty κ] (hC : 0 ≤ C)
    (h𝓠 : ∀ q ∈ 𝓠, ∑ K, μ.real (convexHull ℝ (Set.range (b K))) * simplexAverage (b K) (q K) = 0)
    {𝓦 : Submodule ℝ (brokenContinuous b (V →L[ℝ] V))}
    (h1 : ∀ q ∈ 𝓠, ∀ i j, ∃ S ∈ 𝓦, (∀ A ∈ skewFamily 𝓠, ∀ c : ℝ,
        (∀ K x, ⟪o i, A K x (o j)⟫_ℝ = q K x + c) → 2 * meshNorm μ b (fun K => q K) ^ 2 ≤
          ⟪gradOp μ b o 1 (affineFamily b _ A), gradOp μ b o 1 S⟫_ℝ) ∧
      ‖gradOp μ b o 1 S‖ ≤ C * meshNorm μ b fun K => q K)
    (h2 : ∀ Ω : V →L[ℝ] V, ContinuousLinearMap.adjoint Ω = -Ω →
      ∀ S : brokenContinuous b (V →L[ℝ] V), (∀ K x, S.val K x = Ω) → S ∈ 𝓦)
    {A : 𝒯 → V →ᵃ[ℝ] V →L[ℝ] V} (hA : A ∈ skewFamily 𝓠) :
    ∃ S ∈ 𝓦, ‖gradOp μ b o 1 (affineFamily b _ A)‖ ^ 2 ≤
        ⟪gradOp μ b o 1 (affineFamily b _ A), gradOp μ b o 1 S⟫_ℝ ∧
      ‖gradOp μ b o 1 S‖ ≤ Fintype.card κ * (C + √2) / 2 *
        ‖gradOp μ b o 1 (affineFamily b _ A)‖ := by
  set r := gradOp μ b o 1 (affineFamily b _ A)
  set d := (Fintype.card κ : ℝ)
  choose c q hq hAq using fun p : κ × κ => hA.2 (o p.1) (o p.2)
  choose S hS𝓦 hrS hSn using fun p : κ × κ => h1 (q p) (hq p) p.1 p.2
  -- the pressures as functions on the mesh, and the constant rotations
  let Q : κ × κ → BrokenL2 μ b ℝ := fun p => affineFamily b ℝ (q p)
  let e : BrokenL2 μ b ℝ := ⟨fun _ _ => 1, fun _ => continuousOn_const⟩
  let Ω : κ × κ → V →L[ℝ] V := fun p => wedge (o p.1) (o p.2)
  have hΩ : ∀ p, ContinuousLinearMap.adjoint (Ω p) = -Ω p := fun p => adjoint_wedge _ _
  let M : κ × κ → brokenContinuous b (V →L[ℝ] V) := fun p =>
    ⟨fun _ _ => Ω p, fun _ => continuousOn_const⟩
  have hQe : ∀ p, ⟪Q p, e⟫_ℝ = 0 := fun p => by
    rw [← h𝓠 _ (hq p), BrokenL2.inner_def]
    exact sum_congr rfl fun K _ => congrArg _ (simplexAverage_congr fun x _ => one_mul _)
  have hQn : ∀ p, ‖Q p‖ = meshNorm μ b fun K => q p K := fun p =>
    norm_eq_brokenNorm (fun _ => zero_le_one) fun K x => by
      change ‖q p K x‖ ^ 2 = _
      rw [Real.norm_eq_abs, sq_abs, one_mul]
  have hfrob' : ∀ B : V →L[ℝ] V, ‖gradL o 1 B‖ ^ 2 = frob o B B := fun B => by
    rw [← real_inner_self_eq_norm_sq, inner_gradL_one]
  have hr : ‖r‖ ^ 2 = ∑ p, ‖Q p + c p • e‖ ^ 2 := by
    simp only [BrokenL2.norm_sq_eq]
    rw [sum_comm]
    refine sum_congr rfl fun K _ => ?_
    rw [← mul_sum, ← simplexAverage_sum univ fun p _ =>
      ((Q p + c p • e).property K).norm.fun_pow 2]
    refine congrArg _ (simplexAverage_congr fun x _ => ?_)
    have h3 : ∀ p, ‖(Q p + c p • e).val K x‖ ^ 2 = ⟪o p.1, A K x (o p.2)⟫_ℝ ^ 2 := fun p => by
      change ‖q p K x + c p * 1‖ ^ 2 = _
      rw [mul_one, ← hAq, Real.norm_eq_abs, sq_abs]
    simp only [h3]
    rw [Fintype.sum_prod_type, sum_comm]
    refine (hfrob' _).trans ((frob_self o _).trans (sum_congr rfl fun k _ => ?_))
    exact (o.sum_sq_inner_right _).symm
  have hrM : ∀ p, ⟪r, gradOp μ b o 1 (M p)⟫_ℝ = 2 * ⟪Q p + c p • e, e⟫_ℝ := fun p => by
    rw [BrokenL2.inner_def, BrokenL2.inner_def, mul_sum]
    refine sum_congr rfl fun K _ => ?_
    rw [mul_left_comm, ← smul_eq_mul (2 : ℝ), ← simplexAverage_smul]
    refine congrArg _ (simplexAverage_congr fun x _ => ?_)
    refine (inner_gradL_one (A K x) (Ω p)).trans ?_
    rw [frob_comm, frob_wedge_left, hAq p, real_inner_comm, inner_skew (hA.1 K x), hAq p]
    change _ = 2 * (1 * (q p K x + c p * 1))
    ring
  have hM : ∀ p, ‖gradOp μ b o 1 (M p)‖ ≤ √2 * ‖e‖ := fun p => by
    have h := BrokenL2.norm_sq_le (f := gradOp μ b o 1 (M p)) (g := √2 • e) (C := 1)
      fun K x _ => by
        change 1 * ‖gradL o 1 (Ω p)‖ ^ 2 ≤ ‖√2 * (1 : ℝ)‖ ^ 2
        rw [one_mul, hfrob', mul_one, Real.norm_eq_abs, sq_abs, Real.sq_sqrt zero_le_two,
          frob_wedge_left, wedge_apply, wedge_apply, inner_sub_right, inner_sub_right,
          real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
          o.norm_eq_one, o.norm_eq_one, real_inner_comm (o p.1)]
        nlinarith [sq_nonneg ⟪o p.1, o p.2⟫_ℝ]
    rw [one_mul] at h
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h |>.trans_eq ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have hQ : ∀ p, ‖Q p + c p • e‖ ^ 2 = ‖Q p‖ ^ 2 + (|c p| * ‖e‖) ^ 2 := fun p => by
    rw [norm_add_sq_real, real_inner_smul_right, hQe, norm_smul, Real.norm_eq_abs]
    ring
  refine ⟨(1 / 2 : ℝ) • ∑ p, (S p + c p • M p), 𝓦.smul_mem _ (𝓦.sum_mem fun p _ =>
    𝓦.add_mem (hS𝓦 p) (𝓦.smul_mem _ (h2 _ (hΩ p) _ fun _ _ => rfl))), ?_, ?_⟩
  · rw [map_smul, map_sum, real_inner_smul_right, inner_sum, hr, mul_sum]
    refine sum_le_sum fun p _ => ?_
    have h3 := hrS p A hA (c p) (hAq p)
    rw [map_add, map_smul, inner_add_right, real_inner_smul_right, hrM, hQ, inner_add_left,
      real_inner_smul_left, hQe, real_inner_self_eq_norm_sq, mul_pow, sq_abs]
    rw [← hQn] at h3
    linarith
  · have h3 : ∀ p, ‖gradOp μ b o 1 (S p + c p • M p)‖ ≤ (C + √2) * ‖Q p + c p • e‖ := fun p => by
      have h5 : ‖Q p‖ ≤ ‖Q p + c p • e‖ := le_of_sq_le_sq
        ((le_add_of_nonneg_right (sq_nonneg _)).trans_eq (hQ p).symm) (norm_nonneg _)
      have h6 : |c p| * ‖e‖ ≤ ‖Q p + c p • e‖ := le_of_sq_le_sq
        ((le_add_of_nonneg_left (sq_nonneg _)).trans_eq (hQ p).symm) (norm_nonneg _)
      have h7 : ‖gradOp μ b o 1 (S p)‖ ≤ C * ‖Q p + c p • e‖ :=
        ((hSn p).trans_eq (by rw [hQn])).trans (mul_le_mul_of_nonneg_left h5 hC)
      have h8 := mul_le_mul_of_nonneg_left (hM p) (abs_nonneg (c p))
      have h9 := mul_le_mul_of_nonneg_left h6 (Real.sqrt_nonneg 2)
      rw [map_add, map_smul]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs]
      linarith
    have h4 : ∑ p, ‖Q p + c p • e‖ ≤ d * ‖r‖ := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, hr]
      refine sq_sum_le_card_mul_sum_sq.trans_eq ?_
      rw [card_univ, Fintype.card_prod, Nat.cast_mul, sq d]
    rw [map_smul, map_sum, norm_smul, Real.norm_of_nonneg (by norm_num)]
    have h5 := (norm_sum_le univ fun p => gradOp μ b o 1 (S p + c p • M p)).trans
      (sum_le_sum fun p _ => h3 p)
    rw [← mul_sum] at h5
    have h6 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ C + √2)
    linarith

omit [BorelSpace V] [μ.IsAddHaarMeasure] in
/-- The norm of the stresses of a velocity, for a rotation `Ω` of norm at most one. -/
theorem norm_gradOp_velocityStress_le [Nonempty κ] {Ω : V →L[ℝ] V}
    (hΩ : ContinuousLinearMap.adjoint Ω = -Ω) (hΩ1 : ‖Ω‖ ≤ 1)
    {S G : brokenContinuous b (V →L[ℝ] V)} (hS : ∀ K x, S.val K x = velocityStress Ω (G.val K x)) :
    ‖gradOp μ b o 1 S‖ ≤ (Fintype.card κ + 2) * ‖gradOp μ b o 1 G‖ := by
  have hfrob' : ∀ B : V →L[ℝ] V, ‖gradL o 1 B‖ ^ 2 = frob o B B := fun B => by
    rw [← real_inner_self_eq_norm_sq, inner_gradL_one]
  have h := BrokenL2.norm_sq_le (f := gradOp μ b o 1 S)
    (g := ((Fintype.card κ : ℝ) + 2) • gradOp μ b o 1 G) (C := 1) fun K x _ => by
      change 1 * ‖gradL o 1 (S.val K x)‖ ^ 2 ≤
        ‖((Fintype.card κ : ℝ) + 2) • gradL o 1 (G.val K x)‖ ^ 2
      rw [one_mul, hS, norm_smul, mul_pow, hfrob', hfrob', Real.norm_eq_abs, sq_abs]
      refine (frob_velocityStress_self_le hΩ).trans ?_
      rw [mul_pow, mul_right_comm]
      exact mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) (by rw [frob_self]; positivity))
        (pow_le_one₀ (norm_nonneg _) hΩ1)
  rw [one_mul] at h
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h |>.trans_eq ?_
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]

/-- The constant of the rotations in dimension `d`, from the constant `C` of the Stokes problem. -/
noncomputable def rotationStability (d : ℕ) (C : ℝ) : ℝ := d * ((d + 2) * C + √2) / 2

/-- **The rotations are tested by the stresses of the velocities**, if the velocities `𝓥` and the
pressures `𝓠` are stable for the Stokes problem. The stresses are in every space `𝓦` that contains
the ones of the velocities and the constant skew-symmetric ones. -/
theorem exists_divFree_stress [Nonempty κ] (hb : IsConformingMesh b 𝓑)
    (hs : IsWeaklyStable μ b o 1 δ 𝓥 𝓠 0 C) (h𝓥 : ∀ φ ∈ 𝓥, IsVelocity b 𝓑 φ)
    (h𝓠 : ∀ q ∈ 𝓠, ∑ K, μ.real (convexHull ℝ (Set.range (b K))) * simplexAverage (b K) (q K) = 0)
    {𝓦 : Submodule ℝ (brokenContinuous b (V →L[ℝ] V))}
    (h1 : ∀ φ ∈ 𝓥, ∀ Ω : V →L[ℝ] V, ContinuousLinearMap.adjoint Ω = -Ω →
      ∀ S : brokenContinuous b (V →L[ℝ] V),
        (∀ K x, S.val K x = velocityStress Ω (fderiv ℝ (φ K) x)) → S ∈ 𝓦)
    (h2 : ∀ Ω : V →L[ℝ] V, ContinuousLinearMap.adjoint Ω = -Ω →
      ∀ S : brokenContinuous b (V →L[ℝ] V), (∀ K x, S.val K x = Ω) → S ∈ 𝓦)
    {A : 𝒯 → V →ᵃ[ℝ] V →L[ℝ] V} (hA : A ∈ skewFamily 𝓠) :
    ∃ S ∈ 𝓦, ‖gradOp μ b o 1 (affineFamily b _ A)‖ ^ 2 ≤
        ⟪gradOp μ b o 1 (affineFamily b _ A), gradOp μ b o 1 S⟫_ℝ ∧
      ‖gradOp μ b o 1 S‖ ≤ rotationStability (Fintype.card κ) C *
        ‖gradOp μ b o 1 (affineFamily b _ A)‖ := by
  have hC : 0 ≤ C := hs.right_nonneg
  refine exists_stress_of_entries (C := (Fintype.card κ + 2) * C) (by positivity) h𝓠
    (fun q hq i j => ?_) h2 hA
  obtain ⟨φ, hφ, hφ1, hφ2⟩ := hs.exists_velocity q hq
  have hφc : ∀ K, Continuous (fderiv ℝ (φ K)) := fun K =>
    ((h𝓥 _ hφ).contDiff K).continuous_fderiv one_ne_zero
  let G : brokenContinuous b (V →L[ℝ] V) := ⟨fun K => fderiv ℝ (φ K), fun K => (hφc K).continuousOn⟩
  have hΩ := adjoint_wedge (o i) (o j)
  refine ⟨⟨fun K x => velocityStress (wedge (o i) (o j)) (fderiv ℝ (φ K) x), fun K =>
    ((velocityStress (wedge (o i) (o j))).continuous_of_finiteDimensional.comp
      (hφc K)).continuousOn⟩,
    h1 _ hφ _ hΩ _ fun _ _ => rfl, fun A hA c hc => ?_, ?_⟩
  · -- the product is `2 (q + c, div φ)`
    have h3 : ∀ K x, 2 * (c * LinearMap.trace ℝ V (fderiv ℝ (φ K) x)) +
        2 * (q K x * LinearMap.trace ℝ V (fderiv ℝ (φ K) x)) =
          frob o (A K x) (velocityStress (wedge (o i) (o j)) (fderiv ℝ (φ K) x)) := fun K x => by
      rw [frob_comm, frob_velocityStress hΩ (hA.1 K x), frob_wedge_left, hc, real_inner_comm,
        inner_skew (hA.1 K x), hc]
      ring
    have ht : ∀ K, Continuous fun x => LinearMap.trace ℝ V (fderiv ℝ (φ K) x) := fun K =>
      (traceL V).continuous.comp (hφc K)
    rw [zero_mul, zero_mul, add_zero] at hφ1
    have h4 := (h𝓥 _ hφ).isDisplacement.sum_divergence_eq_zero μ hb
    refine (mul_le_mul_of_nonneg_left hφ1 zero_le_two).trans_eq ?_
    rw [← zero_add (2 * _), ← mul_zero (2 * c), ← h4, BrokenL2.inner_def, mul_sum, mul_sum,
      ← sum_add_distrib]
    refine sum_congr rfl fun K _ => ?_
    rw [mul_left_comm, mul_left_comm (2 : ℝ), ← mul_add, mul_assoc]
    refine congrArg _ ?_
    rw [← smul_eq_mul c, ← smul_eq_mul (2 : ℝ), ← smul_eq_mul (2 : ℝ), ← simplexAverage_smul,
      ← simplexAverage_smul, ← simplexAverage_smul, ← simplexAverage_add]
    · refine simplexAverage_congr fun x _ => ?_
      exact (h3 K x).trans (inner_gradL_one _ _).symm
    · exact (((ht K).const_mul c).const_mul 2).continuousOn
    · exact (((q K).continuous_of_finiteDimensional.mul (ht K)).const_mul 2).continuousOn
  · refine (norm_gradOp_velocityStress_le (G := G) hΩ (norm_wedge_le_one _ _)
      fun _ _ => rfl).trans ?_
    rw [mul_assoc, norm_gradOp zero_le_one]
    exact mul_le_mul_of_nonneg_left hφ2 (by positivity)

end Rotations

end NumericalAnalysis
