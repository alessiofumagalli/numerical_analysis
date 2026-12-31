/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FiniteElement.Bubble
public import NumericalAnalysis.FiniteElement.CrouzeixRaviart
public import NumericalAnalysis.FiniteElement.MeshIntegration
public import NumericalAnalysis.FiniteElement.RaviartThomas

/-!
# The Crouzeix-Raviart element for the Poisson problem

The functions of the Crouzeix-Raviart space are discontinuous, hence the exact solution does not
satisfy the discrete equations. The consistency error is estimated with the orthogonality between
this space and the fluxes in RT0.

## Main results

* `simplexAverage_affine_sub_sq_le`: an explicit Poincaré constant for the affine functions.
* `norm_simplexAverage_rt0Interp_sub_le`: error of the average of the interpolant in RT0.
* `sum_cr_rt0`: **the Crouzeix-Raviart space is orthogonal to RT0**.
* `cr_consistency`: **the consistency error**, of first order.
* `cr_poisson_superclose`, `cr_poisson_pythagoras`, `cr_poisson_error`: **the error for the problem
  `-div (κ ∇ u) = f`**, robust with respect to the jumps of `κ`.
* `existsUnique_cr_poisson`: existence and uniqueness of the discrete solution.
-/

@[expose] public section

open Finset MeasureTheory

namespace NumericalAnalysis

section Local

variable {n : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- **Poincaré's inequality for affine functions**, with the constant `1 / (4 (d + 2))`: the values
at the vertices are in an interval of length `h ‖∇ w‖`. -/
theorem simplexAverage_affine_sub_sq_le (b : AffineBasis (Fin (n + 1)) ℝ X) (w : X →ᵃ[ℝ] ℝ)
    {h : ℝ} (hh : ∀ i j, ‖b i - b j‖ ≤ h) :
    simplexAverage b (fun x => (w x - simplexAverage b w) ^ 2) ≤
      1 / (4 * (n + 2)) * h ^ 2 * ‖w.linear.toContinuousLinearMap‖ ^ 2 := by
  set c : Fin (n + 1) → ℝ := fun i => w (b i) - simplexAverage b w
  have h1 : ∀ x, w x - simplexAverage b w = ∑ i, c i * b.coord i x := fun x => by
    simp only [c, sub_mul, sum_sub_distrib, ← mul_sum, b.sum_coord_apply_eq_one, mul_one]
    rw [affine_apply_eq_sum b w x]
    simp only [smul_eq_mul, mul_comm]
  have h2 : ∑ i, c i = 0 := by
    simp only [c, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [simplexAverage_affine, smul_eq_mul]
    push_cast
    field_simp
    ring
  have h3 : ∀ i k, simplexAverage b (fun x => b.coord i x * b.coord k x) =
      ((n + 1) * (n + 2) : ℝ)⁻¹ * (1 + if i = k then 1 else 0) := fun i k => by
    have h4 := integral_bary_mul i k
    rw [simplexAverage]
    simp only [coord_simplexPoint, smul_eq_mul]
    rw [h4]
    split_ifs <;> ring
  simp only [h1]
  rw [simplexAverage_sum_mul_sq (fun i => (b.coord i).continuous_of_finiteDimensional) h3, h2,
    zero_pow two_ne_zero, zero_add]
  -- compare with the middle point of the interval of the values
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min c
  obtain ⟨i₁, hi₁⟩ := Finite.exists_max c
  set L := ‖w.linear.toContinuousLinearMap‖ * h
  have h5 : c i₁ - c i₀ ≤ L := by
    have h6 : c i₁ - c i₀ = w.linear.toContinuousLinearMap (b i₁ - b i₀) := by
      simp only [c, sub_sub_sub_cancel_right]
      exact (w.linear_apply_vsub _ _).symm
    rw [h6]
    have h7 := (w.linear.toContinuousLinearMap.le_opNorm (b i₁ - b i₀)).trans
      (mul_le_mul_of_nonneg_left (hh i₁ i₀) (norm_nonneg _))
    exact (le_abs_self _).trans h7
  have h6 : ∑ i, c i ^ 2 ≤ (n + 1) * (L / 2) ^ 2 := by
    set r := (c i₀ + c i₁) / 2
    calc _ ≤ ∑ i, c i ^ 2 + (n + 1) * r ^ 2 := le_add_of_nonneg_right (by positivity)
      _ = ∑ i, (c i - r) ^ 2 := by
        have h7 : ∀ i, (c i - r) ^ 2 = c i ^ 2 - 2 * r * c i + r ^ 2 := fun i => by ring
        simp only [h7, sum_add_distrib, sum_sub_distrib, ← mul_sum, h2, sum_const, card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
      _ ≤ ∑ _i : Fin (n + 1), (L / 2) ^ 2 := sum_le_sum fun i _ => by
        have h7 := hi₀ i
        have h8 := hi₁ i
        exact sq_le_sq' (by simp only [r]; linarith) (by simp only [r]; linarith)
      _ = _ := by simp
  calc _ ≤ ((n + 1) * (n + 2) : ℝ)⁻¹ * ((n + 1) * (L / 2) ^ 2) := by gcongr
    _ = _ := by simp only [L]; field_simp; ring

variable [MeasurableSpace X] [BorelSpace X] {b : AffineBasis (Fin (n + 2)) ℝ X} {τ : X → X}

/-- With the uniform measures on the faces, the degrees of freedom of RT0 are the averages. -/
theorem rt0Dof_simplexMeasure (hτ : ContinuousOn τ (convexHull ℝ (Set.range b)))
    (i : Fin (n + 2)) : rt0Dof b (fun i => simplexMeasure (b ∘ i.succAbove)) τ i =
      -(b.coord i).linear (simplexAverage (b ∘ i.succAbove) τ) := by
  have := FiniteDimensional.completeSpace ℝ X
  have h1 := hτ.mono (convexHull_mono (Set.range_comp_subset_range i.succAbove b))
  rw [rt0Dof, integral_simplexMeasure (f := fun y => (b.coord i).linear (τ y))
    ((continuous_coord_linear b i).comp_continuousOn h1)]
  exact congrArg _ (simplexAverage_clm (b.coord i).linear.toContinuousLinearMap h1)

/-- **The average of the interpolant in RT0**: only the average of the derivative is needed. -/
theorem norm_simplexAverage_rt0Interp_sub_le {τ' : X → X →L[ℝ] X}
    (hτ : ∀ x ∈ convexHull ℝ (Set.range b),
      HasFDerivWithinAt τ (τ' x) (convexHull ℝ (Set.range b)) x)
    (hτ' : ContinuousOn τ' (convexHull ℝ (Set.range b))) {h : ℝ} (hh : ∀ i j, ‖b i - b j‖ ≤ h) :
    ‖simplexAverage b (rt0Interp b (fun i => simplexMeasure (b ∘ i.succAbove)) τ) -
        simplexAverage b τ‖ ≤
      h ^ 2 / (n + 2) * (∑ i, ‖(b.coord i).linear.toContinuousLinearMap‖) *
        simplexAverage b fun x => ‖τ' x‖ := by
  have := FiniteDimensional.completeSpace ℝ X
  have h0 : 0 ≤ h := (norm_nonneg _).trans (hh 0 0)
  have hc : ContinuousOn τ (convexHull ℝ (Set.range b)) := fun x hx =>
    (hτ x hx).continuousWithinAt
  set m : X := simplexAverage b fun x => x
  have h1 : ∀ i, simplexAverage b (fun x => x - b i) = m - b i := fun i => by
    rw [simplexAverage_sub (f := fun x => x) (g := fun _ => b i) continuousOn_id
      continuousOn_const, simplexAverage_const]
  have hm : m = (1 / ((n + 1 : ℕ) + 1 : ℝ)) • ∑ j, b j := by
    have h2 := simplexAverage_affine b (AffineMap.id ℝ X)
    exact h2
  have h2 : ∀ i, ‖m - b i‖ ≤ (n + 1) / (n + 2) * h := fun i => by
    have h3 : m - b i = (1 / (n + 2 : ℝ)) • ∑ j, (b j - b i) := by
      rw [hm, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, smul_sub,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      push_cast
      rw [show (n + 1 + 1 : ℝ) = n + 2 by ring, one_div, inv_mul_cancel₀ (by positivity), one_smul]
    rw [h3, norm_smul, Real.norm_of_nonneg (by positivity),
      ← sum_erase univ (f := fun j => b j - b i) (sub_self (b i))]
    calc _ ≤ 1 / (n + 2 : ℝ) * ∑ j ∈ univ.erase i, h := by
          gcongr
          exact (norm_sum_le _ _).trans (sum_le_sum fun j _ => hh j i)
      _ = _ := by
          rw [sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          push_cast [Nat.add_sub_cancel]
          ring
  have h3 : simplexAverage b (rt0Interp b (fun i => simplexMeasure (b ∘ i.succAbove)) τ) -
      simplexAverage b τ = ∑ i, (b.coord i).linear
        (simplexAverage b τ - simplexAverage (b ∘ i.succAbove) τ) • (m - b i) := by
    have h4 := sum_coord_linear_smul_sub b (simplexAverage b τ) m
    have h5 : simplexAverage b (rt0Interp b (fun i => simplexMeasure (b ∘ i.succAbove)) τ) =
        ∑ i, -(b.coord i).linear (simplexAverage (b ∘ i.succAbove) τ) • (m - b i) := by
      have h6 := simplexAverage_sum univ (p := b) (f := fun i x =>
        -(b.coord i).linear (simplexAverage (b ∘ i.succAbove) τ) • (x - b i))
        fun i _ => (continuousOn_id.fun_sub continuousOn_const).fun_const_smul _
      simp only [simplexAverage_smul, h1] at h6
      rw [← h6]
      congr 1
      ext x
      simp only [rt0Interp, rt0Field, rt0Dof_simplexMeasure hc]
    rw [h5]
    conv_lhs => rw [← h4]
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by rw [map_sub]; module
  rw [h3, mul_sum, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  have h4 := norm_simplexAverage_face_sub_le b i hτ hτ' fun j => hh j i
  rw [norm_smul]
  have h5 : ‖(b.coord i).linear (simplexAverage b τ - simplexAverage (b ∘ i.succAbove) τ)‖ ≤
      ‖(b.coord i).linear.toContinuousLinearMap‖ *
        (h / (n + 1) * simplexAverage b fun x => ‖τ' x‖) := by
    refine ((b.coord i).linear.toContinuousLinearMap.le_opNorm _).trans ?_
    rw [norm_sub_rev]
    gcongr
  refine (mul_le_mul h5 (h2 i) (norm_nonneg _) ((norm_nonneg _).trans h5)).trans_eq ?_
  field_simp

end Local

section Mesh

variable {n : ℕ} {𝒯 V J : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]
  {b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V} {𝓑 : Set (Set V)}

/-- **The space RT0 on a mesh**: on the common faces the normal components are the same. -/
def IsRT0Family (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) (v : 𝒯 → V → V) : Prop :=
  (∀ K, v K ∈ rt0 V) ∧ ∀ K L i j, meshFace b K i = meshFace b L j →
    ∀ x ∈ convexHull ℝ (meshFace b K i),
      ((b K).coord i).linear (v L x) = ((b K).coord i).linear (v K x)

variable [MeasurableSpace V] [BorelSpace V]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The normal component of a field of RT0 is constant on the hyperplane of a face. -/
theorem exists_rt0_normal_eq {v : V → V} (hv : v ∈ rt0 V) (b : AffineBasis (Fin (n + 2)) ℝ V)
    (i : Fin (n + 2)) : ∃ s : ℝ, ∀ x, b.coord i x = 0 → (b.coord i).linear (v x) = s := by
  obtain ⟨a, c, rfl⟩ := hv
  refine ⟨(b.coord i).linear a - c * b.coord i 0, fun x hx => ?_⟩
  have h := coord_linear_sub b i x 0
  rw [sub_zero, hx] at h
  rw [map_add, map_smul, h, smul_eq_mul]
  ring

/-- **The interpolants are in the space** when the normal averages of the fields agree on the
common faces. -/
theorem isRT0Family_rt0Interp {τ : 𝒯 → V → V}
    (hτ : ∀ K, ContinuousOn (τ K) (convexHull ℝ (Set.range (b K))))
    (hn : ∀ K L i j, meshFace b K i = meshFace b L j →
      simplexAverage (b K ∘ i.succAbove) (fun x => ((b K).coord i).linear (τ L x)) =
        simplexAverage (b K ∘ i.succAbove) fun x => ((b K).coord i).linear (τ K x)) :
    IsRT0Family b fun K =>
      rt0Interp (b K) (fun i => simplexMeasure (b K ∘ i.succAbove)) (τ K) := by
  have := FiniteDimensional.completeSpace ℝ V
  refine ⟨fun K => rt0Field_mem _ _, fun K L i j h x hx => ?_⟩
  have h1 : ∀ K (i : Fin (n + 2)), x ∈ convexHull ℝ (meshFace b K i) → ((b K).coord i).linear
      (rt0Interp (b K) (fun i => simplexMeasure (b K ∘ i.succAbove)) (τ K) x) =
        ((b K).coord i).linear (simplexAverage (b K ∘ i.succAbove) (τ K)) := fun K i hx => by
    have h2 := rt0_normal_eq (b := b K)
      (rt0Dof (b K) (fun i => simplexMeasure (b K ∘ i.succAbove)) (τ K))
      (coord_eq_zero_of_mem_meshFace hx)
    rw [rt0Dof_simplexMeasure (hτ K), neg_inj] at h2
    exact h2
  -- the coordinate of `L` is a multiple of the one of `K`
  have h3 := h1 L j (h ▸ hx)
  rw [coord_linear_eq_of_face_eq h, coord_linear_eq_of_face_eq h] at h3
  have h4 : (b L).coord j (b K i) ≠ 0 := left_ne_zero_of_mul_eq_one (coord_mul_coord_of_face_eq h)
  have hc : ∀ M (k : Fin (n + 2)), ContinuousOn (τ M)
      (convexHull ℝ (Set.range (b M ∘ k.succAbove))) := fun M k =>
    (hτ M).mono (convexHull_mono (Set.range_comp_subset_range _ _))
  have h5 : simplexAverage (b L ∘ j.succAbove) (τ L) = simplexAverage (b K ∘ i.succAbove) (τ L) :=
    simplexAverage_eq_of_range_eq ((b L).ind.injective.comp Fin.succAbove_right_injective)
      ((b K).ind.injective.comp Fin.succAbove_right_injective) h.symm _
  have h6 : ContinuousOn (τ L) (convexHull ℝ (Set.range (b K ∘ i.succAbove))) := by
    have h7 := hc L j
    rwa [show Set.range (b L ∘ j.succAbove) = Set.range (b K ∘ i.succAbove) from h.symm] at h7
  rw [mul_left_cancel₀ h4 h3, h1 K i hx, h5]
  have h7 := hn K L i j h
  exact (simplexAverage_clm ((b K).coord i).linear.toContinuousLinearMap h6).symm.trans
    (h7.trans (simplexAverage_clm ((b K).coord i).linear.toContinuousLinearMap (hc K i)))

variable (μ : Measure V) [μ.IsAddHaarMeasure] [Fintype 𝒯]

/-- **The Crouzeix-Raviart space is orthogonal to RT0**: integration by parts has no terms on the
faces, although the functions are discontinuous. -/
theorem sum_cr_rt0 (hb : IsConformingMesh b 𝓑) {v : 𝒯 → V → V} (hv : IsRT0Family b v)
    {w : 𝒯 → V →ᵃ[ℝ] ℝ} (hw : IsCRFamily b 𝓑 w) :
    ∑ K, μ.real (convexHull ℝ (Set.range (b K))) * (simplexAverage (b K) (fun x =>
      (w K).linear (v K x)) + simplexAverage (b K) fun x =>
        w K x * LinearMap.trace ℝ V (fderiv ℝ (v K) x)) = 0 := by
  have hw1 : ∀ K x, HasFDerivAt (w K) (w K).linear.toContinuousLinearMap x := fun K x => by
    have h1 : (w K : V → ℝ) = fun x => (w K).linear.toContinuousLinearMap x + w K 0 := (w K).decomp
    rw [h1]
    exact (ContinuousLinearMap.hasFDerivAt _).add_const _
  have hv1 : ∀ K, ∃ c : ℝ, ∀ x, HasFDerivAt (v K) (c • ContinuousLinearMap.id ℝ V) x := fun K => by
    obtain ⟨a, c, h1⟩ := hv.1 K
    exact ⟨c, fun x => h1 ▸ ((hasFDerivAt_id x).const_smul c).const_add a⟩
  choose c hc using hv1
  have hs := fun K i => exists_rt0_normal_eq (hv.1 K) (b K) i
  choose s hs using hs
  have hflux : ∀ K L i j, meshFace b K i = meshFace b L j →
      simplexAverage (b K ∘ i.succAbove) (fun x => ((b K).coord i).linear (w L x • v L x)) =
        s K i * faceAverage (b L) (w L) j := fun K L i j h => by
    rw [faceAverage, ← simplexAverage_eq_of_range_eq
      ((b K).ind.injective.comp Fin.succAbove_right_injective)
      ((b L).ind.injective.comp Fin.succAbove_right_injective) h, ← smul_eq_mul,
      ← simplexAverage_smul]
    refine simplexAverage_congr fun x hx => ?_
    rw [map_smul, hv.2 K L i j h x hx, hs K i x (coord_eq_zero_of_mem_meshFace hx),
      smul_eq_mul, smul_eq_mul, mul_comm]
  rw [← sum_divergence_eq_zero μ hb (v := fun K x => w K x • v K x)
    (v' := fun K x => w K x • (c K • ContinuousLinearMap.id ℝ V) +
      (w K).linear.toContinuousLinearMap.smulRight (v K x))
    (fun K x _ => ((hw1 K x).smul (hc K x)).hasFDerivWithinAt)
    (fun K => ?_) (fun K L i j h => ?_) fun K i h => ?_]
  · refine sum_congr rfl fun K _ => ?_
    have hvc : Continuous (v K) := continuous_iff_continuousAt.2 fun x => (hc K x).continuousAt
    have hwc : Continuous (w K) := (w K).continuous_of_finiteDimensional
    have h4 : ContinuousOn (fun x => w K x * LinearMap.trace ℝ V (fderiv ℝ (v K) x))
        (convexHull ℝ (Set.range (b K))) := by
      simp only [(hc K _).fderiv]
      exact (hwc.mul continuous_const).continuousOn
    rw [← simplexAverage_add (f := fun x => (w K).linear (v K x))
      ((w K).linear.continuous_of_finiteDimensional.comp hvc).continuousOn h4]
    congr 2
    ext x
    rw [(hc K x).fderiv]
    have h3 : ((w K x • (c K • ContinuousLinearMap.id ℝ V) +
        (w K).linear.toContinuousLinearMap.smulRight (v K x) : V →L[ℝ] V) : V →ₗ[ℝ] V) =
        w K x • ((c K • ContinuousLinearMap.id ℝ V : V →L[ℝ] V) : V →ₗ[ℝ] V) +
          (w K).linear.smulRight (v K x) := by
      ext z
      simp
    rw [h3, map_add, map_smul, LinearMap.trace_smulRight, smul_eq_mul, add_comm]
  · have hvc : Continuous (v K) := continuous_iff_continuousAt.2 fun x => (hc K x).continuousAt
    have hwc : Continuous (w K) := (w K).continuous_of_finiteDimensional
    exact ((hwc.smul continuous_const).add
      (((StrongDual.smulRightL ℝ V V) (w K).linear.toContinuousLinearMap).continuous.comp
        hvc)).continuousOn
  · rw [hflux K L i j h, hflux K K i i rfl, hw.1 K L i j h]
  · rw [hflux K K i i rfl, hw.2 K i h, mul_zero]

/-- The norm in `L²` of the mesh with the weights `a`, constant on each simplex. -/
noncomputable def brokenNorm (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) (a : 𝒯 → ℝ)
    (q : 𝒯 → V → ℝ) : ℝ :=
  √(∑ K, μ.real (convexHull ℝ (Set.range (b K))) *
    (a K * simplexAverage (b K) fun x => q K x ^ 2))

omit [FiniteDimensional ℝ V] [BorelSpace V] [μ.IsAddHaarMeasure] in
theorem brokenNorm_sq {a : 𝒯 → ℝ} (ha : ∀ K, 0 ≤ a K) (q : 𝒯 → V → ℝ) :
    brokenNorm μ b a q ^ 2 = ∑ K, μ.real (convexHull ℝ (Set.range (b K))) *
      (a K * simplexAverage (b K) fun x => q K x ^ 2) :=
  Real.sq_sqrt (sum_nonneg fun K _ => mul_nonneg measureReal_nonneg (mul_nonneg (ha K)
    (smul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _))))

/-- **The consistency error of the Crouzeix-Raviart element**, for a flux `τ` with continuous normal
averages. The first term has the shape constant `ρ` and the averages of `‖τ'‖²`, the second one the
oscillation of the divergence. With the diffusion coefficient as weight `κ`, the constants do not
depend on its jumps. -/
theorem cr_consistency (hb : IsConformingMesh b 𝓑) {τ : 𝒯 → V → V} {τ' : 𝒯 → V → V →L[ℝ] V}
    (hτ : ∀ K, ∀ x ∈ convexHull ℝ (Set.range (b K)),
      HasFDerivWithinAt (τ K) (τ' K x) (convexHull ℝ (Set.range (b K))) x)
    (hτ' : ∀ K, ContinuousOn (τ' K) (convexHull ℝ (Set.range (b K))))
    (hn : ∀ K L i j, meshFace b K i = meshFace b L j →
      simplexAverage (b K ∘ i.succAbove) (fun x => ((b K).coord i).linear (τ L x)) =
        simplexAverage (b K ∘ i.succAbove) fun x => ((b K).coord i).linear (τ K x))
    {h : 𝒯 → ℝ} (hh : ∀ K i j, ‖b K i - b K j‖ ≤ h K) {ρ : ℝ}
    (hρ : ∀ K i, h K * ‖((b K).coord i).linear.toContinuousLinearMap‖ ≤ ρ)
    {κ : 𝒯 → ℝ} (hκ : ∀ K, 0 < κ K) {w : 𝒯 → V →ᵃ[ℝ] ℝ} (hw : IsCRFamily b 𝓑 w) :
    |∑ K, μ.real (convexHull ℝ (Set.range (b K))) * (simplexAverage (b K) (fun x =>
      (w K).linear (τ K x)) + simplexAverage (b K) fun x =>
        w K x * LinearMap.trace ℝ V (τ' K x))| ≤
      (ρ * brokenNorm μ b (fun K => h K ^ 2 / κ K) (fun K x => ‖τ' K x‖) +
        1 / (2 * √(n + 3)) * brokenNorm μ b (fun K => h K ^ 2 / κ K) fun K x =>
          LinearMap.trace ℝ V (τ' K x) -
            simplexAverage (b K) fun x => LinearMap.trace ℝ V (τ' K x)) *
      brokenNorm μ b κ fun K _ => ‖(w K).linear.toContinuousLinearMap‖ := by
  simp only [brokenNorm, simplexAverage_const]
  have hcomp := FiniteDimensional.completeSpace ℝ V
  set ω : 𝒯 → ℝ := fun K => μ.real (convexHull ℝ (Set.range (b K)))
  have hω : ∀ K, 0 ≤ ω K := fun K => measureReal_nonneg
  set D : 𝒯 → V → ℝ := fun K x => LinearMap.trace ℝ V (τ' K x)
  set P : 𝒯 → V → V := fun K =>
    rt0Interp (b K) (fun i => simplexMeasure (b K ∘ i.succAbove)) (τ K)
  set W : 𝒯 → ℝ := fun K => ‖(w K).linear.toContinuousLinearMap‖
  set A : 𝒯 → ℝ := fun K => simplexAverage (b K) fun x => ‖τ' K x‖ ^ 2
  set O : 𝒯 → ℝ := fun K => simplexAverage (b K) fun x => (D K x - simplexAverage (b K) (D K)) ^ 2
  have hτc : ∀ K, ContinuousOn (τ K) (convexHull ℝ (Set.range (b K))) := fun K x hx =>
    (hτ K x hx).continuousWithinAt
  have hDc : ∀ K, ContinuousOn (D K) (convexHull ℝ (Set.range (b K))) := fun K => by
    simp only [D, trace_eq_sum_coord (b K) 0]
    exact continuousOn_finsetSum _ fun i _ =>
      ((b K).coord i).linear.continuous_of_finiteDimensional.comp_continuousOn
        ((hτ' K).clm_apply continuousOn_const)
  have hwc : ∀ K, Continuous (w K) := fun K => (w K).continuous_of_finiteDimensional
  have hPc : ∀ K, Continuous (P K) := fun K => by
    obtain ⟨a, c, h1⟩ := rt0Field_mem (b K)
      (rt0Dof (b K) (fun i => simplexMeasure (b K ∘ i.succAbove)) (τ K))
    rw [show P K = fun x => a + c • x from h1]
    fun_prop
  have h0 : ∀ K, 0 ≤ h K := fun K => (norm_nonneg _).trans (hh K 0 0)
  -- subtract the orthogonality with the interpolant of `τ`
  have h1 := sum_cr_rt0 μ hb (isRT0Family_rt0Interp hτc hn) hw
  have h2 : ∀ K, |simplexAverage (b K) (fun x => (w K).linear (τ K x)) +
      simplexAverage (b K) (fun x => w K x * D K x) -
      (simplexAverage (b K) (fun x => (w K).linear (P K x)) + simplexAverage (b K) fun x =>
        w K x * LinearMap.trace ℝ V (fderiv ℝ (P K) x))| ≤
      ρ * (h K * √(A K) * W K) +
        1 / (2 * √(n + 3)) * (h K * √(O K) * W K) := fun K => by
    have h3 : simplexAverage (b K) (fun x => (w K).linear (τ K x)) =
        (w K).linear (simplexAverage (b K) (τ K)) :=
      simplexAverage_clm (w K).linear.toContinuousLinearMap (hτc K)
    have h4 : simplexAverage (b K) (fun x => (w K).linear (P K x)) =
        (w K).linear (simplexAverage (b K) (P K)) :=
      simplexAverage_clm (w K).linear.toContinuousLinearMap (hPc K).continuousOn
    have h5 : simplexAverage (b K) (fun x =>
        w K x * LinearMap.trace ℝ V (fderiv ℝ (P K) x)) =
        simplexAverage (b K) (w K) * simplexAverage (b K) (D K) := by
      simp only [P, trace_fderiv_rt0Interp_eq_average (b K) (hτ K) (hτ' K)]
      have h6 := simplexAverage_smul (b K) (simplexAverage (b K) (D K)) (w K)
      simp only [smul_eq_mul, mul_comm (simplexAverage (b K) (D K))] at h6
      exact h6
    have h6 := simplexAverage_sub_mul_sub (hwc K).continuousOn (hDc K)
    rw [h3, h4, h5, show ∀ a b c d : ℝ, a + b - (c + d) = -(c - a) + (b - d) by intros; ring,
      ← map_sub, ← h6]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_neg]
      have h7 := norm_simplexAverage_rt0Interp_sub_le (hτ K) (hτ' K) (hh K)
      have h8 : simplexAverage (b K) (fun x => ‖τ' K x‖) ≤ √(A K) :=
        Real.le_sqrt_of_sq_le (by
          have := norm_simplexAverage_sq_le (hτ' K).norm
          simpa only [Real.norm_eq_abs, sq_abs, abs_norm] using this)
      have h9 : h K * ∑ i, ‖((b K).coord i).linear.toContinuousLinearMap‖ ≤ (n + 2) * ρ := by
        rw [mul_sum]
        refine (sum_le_sum fun i _ => hρ K i).trans_eq ?_
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
      have h10 : 0 ≤ simplexAverage (b K) fun x => ‖τ' K x‖ := (norm_nonneg _).trans
        (norm_simplexAverage_le_average (b K) (τ' K))
      refine ((w K).linear.toContinuousLinearMap.le_opNorm _).trans ?_
      calc _ ≤ W K * (h K ^ 2 / (n + 2) *
            (∑ i, ‖((b K).coord i).linear.toContinuousLinearMap‖) *
              simplexAverage (b K) fun x => ‖τ' K x‖) := by gcongr
        _ = W K * (h K / (n + 2) * (h K *
            ∑ i, ‖((b K).coord i).linear.toContinuousLinearMap‖) *
              simplexAverage (b K) fun x => ‖τ' K x‖) := by ring
        _ ≤ W K * (h K / (n + 2) * ((n + 2) * ρ) * √(A K)) := by
          have := h0 K
          gcongr
          exact mul_nonneg (by positivity) ((mul_nonneg (h0 K)
            (sum_nonneg fun i _ => norm_nonneg _)).trans h9)
        _ = _ := by field_simp
    · refine Real.abs_le_sqrt (simplexAverage_mul_sq_le
        ((hwc K).continuousOn.fun_sub continuousOn_const)
        ((hDc K).fun_sub continuousOn_const)) |>.trans ?_
      have h7 := simplexAverage_affine_sub_sq_le (b K) (w K) (hh K)
      have h8 : 0 ≤ O K := (sq_nonneg _).trans (norm_simplexAverage_sq_le
        ((hDc K).fun_sub continuousOn_const)) |>.trans_eq (by
          simp only [Real.norm_eq_abs, sq_abs]; rfl)
      refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right h7 h8)).trans_eq ?_
      have h9 : 1 / (4 * ((n + 1 : ℕ) + 2 : ℝ)) * h K ^ 2 * W K ^ 2 * O K =
          (1 / (2 * √(n + 3)) * h K * W K) ^ 2 * O K := by
        have h10 : √(n + 3 : ℝ) ^ 2 = n + 3 := Real.sq_sqrt (by positivity)
        rw [mul_pow, mul_pow, div_pow, mul_pow, h10]
        push_cast
        ring
      have h10 := h0 K
      rw [h9, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      ring
  -- the Cauchy-Schwarz inequality with the weights
  have h3 : ∀ B : 𝒯 → ℝ, (∀ K, 0 ≤ B K) → ∑ K, ω K * (h K * √(B K) * W K) ≤
      √(∑ K, ω K * (h K ^ 2 / κ K * B K)) * √(∑ K, ω K * (κ K * W K ^ 2)) := fun B hB => by
    have h4 := Real.sum_mul_le_sqrt_mul_sqrt univ (fun K => √(ω K) * (h K / √(κ K) * √(B K)))
      fun K => √(ω K) * (√(κ K) * W K)
    refine (le_of_eq ?_).trans (h4.trans_eq ?_)
    · refine sum_congr rfl fun K _ => ?_
      have h5 := Real.sqrt_pos.2 (hκ K)
      have h6 := Real.mul_self_sqrt (hω K)
      field_simp
      rw [Real.sq_sqrt (hω K)]
      ring
    · simp only [mul_pow, div_pow, Real.sq_sqrt (hω _), Real.sq_sqrt (hκ _).le,
        Real.sq_sqrt (hB _)]
  have hA : ∀ K, 0 ≤ A K := fun K => (sq_nonneg _).trans (norm_simplexAverage_sq_le (hτ' K).norm)
    |>.trans_eq (by simp only [norm_norm]; rfl)
  have hO : ∀ K, 0 ≤ O K := fun K => (sq_nonneg _).trans (norm_simplexAverage_sq_le
    ((hDc K).fun_sub continuousOn_const)) |>.trans_eq (by simp only [Real.norm_eq_abs, sq_abs]; rfl)
  rw [← sub_zero (∑ K, _), ← h1, ← sum_sub_distrib]
  simp only [← mul_sub]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun K => ω K *
    (ρ * (h K * √(A K) * W K) + 1 / (2 * √(n + 3)) * (h K * √(O K) * W K)))
    fun K _ => ?_).trans ?_)
  · rw [abs_mul, abs_of_nonneg (hω K)]
    exact mul_le_mul_of_nonneg_left (h2 K) (hω K)
  · have hρ0 : 0 ≤ ρ ∨ IsEmpty 𝒯 := by
      rcases isEmpty_or_nonempty 𝒯 with h4 | ⟨⟨K⟩⟩
      · exact Or.inr h4
      · exact Or.inl ((mul_nonneg (h0 K) (norm_nonneg _)).trans (hρ K 0))
    rcases hρ0 with hρ0 | h4
    · have hC : 0 ≤ 1 / (2 * √(n + 3 : ℝ)) := by positivity
      generalize 1 / (2 * √(n + 3 : ℝ)) = C at hC ⊢
      simp only [mul_add, sum_add_distrib, mul_left_comm (ω _) ρ, mul_left_comm (ω _) C, ← mul_sum]
      rw [add_mul, mul_assoc, mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_left (h3 A hA) hρ0)
        (mul_le_mul_of_nonneg_left (h3 O hO) hC)
    · simp

/-! ### The Poisson problem -/

omit [MeasurableSpace V] [BorelSpace V] [Fintype 𝒯] in
theorem IsCRFamily.sub {v w : 𝒯 → V →ᵃ[ℝ] ℝ} (hv : IsCRFamily b 𝓑 v) (hw : IsCRFamily b 𝓑 w) :
    IsCRFamily b 𝓑 (v - w) := by
  have h1 : ∀ K i, faceAverage (b K) ((v - w) K) i =
      faceAverage (b K) (v K) i - faceAverage (b K) (w K) i := fun K i =>
    simplexAverage_sub (v K).continuous_of_finiteDimensional.continuousOn
      (w K).continuous_of_finiteDimensional.continuousOn
  exact ⟨fun K L i j h => by rw [h1, h1, hv.1 K L i j h, hw.1 K L i j h],
    fun K i h => by rw [h1, hv.2 K i h, hw.2 K i h, sub_zero]⟩

/-- **The discrete problem** for `-div (κ ∇ u) = f`, with a coefficient constant on each simplex. -/
structure IsCRSolution (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) (𝓑 : Set (Set V)) [Fintype J]
    (e : OrthonormalBasis J ℝ V) (κ : 𝒯 → ℝ) (f : 𝒯 → V → ℝ) (g : 𝒯 → V →ᵃ[ℝ] ℝ) : Prop where
  mem : IsCRFamily b 𝓑 g
  eq : ∀ w : 𝒯 → V →ᵃ[ℝ] ℝ, IsCRFamily b 𝓑 w →
    ∑ K, μ.real (convexHull ℝ (Set.range (b K))) *
      (κ K * ∑ k, (g K).linear (e k) * (w K).linear (e k)) =
    ∑ K, μ.real (convexHull ℝ (Set.range (b K))) * simplexAverage (b K) fun x => w K x * f K x

/-- The function `u` solves `-div (κ ∇ u) = f` on each simplex with flux `τ = κ ∇ u`, it is zero on
the boundary, and the normal averages of the flux are continuous. -/
structure IsPoissonSolution (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) (𝓑 : Set (Set V))
    (κ : 𝒯 → ℝ) (f : 𝒯 → V → ℝ) (u : V → ℝ) (τ : 𝒯 → V → V) (τ' : 𝒯 → V → V →L[ℝ] V) :
    Prop where
  eq_zero : ∀ s ∈ 𝓑, ∀ x ∈ convexHull ℝ s, u x = 0
  hasFDerivWithinAt : ∀ K, ∀ x ∈ convexHull ℝ (Set.range (b K)),
    HasFDerivWithinAt u ((κ K)⁻¹ • innerSL ℝ (τ K x)) (convexHull ℝ (Set.range (b K))) x
  hasFDerivWithinAt_flux : ∀ K, ∀ x ∈ convexHull ℝ (Set.range (b K)),
    HasFDerivWithinAt (τ K) (τ' K x) (convexHull ℝ (Set.range (b K))) x
  continuousOn : ∀ K, ContinuousOn (τ' K) (convexHull ℝ (Set.range (b K)))
  normal : ∀ K L i j, meshFace b K i = meshFace b L j →
    simplexAverage (b K ∘ i.succAbove) (fun x => ((b K).coord i).linear (τ L x)) =
      simplexAverage (b K ∘ i.succAbove) fun x => ((b K).coord i).linear (τ K x)
  divergence : ∀ K, ∀ x ∈ convexHull ℝ (Set.range (b K)), -LinearMap.trace ℝ V (τ' K x) = f K x

variable [Fintype J] {e : OrthonormalBasis J ℝ V} {κ : 𝒯 → ℝ} {f : 𝒯 → V → ℝ} {u : V → ℝ}
  {τ : 𝒯 → V → V} {τ' : 𝒯 → V → V →L[ℝ] V} {g : 𝒯 → V →ᵃ[ℝ] ℝ} {h : 𝒯 → ℝ} {ρ : ℝ}

omit [MeasurableSpace V] [BorelSpace V] [Fintype 𝒯] [Fintype J] in
/-- The gradient of the interpolant is the average of the flux, divided by the coefficient. -/
theorem IsPoissonSolution.crInterp_linear (hu : IsPoissonSolution b 𝓑 κ f u τ τ') (K : 𝒯) (v : V) :
    (crInterp (b K) u).linear v = (κ K)⁻¹ * inner ℝ (simplexAverage (b K) (τ K)) v := by
  have := FiniteDimensional.completeSpace ℝ V
  have hτ : ContinuousOn (τ K) (convexHull ℝ (Set.range (b K))) := fun x hx =>
    (hu.hasFDerivWithinAt_flux K x hx).continuousWithinAt
  rw [NumericalAnalysis.crInterp_linear (hu.hasFDerivWithinAt K)
    (((innerSL ℝ).continuous.comp_continuousOn hτ).fun_const_smul _)]
  have h1 := simplexAverage_smul (b K) (κ K)⁻¹ fun x => inner ℝ (τ K x) v
  have h2 := simplexAverage_clm ((innerSL ℝ).flip v) hτ
  simp only [ContinuousLinearMap.flip_apply, innerSL_apply_apply] at h2
  rw [h2, smul_eq_mul] at h1
  exact h1

/-- **Superconvergence to the interpolant**: the discrete solution is close to the interpolant up to
the consistency error only, since the interpolant is the Galerkin projection of `u`. -/
theorem cr_poisson_superclose (hb : IsConformingMesh b 𝓑) (hκ : ∀ K, 0 < κ K)
    (hu : IsPoissonSolution b 𝓑 κ f u τ τ') (hg : IsCRSolution μ b 𝓑 e κ f g)
    (hh : ∀ K i j, ‖b K i - b K j‖ ≤ h K)
    (hρ : ∀ K i, h K * ‖((b K).coord i).linear.toContinuousLinearMap‖ ≤ ρ) :
    brokenNorm μ b κ (fun K _ => ‖(crInterp (b K) u - g K).linear.toContinuousLinearMap‖) ≤
      ρ * brokenNorm μ b (fun K => h K ^ 2 / κ K) (fun K x => ‖τ' K x‖) +
        1 / (2 * √(n + 3)) * brokenNorm μ b (fun K => h K ^ 2 / κ K) fun K x =>
          f K x - simplexAverage (b K) (f K) := by
  have := FiniteDimensional.completeSpace ℝ V
  have hw : IsCRFamily b 𝓑 ((fun K => crInterp (b K) u) - g) :=
    (isCRFamily_crInterp hu.eq_zero).sub hg.mem
  set w : 𝒯 → V →ᵃ[ℝ] ℝ := (fun K => crInterp (b K) u) - g
  have h1 := cr_consistency μ hb hu.hasFDerivWithinAt_flux hu.continuousOn hu.normal hh hρ hκ hw
  have hosc : (brokenNorm μ b (fun K => h K ^ 2 / κ K) fun K x => LinearMap.trace ℝ V (τ' K x) -
      simplexAverage (b K) fun x => LinearMap.trace ℝ V (τ' K x)) =
      brokenNorm μ b (fun K => h K ^ 2 / κ K) fun K x => f K x - simplexAverage (b K) (f K) := by
    simp only [brokenNorm]
    congr 1
    refine sum_congr rfl fun K _ => ?_
    congr 2
    have h2 : simplexAverage (b K) (f K) =
        -simplexAverage (b K) fun x => LinearMap.trace ℝ V (τ' K x) := by
      have h3 := simplexAverage_smul (b K) (-1) fun x => LinearMap.trace ℝ V (τ' K x)
      simp only [neg_smul, one_smul] at h3
      rw [← h3]
      exact simplexAverage_congr fun x hx => (hu.divergence K x hx).symm
    refine simplexAverage_congr fun x hx => ?_
    rw [h2, ← hu.divergence K x hx]
    ring
  rw [hosc] at h1
  -- the consistency error is the square of the norm
  have h2 : ∀ K, simplexAverage (b K) (fun x => (w K).linear (τ K x)) =
      κ K * ∑ k, (crInterp (b K) u).linear (e k) * (w K).linear (e k) := fun K => by
    have hτ : ContinuousOn (τ K) (convexHull ℝ (Set.range (b K))) := fun x hx =>
      (hu.hasFDerivWithinAt_flux K x hx).continuousWithinAt
    refine (simplexAverage_clm (w K).linear.toContinuousLinearMap hτ).trans ?_
    change (w K).linear _ = _
    conv_lhs => rw [← e.sum_repr (simplexAverage (b K) (τ K)), map_sum]
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [hu.crInterp_linear, map_smul, e.repr_apply_apply, real_inner_comm, smul_eq_mul]
    have := (hκ K).ne'
    field_simp
  have h3 : ∀ K, simplexAverage (b K) (fun x => w K x * LinearMap.trace ℝ V (τ' K x)) =
      -simplexAverage (b K) fun x => w K x * f K x := fun K => by
    have h4 := simplexAverage_smul (b K) (-1) fun x => w K x * f K x
    simp only [neg_smul, one_smul] at h4
    rw [← h4]
    exact simplexAverage_congr fun x hx => by rw [← hu.divergence K x hx]; ring
  have h4 : brokenNorm μ b κ (fun K _ => ‖(w K).linear.toContinuousLinearMap‖) ^ 2 =
      ∑ K, μ.real (convexHull ℝ (Set.range (b K))) * (simplexAverage (b K) (fun x =>
        (w K).linear (τ K x)) + simplexAverage (b K) fun x =>
          w K x * LinearMap.trace ℝ V (τ' K x)) := by
    rw [brokenNorm_sq μ fun K => (hκ K).le]
    simp only [h2, h3, mul_add, mul_neg, sum_add_distrib, sum_neg_distrib]
    rw [← hg.eq w hw, ← sub_eq_add_neg, ← sum_sub_distrib]
    refine sum_congr rfl fun K _ => ?_
    rw [simplexAverage_const, e.norm_dual, ← mul_sub, ← mul_sub, ← sum_sub_distrib]
    congr 2
    refine sum_congr rfl fun k _ => ?_
    rw [← sub_mul, sq]
    rfl
  rw [← h4, abs_of_nonneg (sq_nonneg _), sq] at h1
  set N := brokenNorm μ b κ fun K _ => ‖(w K).linear.toContinuousLinearMap‖
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  change N ≤ _
  rcases hN.eq_or_lt with h5 | h5
  · rw [← h5]
    rcases isEmpty_or_nonempty 𝒯 with h6 | ⟨⟨K⟩⟩
    · simp [brokenNorm]
    · have h6 : 0 ≤ ρ := (mul_nonneg ((norm_nonneg _).trans (hh K 0 0)) (norm_nonneg _)).trans
        (hρ K 0)
      exact add_nonneg (mul_nonneg h6 (Real.sqrt_nonneg _))
        (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
  · exact le_of_mul_le_mul_right h1 h5

omit [BorelSpace V] [μ.IsAddHaarMeasure] [Fintype J] in
/-- **Pythagoras' theorem** for the error: the first term is the interpolation error. -/
theorem cr_poisson_pythagoras (hκ : ∀ K, 0 < κ K) (hu : IsPoissonSolution b 𝓑 κ f u τ τ')
    (g : 𝒯 → V →ᵃ[ℝ] ℝ) :
    brokenNorm μ b κ (fun K x =>
        ‖(κ K)⁻¹ • innerSL ℝ (τ K x) - (g K).linear.toContinuousLinearMap‖) ^ 2 =
      brokenNorm μ b κ (fun K x => ‖(κ K)⁻¹ • innerSL ℝ (τ K x) -
        (crInterp (b K) u).linear.toContinuousLinearMap‖) ^ 2 +
      brokenNorm μ b κ (fun K _ =>
        ‖(crInterp (b K) u - g K).linear.toContinuousLinearMap‖) ^ 2 := by
  have := FiniteDimensional.completeSpace ℝ V
  simp only [brokenNorm_sq μ fun K => (hκ K).le]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun K _ => ?_
  rw [← mul_add, ← mul_add, simplexAverage_const]
  congr 2
  have hτ : ContinuousOn (τ K) (convexHull ℝ (Set.range (b K))) := fun x hx =>
    (hu.hasFDerivWithinAt_flux K x hx).continuousWithinAt
  -- the linear forms are represented by vectors
  have h1 : ∀ (y : V) (φ : V →L[ℝ] ℝ), ‖(κ K)⁻¹ • innerSL ℝ y - φ‖ =
      ‖(κ K)⁻¹ • y - (InnerProductSpace.toDual ℝ V).symm φ‖ := fun y φ => by
    rw [← (InnerProductSpace.toDual ℝ V).norm_map, map_sub, map_smul,
      LinearIsometryEquiv.apply_symm_apply]
    rfl
  have h2 : simplexAverage (b K) (fun x => (κ K)⁻¹ • τ K x) =
      (InnerProductSpace.toDual ℝ V).symm (crInterp (b K) u).linear.toContinuousLinearMap := by
    rw [simplexAverage_smul, LinearIsometryEquiv.eq_symm_apply]
    ext v
    refine Eq.trans ?_ (hu.crInterp_linear K v).symm
    rw [map_smul]
    rfl
  have h3 := simplexAverage_norm_sub_sq (hτ.fun_const_smul (κ K)⁻¹)
    ((InnerProductSpace.toDual ℝ V).symm (g K).linear.toContinuousLinearMap)
  rw [h2, ← map_sub, LinearIsometryEquiv.norm_map] at h3
  simp only [h1]
  exact h3

omit [BorelSpace V] [μ.IsAddHaarMeasure] [Fintype J] in
/-- The interpolation error, with Poincaré's inequality. -/
theorem cr_poisson_interp (hκ : ∀ K, 0 < κ K) (hu : IsPoissonSolution b 𝓑 κ f u τ τ')
    (hh : ∀ K i j, ‖b K i - b K j‖ ≤ h K) :
    brokenNorm μ b κ (fun K x => ‖(κ K)⁻¹ • innerSL ℝ (τ K x) -
        (crInterp (b K) u).linear.toContinuousLinearMap‖) ^ 2 ≤
      poincareConstant (n + 1) *
        brokenNorm μ b (fun K => h K ^ 2 / κ K) (fun K x => ‖τ' K x‖) ^ 2 := by
  have := FiniteDimensional.completeSpace ℝ V
  rw [brokenNorm_sq μ fun K => (hκ K).le, brokenNorm_sq μ fun K => by
    have := hκ K; positivity, mul_sum]
  refine sum_le_sum fun K _ => ?_
  rw [mul_left_comm (poincareConstant _)]
  refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
  have h1 : ∀ x, ‖(κ K)⁻¹ • innerSL ℝ (τ K x) -
      (crInterp (b K) u).linear.toContinuousLinearMap‖ ^ 2 =
      ((κ K)⁻¹ ^ 2) • ‖τ K x - simplexAverage (b K) (τ K)‖ ^ 2 := fun x => by
    have h2 : (κ K)⁻¹ • innerSL ℝ (τ K x) - (crInterp (b K) u).linear.toContinuousLinearMap =
        (κ K)⁻¹ • innerSL ℝ (τ K x - simplexAverage (b K) (τ K)) := by
      ext v
      have h3 := hu.crInterp_linear K v
      change (κ K)⁻¹ * inner ℝ (τ K x) v - (crInterp (b K) u).linear v =
        (κ K)⁻¹ * inner ℝ (τ K x - simplexAverage (b K) (τ K)) v
      rw [h3, inner_sub_left, mul_sub]
    rw [h2, norm_smul, innerSL_apply_norm, mul_pow, Real.norm_eq_abs, sq_abs, smul_eq_mul]
  simp only [h1, simplexAverage_smul]
  have h2 := poincare_simplex (b K) (hu.hasFDerivWithinAt_flux K) (hu.continuousOn K) (hh K)
  have h3 := hκ K
  rw [smul_eq_mul]
  calc _ = (κ K)⁻¹ * simplexAverage (b K) (fun x => ‖τ K x - simplexAverage (b K) (τ K)‖ ^ 2) := by
        field_simp
    _ ≤ (κ K)⁻¹ * (poincareConstant (n + 1) * h K ^ 2 *
        simplexAverage (b K) fun x => ‖τ' K x‖ ^ 2) := by gcongr
    _ = _ := by ring

/-- **The error of the Crouzeix-Raviart element for the Poisson problem** is of first order, with a
constant that depends on the shape of the simplices and not on the jumps of the coefficient. -/
theorem cr_poisson_error (hb : IsConformingMesh b 𝓑) (hκ : ∀ K, 0 < κ K)
    (hu : IsPoissonSolution b 𝓑 κ f u τ τ') (hg : IsCRSolution μ b 𝓑 e κ f g)
    (hh : ∀ K i j, ‖b K i - b K j‖ ≤ h K)
    (hρ : ∀ K i, h K * ‖((b K).coord i).linear.toContinuousLinearMap‖ ≤ ρ) :
    brokenNorm μ b κ (fun K x =>
        ‖(κ K)⁻¹ • innerSL ℝ (τ K x) - (g K).linear.toContinuousLinearMap‖) ^ 2 ≤
      poincareConstant (n + 1) *
        brokenNorm μ b (fun K => h K ^ 2 / κ K) (fun K x => ‖τ' K x‖) ^ 2 +
      (ρ * brokenNorm μ b (fun K => h K ^ 2 / κ K) (fun K x => ‖τ' K x‖) +
        1 / (2 * √(n + 3)) * brokenNorm μ b (fun K => h K ^ 2 / κ K) fun K x =>
          f K x - simplexAverage (b K) (f K)) ^ 2 := by
  rw [cr_poisson_pythagoras μ hκ hu g]
  exact add_le_add (cr_poisson_interp μ hκ hu hh) (pow_le_pow_left₀ (Real.sqrt_nonneg _)
    (cr_poisson_superclose μ hb hκ hu hg hh hρ) 2)

/-! ### Existence and uniqueness -/

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Fintype 𝒯] in
/-- **The broken gradient is injective** if every simplex is connected to the boundary through the
faces. -/
theorem IsCRFamily.eq_zero {w : 𝒯 → V →ᵃ[ℝ] ℝ} (hw : IsCRFamily b 𝓑 w)
    (h0 : ∀ K, (w K).linear = 0)
    (hc : ∀ K, ∃ L i, (faceGraph b).Reachable K L ∧ meshFace b L i ∈ 𝓑) : w = 0 := by
  have h1 : ∀ K, ∃ c : ℝ, w K = AffineMap.const ℝ V c := fun K =>
    (AffineMap.linear_eq_zero_iff_exists_const _).1 (h0 K)
  choose c hc1 using h1
  have h2 : ∀ K i, faceAverage (b K) (w K) i = c K := fun K i => by
    rw [hc1]
    exact simplexAverage_const _ _
  have h3 : ∀ K L, (faceGraph b).Reachable K L → c K = c L := fun K L h => by
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    induction h with
    | refl => rfl
    | tail _ h4 ih =>
      obtain ⟨-, i, j, h5⟩ := h4
      rw [ih, ← h2 _ i, hw.1 _ _ i j h5, h2]
  ext K x
  obtain ⟨L, i, h4, h5⟩ := hc K
  rw [hc1, h3 K L h4, ← h2 L i, hw.2 L i h5]
  rfl

omit [BorelSpace V] in
/-- **The discrete problem has exactly one solution.** -/
theorem existsUnique_cr_poisson (hκ : ∀ K, 0 < κ K)
    (hf : ∀ K, ContinuousOn (f K) (convexHull ℝ (Set.range (b K))))
    (hc : ∀ K, ∃ L i, (faceGraph b).Reachable K L ∧ meshFace b L i ∈ 𝓑) :
    ∃! g, IsCRSolution μ b 𝓑 e κ f g := by
  set ω : 𝒯 → ℝ := fun K => μ.real (convexHull ℝ (Set.range (b K)))
  have hω : ∀ K, 0 < ω K := fun K => by
    have h1 : IsCompact (convexHull ℝ (Set.range (b K))) :=
      (Set.finite_range (b K)).isCompact_convexHull (𝕜 := ℝ)
    exact ENNReal.toReal_pos (Measure.measure_pos_of_nonempty_interior _
      ⟨_, (b K).centroid_mem_interior_convexHull⟩).ne' h1.measure_lt_top.ne
  -- the space, with the averages on the faces as coordinates
  let S : Submodule ℝ (𝒯 → Fin (n + 2) → ℝ) :=
    { carrier := {c | (∀ K L i j, meshFace b K i = meshFace b L j → c K i = c L j) ∧
        ∀ K i, meshFace b K i ∈ 𝓑 → c K i = 0}
      add_mem' := fun {c d} hc hd => ⟨fun K L i j h => by
        simp only [Pi.add_apply, hc.1 K L i j h, hd.1 K L i j h], fun K i h => by
        simp only [Pi.add_apply, hc.2 K i h, hd.2 K i h, add_zero]⟩
      zero_mem' := ⟨fun _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩
      smul_mem' := fun r c hc => ⟨fun K L i j h => by
        simp only [Pi.smul_apply, hc.1 K L i j h], fun K i h => by
        simp only [Pi.smul_apply, hc.2 K i h, smul_zero]⟩ }
  let G : S → 𝒯 → V →ᵃ[ℝ] ℝ := fun c K => crAffine (b K) (c.val K)
  have hG : ∀ c : S, IsCRFamily b 𝓑 (G c) := fun c =>
    ⟨fun K L i j h => by
      simp only [G, faceAverage_crAffine]; exact c.property.1 K L i j h, fun K i h => by
      simp only [G, faceAverage_crAffine]; exact c.property.2 K i h⟩
  have hG' : ∀ w, IsCRFamily b 𝓑 w → ∃ c : S, G c = w := fun w hw =>
    ⟨⟨fun K => faceAverage (b K) (w K), hw⟩, funext fun K => crAffine_faceAverage (w K)⟩
  have hGl : ∀ (c d : S) K v, (G (c + d) K).linear v = (G c K).linear v + (G d K).linear v :=
    fun c d K v => by
      simp only [G, crAffine_linear, Submodule.coe_add, Pi.add_apply, smul_eq_mul, mul_add,
        sum_add_distrib]
  have hGl' : ∀ (r : ℝ) (c : S) K v, (G (r • c) K).linear v = r * (G c K).linear v :=
    fun r c K v => by
      simp only [G, crAffine_linear, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,
        mul_left_comm _ r, ← mul_sum]
  let B : S →ₗ[ℝ] S →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ
    (fun c d => ∑ K, ω K * (κ K * ∑ k, (G c K).linear (e k) * (G d K).linear (e k)))
    (fun c c' d => by simp only [hGl, add_mul, mul_add, sum_add_distrib])
    (fun r c d => by
      simp only [hGl', mul_assoc, ← mul_sum, mul_left_comm _ r, smul_eq_mul])
    (fun c d d' => by simp only [hGl, mul_add, sum_add_distrib])
    (fun r c d => by
      simp only [hGl', ← mul_sum, mul_left_comm _ r, smul_eq_mul])
  have hGf : ∀ (c : S) K, ContinuousOn (fun x => G c K x * f K x)
      (convexHull ℝ (Set.range (b K))) := fun c K =>
    (G c K).continuous_of_finiteDimensional.continuousOn.mul (hf K)
  let F : S →ₗ[ℝ] ℝ :=
    { toFun := fun d => ∑ K, ω K * simplexAverage (b K) fun x => G d K x * f K x
      map_add' := fun c d => by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun K _ => ?_
        rw [← mul_add, ← simplexAverage_add (hGf c K) (hGf d K)]
        congr 2
        ext x
        simp only [G, crAffine_apply, Submodule.coe_add, Pi.add_apply, smul_eq_mul, mul_add,
          sum_add_distrib, add_mul]
      map_smul' := fun r c => by
        rw [RingHom.id_apply, smul_eq_mul, mul_sum]
        refine sum_congr rfl fun K _ => ?_
        rw [mul_left_comm, ← smul_eq_mul r, ← simplexAverage_smul]
        congr 2
        ext x
        simp only [G, crAffine_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,
          mul_left_comm _ r, ← mul_sum, mul_assoc] }
  have hB : Function.Injective B := by
    rw [injective_iff_map_eq_zero]
    intro c h1
    have h2 : ∑ K, ω K * (κ K * ∑ k, (G c K).linear (e k) * (G c K).linear (e k)) = 0 :=
      LinearMap.congr_fun h1 c
    have h3 : ∀ K, (G c K).linear = 0 := fun K => by
      have h4 := (sum_eq_zero_iff_of_nonneg fun K _ => mul_nonneg (hω K).le (mul_nonneg (hκ K).le
        (sum_nonneg fun k _ => mul_self_nonneg _))).1 h2 K (mem_univ K)
      have h5 := (mul_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left (hω K).ne')).resolve_left
        (hκ K).ne'
      have h6 := (sum_eq_zero_iff_of_nonneg fun k _ => mul_self_nonneg _).1 h5
      exact e.toBasis.ext fun k => by
        rw [e.coe_toBasis, mul_self_eq_zero.1 (h6 k (mem_univ k))]
        rfl
    have h4 := (hG c).eq_zero h3 hc
    ext K i
    have h5 := faceAverage_crAffine (b := b K) (c.val K) i
    rw [show crAffine (b K) (c.val K) = 0 from congrFun h4 K] at h5
    rw [← h5]
    exact simplexAverage_const _ _
  have hB' : Function.Surjective B := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := ℝ) (V := S)).symm).1 hB
  obtain ⟨c, h1⟩ := hB' F
  refine ⟨G c, ⟨hG c, fun w hw => ?_⟩, fun g hg => ?_⟩
  · obtain ⟨d, rfl⟩ := hG' w hw
    exact LinearMap.congr_fun h1 d
  · obtain ⟨c', rfl⟩ := hG' g hg.mem
    congr 1
    refine hB (LinearMap.ext fun d => ?_)
    rw [h1]
    exact hg.eq _ (hG d)

end Mesh

end NumericalAnalysis
