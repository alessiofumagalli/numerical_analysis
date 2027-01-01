/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FiniteElement.StokesStability

/-!
# Order of convergence for the Stokes problem

The nodal interpolants in the error estimate `stokes_error`: the errors are of first order, with a
velocity with Lipschitz derivatives and a Lipschitz pressure. The sizes of the simplices and the
Lipschitz constants are local.

## Main results

* `gradNorm_sub_interp_le`, `meshNorm_sub_interp_le`, `brokenNorm_grad_interp_le`: the errors of the
  interpolants and the size of the stabilization.
* `stokes_error_interp`: first order for every pair that contains the interpolants.
-/

@[expose] public section

open Finset MeasureTheory
open scoped InnerProductSpace

namespace NumericalAnalysis

variable {n : ℕ} {𝒯 κ V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Fintype κ] {o : OrthonormalBasis κ ℝ V} [Fintype 𝒯] [MeasurableSpace V]
  {μ : Measure V} {b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V} {𝓑 : Set (Set V)} {ν α s : ℝ}
  {δ h M R : 𝒯 → ℝ} {f : 𝒯 → V → V} {u : V → V} {u' : 𝒯 → V → V →L[ℝ] V} {p : V → ℝ}

/-! ### The interpolants -/

/-- **The gradient of the interpolation error**: `M K` is a Lipschitz constant of the derivative of
`u` and `s` is the shape constant of the mesh. -/
theorem gradNorm_sub_interp_le (hu : IsPiecewiseC1 b u u') (hM : ∀ K, 0 ≤ M K)
    (hL : ∀ K, ∀ x ∈ convexHull ℝ (Set.range (b K)), ∀ y ∈ convexHull ℝ (Set.range (b K)),
      ‖u' K y - u' K x‖ ≤ M K * ‖y - x‖) (hh : ∀ K i j, ‖b K i - b K j‖ ≤ h K)
    (hs : ∀ K v, h K * ∑ i, |((b K).coord i).linear v| ≤ s * ‖v‖) :
    gradNorm μ b o (fun K x => u' K x - fderiv ℝ (vertexAffine (b K) fun i => u (b K i)) x) ≤
      √(Fintype.card κ) * s / 2 *
        √(∑ K, μ.real (convexHull ℝ (Set.range (b K))) * (M K * h K) ^ 2) := by
  rcases isEmpty_or_nonempty (𝒯 × κ) with h𝒯 | ⟨K₀, k₀⟩
  · rcases isEmpty_prod.1 h𝒯 with h𝒯 | h𝒯 <;> simp [gradNorm, simplexAverage_const]
  have hh0 : ∀ K, 0 ≤ h K := fun K => (norm_nonneg _).trans (hh K 0 0)
  have hs0 : 0 ≤ s := by
    have h1 := (mul_nonneg (hh0 K₀) (sum_nonneg fun i _ => abs_nonneg _)).trans (hs K₀ (o k₀))
    rwa [o.norm_eq_one, mul_one] at h1
  have h1 : ∀ K, ∀ x ∈ convexHull ℝ (Set.range (b K)), ∀ k,
      ‖(u' K x - fderiv ℝ (vertexAffine (b K) fun i => u (b K i)) x) (o k)‖ ^ 2 ≤
        (M K * h K * s / 2) ^ 2 := fun K x hx k => by
    have h2 := norm_fderiv_sub_p1Interp_le (hM K) (hu.hasFDerivWithinAt K) (hL K) (hh K) hx (o k)
    have h3 := hs K (o k)
    rw [o.norm_eq_one, mul_one] at h3
    rw [FunLike.coe_sub, Pi.sub_apply, fderiv_affineMap, vertexAffine_linear, norm_sub_rev]
    refine pow_le_pow_left₀ (norm_nonneg _) (h2.trans ?_) 2
    have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg (hM K) (hh0 K))
    linarith
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [gradNorm_sq, mul_pow, Real.sq_sqrt (sum_nonneg fun K _ =>
    mul_nonneg measureReal_nonneg (sq_nonneg _)), mul_sum]
  refine sum_le_sum fun K _ => ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
  have h2 : ∀ x ∈ convexHull ℝ (Set.range (b K)), ∑ k, ‖(u' K x -
      fderiv ℝ (vertexAffine (b K) fun i => u (b K i)) x) (o k)‖ ^ 2 ≤
        Fintype.card κ * (M K * h K * s / 2) ^ 2 := fun x hx =>
    (sum_le_card_nsmul _ _ _ fun k _ => h1 K x hx k).trans_eq (by rw [card_univ, nsmul_eq_mul])
  have h3 : ContDiff ℝ 1 (vertexAffine (b K) fun i => u (b K i)) := contDiff_affineMap _
  refine (simplexAverage_mono (continuousOn_finsetSum _ fun k _ =>
    (((hu.continuousOn K).sub (h3.continuous_fderiv one_ne_zero).continuousOn).clm_apply
      continuousOn_const).norm.pow 2) continuousOn_const h2).trans_eq ?_
  have h4 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (Fintype.card κ))
  rw [simplexAverage_const]
  linear_combination (-(s / 2) ^ 2 * (M K * h K) ^ 2) * h4

omit [FiniteDimensional ℝ V] [Fintype 𝒯] [MeasurableSpace V] in
/-- A Lipschitz function at a vertex. -/
theorem abs_sub_vertex_le {b : AffineBasis (Fin (n + 2)) ℝ V} {h R : ℝ} (hR : 0 ≤ R)
    (hL : ∀ x ∈ convexHull ℝ (Set.range b), ∀ y ∈ convexHull ℝ (Set.range b),
      |p y - p x| ≤ R * ‖y - x‖) (hh : ∀ i j, ‖b i - b j‖ ≤ h) {x : V}
    (hx : x ∈ convexHull ℝ (Set.range b)) (i : Fin (n + 2)) : |p (b i) - p x| ≤ R * h :=
  (hL x hx _ (subset_convexHull ℝ _ ⟨i, rfl⟩)).trans (mul_le_mul_of_nonneg_left
    (norm_sub_le_of_mem_convexHull hh (subset_convexHull ℝ _ ⟨i, rfl⟩) hx) hR)

omit [FiniteDimensional ℝ V] [Fintype 𝒯] [MeasurableSpace V] in
/-- The interpolant of a Lipschitz function. -/
theorem abs_sub_vertexAffine_le {b : AffineBasis (Fin (n + 2)) ℝ V} {h R : ℝ} (hR : 0 ≤ R)
    (hL : ∀ x ∈ convexHull ℝ (Set.range b), ∀ y ∈ convexHull ℝ (Set.range b),
      |p y - p x| ≤ R * ‖y - x‖) (hh : ∀ i j, ‖b i - b j‖ ≤ h) {x : V}
    (hx : x ∈ convexHull ℝ (Set.range b)) :
    |p x - vertexAffine b (fun i => p (b i)) x| ≤ R * h := by
  have hw : ∀ i, 0 ≤ b.coord i x := by
    have h2 := hx
    rw [AffineBasis.convexHull_eq_nonneg_coord] at h2
    exact h2
  have h1 := b.sum_coord_apply_eq_one x
  have h2 : vertexAffine b (fun i => p (b i)) x - p x = ∑ i, b.coord i x * (p (b i) - p x) := by
    simp only [vertexAffine_apply, smul_eq_mul, mul_sub, sum_sub_distrib]
    rw [← sum_mul, h1, one_mul]
  rw [abs_sub_comm, h2]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun i => b.coord i x * (R * h))
    fun i _ => ?_).trans_eq (by rw [← sum_mul, h1, one_mul]))
  rw [abs_mul, abs_of_nonneg (hw i)]
  exact mul_le_mul_of_nonneg_left (abs_sub_vertex_le hR hL hh hx i) (hw i)

/-- **The interpolation error of the pressure**: `R K` is a Lipschitz constant. -/
theorem meshNorm_sub_interp_le (hp : ∀ K, ContinuousOn p (convexHull ℝ (Set.range (b K))))
    (hR : ∀ K, 0 ≤ R K)
    (hL : ∀ K, ∀ x ∈ convexHull ℝ (Set.range (b K)), ∀ y ∈ convexHull ℝ (Set.range (b K)),
      |p y - p x| ≤ R K * ‖y - x‖) (hh : ∀ K i j, ‖b K i - b K j‖ ≤ h K) :
    meshNorm μ b (fun K x => p x - vertexAffine (b K) (fun i => p (b K i)) x) ≤
      √(∑ K, μ.real (convexHull ℝ (Set.range (b K))) * (R K * h K) ^ 2) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [meshNorm_sq]
  refine sum_le_sum fun K _ => mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
  have h1 := simplexAverage_mono (p := b K) (((hp K).fun_sub (vertexAffine (b K)
    fun i => p (b K i)).continuous_of_finiteDimensional.continuousOn).fun_pow 2)
      (continuousOn_const (c := (R K * h K) ^ 2)) fun x hx => sq_le_sq' (neg_le_of_abs_le
        (abs_sub_vertexAffine_le (hR K) (hL K) (hh K) hx)) (le_of_abs_le
          (abs_sub_vertexAffine_le (hR K) (hL K) (hh K) hx))
  rwa [simplexAverage_const] at h1

/-- **The size of the stabilization** for the interpolant of the pressure. -/
theorem brokenNorm_grad_interp_le (hδ : ∀ K, 0 ≤ δ K) (hν : 0 < ν) (hα : 0 ≤ α)
    (hδα : ∀ K, ν * δ K ≤ α * h K ^ 2) (hs0 : 0 ≤ s) (hR : ∀ K, 0 ≤ R K)
    (hL : ∀ K, ∀ x ∈ convexHull ℝ (Set.range (b K)), ∀ y ∈ convexHull ℝ (Set.range (b K)),
      |p y - p x| ≤ R K * ‖y - x‖) (hh : ∀ K i j, ‖b K i - b K j‖ ≤ h K)
    (hs : ∀ K v, h K * ∑ i, |((b K).coord i).linear v| ≤ s * ‖v‖) :
    brokenNorm μ b δ (fun K _ => ‖affineGrad (vertexAffine (b K) fun i => p (b K i))‖) ≤
      √(α / ν) * s * √(∑ K, μ.real (convexHull ℝ (Set.range (b K))) * (R K * h K) ^ 2) := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [brokenNorm_sq μ hδ, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (sum_nonneg fun K _ => mul_nonneg measureReal_nonneg (sq_nonneg _)), mul_sum]
  refine sum_le_sum fun K _ => ?_
  rw [simplexAverage_const, mul_left_comm (α / ν * s ^ 2)]
  refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
  set g := affineGrad (vertexAffine (b K) fun i => p (b K i))
  have h1 : ‖g‖ ≤ R K * s := by
    rcases (norm_nonneg g).eq_or_lt with h2 | h2
    · rw [← h2]; exact mul_nonneg (hR K) hs0
    refine le_of_mul_le_mul_right ?_ h2
    have h3 : ∑ i, ((b K).coord i).linear g = 0 := sum_coord_linear (b K) g
    have h4 : ‖g‖ * ‖g‖ = ∑ i, ((b K).coord i).linear g * (p (b K i) - p (b K 0)) := by
      rw [← sq, ← real_inner_self_eq_norm_sq, inner_affineGrad, vertexAffine_linear]
      simp only [smul_eq_mul, mul_sub, sum_sub_distrib]
      rw [← sum_mul, h3, zero_mul, sub_zero]
    have h5 : ∀ i, ((b K).coord i).linear g * (p (b K i) - p (b K 0)) ≤
        |((b K).coord i).linear g| * (R K * h K) := fun i => by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_sub_vertex_le (hR K) (hL K) (hh K)
        (subset_convexHull ℝ _ ⟨0, rfl⟩) i) (abs_nonneg _)
    rw [h4]
    refine (sum_le_sum fun i _ => h5 i).trans ?_
    rw [← sum_mul]
    have h6 := mul_le_mul_of_nonneg_left (hs K g) (hR K)
    linarith
  have h2 : δ K ≤ α / ν * h K ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hν, mul_comm]
    exact hδα K
  calc _ ≤ α / ν * h K ^ 2 * (R K * s) ^ 2 :=
        mul_le_mul h2 (pow_le_pow_left₀ (norm_nonneg _) h1 2) (sq_nonneg _) (by positivity)
    _ = _ := by ring

/-! ### The errors of first order -/

omit [FiniteDimensional ℝ V] [Fintype 𝒯] [MeasurableSpace V] in
/-- The pressure is unique up to a constant. -/
theorem IsStokesSolution.sub_const {p : 𝒯 → V → ℝ} {s : κ → 𝒯 → V → V}
    {s' : κ → 𝒯 → V → V →L[ℝ] V} (hu : IsStokesSolution b 𝓑 o ν f u u' p s s') (c : ℝ) :
    IsStokesSolution b 𝓑 o ν f u u' (fun K x => p K x - c) (fun i K x => s i K x + c • o i) s' where
  velocity := hu.velocity
  eq_zero := hu.eq_zero
  divergence := hu.divergence
  pressure K := (hu.pressure K).sub continuousOn_const
  stress i K x hx w := by
    rw [inner_add_left, hu.stress i K x hx w, real_inner_smul_left]
    ring
  hasFDerivWithinAt i K x hx := (hu.hasFDerivWithinAt i K x hx).add_const _
  continuousOn := hu.continuousOn
  normal i K L k l h x hx := by
    rw [map_add, map_add, hu.normal i K L k l h x hx]
  eq := hu.eq

variable {s₀ : κ → 𝒯 → V → V} {s₀' : κ → 𝒯 → V → V →L[ℝ] V} {𝓥 : Submodule ℝ (𝒯 → V → V)}
  {𝓠 : Submodule ℝ (𝒯 → V →ᵃ[ℝ] ℝ)} {v : 𝒯 → V → V} {q : 𝒯 → V →ᵃ[ℝ] ℝ} {C₁ C₂ c : ℝ}
  [BorelSpace V] [μ.IsAddHaarMeasure]

/-- **First order of convergence** for a weakly stable pair that contains the nodal interpolants, up
to the constant `c` for the pressure: `M K` is a Lipschitz constant of the derivative of the
velocity, `R K` of the pressure, and `ν δ_K ≤ α h_K²`. -/
theorem stokes_error_interp (hν : 0 < ν) (hδ : ∀ K, 0 ≤ δ K) (hα : 0 ≤ α)
    (hδα : ∀ K, ν * δ K ≤ α * h K ^ 2) (hb : IsConformingMesh b 𝓑)
    (hu : IsStokesSolution b 𝓑 o ν f u u' (fun _ => p) s₀ s₀') (h𝓥 : ∀ v ∈ 𝓥, IsVelocity b 𝓑 v)
    (hst : IsWeaklyStable μ b o ν δ 𝓥 𝓠 C₁ C₂) (hh : IsStokesFEM μ b o ν δ f 𝓥 𝓠 v q)
    (huI : (fun K => ⇑(vertexAffine (b K) fun i => u (b K i))) ∈ 𝓥)
    (hpI : (fun K => vertexAffine (b K) (fun i => p (b K i)) - AffineMap.const ℝ V c) ∈ 𝓠)
    (hM : ∀ K, 0 ≤ M K)
    (hML : ∀ K, ∀ x ∈ convexHull ℝ (Set.range (b K)), ∀ y ∈ convexHull ℝ (Set.range (b K)),
      ‖u' K y - u' K x‖ ≤ M K * ‖y - x‖) (hR : ∀ K, 0 ≤ R K)
    (hRL : ∀ K, ∀ x ∈ convexHull ℝ (Set.range (b K)), ∀ y ∈ convexHull ℝ (Set.range (b K)),
      |p y - p x| ≤ R K * ‖y - x‖) (hhK : ∀ K i j, ‖b K i - b K j‖ ≤ h K) (hs0 : 0 ≤ s)
    (hs : ∀ K v, h K * ∑ i, |((b K).coord i).linear v| ≤ s * ‖v‖) :
    let d : ℝ := Fintype.card κ
    let Eu := √(∑ K, μ.real (convexHull ℝ (Set.range (b K))) * (M K * h K) ^ 2)
    let Ep := √(∑ K, μ.real (convexHull ℝ (Set.range (b K))) * (R K * h K) ^ 2)
    let B := (1 + √(d / ν) * (C₁ + C₂)) * (√ν * (√d * s / 2 * Eu)) + √(d / ν) * Ep +
      √(α / ν) * s * Ep
    √ν * gradNorm μ b o (fun K x => u' K x - fderiv ℝ (v K) x) ≤ 9 / 4 * B ∧
      meshNorm μ b (fun K x => p x - c - q K x) ≤ Ep + (C₂ + 5 / 4 * (C₁ + C₂)) * B := by
  intro d Eu Ep B
  have h1 := stokes_error hν hδ hb (hu.sub_const c) h𝓥 hst hh huI hpI
  have hC₁ := hst.left_nonneg
  have hC₂ := hst.right_nonneg
  have h2 := gradNorm_sub_interp_le (μ := μ) (o := o) hu.velocity hM hML hhK hs
  have h3 := meshNorm_sub_interp_le (μ := μ) hu.pressure hR hRL hhK
  have h4 := brokenNorm_grad_interp_le (μ := μ) hδ hν hα hδα hs0 hR hRL hhK hs
  have h5 : ∀ K, affineGrad (vertexAffine (b K) (fun i => p (b K i)) - AffineMap.const ℝ V c) =
      affineGrad (vertexAffine (b K) fun i => p (b K i)) := fun K =>
    ext_inner_right ℝ fun v => by
      rw [inner_affineGrad, inner_affineGrad, AffineMap.sub_linear, AffineMap.const_linear,
        sub_zero]
  have h6 : ∀ K x, p x - c - (vertexAffine (b K) (fun i => p (b K i)) - AffineMap.const ℝ V c) x =
      p x - vertexAffine (b K) (fun i => p (b K i)) x := fun K x => by
    change p x - c - (vertexAffine (b K) (fun i => p (b K i)) x - c) = _
    ring
  simp only [h5, h6] at h1
  have h7 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg ν))
    (by positivity : 0 ≤ 1 + √(d / ν) * (C₁ + C₂))
  have h8 := mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg (d / ν))
  have h9 := add_le_add (add_le_add h7 h8) h4
  exact ⟨h1.1.trans (mul_le_mul_of_nonneg_left h9 (by norm_num)),
    h1.2.trans (add_le_add h3 (mul_le_mul_of_nonneg_left h9 (by positivity)))⟩

end NumericalAnalysis
