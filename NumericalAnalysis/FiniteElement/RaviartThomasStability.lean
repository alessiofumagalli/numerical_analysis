/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FiniteElement.CrouzeixRaviartPoisson
public import NumericalAnalysis.FiniteElement.Friedrichs
public import NumericalAnalysis.FiniteElement.StokesStability
public import NumericalAnalysis.MeasureTheory.TraceInequality

/-!
# Stability of the mixed method of lowest order on a mesh

The velocity of the continuous inf-sup condition is interpolated in RT0, which keeps the averages
of the divergence and is bounded in `L²` for the functions with a gradient in `L²`.

## Main results

* `norm_rt0Interp_sq_le`: the bound of the interpolant on a simplex, with the trace inequality.
* `rt0_inf_sup`: the discrete inf-sup condition on a mesh, with its constant.
-/

@[expose] public section

open Finset MeasureTheory
open scoped InnerProductSpace

namespace NumericalAnalysis

variable {n : ℕ} {𝒯 κ V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fintype κ]
  {o : OrthonormalBasis κ ℝ V} [MeasurableSpace V] [BorelSpace V]

omit [MeasurableSpace V] [BorelSpace V] in
/-- **The flux of a field through a face** of a simplex with edges of length at most `h`. -/
theorem sq_flux_simplexAverage_le (b : AffineBasis (Fin (n + 2)) ℝ V) {u : V → V}
    {u' : V → V →L[ℝ] V} (hu : ∀ x ∈ convexHull ℝ (Set.range b),
      HasFDerivWithinAt u (u' x) (convexHull ℝ (Set.range b)) x)
    (hu' : ContinuousOn u' (convexHull ℝ (Set.range b))) {h : ℝ} (hh : ∀ i j, ‖b i - b j‖ ≤ h)
    (i : Fin (n + 2)) :
    (b.coord i).linear (simplexAverage (b ∘ i.succAbove) u) ^ 2 ≤
      (∑ k, (b.coord i).linear (o k) ^ 2) *
        ((1 + 1 / (n + 1 : ℝ)) * simplexAverage b (fun x => ‖u x‖ ^ 2) +
          h ^ 2 / (n + 1) * simplexAverage b fun x => ‖u' x‖ ^ 2) := by
  have := b.finiteDimensional
  have := FiniteDimensional.completeSpace ℝ V
  have hF : ContinuousOn u (convexHull ℝ (Set.range (b ∘ i.succAbove))) :=
    ContinuousOn.mono (fun x hx => (hu x hx).continuousWithinAt)
      (convexHull_mono (Set.range_comp_subset_range _ _))
  refine (sq_linear_le_sum o _ _).trans (mul_le_mul_of_nonneg_left ?_
    (sum_nonneg fun _ _ => sq_nonneg _))
  exact (norm_simplexAverage_sq_le hF).trans
    (simplexAverage_face_norm_sq_le' b i hu hu' fun j => hh j i)

/-- **The interpolant in RT0 is bounded in `L²`** on a simplex with edges of length at most `h` and
shape constant `γ`. -/
theorem norm_rt0Interp_sq_le (b : AffineBasis (Fin (n + 2)) ℝ V) {u : V → V} {u' : V → V →L[ℝ] V}
    (hu : ∀ x ∈ convexHull ℝ (Set.range b),
      HasFDerivWithinAt u (u' x) (convexHull ℝ (Set.range b)) x)
    (hu' : ContinuousOn u' (convexHull ℝ (Set.range b))) {h γ : ℝ} (hh : ∀ i j, ‖b i - b j‖ ≤ h)
    (hγ : (∑ k, ∑ i, (b.coord i).linear (o k) ^ 2) * h ^ 2 ≤ γ) {x : V}
    (hx : x ∈ convexHull ℝ (Set.range b)) :
    ‖rt0Interp b (fun i => simplexMeasure (b ∘ i.succAbove)) u x‖ ^ 2 ≤ (n + 2) * γ *
      ((1 + 1 / (n + 1 : ℝ)) * simplexAverage b (fun x => ‖u x‖ ^ 2) +
        h ^ 2 / (n + 1) * simplexAverage b fun x => ‖u' x‖ ^ 2) := by
  have := b.finiteDimensional
  have := FiniteDimensional.completeSpace ℝ V
  have huc : ContinuousOn u (convexHull ℝ (Set.range b)) := fun x hx => (hu x hx).continuousWithinAt
  set t := (1 + 1 / (n + 1 : ℝ)) * simplexAverage b (fun x => ‖u x‖ ^ 2) +
    h ^ 2 / (n + 1) * simplexAverage b fun x => ‖u' x‖ ^ 2
  set σ := rt0Dof b (fun i => simplexMeasure (b ∘ i.succAbove)) u
  have h1 : ∀ i, σ i ^ 2 ≤ (∑ k, (b.coord i).linear (o k) ^ 2) * t := fun i => by
    rw [show σ i = _ from rt0Dof_simplexMeasure huc i, neg_sq]
    exact sq_flux_simplexAverage_le b hu hu' hh i
  have h2 : ‖rt0Field b σ x‖ ≤ ∑ i, |σ i| * h := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact norm_sub_le_of_mem_convexHull hh hx (subset_convexHull ℝ _ ⟨i, rfl⟩)
  have ht : 0 ≤ t := by
    have h3 : ∀ f : V → ℝ, 0 ≤ simplexAverage b fun x => f x ^ 2 := fun f =>
      smul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)
    exact add_nonneg (mul_nonneg (by positivity) (h3 _)) (mul_nonneg (by positivity) (h3 _))
  calc ‖rt0Field b σ x‖ ^ 2 ≤ (∑ i, |σ i| * h) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    _ ≤ (n + 2) * ∑ i, (|σ i| * h) ^ 2 := by
      refine sq_sum_le_card_mul_sum_sq.trans_eq ?_
      rw [card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_ofNat]
    _ ≤ (n + 2) * ∑ i, (∑ k, (b.coord i).linear (o k) ^ 2) * t * h ^ 2 := by
      gcongr with i _
      rw [mul_pow, sq_abs]
      exact mul_le_mul_of_nonneg_right (h1 i) (sq_nonneg h)
    _ = (n + 2) * ((∑ k, ∑ i, (b.coord i).linear (o k) ^ 2) * h ^ 2) * t := by
      rw [sum_comm, ← sum_mul, ← sum_mul]
      ring
    _ ≤ (n + 2) * γ * t := by gcongr

/-- The square of the constant of the interpolant in RT0, for a velocity that is zero on the
boundary of a mesh in a ball of radius `R`. -/
noncomputable def rt0Stability (n : ℕ) (γ R : ℝ) : ℝ :=
  (n + 2) * γ * (2 * R) ^ 2 * ((n + 2) / (n + 1) ^ 3 + 1 / (n + 1))

variable [Fintype 𝒯] {b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V} {𝓑 : Set (Set V)} {μ : Measure V}
  [μ.IsAddHaarMeasure] [FiniteDimensional ℝ V] {h : 𝒯 → ℝ} {γ R β : ℝ} {x₀ : V}

/-- **The interpolant in RT0 of the velocity of a piecewise constant pressure** `q`: its divergence
`g` has mean zero and the product of `q` with itself. -/
theorem exists_rt0_of_lift (hb : IsConformingMesh b 𝓑) (hR : ∀ K i, ‖b K i - x₀‖ ≤ R)
    (hh : ∀ K i j, ‖b K i - b K j‖ ≤ h K)
    (hγ : ∀ K, (∑ k, ∑ i, ((b K).coord i).linear (o k) ^ 2) * h K ^ 2 ≤ γ) {q : 𝒯 → ℝ}
    (hl : HasVelocityLift μ b 𝓑 (fun K _ => q K) β) :
    ∃ (v : 𝒯 → V → V) (g : 𝒯 → ℝ), IsRT0Family b v ∧
      (∀ K x, LinearMap.trace ℝ V (fderiv ℝ (v K) x) = g K) ∧
      ∑ K, μ.real (convexHull ℝ (Set.range (b K))) * g K = 0 ∧
      ∑ K, μ.real (convexHull ℝ (Set.range (b K))) * (q K * g K) =
        ∑ K, μ.real (convexHull ℝ (Set.range (b K))) * q K ^ 2 ∧
      β ^ 2 * ∑ K, μ.real (convexHull ℝ (Set.range (b K))) *
        simplexAverage (b K) (fun x => ‖v K x‖ ^ 2) ≤
          rt0Stability n γ R * ∑ K, μ.real (convexHull ℝ (Set.range (b K))) * q K ^ 2 := by
  obtain ⟨u, u', hu, hu0, hdiv, hU⟩ := hl
  have hw := hu.isDisplacement hu0
  have huc : ∀ K, ContinuousOn u (convexHull ℝ (Set.range (b K))) := fun K x hx =>
    (hu.hasFDerivWithinAt K x hx).continuousWithinAt
  refine ⟨fun K => rt0Interp (b K) (fun i => simplexMeasure (b K ∘ i.succAbove)) u,
    fun K => simplexAverage (b K) fun x => LinearMap.trace ℝ V (u' K x),
    isRT0Family_rt0Interp huc fun _ _ _ _ _ => rfl,
    fun K x => trace_fderiv_rt0Interp_eq_average (b K) (hu.hasFDerivWithinAt K)
      (hu.continuousOn K) x, ?_, ?_, ?_⟩
  · exact hw.sum_divergence_eq_zero μ hb
  · simp only [simplexAverage_const, ← smul_eq_mul (q _), simplexAverage_smul] at hdiv ⊢
    exact hdiv
  · simp only [simplexAverage_const] at hU
    have hF := friedrichs_mesh μ hb hw.hasFDerivWithinAt hw.continuousOn hw.trace_eq
      hw.trace_eq_zero hR
    set a := ∑ K, μ.real (convexHull ℝ (Set.range (b K))) *
      simplexAverage (b K) fun x => ‖u x‖ ^ 2
    set a' := ∑ K, μ.real (convexHull ℝ (Set.range (b K))) *
      simplexAverage (b K) fun x => ‖u' K x‖ ^ 2
    have h1 : ∀ K, simplexAverage (b K) (fun x => ‖rt0Interp (b K) (fun i => simplexMeasure
        (b K ∘ i.succAbove)) u x‖ ^ 2) ≤ (n + 2) * γ * ((1 + 1 / (n + 1 : ℝ)) *
          simplexAverage (b K) (fun x => ‖u x‖ ^ 2) + (2 * R) ^ 2 / (n + 1) *
            simplexAverage (b K) fun x => ‖u' K x‖ ^ 2) := fun K => by
      have hh0 : 0 ≤ h K := (norm_nonneg _).trans (hh K 0 0)
      have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR K 0)
      -- the edges are bounded also by the diameter of the ball
      have h2 : ∀ i j, ‖b K i - b K j‖ ≤ min (h K) (2 * R) := fun i j => by
        refine le_min (hh K i j) ((norm_sub_le_norm_sub_add_norm_sub _ x₀ _).trans ?_)
        rw [norm_sub_rev x₀]
        linarith [hR K i, hR K j]
      have h3 : 0 ≤ min (h K) (2 * R) := le_min hh0 (by positivity)
      have h4 : (∑ k, ∑ i, ((b K).coord i).linear (o k) ^ 2) * min (h K) (2 * R) ^ 2 ≤ γ :=
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h3 (min_le_left _ _) 2)
          (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)).trans (hγ K)
      have hγ0 : 0 ≤ γ := (mul_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
        (sq_nonneg _)).trans (hγ K)
      have h5 : 0 ≤ simplexAverage (b K) fun x => ‖u' K x‖ ^ 2 :=
        smul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)
      have hc : Continuous (rt0Interp (b K) (fun i => simplexMeasure (b K ∘ i.succAbove)) u) := by
        obtain ⟨a, c, h⟩ := rt0Field_mem (b K)
          (rt0Dof (b K) (fun i => simplexMeasure (b K ∘ i.succAbove)) u)
        rw [rt0Interp, h]
        fun_prop
      refine (simplexAverage_mono (hc.norm.pow 2).continuousOn continuousOn_const fun x hx =>
        norm_rt0Interp_sq_le (b K) (hu.hasFDerivWithinAt K) (hu.continuousOn K) h2 h4 hx).trans ?_
      have := FiniteDimensional.completeSpace ℝ V
      rw [simplexAverage_const]
      have h6 := pow_le_pow_left₀ h3 (min_le_right (h K) (2 * R)) 2
      gcongr
    rcases isEmpty_or_nonempty 𝒯 with h𝒯 | ⟨⟨K₀⟩⟩
    · simp
    have hγ0 : 0 ≤ γ := (mul_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
      (sq_nonneg _)).trans (hγ K₀)
    have h2 := sum_le_sum fun K (_ : K ∈ univ) => mul_le_mul_of_nonneg_left (h1 K)
      (measureReal_nonneg (μ := μ) (s := convexHull ℝ (Set.range (b K))))
    have h3 : ∑ K, μ.real (convexHull ℝ (Set.range (b K))) * ((n + 2) * γ * ((1 + 1 / (n + 1 : ℝ)) *
        simplexAverage (b K) (fun x => ‖u x‖ ^ 2) + (2 * R) ^ 2 / (n + 1) *
          simplexAverage (b K) fun x => ‖u' K x‖ ^ 2)) =
        (n + 2) * γ * ((1 + 1 / (n + 1 : ℝ)) * a + (2 * R) ^ 2 / (n + 1) * a') := by
      simp only [a, a', mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun K _ => by ring
    rw [h3] at h2
    have h4 : (n + 2) * γ * ((1 + 1 / (n + 1 : ℝ)) * a + (2 * R) ^ 2 / (n + 1) * a') ≤
        rt0Stability n γ R * a' := by
      have h5 : a ≤ (2 * R) ^ 2 * a' / (n + 1) ^ 2 := (le_div_iff₀' (by positivity)).2 hF
      refine (mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left h5
        (by positivity)) _) (by positivity)).trans_eq ?_
      rw [rt0Stability]
      field_simp
      ring
    have h5 : 0 ≤ rt0Stability n γ R := by unfold rt0Stability; positivity
    have h6 := mul_le_mul_of_nonneg_left (h2.trans h4) (sq_nonneg β)
    have h7 := mul_le_mul_of_nonneg_left hU h5
    linarith

/-- **The discrete inf-sup condition of RT0** with piecewise constant pressures, for the problem
with a condition on the pressure on the whole boundary: the mean of `q` is not zero, and it is
tested by the field `x - x₀`. -/
theorem rt0_inf_sup (hb : IsConformingMesh b 𝓑) (hR : ∀ K i, ‖b K i - x₀‖ ≤ R)
    (hh : ∀ K i j, ‖b K i - b K j‖ ≤ h K)
    (hγ : ∀ K, (∑ k, ∑ i, ((b K).coord i).linear (o k) ^ 2) * h K ^ 2 ≤ γ) (hβ : 0 < β)
    (hl : HasInfSup μ b 𝓑 (brokenPoly b 0) β) (q : 𝒯 → ℝ) :
    ∃ (v : 𝒯 → V → V) (g : 𝒯 → ℝ), IsRT0Family b v ∧
      (∀ K x, LinearMap.trace ℝ V (fderiv ℝ (v K) x) = g K) ∧
      ∑ K, μ.real (convexHull ℝ (Set.range (b K))) * (q K * g K) =
        ∑ K, μ.real (convexHull ℝ (Set.range (b K))) * q K ^ 2 ∧
      ∑ K, μ.real (convexHull ℝ (Set.range (b K))) *
        simplexAverage (b K) (fun x => ‖v K x‖ ^ 2) ≤ (rt0Stability n γ R / β ^ 2 +
          (R / (n + 1)) ^ 2) * ∑ K, μ.real (convexHull ℝ (Set.range (b K))) * q K ^ 2 := by
  rcases isEmpty_or_nonempty 𝒯 with h𝒯 | ⟨⟨K₀⟩⟩
  · exact ⟨0, 0, ⟨fun K => h𝒯.elim K, fun K => h𝒯.elim K⟩, fun K => h𝒯.elim K, by simp, by simp⟩
  set ω := fun K => μ.real (convexHull ℝ (Set.range (b K)))
  have hω : ∀ K, 0 < ω K := fun K => measureReal_convexHull_pos μ (b K)
  have hΩ : 0 < ∑ K, ω K := sum_pos (fun K _ => hω K) ⟨K₀, mem_univ _⟩
  -- the mean of `q`
  set c := (∑ K, ω K * q K) / ∑ K, ω K
  have hc : ∑ K, ω K * (q K - c) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, c]
    rw [mul_div_cancel₀ _ hΩ.ne', sub_self]
  obtain ⟨v, g, hv, hg, hg0, hqg, hvn⟩ := exists_rt0_of_lift hb hR hh hγ (q := fun K => q K - c)
    (hl ⟨fun K _ => q K - c, fun _ => continuousOn_const⟩ (fun _ => const_mem_polySimplex _ _) (by
      rw [← hc]
      exact sum_congr rfl fun K _ => congrArg _ (simplexAverage_const _ _)))
  have hvc : ∀ K, ∃ (a : V) (r : ℝ), v K = fun x => a + r • x := fun K => hv.1 K
  have hvd : ∀ K, Differentiable ℝ (v K) := fun K => by
    obtain ⟨a, r, h1⟩ := hvc K
    rw [h1]
    fun_prop
  set r := c / (n + 1)
  have hq2 : ∑ K, ω K * q K ^ 2 = ∑ K, ω K * (q K - c) ^ 2 + c ^ 2 * ∑ K, ω K := by
    have h1 : ∑ K, ω K * q K ^ 2 = ∑ K, ω K * (q K - c) ^ 2 + 2 * c * ∑ K, ω K * (q K - c) +
        c ^ 2 * ∑ K, ω K := by
      simp only [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun K _ => by ring
    rw [h1, hc, mul_zero, add_zero]
  refine ⟨fun K x => v K x + r • (x - x₀), fun K => g K + c, ⟨fun K => (rt0 V).add_mem (hv.1 K)
    ⟨-(r • x₀), r, by ext x; rw [smul_sub]; abel⟩, fun K L i j e x hx => ?_⟩, fun K x => ?_, ?_, ?_⟩
  · rw [map_add, map_add, hv.2 K L i j e x hx]
  · have h1 : HasFDerivAt (fun x => v K x + r • (x - x₀))
        (fderiv ℝ (v K) x + r • ContinuousLinearMap.id ℝ V) x :=
      (hvd K x).hasFDerivAt.add (((hasFDerivAt_id x).sub_const x₀).const_smul r)
    have h2 : LinearMap.trace ℝ V (fderiv ℝ (v K) x + r • ContinuousLinearMap.id ℝ V : V →L[ℝ] V) =
        LinearMap.trace ℝ V (fderiv ℝ (v K) x) + r * LinearMap.trace ℝ V LinearMap.id := by
      change LinearMap.trace ℝ V ((fderiv ℝ (v K) x : V →ₗ[ℝ] V) + r • LinearMap.id) = _
      rw [map_add, map_smul, smul_eq_mul]
    rw [h1.fderiv, h2, hg, LinearMap.trace_id, finrank_eq_of_affineBasis (b K)]
    simp only [r]
    push_cast
    field_simp
  · have h1 : ∑ K, ω K * (q K * (g K + c)) = ∑ K, ω K * ((q K - c) * g K) + c * ∑ K, ω K * g K +
        c * ∑ K, ω K * (q K - c) + c ^ 2 * ∑ K, ω K := by
      simp only [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun K _ => by ring
    rw [h1, hg0, hc, hqg, hq2]
    ring
  · let A : BrokenL2 μ b V := ⟨v, fun K => (hvd K).continuous.continuousOn⟩
    let Y : BrokenL2 μ b V := ⟨fun _ x => x - x₀, fun _ => by fun_prop⟩
    have hY : ‖Y‖ ^ 2 ≤ R ^ 2 * ∑ K, ω K := by
      rw [BrokenL2.norm_sq_eq, mul_sum]
      refine sum_le_sum fun K _ => ?_
      rw [mul_comm (R ^ 2)]
      refine mul_le_mul_of_nonneg_left ?_ (hω K).le
      refine (simplexAverage_mono (g := fun _ => R ^ 2) ((Y.property K).norm.pow 2)
        continuousOn_const fun x hx => ?_).trans_eq (simplexAverage_const _ _)
      exact pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_iff_norm.1 (convexHull_min
        (Set.range_subset_iff.2 fun i => mem_closedBall_iff_norm.2 (hR K i))
        (convex_closedBall x₀ R) hx)) 2
    have hA : ‖A‖ ^ 2 ≤ rt0Stability n γ R / β ^ 2 * ∑ K, ω K * (q K - c) ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀' (by positivity), BrokenL2.norm_sq_eq]
      exact hvn
    have hB : ‖r • Y‖ ^ 2 ≤ (R / (n + 1)) ^ 2 * (c ^ 2 * ∑ K, ω K) := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      refine (mul_le_mul_of_nonneg_left hY (sq_nonneg r)).trans_eq ?_
      simp only [r]
      ring
    have h1 : ‖A + r • Y‖ ^ 2 = ∑ K, ω K * simplexAverage (b K)
        (fun x => ‖v K x + r • (x - x₀)‖ ^ 2) := BrokenL2.norm_sq_eq _
    have hγ0 : 0 ≤ γ := (mul_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
      (sq_nonneg _)).trans (hγ K₀)
    have hS : 0 ≤ rt0Stability n γ R / β ^ 2 := by unfold rt0Stability; positivity
    have hs : 0 ≤ ∑ K, ω K * (q K - c) ^ 2 := sum_nonneg fun K _ =>
      mul_nonneg (hω K).le (sq_nonneg _)
    rw [← h1, hq2]
    have h2 : ‖A + r • Y‖ ≤ ‖A‖ + ‖r • Y‖ := norm_add_le A (r • Y)
    refine (pow_le_pow_left₀ (norm_nonneg (A + r • Y)) h2 2).trans ?_
    exact add_sq_le_add_mul_add hS (sq_nonneg _) hs (by positivity) hA hB

end NumericalAnalysis
