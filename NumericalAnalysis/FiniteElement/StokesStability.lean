/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FiniteElement.BernardiRaugelStokes
public import NumericalAnalysis.FiniteElement.StokesError

/-!
# Stable and stabilized pairs for the Stokes problem

The inf-sup conditions of the elements, in the form of the error estimate `stokes_error`. The
inf-sup condition of the continuous problem is the hypothesis `HasVelocityLifting`.

## Main results

* `brezziPitkaranta_stable`: continuous linear velocities and pressures, with the stabilization
  `δ_K ∇ p · ∇ q`. The parameter `δ_K` is at least `α / ν` times the inverse of the sum of the
  squares of the gradients of the coordinates; `le_sum_coord_mul_sq` shows that `δ_K = C h_K² / ν`
  is enough.
* `IsRegularMesh.shape_le`: the shape constant of a regular mesh.
* `mini_stable`, `taylorHood_stable`, `br_stable`: the pairs that do not need the stabilization.
-/

@[expose] public section

open Finset MeasureTheory
open scoped InnerProductSpace

namespace NumericalAnalysis

section Spaces

variable {n : ℕ} {𝒯 V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **The continuous fields of degree `k`** on a mesh, zero on the faces in `𝓑`. -/
def lagrangeVelocity (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) (𝓑 : Set (Set V)) (k : ℕ) :
    Submodule ℝ (𝒯 → V → V) where
  carrier := {v | IsLagrangeFamily b 𝓑 k v}
  add_mem' {v w} hv hw := by
    have h := hv.add_smul hw 1 1
    simp only [one_smul] at h
    exact h
  zero_mem' := ⟨fun K φ => by
    simp only [Pi.zero_apply, map_zero]
    exact (polySimplex (b K) k).zero_mem, fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  smul_mem' r v hv := by
    have h := hv.add_smul hv r 0
    simp only [zero_smul, add_zero] at h
    exact h

/-- **The velocities of the MINI element**, as a vector space. -/
def miniVelocity (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) (𝓑 : Set (Set V)) :
    Submodule ℝ (𝒯 → V → V) where
  carrier := {v | ∃ g e, IsMiniFamily b 𝓑 g e ∧ v = miniMeshField b g e}
  add_mem' := by
    rintro _ _ ⟨g, e, h, rfl⟩ ⟨g', e', h', rfl⟩
    have h1 : miniMeshField b (g + g') (e + e') = miniMeshField b g e + miniMeshField b g' e' := by
      funext K x
      change g K x + g' K x + bubble (b K) x • (e K + e' K) =
        g K x + bubble (b K) x • e K + (g' K x + bubble (b K) x • e' K)
      rw [smul_add]
      abel
    refine ⟨g + g', e + e', ⟨fun K L i j hf x hx => ?_, fun K i hf x hx => ?_⟩, h1.symm⟩
    · rw [h1]
      exact congrArg₂ (· + ·) (h.trace_eq K L i j hf x hx) (h'.trace_eq K L i j hf x hx)
    · rw [h1]
      exact (congrArg₂ (· + ·) (h.trace_eq_zero K i hf x hx)
        (h'.trace_eq_zero K i hf x hx)).trans (add_zero 0)
  zero_mem' := by
    have h1 : miniMeshField b (0 : 𝒯 → V →ᵃ[ℝ] V) 0 = 0 := by
      funext K x
      change (0 : V) + bubble (b K) x • (0 : V) = 0
      rw [smul_zero, zero_add]
    exact ⟨0, 0, ⟨fun _ _ _ _ _ _ _ => by rw [h1]; rfl, fun _ _ _ _ _ => by rw [h1]; rfl⟩, h1.symm⟩
  smul_mem' := by
    rintro r _ ⟨g, e, h, rfl⟩
    have h1 : miniMeshField b (r • g) (r • e) = r • miniMeshField b g e := by
      funext K x
      change r • g K x + bubble (b K) x • r • e K = r • (g K x + bubble (b K) x • e K)
      rw [smul_add, smul_comm r]
    refine ⟨r • g, r • e, ⟨fun K L i j hf x hx => ?_, fun K i hf x hx => ?_⟩, h1.symm⟩
    · rw [h1]
      exact congrArg (r • ·) (h.trace_eq K L i j hf x hx)
    · rw [h1]
      exact (congrArg (r • ·) (h.trace_eq_zero K i hf x hx)).trans (smul_zero r)

/-- **The velocities of the Bernardi-Raugel element**, as a vector space. -/
def brVelocity (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) (ν : Set V → V) (𝓑 : Set (Set V)) :
    Submodule ℝ (𝒯 → V → V) where
  carrier := {v | ∃ g e, IsBRFamily b ν 𝓑 g e ∧ v = brMeshField b ν g e}
  add_mem' := by
    rintro _ _ ⟨g, e, h, rfl⟩ ⟨g', e', h', rfl⟩
    have h1 : brMeshField b ν (g + g') (e + e') = brMeshField b ν g e + brMeshField b ν g' e' := by
      funext K x
      change g K x + g' K x + ∑ i, ((e K i + e' K i) * faceBubble (b K) i x) • ν (meshFace b K i) =
        g K x + ∑ i, (e K i * faceBubble (b K) i x) • ν (meshFace b K i) +
          (g' K x + ∑ i, (e' K i * faceBubble (b K) i x) • ν (meshFace b K i))
      simp only [add_mul, add_smul, sum_add_distrib]
      abel
    refine ⟨g + g', e + e', ⟨fun K L i j hf x hx => ?_, fun K i hf x hx => ?_⟩, h1.symm⟩
    · rw [h1]
      exact congrArg₂ (· + ·) (h.trace_eq K L i j hf x hx) (h'.trace_eq K L i j hf x hx)
    · rw [h1]
      exact (congrArg₂ (· + ·) (h.trace_eq_zero K i hf x hx)
        (h'.trace_eq_zero K i hf x hx)).trans (add_zero 0)
  zero_mem' := by
    have h1 : brMeshField b ν (0 : 𝒯 → V →ᵃ[ℝ] V) 0 = 0 := by
      funext K x
      change (0 : V) + ∑ i, ((0 : ℝ) * faceBubble (b K) i x) • ν (meshFace b K i) = 0
      simp
    exact ⟨0, 0, ⟨fun _ _ _ _ _ _ _ => by rw [h1]; rfl, fun _ _ _ _ _ => by rw [h1]; rfl⟩, h1.symm⟩
  smul_mem' := by
    rintro r _ ⟨g, e, h, rfl⟩
    have h1 : brMeshField b ν (r • g) (r • e) = r • brMeshField b ν g e := by
      funext K x
      change r • g K x + ∑ i, ((r * e K i) * faceBubble (b K) i x) • ν (meshFace b K i) =
        r • (g K x + ∑ i, (e K i * faceBubble (b K) i x) • ν (meshFace b K i))
      rw [smul_add, smul_sum]
      simp only [smul_smul, mul_assoc]
    refine ⟨r • g, r • e, ⟨fun K L i j hf x hx => ?_, fun K i hf x hx => ?_⟩, h1.symm⟩
    · rw [h1]
      exact congrArg (r • ·) (h.trace_eq K L i j hf x hx)
    · rw [h1]
      exact (congrArg (r • ·) (h.trace_eq_zero K i hf x hx)).trans (smul_zero r)

variable {b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V} {𝓑 : Set (Set V)} {v : 𝒯 → V → V}

theorem contDiff_of_mem_lagrange [FiniteDimensional ℝ V] {k : ℕ} {m : WithTop ℕ∞}
    (hv : v ∈ lagrangeVelocity b 𝓑 k) (K : 𝒯) : ContDiff ℝ m (v K) := by
  have h1 : v K = fun x => ∑ i, ⟪stdOrthonormalBasis ℝ V i, v K x⟫_ℝ •
      stdOrthonormalBasis ℝ V i := funext fun x => by
    simpa only [OrthonormalBasis.repr_apply_apply] using
      ((stdOrthonormalBasis ℝ V).sum_repr (v K x)).symm
  rw [h1]
  exact ContDiff.sum fun i _ => (contDiff_of_mem_polySimplex
    (hv.mem K (innerSL ℝ (stdOrthonormalBasis ℝ V i) : V →ₗ[ℝ] ℝ))).smul contDiff_const

/-- The entries of the gradient of a discrete velocity are polynomials of one degree less. -/
theorem inner_fderiv_mem_polySimplex [FiniteDimensional ℝ V] {k : ℕ}
    (hv : v ∈ lagrangeVelocity b 𝓑 k) (K : 𝒯) (u w : V) :
    (fun x => ⟪u, fderiv ℝ (v K) x w⟫_ℝ) ∈ polySimplex (b K) (k - 1) := by
  refine (congrArg (· ∈ polySimplex (b K) (k - 1)) (funext fun x => ?_)).mpr
    (fderiv_mem_polySimplex (hv.mem K (innerSL ℝ u : V →ₗ[ℝ] ℝ)) w)
  exact (congrArg (fun A : V →L[ℝ] ℝ => A w) (((innerSL ℝ u).hasFDerivAt.comp x
    ((contDiff_of_mem_lagrange hv K).differentiable one_ne_zero x).hasFDerivAt).fderiv)).symm

theorem isVelocity_of_mem_lagrange [FiniteDimensional ℝ V] {k : ℕ}
    (hv : v ∈ lagrangeVelocity b 𝓑 k) : IsVelocity b 𝓑 v where
  contDiff := contDiff_of_mem_lagrange hv
  trace_eq := hv.trace_eq
  trace_eq_zero := hv.trace_eq_zero

instance finiteDimensional_lagrangeVelocity [FiniteDimensional ℝ V] [Finite 𝒯] (k : ℕ) :
    FiniteDimensional ℝ (lagrangeVelocity b 𝓑 k) := by
  -- a field is given by its components
  let o := stdOrthonormalBasis ℝ V
  let P : lagrangeVelocity b 𝓑 k →ₗ[ℝ]
      (K : 𝒯) → Fin (Module.finrank ℝ V) → polySimplex (b K) k :=
    { toFun v K i := ⟨_, v.property.mem K (innerSL ℝ (o i) : V →ₗ[ℝ] ℝ)⟩
      map_add' v w := funext fun K => funext fun i => Subtype.ext (funext fun x =>
        inner_add_right (o i) _ _)
      map_smul' r v := funext fun K => funext fun i => Subtype.ext (funext fun x =>
        real_inner_smul_right (o i) _ r) }
  refine FiniteDimensional.of_injective P fun v w h => Subtype.ext (funext fun K => funext fun x =>
    InnerProductSpace.ext_inner_left_basis o.toBasis fun i => ?_)
  rw [o.coe_toBasis]
  exact congrFun (congrArg Subtype.val (congrFun (congrFun h K) i)) x

theorem lagrangeVelocity_mono {j k : ℕ} (h : j ≤ k) :
    lagrangeVelocity b 𝓑 j ≤ lagrangeVelocity b 𝓑 k := fun _ hv =>
  ⟨fun K φ => polySimplex_mono h (hv.mem K φ), hv.trace_eq, hv.trace_eq_zero⟩

/-- The velocities of the MINI element have the degree of the bubble. -/
theorem miniVelocity_le : miniVelocity b 𝓑 ≤ lagrangeVelocity b 𝓑 (n + 2) := by
  rintro _ ⟨g, e, h, rfl⟩
  refine ⟨fun K φ => ?_, h.trace_eq, h.trace_eq_zero⟩
  refine (congrArg (· ∈ polySimplex (b K) (n + 2)) (funext fun x => ?_)).mpr (Submodule.add_mem _
    (polySimplex_mono (Nat.le_add_left 1 (n + 1)) (affineMap_mem_polySimplex
      (φ.toAffineMap.comp (g K)))) (Submodule.smul_mem _ (φ (e K)) (prod_coord_mem_polySimplex id)))
  change φ (g K x + bubble (b K) x • e K) = φ (g K x) + φ (e K) * bubble (b K) x
  rw [map_add, map_smul, smul_eq_mul, mul_comm]

/-- The velocities of Bernardi and Raugel have the degree of the bubbles of the faces. -/
theorem brVelocity_le {ν : Set V → V} : brVelocity b ν 𝓑 ≤ lagrangeVelocity b 𝓑 (n + 1) := by
  rintro _ ⟨g, e, h, rfl⟩
  refine ⟨fun K φ => ?_, h.trace_eq, h.trace_eq_zero⟩
  refine (congrArg (· ∈ polySimplex (b K) (n + 1)) (funext fun x => ?_)).mpr (Submodule.add_mem _
    (polySimplex_mono (Nat.le_add_left 1 n) (affineMap_mem_polySimplex
      (φ.toAffineMap.comp (g K)))) (Submodule.sum_mem _ fun i (_ : i ∈ univ) =>
        Submodule.smul_mem _ (φ (ν (meshFace b K i)) * e K i)
          (prod_coord_mem_polySimplex i.succAbove)))
  change φ (g K x + ∑ i, (e K i * faceBubble (b K) i x) • ν (meshFace b K i)) = _
  rw [map_add, map_sum, Pi.add_apply, Finset.sum_apply]
  refine congrArg _ (sum_congr rfl fun i _ => ?_)
  rw [map_smul, smul_eq_mul, mul_comm, ← mul_assoc]
  rfl

theorem isVelocity_of_mem_mini (hv : v ∈ miniVelocity b 𝓑) : IsVelocity b 𝓑 v := by
  obtain ⟨g, e, h, rfl⟩ := hv
  exact ⟨contDiff_miniMeshField g e, h.trace_eq, h.trace_eq_zero⟩

theorem isVelocity_of_mem_br {ν : Set V → V} (hv : v ∈ brVelocity b ν 𝓑) : IsVelocity b 𝓑 v := by
  obtain ⟨g, e, h, rfl⟩ := hv
  exact ⟨fun K => contDiff_brField (b K) _ (g K) (e K), h.trace_eq, h.trace_eq_zero⟩

end Spaces

section Stability

variable {n : ℕ} {𝒯 κ V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fintype κ]
  {o : OrthonormalBasis κ ℝ V}

/-- A linear form is bounded by its values on an orthonormal basis. -/
theorem sq_linear_le_sum (o : OrthonormalBasis κ ℝ V) (φ : V →ₗ[ℝ] ℝ) (v : V) :
    φ v ^ 2 ≤ (∑ k, φ (o k) ^ 2) * ‖v‖ ^ 2 := by
  have h3 : φ v = ∑ k, φ (o k) * ⟪o k, v⟫_ℝ := by
    conv_lhs => rw [← o.sum_repr v, map_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [map_smul, o.repr_apply_apply, smul_eq_mul, mul_comm]
  have h4 := sum_mul_sq_le_sq_mul_sq univ (fun k => φ (o k)) fun k => ⟪o k, v⟫_ℝ
  have h5 : ∑ k, ⟪o k, v⟫_ℝ ^ 2 = ‖v‖ ^ 2 := by
    rw [← o.sum_sq_norm_inner_right]
    simp only [Real.norm_eq_abs, sq_abs]
  rwa [← h3, h5] at h4

/-- **The heights are not larger than the diameter**, in dimension `d = n + 1`. -/
theorem le_sum_coord_mul_sq (o : OrthonormalBasis κ ℝ V) (b : AffineBasis (Fin (n + 2)) ℝ V)
    {h : ℝ} (hh : ∀ i j, ‖b i - b j‖ ≤ h) :
    (n + 2 : ℝ) ≤ (∑ k, ∑ i, (b.coord i).linear (o k) ^ 2) * h ^ 2 := by
  have h1 : ∀ i, 1 ≤ (∑ k, (b.coord i).linear (o k) ^ 2) * h ^ 2 := fun i => by
    obtain ⟨j, hj⟩ := exists_ne i
    have h2 : (b.coord i).linear (b i - b j) = 1 := by
      rw [← vsub_eq_sub, AffineMap.linear_apply_vsub, b.coord_apply_eq, b.coord_apply_ne hj.symm,
        vsub_eq_sub, sub_zero]
    have h4 := sq_linear_le_sum o (b.coord i).linear (b i - b j)
    rw [h2, one_pow] at h4
    exact h4.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hh i j) 2)
      (sum_nonneg fun _ _ => sq_nonneg _))
  rw [sum_comm, sum_mul]
  have h2 := card_nsmul_le_sum univ _ 1 fun i (_ : i ∈ univ) => h1 i
  simpa using h2

/-- **The shape constant** of a simplex, in dimension `d = n + 1`. -/
theorem mul_sum_abs_coord_linear_le (b : AffineBasis (Fin (n + 2)) ℝ V) {h γ : ℝ}
    (hγh : (∑ k, ∑ i, (b.coord i).linear (o k) ^ 2) * h ^ 2 ≤ γ) (v : V) :
    h * ∑ i, |(b.coord i).linear v| ≤ √((n + 2) * γ) * ‖v‖ := by
  have hγ : 0 ≤ γ := (mul_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    (sq_nonneg _)).trans hγh
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  have h1 : (∑ i, |(b.coord i).linear v|) ^ 2 ≤ (n + 2) * ((∑ k, ∑ i,
      (b.coord i).linear (o k) ^ 2) * ‖v‖ ^ 2) := by
    refine sq_sum_le_card_mul_sum_sq.trans ?_
    rw [card_univ, Fintype.card_fin, sum_comm, sum_mul]
    push_cast
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (by positivity)
    rw [sq_abs]
    exact sq_linear_le_sum o _ v
  calc _ ≤ h ^ 2 * ((n + 2) * ((∑ k, ∑ i, (b.coord i).linear (o k) ^ 2) * ‖v‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    _ = (n + 2) * ((∑ k, ∑ i, (b.coord i).linear (o k) ^ 2) * h ^ 2) * ‖v‖ ^ 2 := by ring
    _ ≤ _ := by gcongr

theorem IsRegularMesh.shape_le [Fintype 𝒯] {b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V} {ω h : 𝒯 → ℝ}
    {N : ℕ} {ρ γ : ℝ} (hr : IsRegularMesh b o ω h N ρ γ) (K : 𝒯) (v : V) :
    h K * ∑ i, |((b K).coord i).linear v| ≤ √((n + 2) * γ) * ‖v‖ :=
  mul_sum_abs_coord_linear_le (b K) (hr.height_le K) v

variable [FiniteDimensional ℝ V] [Fintype 𝒯] [MeasurableSpace V] (μ : Measure V)

/-- **A velocity for the pressure `q`**, zero on the boundary faces, with `(q, div u) = ‖q‖²` and
`β ‖∇ u‖ ≤ ‖q‖`. -/
def HasVelocityLift (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) (𝓑 : Set (Set V)) (q : 𝒯 → V → ℝ)
    (β : ℝ) : Prop :=
  ∃ (u : V → V) (u' : 𝒯 → V → V →L[ℝ] V), IsPiecewiseC1 b u u' ∧
    (∀ F ∈ 𝓑, ∀ x ∈ convexHull ℝ F, u x = 0) ∧
    ∑ K, μ.real (convexHull ℝ (Set.range (b K))) *
      simplexAverage (b K) (fun x => q K x * LinearMap.trace ℝ V (u' K x)) =
        ∑ K, μ.real (convexHull ℝ (Set.range (b K))) * simplexAverage (b K) (fun x => q K x ^ 2) ∧
    β ^ 2 * ∑ K, μ.real (convexHull ℝ (Set.range (b K))) *
      simplexAverage (b K) (fun x => ‖u' K x‖ ^ 2) ≤
        ∑ K, μ.real (convexHull ℝ (Set.range (b K))) * simplexAverage (b K) fun x => q K x ^ 2

/-- **The inf-sup condition of the continuous problem** for the discrete pressures. -/
def HasVelocityLifting (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) (𝓑 : Set (Set V))
    (𝓠 : Submodule ℝ (𝒯 → V →ᵃ[ℝ] ℝ)) (β : ℝ) : Prop :=
  ∀ q ∈ 𝓠, HasVelocityLift μ b 𝓑 (fun K => q K) β

/-- The piecewise polynomials of degree at most `k`, without continuity. -/
def brokenPoly (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) (k : ℕ) :
    Submodule ℝ (brokenContinuous b ℝ) where
  carrier := {q | ∀ K, q.val K ∈ polySimplex (b K) k}
  add_mem' hq hr K := (polySimplex (b K) k).add_mem (hq K) (hr K)
  zero_mem' K := (polySimplex (b K) k).zero_mem
  smul_mem' r _ hq K := (polySimplex (b K) k).smul_mem r (hq K)

/-- **The inf-sup condition of the continuous problem** for the pressures with mean zero in the
space `𝓜`. With `𝓜 = ⊤` they are all the ones continuous on each simplex; the discrete problems need
only `brokenPoly b k`. -/
def HasInfSup (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) (𝓑 : Set (Set V))
    (𝓜 : Submodule ℝ (brokenContinuous b ℝ)) (β : ℝ) : Prop :=
  ∀ q ∈ 𝓜, BrokenL2.integral μ q = 0 → HasVelocityLift μ b 𝓑 q.val β

variable {μ} {b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V} {𝓑 : Set (Set V)} {ν : ℝ} {δ h : 𝒯 → ℝ}
  {𝓠 : Submodule ℝ (𝒯 → V →ᵃ[ℝ] ℝ)} {N : ℕ} {ρ γ β : ℝ} {v : 𝒯 → V → V}

omit [Fintype 𝒯] [MeasurableSpace V] [FiniteDimensional ℝ V] in
theorem brokenPoly_mono {j k : ℕ} (h : j ≤ k) : brokenPoly b j ≤ brokenPoly b k :=
  fun _ hq K => polySimplex_mono h (hq K)

omit [FiniteDimensional ℝ V] in
theorem HasInfSup.mono {𝓜 𝓜' : Submodule ℝ (brokenContinuous b ℝ)} (hl : HasInfSup μ b 𝓑 𝓜 β)
    (h : 𝓜' ≤ 𝓜) : HasInfSup μ b 𝓑 𝓜' β := fun q hq => hl q (h hq)

omit [FiniteDimensional ℝ V] in
theorem gradNorm_fderiv_sq (hv : ∀ K, ContDiff ℝ 1 (v K)) :
    gradNorm μ b o (fun K => fderiv ℝ (v K)) ^ 2 = ∑ K, μ.real (convexHull ℝ (Set.range (b K))) *
      ∑ k, simplexAverage (b K) fun x => ‖lineDeriv ℝ (v K) x (o k)‖ ^ 2 := by
  rw [gradNorm_sq]
  refine sum_congr rfl fun K _ => congrArg _ ?_
  rw [simplexAverage_sum univ fun k _ =>
    (((hv K).continuous_fderiv one_ne_zero).clm_apply continuous_const).norm.fun_pow 2
      |>.continuousOn]
  refine sum_congr rfl fun k _ => simplexAverage_congr fun x _ => ?_
  rw [((hv K).differentiable one_ne_zero x).lineDeriv_eq_fderiv]

omit [FiniteDimensional ℝ V] in
/-- From the squares to the norms. -/
theorem sqrt_mul_gradNorm_le (hν : 0 ≤ ν) (hv : ∀ K, ContDiff ℝ 1 (v K)) {C t : ℝ} (hC : 0 ≤ C)
    (ht : 0 < t) {q : 𝒯 → V → ℝ} (h : t ^ 2 * ∑ K, μ.real (convexHull ℝ (Set.range (b K))) *
      ∑ k, simplexAverage (b K) (fun x => ‖lineDeriv ℝ (v K) x (o k)‖ ^ 2) ≤
        C * ∑ K, μ.real (convexHull ℝ (Set.range (b K))) * simplexAverage (b K)
          fun x => q K x ^ 2) :
    √ν * gradNorm μ b o (fun K => fderiv ℝ (v K)) ≤ √(ν * C) / t * meshNorm μ b q := by
  have h0 : 0 ≤ meshNorm μ b q := Real.sqrt_nonneg _
  rw [← gradNorm_fderiv_sq hv, ← meshNorm_sq] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ ht]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hν, Real.sq_sqrt (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h hν]

variable [BorelSpace V] [μ.IsAddHaarMeasure]

/-- **The stabilization of Brezzi and Pitkaranta**: continuous linear elements for the velocity and
for the pressure satisfy the weak inf-sup condition. -/
theorem brezziPitkaranta_stable (hν : 0 < ν) {α : ℝ} (hα : 0 < α) (hδ : ∀ K, 0 ≤ δ K)
    (hδα : ∀ K, α ≤ ν * δ K * ∑ k, ∑ i, ((b K).coord i).linear (o k) ^ 2)
    (hb : IsConformingMesh b 𝓑)
    (hr : IsRegularMesh b o (fun K => μ.real (convexHull ℝ (Set.range (b K)))) h N ρ γ)
    (hc : ∀ K i, ((faceGraph b).induce {L | b K i ∈ Set.range (b L)}).Preconnected)
    (h𝓑 : ∀ F ∈ 𝓑, ∃ K i, F = meshFace b K i) (h𝓠 : ∀ q ∈ 𝓠, IsContinuousFamily b q) (hβ : 0 < β)
    (hl : HasVelocityLifting μ b 𝓑 𝓠 β) :
    IsWeaklyStable μ b o ν δ (lagrangeVelocity b 𝓑 1) 𝓠 (√(ν * quasiInterpError n N ρ γ / α) / β)
      (√(ν * quasiInterpStability n N ρ γ) / β) where
  left_nonneg := by positivity
  right_nonneg := by positivity
  exists_velocity q hq := by
    rcases isEmpty_or_nonempty 𝒯 with h𝒯 | h𝒯
    · exact ⟨0, Submodule.zero_mem _, by simp [meshNorm, brokenNorm],
      by simp [meshNorm, brokenNorm, gradNorm]⟩
    have := FiniteDimensional.completeSpace ℝ V
    have hγ := hr.shape_nonneg
    have hρ := hr.ratio_nonneg
    have hC : 0 ≤ quasiInterpError n N ρ γ := by
      have h6 := poincareConstant_nonneg (n + 1)
      unfold quasiInterpError
      positivity
    have hCs : 0 ≤ quasiInterpStability n N ρ γ := by
      unfold quasiInterpStability
      positivity
    have hS : ∀ K, 0 ≤ ∑ k, ∑ i, ((b K).coord i).linear (o k) ^ 2 := fun K =>
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
    have hδ0 : ∀ K, 0 < δ K := fun K => (hδ K).lt_of_ne fun h0 => by
      have h1 := hδα K
      rw [← h0, mul_zero, zero_mul] at h1
      exact hα.not_ge h1
    obtain ⟨u, u', hu, hu0, hdiv, hU⟩ := hl q hq
    obtain ⟨σ, hσ⟩ := exists_isNodal hc h𝓑 hu0
    set P := quasiInterp b (⋃₀ 𝓑) σ u
    have hP : (fun K => ⇑(P K)) ∈ lagrangeVelocity b 𝓑 1 := isLagrangeFamily_quasiInterp le_rfl σ u
    have hPv := isVelocity_of_mem_lagrange hP
    have hPc : ∀ K, Continuous (P K) := fun K => (P K).continuous_of_finiteDimensional
    have hl : ∀ K, Continuous (q K).linear := fun K => (q K).linear.continuous_of_finiteDimensional
    have huc : ∀ K, ContinuousOn u (convexHull ℝ (Set.range (b K))) := fun K x hx =>
      (hu.hasFDerivWithinAt K x hx).continuousWithinAt
    refine ⟨_, hP, ?_, sqrt_mul_gradNorm_le hν.le hPv.contDiff hCs hβ ?_⟩
    · -- the error of the interpolation against the gradient of the pressure
      let z₁ : BrokenL2 μ b V := ⟨fun K _ => √(δ K) • affineGrad (q K), fun _ => continuousOn_const⟩
      let z₂ : BrokenL2 μ b V := ⟨fun K x => (√(δ K))⁻¹ • (u x - P K x), fun K =>
        ((huc K).sub (hPc K).continuousOn).fun_const_smul _⟩
      have h1 := sum_mul_divergence_eq (μ := μ) hb (h𝓠 q hq) (v := fun _ => u)
        hu.hasFDerivWithinAt hu.continuousOn (fun _ _ _ _ _ _ _ => rfl)
        fun K i h x hx => hu0 _ h x hx
      have h2 := sum_mul_divergence_eq (μ := μ) hb (h𝓠 q hq) (v := fun K => P K)
        (fun K x _ => ((hPv.contDiff K).differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt)
        (fun K => ((hPv.contDiff K).continuous_fderiv one_ne_zero).continuousOn)
        hPv.trace_eq hPv.trace_eq_zero
      have h3 : ⟪z₁, z₂⟫_ℝ = ∑ K, μ.real (convexHull ℝ (Set.range (b K))) *
            simplexAverage (b K) (fun x => (q K).linear (u x)) -
          ∑ K, μ.real (convexHull ℝ (Set.range (b K))) *
            simplexAverage (b K) fun x => (q K).linear (P K x) := by
        rw [BrokenL2.inner_def, ← sum_sub_distrib]
        refine sum_congr rfl fun K _ => ?_
        rw [← mul_sub, ← simplexAverage_sub (f := fun x => (q K).linear (u x))
          (g := fun x => (q K).linear (P K x))
          ((hl K).comp_continuousOn (huc K)) ((hl K).comp (hPc K)).continuousOn]
        refine congrArg _ (simplexAverage_congr fun x _ => ?_)
        change ⟪√(δ K) • affineGrad (q K), (√(δ K))⁻¹ • (u x - P K x)⟫_ℝ = _
        rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
          mul_inv_cancel₀ (Real.sqrt_pos.2 (hδ0 K)).ne', one_mul, inner_affineGrad, map_sub]
      have h4 : ‖z₁‖ = brokenNorm μ b δ fun K _ => ‖affineGrad (q K)‖ :=
        norm_eq_brokenNorm hδ fun K x => by
          change ‖√(δ K) • affineGrad (q K)‖ ^ 2 = _
          rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hδ K)]
      have hM : 0 ≤ meshNorm μ b fun K => q K := Real.sqrt_nonneg _
      have h5 : ‖z₂‖ ≤ √(ν * quasiInterpError n N ρ γ / α) / β * meshNorm μ b fun K => q K := by
        refine le_of_sq_le_sq ?_ (by positivity)
        rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), meshNorm_sq, BrokenL2.norm_sq_eq]
        have h6 : ∀ K, μ.real (convexHull ℝ (Set.range (b K))) *
            simplexAverage (b K) (fun x => ‖z₂.val K x‖ ^ 2) ≤
              ν / α * (μ.real (convexHull ℝ (Set.range (b K))) *
                ((∑ k, ∑ i, ((b K).coord i).linear (o k) ^ 2) *
                  simplexAverage (b K) fun x => ‖u x - P K x‖ ^ 2)) := fun K => by
          have h7 : simplexAverage (b K) (fun x => ‖z₂.val K x‖ ^ 2) =
              (δ K)⁻¹ * simplexAverage (b K) fun x => ‖u x - P K x‖ ^ 2 := by
            rw [← smul_eq_mul, ← simplexAverage_smul]
            refine simplexAverage_congr fun x _ => ?_
            change ‖(√(δ K))⁻¹ • (u x - P K x)‖ ^ 2 = _
            rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (hδ K),
              smul_eq_mul]
          have h8 : (δ K)⁻¹ ≤ ν / α * ∑ k, ∑ i, ((b K).coord i).linear (o k) ^ 2 := by
            rw [inv_le_iff_one_le_mul₀ (hδ0 K), div_mul_eq_mul_div, div_mul_eq_mul_div,
              one_le_div hα]
            exact (hδα K).trans_eq (by ring)
          rw [h7, mul_left_comm (ν / α), ← mul_assoc (ν / α)]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h8 (smul_nonneg
            (by positivity) (integral_nonneg fun _ => sq_nonneg _))) measureReal_nonneg
        refine (sum_le_sum fun K _ => h6 K).trans ?_
        rw [← mul_sum]
        refine (mul_le_mul_of_nonneg_left (sum_quasiInterp_error_sq_le hr hu hσ)
          (by positivity)).trans ?_
        rw [div_mul_eq_mul_div _ (β ^ 2), le_div_iff₀ (by positivity)]
        calc _ = ν / α * quasiInterpError n N ρ γ * (β ^ 2 * ∑ K, μ.real (convexHull ℝ
              (Set.range (b K))) * simplexAverage (b K) fun x => ‖u' K x‖ ^ 2) := by ring
          _ ≤ ν / α * quasiInterpError n N ρ γ * _ :=
            mul_le_mul_of_nonneg_left hU (by positivity)
          _ = _ := by ring
      have h6 := neg_le_of_abs_le (abs_real_inner_le_norm z₁ z₂)
      have h7 := mul_le_mul_of_nonneg_left h5 (norm_nonneg z₁)
      rw [h3] at h6
      rw [meshNorm_sq, ← hdiv, ← h4]
      linarith
    · refine (mul_le_mul_of_nonneg_left ?_ (sq_nonneg β)).trans ((mul_left_comm _ _ _).trans_le
        (mul_le_mul_of_nonneg_left hU hCs))
      refine (sum_congr rfl fun K _ => congrArg _ (sum_congr rfl fun k _ => ?_)).trans_le
        (sum_quasiInterp_linear_sq_le hr hu hσ)
      have h3 : ∀ x, ‖lineDeriv ℝ (P K) x (o k)‖ ^ 2 = ‖(P K).linear (o k)‖ ^ 2 := fun x => by
        rw [((hPv.contDiff K).differentiable one_ne_zero x).lineDeriv_eq_fderiv, fderiv_affineMap]
      simp only [h3, simplexAverage_const]
      rfl

/-- **The MINI element** is stable. -/
theorem mini_stable (hν : 0 < ν) (hb : IsConformingMesh b 𝓑)
    (hr : IsRegularMesh b o (fun K => μ.real (convexHull ℝ (Set.range (b K)))) h N ρ γ)
    (hc : ∀ K i, ((faceGraph b).induce {L | b K i ∈ Set.range (b L)}).Preconnected)
    (h𝓑 : ∀ F ∈ 𝓑, ∃ K i, F = meshFace b K i) (h𝓠 : ∀ q ∈ 𝓠, IsContinuousFamily b q) (hβ : 0 < β)
    (hl : HasVelocityLifting μ b 𝓑 𝓠 β) :
    IsWeaklyStable μ b o ν δ (miniVelocity b 𝓑) 𝓠 0 (√(ν * miniStability n N ρ γ) / β) where
  left_nonneg := le_rfl
  right_nonneg := by positivity
  exists_velocity q hq := by
    have hC : 0 ≤ miniStability n N ρ γ := by
      have h4 := hr.ratio_nonneg
      have h5 := hr.shape_nonneg
      have h6 := poincareConstant_nonneg (n + 1)
      unfold miniStability quasiInterpStability quasiInterpError miniConstant
      positivity
    obtain ⟨u, u', hu, hu0, hdiv, hU⟩ := hl q hq
    obtain ⟨g, e, hg, h1, h2⟩ := mini_inf_sup hb hr hu hc h𝓑 hu0 (h𝓠 q hq) hdiv hU
    refine ⟨_, ⟨g, e, hg, rfl⟩, ?_,
      sqrt_mul_gradNorm_le hν.le (contDiff_miniMeshField g e) hC hβ h2⟩
    rw [h1, meshNorm_sq, zero_mul, zero_mul, add_zero]

/-- **The Taylor-Hood element** is stable, if in every simplex the edges from one of the vertices
are not in the boundary faces. -/
theorem taylorHood_stable (hν : 0 < ν) (hb : IsConformingMesh b 𝓑)
    (hr : IsRegularMesh b o (fun K => μ.real (convexHull ℝ (Set.range (b K)))) h N ρ γ)
    (hc : ∀ K i, ((faceGraph b).induce {L | b K i ∈ Set.range (b L)}).Preconnected)
    (h𝓑 : ∀ F ∈ 𝓑, ∃ K i, F = meshFace b K i)
    (hin : ∀ K, ∃ a, ∀ i ≠ a, ∀ F ∈ 𝓑, b K i ∈ F → b K a ∉ F)
    (h𝓠 : ∀ q ∈ 𝓠, IsContinuousFamily b q) (hβ : 0 < β) (hl : HasVelocityLifting μ b 𝓑 𝓠 β) :
    IsWeaklyStable μ b o ν δ (lagrangeVelocity b 𝓑 2) 𝓠 0
      (√(ν * taylorHoodStability n N ρ γ β) / β ^ 2) where
  left_nonneg := le_rfl
  right_nonneg := by positivity
  exists_velocity q hq := by
    have hC : 0 ≤ taylorHoodStability n N ρ γ β := by
      have h4 := hr.ratio_nonneg
      have h5 := hr.shape_nonneg
      unfold taylorHoodStability quasiInterpStability
      positivity
    obtain ⟨u, u', hu, hu0, hdiv, hU⟩ := hl q hq
    obtain ⟨v, hv, h1, h2⟩ := taylorHood_inf_sup hb hr hu hc h𝓑 hu0 hin (h𝓠 q hq) hβ hdiv hU
    refine ⟨v, hv, ?_, sqrt_mul_gradNorm_le hν.le (isVelocity_of_mem_lagrange hv).contDiff hC
      (by positivity) (by rw [← pow_mul]; exact h2)⟩
    rw [h1, meshNorm_sq, zero_mul, zero_mul, add_zero]

end Stability

section BernardiRaugel

variable {n : ℕ} {𝒯 κ V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fintype κ]
  {o : OrthonormalBasis κ ℝ V} [FiniteDimensional ℝ V] [Fintype 𝒯] [MeasurableSpace V]
  [BorelSpace V] {μ : Measure V} {b : 𝒯 → AffineBasis (Fin (n + 3)) ℝ V} {𝓑 : Set (Set V)} {ν : ℝ}
  {δ h : 𝒯 → ℝ} {𝓠 : Submodule ℝ (𝒯 → V →ᵃ[ℝ] ℝ)} {N : ℕ} {ρ γ β : ℝ} {η : Set V → V}

omit [BorelSpace V] in
/-- **The Bernardi-Raugel element** is stable, with constant pressures. -/
theorem br_stable (hν : 0 < ν) (hη : IsFaceNormal b η)
    (hr : IsRegularMesh b o (fun K => μ.real (convexHull ℝ (Set.range (b K)))) h N ρ γ)
    (hc : ∀ K i, ((faceGraph b).induce {L | b K i ∈ Set.range (b L)}).Preconnected)
    (h𝓑 : ∀ F ∈ 𝓑, ∃ K i, F = meshFace b K i)
    (h𝓠 : ∀ q ∈ 𝓠, ∀ K, ∃ c, q K = AffineMap.const ℝ V c) (hβ : 0 < β)
    (hl : HasVelocityLifting μ b 𝓑 𝓠 β) :
    IsWeaklyStable μ b o ν δ (brVelocity b η 𝓑) 𝓠 0 (√(ν * brStability n N ρ γ) / β) where
  left_nonneg := le_rfl
  right_nonneg := by positivity
  exists_velocity q hq := by
    rcases isEmpty_or_nonempty 𝒯 with h𝒯 | h𝒯
    · exact ⟨0, Submodule.zero_mem _, by simp [meshNorm, brokenNorm],
      by simp [meshNorm, brokenNorm, gradNorm]⟩
    have hC : 0 ≤ brStability n N ρ γ := by
      have h4 := hr.ratio_nonneg
      have h5 := hr.shape_nonneg
      have h6 := poincareConstant_nonneg (n + 1 + 1)
      unfold brStability quasiInterpTrace quasiInterpStability quasiInterpError brConstant
      positivity
    obtain ⟨u, u', hu, hu0, hdiv, hU⟩ := hl q hq
    obtain ⟨σ, hσ⟩ := exists_isNodal hc h𝓑 hu0
    obtain ⟨h1, h2⟩ := br_fortin hη hr hu hσ
    refine ⟨_, ⟨_, _, isBRFamily_brInterp η σ hu0, rfl⟩, ?_, sqrt_mul_gradNorm_le hν.le
      (fun K => contDiff_brField (b K) _ _ _) hC hβ ?_⟩
    · rw [zero_mul, zero_mul, add_zero, meshNorm_sq, ← hdiv]
      refine le_of_eq (sum_congr rfl fun K _ => congrArg _ ?_)
      obtain ⟨c, hcK⟩ := h𝓠 q hq K
      simp only [hcK, AffineMap.const_apply, ← smul_eq_mul c]
      rw [simplexAverage_smul, simplexAverage_smul, h1 K]
    · exact (mul_le_mul_of_nonneg_left h2 (sq_nonneg β)).trans ((mul_left_comm _ _ _).trans_le
        (mul_le_mul_of_nonneg_left hU hC))

end BernardiRaugel

end NumericalAnalysis
