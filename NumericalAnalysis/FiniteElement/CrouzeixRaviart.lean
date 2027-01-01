/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Analysis.ConvexCombination
public import NumericalAnalysis.MeasureTheory.DivergenceSimplex

/-!
# The Crouzeix-Raviart element

Affine functions on a simplex of dimension `d = n + 1`, with the averages on the faces as degrees of
freedom. They are the values in the barycentres of the faces.

## Main results

* `existsUnique_cr`: unisolvence.
* `crInterp_linear`: **the gradient of the interpolant is the average of the gradient.**
* `crInterp_pythagoras`: the interpolant has the best piecewise constant gradient.
* `norm_crInterp_sub_le`: interpolation error `(2 d - 1) M / 2 h²`.
* `isCRFamily_crInterp`, `cr_fortin`, `cr_inf_sup`: on a mesh, the interpolant is a Fortin operator
  of norm one for the divergence, so that the inf-sup constant of the discrete Stokes problem with
  piecewise constant pressures is at least the continuous one.
-/

@[expose] public section

open Finset

namespace NumericalAnalysis

variable {n : ℕ} {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- The average on the face opposite to the vertex `i`. -/
noncomputable def faceAverage (b : AffineBasis (Fin (n + 2)) ℝ X) (u : X → E) (i : Fin (n + 2)) :
    E := simplexAverage (b ∘ i.succAbove) u

/-- The affine function with averages `c` on the faces. The shape functions are `1 - d λ i`. -/
noncomputable def crAffine (b : AffineBasis (Fin (n + 2)) ℝ X) (c : Fin (n + 2) → E) :
    X →ᵃ[ℝ] E :=
  ∑ i, (LinearMap.toSpanSingleton ℝ E (c i)).toAffineMap.comp
    (AffineMap.const ℝ X 1 - (n + 1 : ℝ) • b.coord i)

variable {b : AffineBasis (Fin (n + 2)) ℝ X}

theorem crAffine_apply (c : Fin (n + 2) → E) (x : X) :
    crAffine b c x = ∑ i, (1 - (n + 1) * b.coord i x) • c i := by
  simp [crAffine]

theorem crAffine_linear (c : Fin (n + 2) → E) (v : X) :
    (crAffine b c).linear v = -(n + 1 : ℝ) • ∑ i, (b.coord i).linear v • c i := by
  have h1 := (crAffine b c).linear_apply_vsub v 0
  rw [vsub_eq_sub, vsub_eq_sub, sub_zero, crAffine_apply, crAffine_apply, ← sum_sub_distrib] at h1
  rw [h1, smul_sum]
  refine sum_congr rfl fun i _ => ?_
  have h2 := coord_linear_sub b i v 0
  rw [sub_zero] at h2
  rw [h2, ← sub_smul, smul_smul]
  congr 1
  ring

variable [CompleteSpace E]

theorem faceAverage_affine (g : X →ᵃ[ℝ] E) (i : Fin (n + 2)) :
    faceAverage b g i = (1 / (n + 1 : ℝ)) • (∑ j, g (b j) - g (b i)) := by
  rw [faceAverage, simplexAverage_affine, Fin.sum_univ_succAbove _ i, add_sub_cancel_left]
  rfl

/-- **Duality** of the shape functions and the averages on the faces. -/
theorem faceAverage_crAffine (c : Fin (n + 2) → E) (i : Fin (n + 2)) :
    faceAverage b (crAffine b c) i = c i := by
  have h1 : ∀ j, crAffine b c (b j) = ∑ k, c k - (n + 1 : ℝ) • c j := fun j => by
    simp only [crAffine_apply, b.coord_apply, sub_smul, sum_sub_distrib, one_smul]
    congr 1
    rw [sum_eq_single j (fun k _ hk => by simp [hk]) (by simp)]
    simp
  have h2 : (n + 1 : ℝ) ≠ 0 := by positivity
  rw [faceAverage_affine]
  simp only [h1, sum_sub_distrib, ← smul_sum]
  rw [sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
  push_cast
  rw [show ((n : ℝ) + 2) • ∑ k, c k - (n + 1 : ℝ) • ∑ k, c k - (∑ k, c k - (n + 1 : ℝ) • c i) =
    (n + 1 : ℝ) • c i by module, smul_smul, one_div_mul_cancel h2, one_smul]

/-- An affine function is determined by its averages on the faces. -/
theorem crAffine_faceAverage (g : X →ᵃ[ℝ] E) : crAffine b (faceAverage b g) = g := by
  ext x
  have h1 : g x = ∑ i, b.coord i x • g (b i) := by
    conv_lhs => rw [← b.linear_combination_coord_eq_self x]
    exact affine_sum_smul g (b.sum_coord_apply_eq_one x) b
  have h2 : (n + 1 : ℝ) ≠ 0 := by positivity
  rw [crAffine_apply]
  simp only [faceAverage_affine]
  set s := ∑ j, g (b j)
  have h3 : ∀ i, (1 - (n + 1) * b.coord i x) • (1 / (n + 1 : ℝ)) • (s - g (b i)) =
      (1 / (n + 1 : ℝ)) • s - b.coord i x • s - (1 / (n + 1 : ℝ)) • g (b i) +
        b.coord i x • g (b i) := fun i => by
    rw [smul_smul, show (1 - (n + 1) * b.coord i x) * (1 / (n + 1 : ℝ)) =
      1 / (n + 1) - b.coord i x by field_simp]
    module
  simp only [h3, sum_add_distrib, sum_sub_distrib, ← sum_smul, ← smul_sum, ← h1,
    b.sum_coord_apply_eq_one]
  rw [sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_eq_mul]
  have h4 : ((n + 2 : ℕ) : ℝ) * (1 / (n + 1)) = 1 + 1 / (n + 1) := by
    push_cast
    field_simp
    ring
  rw [h4]
  module

/-- The average on the simplex is `1 / (d + 1)` times the sum of the averages on the faces. -/
theorem simplexAverage_crAffine (c : Fin (n + 2) → E) :
    simplexAverage b (crAffine b c) = (1 / (n + 2 : ℝ)) • ∑ i, c i := by
  rw [simplexAverage_affine]
  simp only [crAffine_apply, b.coord_apply]
  rw [sum_comm]
  have h : ∀ i, ∑ j, (1 - (n + 1) * if i = j then 1 else 0 : ℝ) • c i = c i := fun i => by
    rw [← sum_smul, sum_sub_distrib, ← mul_sum]
    simp only [sum_ite_eq, mem_univ, ite_true, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    rw [show (n + 2 : ℝ) * 1 - (n + 1) * 1 = 1 by ring, one_smul]
  simp only [h]
  push_cast
  rw [show (n + 1 + 1 : ℝ) = n + 2 by ring]

/-- **Unisolvence of the Crouzeix-Raviart element**, in any dimension. -/
theorem existsUnique_cr (b : AffineBasis (Fin (n + 2)) ℝ X) (c : Fin (n + 2) → E) :
    ∃! g : X →ᵃ[ℝ] E, ∀ i, faceAverage b g i = c i :=
  ⟨crAffine b c, faceAverage_crAffine c, fun g hg => by
    rw [← crAffine_faceAverage (b := b) g, funext hg]⟩

/-! ### Interpolation -/

/-- The interpolant has the averages of `u` on the faces. -/
noncomputable def crInterp (b : AffineBasis (Fin (n + 2)) ℝ X) (u : X → E) : X →ᵃ[ℝ] E :=
  crAffine b (faceAverage b u)

variable {u : X → E} {u' : X → X →L[ℝ] E}

/-- **The gradient of the interpolant is the average of the gradient.** -/
theorem crInterp_linear (hu : ∀ x ∈ convexHull ℝ (Set.range b),
      HasFDerivWithinAt u (u' x) (convexHull ℝ (Set.range b)) x)
    (hu' : ContinuousOn u' (convexHull ℝ (Set.range b))) (v : X) :
    (crInterp b u).linear v = simplexAverage b fun x => u' x v := by
  have h1 : ∀ x, u' x v = ∑ i, (b.coord i).linear v • u' x (b i - b 0) := fun x => by
    conv_lhs => rw [← sum_coord_linear_smul_sub b v (b 0)]
    simp only [map_sum, map_smul]
  have h2 : ∀ w, ContinuousOn (fun x => u' x w) (convexHull ℝ (Set.range b)) := fun w =>
    hu'.clm_apply continuousOn_const
  simp only [h1]
  rw [simplexAverage_sum univ (f := fun i x => (b.coord i).linear v • u' x (b i - b 0))
    fun i _ => (h2 _).const_smul _]
  simp only [simplexAverage_smul, simplexAverage_fderiv_sub hu hu']
  rw [crInterp, crAffine_linear]
  have h3 := sum_coord_linear b v
  simp only [smul_sub, sum_sub_distrib, smul_comm _ ((n + 1 : ℕ) : ℝ), ← smul_sum, ← sum_smul, h3,
    zero_smul, smul_zero, zero_sub, neg_smul]
  push_cast
  rfl

/-- **The gradient of the interpolant is the best constant**, in the direction `v`. -/
theorem crInterp_pythagoras {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {u : X → H} {u' : X → X →L[ℝ] H} (hu : ∀ x ∈ convexHull ℝ (Set.range b),
      HasFDerivWithinAt u (u' x) (convexHull ℝ (Set.range b)) x)
    (hu' : ContinuousOn u' (convexHull ℝ (Set.range b))) (v : X) (c : H) :
    simplexAverage b (fun x => ‖u' x v - c‖ ^ 2) =
      simplexAverage b (fun x => ‖u' x v - (crInterp b u).linear v‖ ^ 2) +
        ‖(crInterp b u).linear v - c‖ ^ 2 := by
  rw [crInterp_linear hu hu', simplexAverage_norm_sub_sq (hu'.clm_apply continuousOn_const)]

/-- The interpolant does not increase the norm of the gradient. -/
theorem crInterp_norm_sq_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {u : X → H} {u' : X → X →L[ℝ] H} (hu : ∀ x ∈ convexHull ℝ (Set.range b),
      HasFDerivWithinAt u (u' x) (convexHull ℝ (Set.range b)) x)
    (hu' : ContinuousOn u' (convexHull ℝ (Set.range b))) (v : X) :
    ‖(crInterp b u).linear v‖ ^ 2 ≤ simplexAverage b fun x => ‖u' x v‖ ^ 2 := by
  have h1 := crInterp_pythagoras hu hu' v 0
  simp only [sub_zero] at h1
  rw [h1, le_add_iff_nonneg_left, ← simplexAverage_const b (0 : ℝ)]
  exact simplexAverage_mono continuousOn_const
    (((hu'.clm_apply continuousOn_const).sub continuousOn_const).norm.pow 2)
    fun x _ => by positivity

/-- **The divergence of the interpolant is the average of the divergence.** -/
theorem trace_crInterp {u : X → X} {u' : X → X →L[ℝ] X} (hu : ∀ x ∈ convexHull ℝ (Set.range b),
      HasFDerivWithinAt u (u' x) (convexHull ℝ (Set.range b)) x)
    (hu' : ContinuousOn u' (convexHull ℝ (Set.range b))) :
    LinearMap.trace ℝ X (crInterp b u).linear =
      simplexAverage b fun x => LinearMap.trace ℝ X (u' x) := by
  have := b.finiteDimensional
  have : CompleteSpace X := FiniteDimensional.completeSpace ℝ X
  have h1 : ∀ w, ContinuousOn (fun x => u' x w) (convexHull ℝ (Set.range b)) := fun w =>
    hu'.clm_apply continuousOn_const
  let l : Fin (n + 2) → X →L[ℝ] ℝ := fun i => (b.coord i).linear.toContinuousLinearMap
  have h2 : ∀ x, LinearMap.trace ℝ X (u' x) = ∑ i, l i (u' x (b i - b 0)) := fun x =>
    trace_eq_sum_coord b 0 (u' x)
  rw [trace_eq_sum_coord b 0]
  simp only [h2]
  rw [simplexAverage_sum univ (f := fun i x => l i (u' x (b i - b 0)))
    fun i _ => (l i).continuous.comp_continuousOn (h1 _)]
  refine sum_congr rfl fun i _ => ?_
  rw [crInterp_linear hu hu', simplexAverage_clm (l i) (h1 _)]
  rfl

/-! ### Interpolation error -/

/-- The shape functions on the simplex: the sum of the moduli is at most `2 d - 1`. -/
theorem sum_abs_cr_le {x : X} (hx : x ∈ convexHull ℝ (Set.range b)) :
    ∑ i, |1 - (n + 1) * b.coord i x| ≤ 2 * n + 1 := by
  have h0 : ∀ i, 0 ≤ b.coord i x := by
    rw [AffineBasis.convexHull_eq_nonneg_coord] at hx
    exact hx
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : ∀ i, |1 - (n + 1) * b.coord i x| ≤ 1 + (n - 1) * b.coord i x := fun i => by
    have h2 : b.coord i x ≤ 1 := by
      rw [← b.sum_coord_apply_eq_one x]
      exact single_le_sum (fun i _ => h0 i) (mem_univ i)
    exact abs_le.2 ⟨by linarith, by nlinarith [mul_nonneg hn (h0 i)]⟩
  refine (sum_le_sum fun i _ => h1 i).trans (le_of_eq ?_)
  rw [sum_add_distrib, ← mul_sum, b.sum_coord_apply_eq_one, sum_const, card_univ, Fintype.card_fin]
  simp
  ring

/-- **Interpolation error in the maximum norm**: `M` is a Lipschitz constant of the derivative and
`h` bounds the edges. -/
theorem norm_crInterp_sub_le {M h : ℝ} (hM0 : 0 ≤ M)
    (hu : ∀ x ∈ convexHull ℝ (Set.range b), HasFDerivAt u (u' x) x)
    (hM : ∀ x ∈ convexHull ℝ (Set.range b), ∀ y ∈ convexHull ℝ (Set.range b),
      ‖u' y - u' x‖ ≤ M * ‖y - x‖) (hh : ∀ i j, ‖b i - b j‖ ≤ h) {x : X}
    (hx : x ∈ convexHull ℝ (Set.range b)) :
    ‖crInterp b u x - u x‖ ≤ (2 * n + 1) * (M / 2 * h ^ 2) := by
  -- the affine Taylor polynomial in the point `x`
  let g : X →ᵃ[ℝ] E := (u' x).toLinearMap.toAffineMap + AffineMap.const ℝ X (u x - u' x x)
  have hg : ∀ y, g y = u x + u' x (y - x) := fun y => by
    rw [map_sub]
    exact add_sub_left_comm _ _ _
  have hsub : ∀ i : Fin (n + 2),
      convexHull ℝ (Set.range (b ∘ i.succAbove)) ⊆ convexHull ℝ (Set.range b) := fun i =>
    convexHull_mono (Set.range_comp_subset_range _ _)
  have huc : ContinuousOn u (convexHull ℝ (Set.range b)) := fun x hx =>
    (hu x hx).continuousAt.continuousWithinAt
  have hgc : ContinuousOn g (convexHull ℝ (Set.range b)) := by
    rw [funext hg]
    fun_prop
  have h1 : ∀ i, ‖faceAverage b u i - faceAverage b g i‖ ≤ M / 2 * h ^ 2 := fun i => by
    rw [faceAverage, faceAverage, ← simplexAverage_sub (huc.mono (hsub i)) (hgc.mono (hsub i))]
    refine norm_simplexAverage_le fun y hy => ?_
    rw [hg, ← sub_sub]
    refine (norm_sub_sub_fderiv_le (convex_convexHull ℝ _)
      (fun x hx => (hu x hx).hasFDerivWithinAt) hM hx (hsub i hy)).trans ?_
    gcongr
    exact norm_sub_le_of_mem_convexHull hh (hsub i hy) hx
  have h2 : crInterp b u x - u x =
      ∑ i, (1 - (n + 1) * b.coord i x) • (faceAverage b u i - faceAverage b g i) := by
    simp only [smul_sub, sum_sub_distrib, ← crAffine_apply, crAffine_faceAverage, crInterp]
    rw [hg, sub_self, map_zero, add_zero]
  rw [h2]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (sum_abs_cr_le hx) (by positivity))
  rw [sum_mul]
  exact sum_le_sum fun i _ => by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (h1 i) (abs_nonneg _)

/-- **Error of the gradient**, of first order without conditions on the shape of the simplex. -/
theorem norm_crInterp_linear_sub_le {M h : ℝ} (hM0 : 0 ≤ M)
    (hu : ∀ x ∈ convexHull ℝ (Set.range b),
      HasFDerivWithinAt u (u' x) (convexHull ℝ (Set.range b)) x)
    (hu' : ContinuousOn u' (convexHull ℝ (Set.range b)))
    (hM : ∀ x ∈ convexHull ℝ (Set.range b), ∀ y ∈ convexHull ℝ (Set.range b),
      ‖u' y - u' x‖ ≤ M * ‖y - x‖) (hh : ∀ i j, ‖b i - b j‖ ≤ h) {x : X}
    (hx : x ∈ convexHull ℝ (Set.range b)) (v : X) :
    ‖(crInterp b u).linear v - u' x v‖ ≤ M * h * ‖v‖ := by
  have h1 := simplexAverage_sub (p := b) (f := fun y => u' y v) (g := fun _ => u' x v)
    (hu'.clm_apply continuousOn_const) continuousOn_const
  rw [simplexAverage_const, ← crInterp_linear hu hu'] at h1
  rw [← h1]
  refine norm_simplexAverage_le fun y hy => ?_
  rw [← sub_apply]
  refine ((u' y - u' x).le_opNorm _).trans ?_
  gcongr
  exact (hM x hx y hy).trans (by gcongr; exact norm_sub_le_of_mem_convexHull hh hy hx)

/-! ### The space on a mesh and the Stokes problem -/

section Mesh

variable {𝒯 : Type*}

/-- **The Crouzeix-Raviart space on a mesh** with simplices `b K`: the averages on the common faces
are the same, and they vanish on the faces with vertices in `Γ`. -/
def IsCRFamily (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ X) (Γ : Set (Set X)) (g : 𝒯 → X →ᵃ[ℝ] E) :
    Prop :=
  (∀ K L i j, Set.range (b K ∘ i.succAbove) = Set.range (b L ∘ j.succAbove) →
    faceAverage (b K) (g K) i = faceAverage (b L) (g L) j) ∧
  ∀ K i, Set.range (b K ∘ i.succAbove) ∈ Γ → faceAverage (b K) (g K) i = 0

/-- The interpolant of a function that vanishes on the faces of `Γ` is in the space. -/
theorem isCRFamily_crInterp {b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ X} {Γ : Set (Set X)} {u : X → E}
    (hu : ∀ s ∈ Γ, ∀ x ∈ convexHull ℝ s, u x = 0) :
    IsCRFamily b Γ fun K => crInterp (b K) u := by
  have hinj : ∀ K (i : Fin (n + 2)), (b K ∘ i.succAbove).Injective := fun K i =>
    (b K).ind.injective.comp Fin.succAbove_right_injective
  refine ⟨fun K L i j h => ?_, fun K i h => ?_⟩
  · simp only [crInterp, faceAverage_crAffine]
    exact simplexAverage_eq_of_range_eq (hinj K i) (hinj L j) h u
  · simp only [crInterp, faceAverage_crAffine]
    rw [faceAverage, simplexAverage_congr (g := fun _ => (0 : E)) (hu _ h), simplexAverage_const]

variable {V κ : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fintype 𝒯] [Fintype κ]
  {b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V} {ω : 𝒯 → ℝ} {u : V → V} {u' : 𝒯 → V → V →L[ℝ] V}

/-- **The interpolant is a Fortin operator of norm one**: `ω K` is the volume of the simplex `K`,
`e` an orthonormal basis. The field is continuously differentiable on each simplex. -/
theorem cr_fortin (hω : ∀ K, 0 ≤ ω K) (e : OrthonormalBasis κ ℝ V)
    (hu : ∀ K, ∀ x ∈ convexHull ℝ (Set.range (b K)),
      HasFDerivWithinAt u (u' K x) (convexHull ℝ (Set.range (b K))) x)
    (hu' : ∀ K, ContinuousOn (u' K) (convexHull ℝ (Set.range (b K)))) (q : 𝒯 → ℝ) :
    ∑ K, ω K * (q K * LinearMap.trace ℝ V (crInterp (b K) u).linear) =
        ∑ K, ω K * (q K * simplexAverage (b K) fun x => LinearMap.trace ℝ V (u' K x)) ∧
      ∑ K, ω K * ∑ k, ‖(crInterp (b K) u).linear (e k)‖ ^ 2 ≤
        ∑ K, ω K * simplexAverage (b K) fun x => ∑ k, ‖u' K x (e k)‖ ^ 2 := by
  have h0 : ∀ K, CompleteSpace V := fun K => by
    have := (b K).finiteDimensional
    exact FiniteDimensional.completeSpace ℝ V
  refine ⟨sum_congr rfl fun K _ => ?_, sum_le_sum fun K _ => ?_⟩
  · have := h0 K
    rw [trace_crInterp (hu K) (hu' K)]
  · have := h0 K
    refine mul_le_mul_of_nonneg_left ?_ (hω K)
    rw [simplexAverage_sum univ (f := fun k x => ‖u' K x (e k)‖ ^ 2)
      fun k _ => ((hu' K).clm_apply continuousOn_const).norm.pow 2]
    exact sum_le_sum fun k _ => crInterp_norm_sq_le (hu K) (hu' K) (e k)

/-- **Inf-sup condition for the Stokes problem** with the Crouzeix-Raviart element and piecewise
constant pressures. If `q` is the average of the divergence of a field `u` that vanishes on `Γ`,
with `β |u|₁ ≤ ‖q‖`, then `q` is the divergence of a discrete field with the same bound. -/
theorem cr_inf_sup {Γ : Set (Set V)} {β : ℝ} (hω : ∀ K, 0 ≤ ω K) (e : OrthonormalBasis κ ℝ V)
    (hΓ : ∀ s ∈ Γ, ∀ x ∈ convexHull ℝ s, u x = 0)
    (hu : ∀ K, ∀ x ∈ convexHull ℝ (Set.range (b K)),
      HasFDerivWithinAt u (u' K x) (convexHull ℝ (Set.range (b K))) x)
    (hu' : ∀ K, ContinuousOn (u' K) (convexHull ℝ (Set.range (b K)))) {q : 𝒯 → ℝ}
    (hq : ∀ K, simplexAverage (b K) (fun x => LinearMap.trace ℝ V (u' K x)) = q K)
    (hβ : β ^ 2 * ∑ K, ω K * simplexAverage (b K) (fun x => ∑ k, ‖u' K x (e k)‖ ^ 2) ≤
      ∑ K, ω K * q K ^ 2) :
    ∃ g : 𝒯 → V →ᵃ[ℝ] V, IsCRFamily b Γ g ∧ (∀ K, LinearMap.trace ℝ V (g K).linear = q K) ∧
      β ^ 2 * ∑ K, ω K * ∑ k, ‖(g K).linear (e k)‖ ^ 2 ≤ ∑ K, ω K * q K ^ 2 := by
  rcases isEmpty_or_nonempty 𝒯 with h | ⟨⟨K⟩⟩
  · exact ⟨fun _ => 0, ⟨fun K => h.elim K, fun K => h.elim K⟩, fun K => h.elim K, by simp⟩
  have := (b K).finiteDimensional
  have := FiniteDimensional.completeSpace ℝ V
  refine ⟨fun K => crInterp (b K) u, isCRFamily_crInterp hΓ, fun K => ?_, ?_⟩
  · rw [trace_crInterp (hu K) (hu' K), hq]
  · exact (mul_le_mul_of_nonneg_left (cr_fortin hω e hu hu' q).2 (sq_nonneg β)).trans hβ

end Mesh

end NumericalAnalysis
