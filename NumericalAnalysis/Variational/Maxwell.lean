/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Variational.Cea
public import NumericalAnalysis.Variational.HilbertComplex
public import NumericalAnalysis.Variational.LaxMilgram

/-!
# The curl-curl problem and the eigenvalues of Maxwell's equations

`d : V → W` is the curl, with the graph norm on `V`: the product of the larger space, weighted by
the permittivity, is `(u, v) = ⟪u, v⟫ - ⟪d u, d v⟫`, and that of `W` contains the inverse of the
permeability. The kernel of `d` has infinite dimension, and the results follow from Poincare's
inequality on its orthogonal.

## Main results

* `existsUnique_curlCurl`, `curlCurl_galerkin_error`: well-posedness of
  `(d u, d v) + κ (u, v) = F v`, with `κ > 0`, and error of the Galerkin method.
* `curlCurl_orthogonal`, `curlCurl_norm_le`: if `F` vanishes on the kernel the bound does not depend
  on `κ`.
* `curlCurl_regularization`: the error of the regularization is `O(κ)`.
* `maxwell_eigenvalue_bound`: the eigenvalues that are not zero are bounded from below.
* `maxwell_no_spurious`: the same for the discrete ones, uniformly, with a bounded cochain
  projection.
-/

@[expose] public section

namespace NumericalAnalysis

open scoped RealInnerProductSpace

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] {d : V →L[ℝ] W} {c κ : ℝ} {F : V →L[ℝ] ℝ} {u : V}

/-- The solutions of `(d u, d v) + κ (u, v) = F v`, with the product `(u, v)` of the larger
space. -/
def IsCurlCurlSolution (d : V →L[ℝ] W) (κ : ℝ) (F : V →L[ℝ] ℝ) (u : V) : Prop :=
  ∀ v, ⟪d u, d v⟫ + κ * (⟪u, v⟫ - ⟪d u, d v⟫) = F v

/-- The form of the curl-curl problem, with its bounds. -/
theorem exists_curlCurl_form (hd : ∀ v, ‖d v‖ ≤ ‖v‖) (κ : ℝ) :
    ∃ a : V →L[ℝ] V →L[ℝ] ℝ, (∀ u v, a u v = ⟪d u, d v⟫ + κ * (⟪u, v⟫ - ⟪d u, d v⟫)) ∧
      ∀ v, min 1 κ * ‖v‖ ^ 2 ≤ a v v ∧ a v v ≤ max 1 κ * ‖v‖ ^ 2 := by
  let i₀ : V →L[ℝ] V →L[ℝ] ℝ := innerSL ℝ
  let i₁ : W →L[ℝ] W →L[ℝ] ℝ := innerSL ℝ
  have ha : ∀ u v, (i₁.bilinearComp d d + κ • (i₀ - i₁.bilinearComp d d)) u v =
      ⟪d u, d v⟫ + κ * (⟪u, v⟫ - ⟪d u, d v⟫) := fun _ _ => rfl
  refine ⟨_, ha, fun v => ?_⟩
  have h1 := sub_nonneg.2 (pow_le_pow_left₀ (norm_nonneg _) (hd v) 2)
  have h2 := sq_nonneg ‖d v‖
  rw [ha, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  constructor
  · linarith [mul_le_mul_of_nonneg_right (min_le_left 1 κ) h2,
      mul_le_mul_of_nonneg_right (min_le_right 1 κ) h1]
  · linarith [mul_le_mul_of_nonneg_right (le_max_left 1 κ) h2,
      mul_le_mul_of_nonneg_right (le_max_right 1 κ) h1]

/-- **Well-posedness of the curl-curl problem** for `κ > 0`. The constant degenerates with `κ`. -/
theorem existsUnique_curlCurl [CompleteSpace V] (hd : ∀ v, ‖d v‖ ≤ ‖v‖) (hκ : 0 < κ)
    (F : V →L[ℝ] ℝ) :
    ∃ u, IsCurlCurlSolution d κ F u ∧ ‖u‖ ≤ ‖F‖ / min 1 κ ∧
      ∀ v, IsCurlCurlSolution d κ F v → v = u := by
  obtain ⟨a, ha, ha'⟩ := exists_curlCurl_form hd κ
  obtain ⟨u, hu, hn, huniq⟩ := lax_milgram a F (lt_min one_pos hκ) fun v => (ha' v).1
  exact ⟨u, fun v => by rw [← ha, hu], hn, fun w hw => huniq w fun v => by rw [ha, hw]⟩

/-- **Quasi-optimality of the Galerkin method**, with constant `√(max 1 κ / min 1 κ)`. -/
theorem curlCurl_galerkin_error (hd : ∀ v, ‖d v‖ ≤ ‖v‖) (hκ : 0 < κ) {Vh : Submodule ℝ V}
    (hu : IsCurlCurlSolution d κ F u) {uh : Vh}
    (huh : IsCurlCurlSolution (d.comp Vh.subtypeL) κ (F.comp Vh.subtypeL) uh) {v : V}
    (hv : v ∈ Vh) : min 1 κ * ‖u - uh‖ ^ 2 ≤ max 1 κ * ‖u - v‖ ^ 2 := by
  obtain ⟨a, ha, ha'⟩ := exists_curlCurl_form hd κ
  have h1 := cea_symmetric a F Vh (lt_min one_pos hκ)
    (fun v w => by rw [ha, ha, real_inner_comm (d v), real_inner_comm v])
    (fun v => (ha' v).1) (fun v => by rw [ha, hu]) uh.property
    (fun w hw => by rw [ha]; exact huh ⟨w, hw⟩) v hv
  exact (ha' _).1.trans (h1.1.trans (ha' _).2)

/-- If `F` vanishes on the kernel, the solution is orthogonal to it. -/
theorem curlCurl_orthogonal (hκ : 0 < κ) (hF : ∀ z, d z = 0 → F z = 0)
    (hu : IsCurlCurlSolution d κ F u) : u ∈ d.kerᗮ := fun z hz => by
  have hz' : d z = 0 := hz
  have h1 := hu z
  rw [hF z hz', hz', inner_zero_right, zero_add, sub_zero] at h1
  rw [real_inner_comm]
  exact (mul_eq_zero.1 h1).resolve_left hκ.ne'

/-- **The stability does not depend on `κ`** if `F` vanishes on the kernel. -/
theorem curlCurl_norm_le (hd : ∀ v, ‖d v‖ ≤ ‖v‖) (hP : HasPoincare d c) (hκ : 0 ≤ κ)
    (huk : u ∈ d.kerᗮ) (hu : IsCurlCurlSolution d κ F u) : ‖u‖ ≤ c ^ 2 * ‖F‖ := by
  have h1 := hu u
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h1
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (hd u) 2
  have h3 : ‖d u‖ ^ 2 ≤ ‖F‖ * ‖u‖ := by
    linarith [(Real.le_norm_self _).trans (F.le_opNorm u), mul_nonneg hκ (sub_nonneg.2 h2)]
  have h4 := pow_le_pow_left₀ (norm_nonneg _) (hP u huk) 2
  have h5 : 1 * ‖u‖ ^ 2 ≤ c ^ 2 * ‖F‖ * ‖u‖ := by
    linarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg c), mul_pow c ‖d u‖ 2]
  simpa using mul_le_of_mul_sq_le (norm_nonneg _) (by positivity) h5

/-- **Error of the regularization**: `u₀` is the solution orthogonal to the kernel for `κ = 0`. -/
theorem curlCurl_regularization (hd : ∀ v, ‖d v‖ ≤ ‖v‖) (hP : HasPoincare d c) (hκ : 0 < κ)
    (hF : ∀ z, d z = 0 → F z = 0) (hu : IsCurlCurlSolution d κ F u) {u₀ : V} (hu₀k : u₀ ∈ d.kerᗮ)
    (hu₀ : IsCurlCurlSolution d 0 F u₀) : ‖u - u₀‖ ≤ κ * c ^ 4 * ‖F‖ := by
  let i₀ : V →L[ℝ] V →L[ℝ] ℝ := innerSL ℝ
  let i₁ : W →L[ℝ] W →L[ℝ] ℝ := innerSL ℝ
  -- the difference solves the same problem, with the datum `-κ (u₀, ·)`
  let G : V →L[ℝ] ℝ := -(κ • (i₀ u₀ - (i₁ (d u₀)).comp d))
  have hG : ∀ v, G v = -(κ * (⟪u₀, v⟫ - ⟪d u₀, d v⟫)) := fun _ => rfl
  have h1 : IsCurlCurlSolution d κ G (u - u₀) := fun v => by
    have h2 := hu v
    have h3 := hu₀ v
    rw [hG, map_sub, inner_sub_left, inner_sub_left]
    linarith
  have h2 : ‖G‖ ≤ κ * ‖u₀‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [hG, norm_neg, Real.norm_eq_abs, abs_mul, abs_of_pos hκ, mul_assoc]
    gcongr
    exact abs_inner_sub_inner_le hd u₀ v
  have h3 := curlCurl_norm_le hd hP hκ.le
    (sub_mem (curlCurl_orthogonal hκ hF hu) hu₀k) h1
  have h4 := curlCurl_norm_le hd hP le_rfl hu₀k hu₀
  calc ‖u - u₀‖ ≤ c ^ 2 * (κ * (c ^ 2 * ‖F‖)) := h3.trans (by gcongr; exact h2.trans (by gcongr))
    _ = _ := by ring

/-- The eigenvalue problem of Maxwell's equations, `λ = ω²`. -/
def IsMaxwellEigen (d : V →L[ℝ] W) (l : ℝ) (u : V) : Prop :=
  u ≠ 0 ∧ ∀ v, ⟪d u, d v⟫ = l * (⟪u, v⟫ - ⟪d u, d v⟫)

/-- The eigenvalue zero has the kernel of `d` as eigenspace. -/
theorem isMaxwellEigen_zero_iff : IsMaxwellEigen d 0 u ↔ u ≠ 0 ∧ d u = 0 := by
  refine and_congr Iff.rfl ⟨fun h => ?_, fun h v => by simp [h]⟩
  have h1 := h u
  rw [zero_mul] at h1
  exact inner_self_eq_zero.1 h1

/-- **Lower bound of the eigenvalues that are not zero.** With `c² = 1 + C²`, where `C` is the
constant of `|u| ≤ C |d u|` in the norms of the larger spaces, it is `1 / C² ≤ λ`. -/
theorem maxwell_eigenvalue_bound (hP : HasPoincare d c) (hd : ∀ v, ‖d v‖ ≤ ‖v‖) {l : ℝ}
    (hl : l ≠ 0) (hu : IsMaxwellEigen d l u) : u ∈ d.kerᗮ ∧ 0 < l ∧ 1 ≤ l * (c ^ 2 - 1) := by
  have huk : u ∈ d.kerᗮ := fun z hz => by
    have hz' : d z = 0 := hz
    have h1 := hu.2 z
    rw [hz', inner_zero_right, sub_zero] at h1
    rw [real_inner_comm]
    exact (mul_eq_zero.1 h1.symm).resolve_left hl
  have h1 := hu.2 u
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h1
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (hd u) 2
  have h3 := pow_le_pow_left₀ (norm_nonneg _) (hP u huk) 2
  have hdu : 0 < ‖d u‖ ^ 2 := by
    refine pow_pos (norm_pos_iff.2 fun h0 => hu.1 ?_) 2
    exact inner_self_eq_zero.1 (huk u h0)
  have hl0 : 0 < l := by
    by_contra hneg
    linarith [mul_nonneg (neg_nonneg.2 (not_lt.1 hneg)) (sub_nonneg.2 h2)]
  refine ⟨huk, hl0, le_of_mul_le_mul_right ?_ hdu⟩
  linarith [mul_le_mul_of_nonneg_left h3 hl0.le, mul_pow c ‖d u‖ 2,
    congrArg (l * ·) (mul_pow c ‖d u‖ 2)]

/-- **No spurious eigenvalues near zero**: with a bounded cochain projection, the discrete
eigenvalues that are not zero have the same lower bound, with constant `c ‖π‖`. -/
theorem maxwell_no_spurious {V₀ : Type*} [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀]
    [CompleteSpace V] {d₀ : V₀ →L[ℝ] V} {V₀h : Submodule ℝ V₀} {Vh : Submodule ℝ V}
    {π₀ : V₀ →L[ℝ] V₀} {π : V →L[ℝ] V} (hπ : IsCochainProjection d₀ d V₀h Vh π₀ π)
    (hP : HasPoincare d c) (hd : ∀ v, ‖d v‖ ≤ ‖v‖) {l : ℝ} (hl : l ≠ 0) {uh : Vh}
    (hu : IsMaxwellEigen (d.comp Vh.subtypeL) l uh) : 1 ≤ l * ((c * ‖π‖) ^ 2 - 1) :=
  (maxwell_eigenvalue_bound (hπ.hasPoincare₁ hP) (fun v => hd v) hl hu).2.2

end NumericalAnalysis
