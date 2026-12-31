/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Analysis.Inequalities

/-!
# Mimetic inner products

On a polyhedral cell the mimetic finite difference method has one flux unknown per face and no basis
functions. The inner product of the unknowns must satisfy a *consistency* condition: it is exact
when one of the two arguments comes from a constant field. With `N` the map from the constant
gradients to the unknowns and `T` the first moments of the unknowns, this is the linear equation
`B(N y, x) = (y, T x)`, that has infinitely many solutions.

## Main results

* `mimeticForm_consistent`, `exists_eq_mimeticForm`: the solutions are exactly the sum of
  `(S⁻¹ T x, T x')`, `S = T N`, and of a positive semidefinite form that vanishes on the range of
  `N`.
* `le_mimeticForm`, `mimeticForm_le`: stability with explicit constants.
* `mimeticCell_stable`: the constants for the diffusion problem on a cell with `m` faces, that
  depend only on `m`, on the shape of the cell and on the bounds of the diffusion tensor.
* `diagonal_consistent_iff`: the inner product can be diagonal, as for the two-point flux
  approximation, only if the mesh is orthogonal with respect to the tensor.
* `lifting_consistent`: the mass matrix of a finite element that contains the constants is mimetic.
-/

@[expose] public section

namespace NumericalAnalysis

open scoped RealInnerProductSpace
open MeasureTheory

variable {F X : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup X]
  [InnerProductSpace ℝ X]

/-- The mimetic form with stabilization `s`. -/
noncomputable def mimeticForm (S : X ≃ₗ[ℝ] X) (T : F →ₗ[ℝ] X) (s : LinearMap.BilinForm ℝ F) :
    LinearMap.BilinForm ℝ F :=
  (innerₗ X).compl₁₂ (S.symm.toLinearMap ∘ₗ T) T + s

variable {S : X ≃ₗ[ℝ] X} {T : F →ₗ[ℝ] X} {N : X →ₗ[ℝ] F} {s : LinearMap.BilinForm ℝ F}

theorem mimeticForm_apply (x x' : F) :
    mimeticForm S T s x x' = ⟪S.symm (T x), T x'⟫ + s x x' := rfl

/-- The mimetic form is consistent. -/
theorem mimeticForm_consistent (hTN : ∀ y, T (N y) = S y) (hs : ∀ y x, s (N y) x = 0) (y : X)
    (x : F) : mimeticForm S T s (N y) x = ⟪y, T x⟫ := by
  rw [mimeticForm_apply, hTN, S.symm_apply_apply, hs, add_zero]

/-- **Every consistent symmetric positive semidefinite form is mimetic**, with a stabilization that
is positive semidefinite and vanishes on the range of `N`. -/
theorem exists_eq_mimeticForm {B : LinearMap.BilinForm ℝ F} (hsymm : ∀ x x', B x x' = B x' x)
    (hpos : ∀ x, 0 ≤ B x x) (hTN : ∀ y, T (N y) = S y) (hB : ∀ y x, B (N y) x = ⟪y, T x⟫) :
    ∃ s : LinearMap.BilinForm ℝ F, (∀ x x', s x x' = s x' x) ∧ (∀ x, 0 ≤ s x x) ∧
      (∀ y x, s (N y) x = 0) ∧ B = mimeticForm S T s := by
  have hS : ∀ y z, ⟪S y, z⟫ = ⟪y, S z⟫ := fun y z => by
    rw [← hTN, ← hTN, ← hB y, hsymm, hB, real_inner_comm]
  have hS' : ∀ y z, ⟪S.symm y, z⟫ = ⟪S.symm z, y⟫ := fun y z => by
    rw [real_inner_comm _ (S.symm z), ← S.apply_symm_apply z, S.symm_apply_apply, ← hS,
      S.apply_symm_apply]
  refine ⟨B - mimeticForm S T 0, fun x x' => ?_, fun x => ?_, fun y x => ?_, ?_⟩
  · simp only [LinearMap.sub_apply, mimeticForm_apply, LinearMap.zero_apply]
    rw [hsymm, hS']
  · have h1 := hpos (x - N (S.symm (T x)))
    have h2 : B x (N (S.symm (T x))) = ⟪S.symm (T x), T x⟫ := by rw [hsymm, hB]
    have h3 : B (N (S.symm (T x))) (N (S.symm (T x))) = ⟪S.symm (T x), T x⟫ := by
      rw [hB, hTN, S.apply_symm_apply]
    rw [LinearMap.BilinForm.sub_left, LinearMap.BilinForm.sub_right, LinearMap.BilinForm.sub_right,
      h2, h3, hB] at h1
    simp only [LinearMap.sub_apply, mimeticForm_apply, LinearMap.zero_apply]
    linarith
  · simp only [LinearMap.sub_apply, mimeticForm_apply, LinearMap.zero_apply, hB, hTN,
      S.symm_apply_apply, add_zero, sub_self]
  · ext x x'
    simp [mimeticForm_apply]

/-- **Stability from below.** The three constants bound the consistent part on the range of `N`
from below, the consistent part from above, and the stabilization on the orthogonal of the range. -/
theorem le_mimeticForm [FiniteDimensional ℝ X] {a b c : ℝ} (hS : ∀ y z, ⟪S y, z⟫ = ⟪y, S z⟫)
    (hSpos : ∀ y, 0 ≤ ⟪S y, y⟫) (hTN : ∀ y, T (N y) = S y) (hs : ∀ y x, s (N y) x = 0)
    (hssymm : ∀ x x', s x x' = s x' x) (hb0 : 0 < b) (hc0 : 0 < c)
    (ha : ∀ y, a * ‖N y‖ ^ 2 ≤ ⟪S y, y⟫) (hb : ∀ x, ⟪S.symm (T x), T x⟫ ≤ b * ‖x‖ ^ 2)
    (hc : ∀ z, (∀ y, ⟪N y, z⟫ = 0) → c * ‖z‖ ^ 2 ≤ s z z) (x : F) :
    min (a * c / (2 * b + c)) (c / 2) * ‖x‖ ^ 2 ≤ mimeticForm S T s x x := by
  obtain ⟨_, ⟨y, rfl⟩, z, hz, rfl⟩ := (LinearMap.range N).exists_add_mem_mem_orthogonal x
  have hz' : ∀ y, ⟪N y, z⟫ = 0 := fun y => hz _ ⟨y, rfl⟩
  have h1 : mimeticForm S T s (N y + z) (N y + z) =
      ⟪S y, y⟫ + 2 * ⟪y, T z⟫ + ⟪S.symm (T z), T z⟫ + s z z := by
    have h2 : ⟪S.symm (T z), S y⟫ = ⟪y, T z⟫ := by
      rw [← hS, S.apply_symm_apply, real_inner_comm]
    have h3 : s z (N y) = 0 := by rw [hssymm, hs]
    rw [mimeticForm_apply, LinearMap.BilinForm.add_left, LinearMap.BilinForm.add_right,
      LinearMap.BilinForm.add_right, hs, hs, h3]
    simp only [map_add, hTN, S.symm_apply_apply, inner_add_left, inner_add_right, h2,
      real_inner_comm y (S y)]
    ring
  have h4 : ‖N y + z‖ ^ 2 = ‖N y‖ ^ 2 + ‖z‖ ^ 2 := by
    rw [norm_add_sq_real, hz' y]
    ring
  -- Young's inequality for the mixed term, in the norm of `S`
  have h5 : 0 ≤ (2 * b) ^ 2 * ⟪S y, y⟫ + 2 * (2 * b) * (2 * b + c) * ⟪y, T z⟫
      + (2 * b + c) ^ 2 * ⟪S.symm (T z), T z⟫ := by
    have := hSpos ((2 * b) • y + (2 * b + c) • S.symm (T z))
    simp only [map_add, map_smul, S.apply_symm_apply, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right] at this
    rw [hS y (S.symm (T z)), S.apply_symm_apply, real_inner_comm y (T z),
      real_inner_comm (S.symm (T z)) (T z)] at this
    linarith
  have hd : 0 < 2 * b + c := by linarith
  have h6 : c / (2 * b + c) * ⟪S y, y⟫ - c / (2 * b) * ⟪S.symm (T z), T z⟫ ≤
      ⟪S y, y⟫ + 2 * ⟪y, T z⟫ + ⟪S.symm (T z), T z⟫ := by
    have h7 : ⟪S y, y⟫ + 2 * ⟪y, T z⟫ + ⟪S.symm (T z), T z⟫
        - (c / (2 * b + c) * ⟪S y, y⟫ - c / (2 * b) * ⟪S.symm (T z), T z⟫) =
        ((2 * b) ^ 2 * ⟪S y, y⟫ + 2 * (2 * b) * (2 * b + c) * ⟪y, T z⟫
          + (2 * b + c) ^ 2 * ⟪S.symm (T z), T z⟫) / (2 * b * (2 * b + c)) := by
      field_simp
      ring
    have h8 := div_nonneg h5 (by positivity : 0 ≤ 2 * b * (2 * b + c))
    linarith
  have h9 : c / (2 * b) * ⟪S.symm (T z), T z⟫ ≤ c / 2 * ‖z‖ ^ 2 := by
    calc c / (2 * b) * ⟪S.symm (T z), T z⟫ ≤ c / (2 * b) * (b * ‖z‖ ^ 2) := by gcongr; exact hb z
      _ = _ := by field_simp
  have h10 : a * c / (2 * b + c) * ‖N y‖ ^ 2 ≤ c / (2 * b + c) * ⟪S y, y⟫ := by
    calc a * c / (2 * b + c) * ‖N y‖ ^ 2 = c / (2 * b + c) * (a * ‖N y‖ ^ 2) := by ring
      _ ≤ _ := by gcongr; exact ha y
  rw [h1, h4, mul_add]
  have h11 := mul_le_mul_of_nonneg_right (min_le_left (a * c / (2 * b + c)) (c / 2))
    (sq_nonneg ‖N y‖)
  have h12 := mul_le_mul_of_nonneg_right (min_le_right (a * c / (2 * b + c)) (c / 2))
    (sq_nonneg ‖z‖)
  linarith [hc z hz']

/-- **Stability from above.** -/
theorem mimeticForm_le {b c : ℝ} (hb : ∀ x, ⟪S.symm (T x), T x⟫ ≤ b * ‖x‖ ^ 2)
    (hc : ∀ x, s x x ≤ c * ‖x‖ ^ 2) (x : F) : mimeticForm S T s x x ≤ (b + c) * ‖x‖ ^ 2 := by
  rw [mimeticForm_apply, add_mul]
  exact add_le_add (hb x) (hc x)

/-- The scaled orthogonal projector, the stabilization of common use. -/
noncomputable def projStabilization [FiniteDimensional ℝ X] (N : X →ₗ[ℝ] F) (γ : ℝ) :
    LinearMap.BilinForm ℝ F :=
  γ • (innerₗ F).compl₁₂ LinearMap.id
    (LinearMap.id - (LinearMap.range N).starProjection.toLinearMap)

/-- Its properties. -/
theorem projStabilization_spec [FiniteDimensional ℝ X] (N : X →ₗ[ℝ] F) {γ : ℝ} (hγ : 0 ≤ γ) :
    (∀ x x', projStabilization N γ x x' = projStabilization N γ x' x) ∧
      (∀ y x, projStabilization N γ (N y) x = 0) ∧
      (∀ x, projStabilization N γ x x ≤ γ * ‖x‖ ^ 2) ∧
      ∀ z, (∀ y, ⟪N y, z⟫ = 0) → projStabilization N γ z z = γ * ‖z‖ ^ 2 := by
  set P := (LinearMap.range N).starProjection with hP
  have happ : ∀ x x', projStabilization N γ x x' = γ * (⟪x, x'⟫ - ⟪x, P x'⟫) := fun x x' => by
    rw [← inner_sub_right]
    rfl
  have hsymm : ∀ x x', ⟪x, P x'⟫ = ⟪x', P x⟫ := fun x x' => (real_inner_comm _ _).trans
    ((LinearMap.range N).inner_starProjection_left_eq_right x' x)
  refine ⟨fun x x' => ?_, fun y x => ?_, fun x => ?_, fun z hz => ?_⟩
  · rw [happ, happ, hsymm, real_inner_comm]
  · rw [happ, hsymm, Submodule.starProjection_eq_self_iff.2 (LinearMap.mem_range_self N y),
      real_inner_comm, sub_self, mul_zero]
  · rw [happ, real_inner_self_eq_norm_sq]
    have : 0 ≤ ⟪x, P x⟫ := by
      rw [real_inner_comm]
      exact (LinearMap.range N).re_inner_starProjection_nonneg x
    gcongr
    linarith
  · have : P z = 0 := (Submodule.starProjection_apply_eq_zero_iff _).2 <| by
      rintro _ ⟨y, rfl⟩
      exact hz y
    rw [happ, this, inner_zero_right, sub_zero, real_inner_self_eq_norm_sq]

/-! ### The diffusion problem on a cell -/

section Cell

variable {φ : Type*} [Fintype φ] {K : X ≃ₗ[ℝ] X} {n r : φ → X} {A : φ → ℝ} {v km kp ρ g : ℝ}

/-- The unknowns of the constant flux `K y`, for the unit normals `n f`. -/
noncomputable def cellNormal (K : X ≃ₗ[ℝ] X) (n : φ → X) : X →ₗ[ℝ] EuclideanSpace ℝ φ :=
  (WithLp.linearEquiv 2 ℝ (φ → ℝ)).symm.toLinearMap ∘ₗ
    LinearMap.pi fun f => innerₗ X (n f) ∘ₗ K.toLinearMap

/-- The first moment of the unknowns, for faces of area `A f` and centroids at `r f` from that of
the cell. -/
noncomputable def cellMoment (A : φ → ℝ) (r : φ → X) : EuclideanSpace ℝ φ →ₗ[ℝ] X :=
  ∑ f, (LinearMap.toSpanSingleton ℝ X (A f • r f)) ∘ₗ (EuclideanSpace.proj f).toLinearMap

omit [Fintype φ] in
theorem cellNormal_apply (y : X) (f : φ) : cellNormal K n y f = ⟪n f, K y⟫ := rfl

theorem cellMoment_apply (x : EuclideanSpace ℝ φ) :
    cellMoment A r x = ∑ f, (x f * A f) • r f := by
  simp [cellMoment, LinearMap.sum_apply, smul_smul]

/-- The identity of the divergence theorem gives the matrix of the consistency condition. -/
theorem cellMoment_cellNormal (hgeo : ∀ y, ∑ f, (A f * ⟪n f, y⟫) • r f = v • y) (y : X) :
    cellMoment A r (cellNormal K n y) = v • K y := by
  rw [cellMoment_apply, ← hgeo]
  exact Finset.sum_congr rfl fun f _ => by rw [cellNormal_apply, mul_comm]

/-- The lower stability constant of a cell, divided by its volume. -/
noncomputable def cellStab (m km kp ρ g : ℝ) : ℝ :=
  min (g / (m * kp * (2 * ρ ^ 2 * m / km + g))) (g / 2)

theorem cellStab_pos {m : ℝ} (hm : 0 < m) (hkm : 0 < km) (hkp : 0 < kp) (hg : 0 < g) :
    0 < cellStab m km kp ρ g := by
  refine lt_min ?_ (by positivity)
  have : 0 ≤ 2 * ρ ^ 2 * m / km := by positivity
  positivity

/-- **Stability on a cell** of volume `v` with `m` faces: the constants depend on `m`, on the shape
`ρ`, with `|f| ‖x_f - x_P‖ ≤ ρ |P|`, and on the bounds `km`, `kp` of the tensor, not on the size of
the cell. The stabilization is the orthogonal projector scaled by `g v`. -/
theorem mimeticCell_stable [FiniteDimensional ℝ X] [Nonempty φ] (hv : 0 < v)
    (hK : ∀ y z, ⟪K y, z⟫ = ⟪y, K z⟫) (hkm : 0 < km) (hKm : ∀ y, km * ‖y‖ ^ 2 ≤ ⟪K y, y⟫)
    (hkp : 0 < kp) (hKp : ∀ y, ‖K y‖ ^ 2 ≤ kp * ⟪K y, y⟫) (hn : ∀ f, ‖n f‖ ≤ 1) (hρ : 0 < ρ)
    (hr : ∀ f, |A f| * ‖r f‖ ≤ ρ * v) (hgeo : ∀ y, ∑ f, (A f * ⟪n f, y⟫) • r f = v • y)
    (hg : 0 < g) (x : EuclideanSpace ℝ φ) :
    let B := mimeticForm (K.trans (LinearEquiv.smulOfNeZero ℝ X v hv.ne')) (cellMoment A r)
      (projStabilization (cellNormal K n) (g * v))
    cellStab (Fintype.card φ) km kp ρ g * v * ‖x‖ ^ 2 ≤ B x x ∧
      B x x ≤ (ρ ^ 2 * Fintype.card φ / km + g) * v * ‖x‖ ^ 2 := by
  intro B
  set S := K.trans (LinearEquiv.smulOfNeZero ℝ X v hv.ne') with hSdef
  set m : ℝ := ((Fintype.card φ : ℕ) : ℝ) with hm
  have hm0 : 0 < m := by rw [hm]; exact_mod_cast Fintype.card_pos
  have hS : ∀ y, S y = v • K y := fun _ => rfl
  have hTN : ∀ y, cellMoment A r (cellNormal K n y) = S y := cellMoment_cellNormal hgeo
  obtain ⟨h1, h2, h3, h4⟩ := projStabilization_spec (cellNormal K n) (by positivity : 0 ≤ g * v)
  -- the consistent part, from below on the constants
  have ha : ∀ y, v / (m * kp) * ‖cellNormal K n y‖ ^ 2 ≤ ⟪S y, y⟫ := fun y => by
    have h5 : ‖cellNormal K n y‖ ^ 2 ≤ m * (kp * ⟪K y, y⟫) := by
      rw [EuclideanSpace.norm_sq_eq, hm, ← nsmul_eq_mul, ← Finset.card_univ]
      refine Finset.sum_le_card_nsmul _ _ _ fun f _ => ?_
      refine le_trans ?_ (hKp y)
      rw [cellNormal_apply]
      gcongr
      refine (norm_inner_le_norm _ _).trans ?_
      exact mul_le_of_le_one_left (norm_nonneg _) (hn f)
    rw [hS, real_inner_smul_left, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  -- and from above
  have hb : ∀ x, ⟪S.symm (cellMoment A r x), cellMoment A r x⟫ ≤
      ρ ^ 2 * m / km * v * ‖x‖ ^ 2 := fun x => by
    set w := S.symm (cellMoment A r x) with hw
    have hw' : cellMoment A r x = v • K w := by rw [← hS, hw, S.apply_symm_apply]
    have h5 : ‖cellMoment A r x‖ ≤ ρ * v * ∑ f, ‖x f‖ := by
      rw [cellMoment_apply, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun f _ => ?_)
      calc ‖(x f * A f) • r f‖ = |A f| * ‖r f‖ * ‖x f‖ := by
            rw [norm_smul, norm_mul, Real.norm_eq_abs (A f)]
            ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hr f) (norm_nonneg _)
    have h6 : (∑ f, ‖x f‖) ^ 2 ≤ m * ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, hm, ← Finset.card_univ]
      exact sq_sum_le_card_mul_sum_sq
    have h7 : ‖cellMoment A r x‖ ^ 2 ≤ (ρ * v) ^ 2 * (m * ‖x‖ ^ 2) := by
      calc ‖cellMoment A r x‖ ^ 2 ≤ (ρ * v * ∑ f, ‖x f‖) ^ 2 := by gcongr
        _ = (ρ * v) ^ 2 * (∑ f, ‖x f‖) ^ 2 := by ring
        _ ≤ _ := by gcongr
    -- `km ‖w‖ ≤ ‖K w‖`, hence the energy is at most `‖T x‖² / (km v)`
    have h8 : ⟪w, cellMoment A r x⟫ * (km * v) ≤ ‖cellMoment A r x‖ ^ 2 := by
      have h9 : ⟪w, cellMoment A r x⟫ = v * ⟪K w, w⟫ := by
        rw [hw', real_inner_smul_right, real_inner_comm]
      have h10 : ‖cellMoment A r x‖ ^ 2 = v ^ 2 * ‖K w‖ ^ 2 := by
        rw [hw', norm_smul, mul_pow, Real.norm_of_nonneg hv.le]
      have h11 : km * ⟪K w, w⟫ ≤ ‖K w‖ ^ 2 := by
        have h12 : ⟪K w, w⟫ ≤ ‖K w‖ * ‖w‖ := real_inner_le_norm _ _
        have h13 : km * ‖w‖ ≤ ‖K w‖ :=
          mul_le_of_mul_sq_le (norm_nonneg _) (norm_nonneg _) ((hKm w).trans h12)
        nlinarith [norm_nonneg (K w), norm_nonneg w]
      rw [h9, h10]
      nlinarith [mul_le_mul_of_nonneg_left h11 (sq_nonneg v)]
    rw [← mul_le_mul_iff_left₀ (by positivity : 0 < km * v)]
    refine (h8.trans h7).trans (le_of_eq ?_)
    field_simp
  constructor
  · have h5 := le_mimeticForm (S := S) (a := v / (m * kp)) (b := ρ ^ 2 * m / km * v) (c := g * v)
      (fun y z => by rw [hS, hS, real_inner_smul_left, real_inner_smul_right, hK])
      (fun y => by
        rw [hS, real_inner_smul_left]
        exact mul_nonneg hv.le ((by positivity : 0 ≤ km * ‖y‖ ^ 2).trans (hKm y)))
      hTN h2 h1 (by positivity) (by positivity) ha hb (fun z hz => (h4 z hz).ge) x
    refine le_trans (le_of_eq ?_) h5
    congr 1
    rw [cellStab, min_mul_of_nonneg _ _ hv.le]
    congr 1
    · field_simp
    · ring
  · refine (mimeticForm_le hb h3 x).trans (le_of_eq ?_)
    ring

/-- **Diagonal inner products**: they are consistent if and only if the vector from the centroid of
the cell to that of each face is parallel to `K n`. This is the orthogonality that the two-point
flux approximation needs. -/
theorem diagonal_consistent_iff (hK : ∀ y z, ⟪K y, z⟫ = ⟪y, K z⟫) (w : φ → ℝ) :
    (∀ y x, ∑ f, w f * cellNormal K n y f * x f = ⟪y, cellMoment A r x⟫) ↔
      ∀ f, w f • K (n f) = A f • r f := by
  classical
  have key : ∀ y x, ∑ f, w f * cellNormal K n y f * x f - ⟪y, cellMoment A r x⟫ =
      ∑ f, x f * ⟪y, w f • K (n f) - A f • r f⟫ := fun y x => by
    rw [cellMoment_apply, inner_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [cellNormal_apply, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, ← hK, real_inner_comm]
    ring
  refine ⟨fun h f => ?_, fun h y x => ?_⟩
  · have h1 := key (w f • K (n f) - A f • r f) (EuclideanSpace.single f 1)
    rw [h, sub_self, Finset.sum_eq_single f (fun i _ hi => by simp [hi]) (by simp)] at h1
    simpa [sub_eq_zero] using h1.symm
  · rw [← sub_eq_zero, key]
    exact Finset.sum_eq_zero fun f _ => by rw [h, sub_self, inner_zero_right, mul_zero]

end Cell

/-- **Mass matrices are mimetic**: if the fields `ℓ x` have the unknowns `x`, contain the constant
fluxes and have mean value given by the first moments, their `L²` product is consistent. -/
theorem lifting_consistent [CompleteSpace X] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {K : X ≃ₗ[ℝ] X} {ℓ : F → Ω → X} (hN : ∀ y, ∀ᵐ ω ∂μ, ℓ (N y) ω = K y)
    (hℓ : ∀ x, Integrable (ℓ x) μ) (hT : ∀ x, ∫ ω, ℓ x ω ∂μ = T x) (y : X) (x : F) :
    ∫ ω, ⟪K.symm (ℓ (N y) ω), ℓ x ω⟫ ∂μ = ⟪y, T x⟫ := by
  rw [← hT, ← integral_inner (hℓ x)]
  refine integral_congr_ae ?_
  filter_upwards [hN y] with ω hω
  rw [hω, K.symm_apply_apply]

end NumericalAnalysis
