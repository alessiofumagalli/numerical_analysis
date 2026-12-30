/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import Mathlib
public import NumericalAnalysis.LinearAlgebra.Conditioning

/-!
# Perturbation of eigenvalues
-/

@[expose] public section

namespace NumericalAnalysis

/-- Bauer-Fike. `X` diagonalizes `A` with eigenvalues `d`; every eigenvalue `μ` of `A + E` is within
`cond X * ‖E‖` of some `d i`. Coordinates carry the maximum norm. -/
theorem bauer_fike {𝕜 V ι : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup V]
    [NormedSpace 𝕜 V] [Fintype ι] (A E : V →L[𝕜] V) (X : (ι → 𝕜) ≃L[𝕜] V) (d : ι → 𝕜)
    (hX : ∀ w, A (X w) = X (d * w)) {μ : 𝕜} {v : V} (hv : v ≠ 0) (hμ : (A + E) v = μ • v) :
    ∃ i, ‖d i - μ‖ ≤ cond X * ‖E‖ := by
  obtain ⟨w, rfl⟩ := X.surjective v
  have hw : w ≠ 0 := fun h => hv (by rw [h, map_zero])
  have : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hw (Subsingleton.elim _ _)
  -- `(d - μ) w = - X⁻¹ E X w`
  have h1 : d * w - μ • w = -X.symm (E (X w)) := by
    apply X.injective
    have h : X (d * w) + E (X w) = μ • X w := by rw [← hX]; simpa using hμ
    rw [map_sub, map_smul, map_neg, X.apply_symm_apply, ← h]
    abel
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖w i‖
  have hwi : ‖w‖ = ‖w i‖ :=
    le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr hi) (norm_le_pi_norm w i)
  refine ⟨i, le_of_mul_le_mul_right ?_ (norm_pos_iff.mpr hw)⟩
  calc ‖d i - μ‖ * ‖w‖ = ‖(d * w - μ • w) i‖ := by
        rw [hwi, ← norm_mul]
        simp [sub_mul]
    _ ≤ ‖X.symm (E (X w))‖ := by
        rw [h1, Pi.neg_apply, norm_neg]
        exact norm_le_pi_norm _ i
    _ ≤ ‖(X.symm : V →L[𝕜] ι → 𝕜)‖ * (‖E‖ * (‖(X : (ι → 𝕜) →L[𝕜] V)‖ * ‖w‖)) := by
        refine ((X.symm : V →L[𝕜] ι → 𝕜).le_opNorm _).trans ?_
        gcongr
        refine (E.le_opNorm _).trans ?_
        gcongr
        exact (X : (ι → 𝕜) →L[𝕜] V).le_opNorm w
    _ = cond X * ‖E‖ * ‖w‖ := by unfold cond; ring

/-- A posteriori bound for symmetric operators: the residual of an approximate eigenpair `(μ, x)`
controls the distance of `μ` from the spectrum, constant `1`. -/
theorem exists_eigenvalue_abs_sub_mul_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {n : ℕ} {A : H →ₗ[ℝ] H} (hA : A.IsSymmetric)
    (hn : Module.finrank ℝ H = n) (μ : ℝ) {x : H} (hx : x ≠ 0) :
    ∃ i, |hA.eigenvalues hn i - μ| * ‖x‖ ≤ ‖A x - μ • x‖ := by
  let b := hA.eigenvectorBasis hn
  have : Nonempty (Fin n) := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hx (b.toBasis.ext_elem fun i => h.elim i)
  obtain ⟨i, hi⟩ := Finite.exists_min fun i => |hA.eigenvalues hn i - μ|
  refine ⟨i, abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2⟩
  rw [mul_pow, ← b.repr.norm_map x, ← b.repr.norm_map (A x - μ • x), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have h : b.repr (A x - μ • x) j = (hA.eigenvalues hn j - μ) * b.repr x j := by
    simp [b, hA.eigenvectorBasis_apply_self_apply hn, sub_mul]
  rw [h, norm_mul, mul_pow, Real.norm_eq_abs (_ - μ)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hi j) 2) (by positivity)

end NumericalAnalysis
