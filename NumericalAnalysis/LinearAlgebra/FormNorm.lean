/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import Mathlib

/-!
# The seminorm of a positive semidefinite bilinear form

`formNorm B v = B (v, v) ^ (1 / 2)`, for a symmetric positive semidefinite form on a real vector
space without topology.

## Main results

* `abs_le_formNorm_mul`, `formNorm_add_le`: Cauchy-Schwarz and triangle inequalities.
* `galerkin_pythagoras`, `galerkin_energy_le`: best approximation in energy of a Galerkin method
  with a residual, for instance a consistency error. Without residual it is Céa's lemma.
* `existsUnique_of_pos`: a form positive on a finite-dimensional subspace gives a solvable problem.
-/

@[expose] public section

namespace NumericalAnalysis

variable {W : Type*} [AddCommGroup W] [Module ℝ W] {B : LinearMap.BilinForm ℝ W}

/-- The seminorm of a positive semidefinite form. -/
noncomputable def formNorm (B : LinearMap.BilinForm ℝ W) (v : W) : ℝ := √(B v v)

theorem formNorm_nonneg (v : W) : 0 ≤ formNorm B v := Real.sqrt_nonneg _

theorem formNorm_sq {v : W} (h : 0 ≤ B v v) : formNorm B v ^ 2 = B v v := Real.sq_sqrt h

theorem formNorm_sub_comm (v w : W) : formNorm B (v - w) = formNorm B (w - v) := by
  rw [formNorm, formNorm, ← neg_sub w v, LinearMap.BilinForm.neg_left,
    LinearMap.BilinForm.neg_right, neg_neg]

theorem abs_le_formNorm_mul (hs : B.IsSymm) (hp : ∀ v, 0 ≤ B v v) (v w : W) :
    |B v w| ≤ formNorm B v * formNorm B w := by
  rw [formNorm, formNorm, ← Real.sqrt_mul (hp v)]
  exact Real.abs_le_sqrt (B.apply_sq_le_of_symm hp ⟨hs.eq⟩ v w)

theorem formNorm_add_le (hs : B.IsSymm) (hp : ∀ v, 0 ≤ B v v) (v w : W) :
    formNorm B (v + w) ≤ formNorm B v + formNorm B w := by
  have h1 := (le_abs_self _).trans (abs_le_formNorm_mul hs hp v w)
  have h2 : B w v = B v w := hs.eq w v
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (formNorm_nonneg v) (formNorm_nonneg w), ?_⟩
  rw [add_sq, formNorm_sq (hp v), formNorm_sq (hp w)]
  rw [LinearMap.BilinForm.add_left, LinearMap.BilinForm.add_right,
    LinearMap.BilinForm.add_right, h2]
  linarith

theorem formNorm_sub_le (hs : B.IsSymm) (hp : ∀ v, 0 ≤ B v v) (u v w : W) :
    formNorm B (u - w) ≤ formNorm B (u - v) + formNorm B (v - w) := by
  rw [← sub_add_sub_cancel u v w]
  exact formNorm_add_le hs hp _ _

/-- The energy of the error of `w`, with the one of `uh` and the residual `B (u - uh, uh - w)`. -/
theorem galerkin_pythagoras (hs : B.IsSymm) (u w uh : W) : B (u - w) (u - w) =
    B (u - uh) (u - uh) + 2 * B (u - uh) (uh - w) + B (uh - w) (uh - w) := by
  have h1 : B (uh - w) (u - uh) = B (u - uh) (uh - w) := hs.eq _ _
  rw [← sub_add_sub_cancel u uh w, LinearMap.BilinForm.add_left, LinearMap.BilinForm.add_right,
    LinearMap.BilinForm.add_right, h1]
  ring

/-- **Best approximation in energy with a residual**: if `|B (u - uh, uh - w)| ≤ s |uh - w|`, the
error of `uh` is the one of `w` with the addition of `s`, in the sense of the squares. -/
theorem galerkin_energy_le (hs : B.IsSymm) (hp : ∀ v, 0 ≤ B v v) {u w uh : W} {s : ℝ} (hs0 : 0 ≤ s)
    (h : |B (u - uh) (uh - w)| ≤ s * formNorm B (uh - w)) :
    B (u - uh) (u - uh) ≤ B (u - w) (u - w) + s ^ 2 ∧
      formNorm B (uh - w) ≤ formNorm B (u - w) + s := by
  have h1 := galerkin_pythagoras hs u w uh
  have h2 := neg_le_of_abs_le h
  have h3 := formNorm_sq (hp (uh - w))
  refine ⟨by nlinarith [sq_nonneg (formNorm B (uh - w) - s)], ?_⟩
  rcases (formNorm_nonneg (B := B) (uh - w)).eq_or_lt with h4 | h4
  · rw [← h4]
    exact add_nonneg (formNorm_nonneg _) hs0
  · refine le_of_mul_le_mul_right ?_ h4
    have h5 := (le_abs_self _).trans (abs_le_formNorm_mul hs hp (u - w) (uh - w))
    have h6 : B (u - w) (uh - w) = B (u - uh) (uh - w) + B (uh - w) (uh - w) := by
      rw [← LinearMap.BilinForm.add_left, sub_add_sub_cancel]
    linarith

/-- A form that is positive on a subspace of finite dimension gives a uniquely solvable problem. -/
theorem existsUnique_of_pos (Vh : Submodule ℝ W) [FiniteDimensional ℝ Vh]
    (h : ∀ v ∈ Vh, B v v ≤ 0 → v = 0) (l : Module.Dual ℝ Vh) :
    ∃! u : Vh, ∀ v : Vh, B u v = l v := by
  let A : Vh →ₗ[ℝ] Module.Dual ℝ Vh := B.restrict Vh
  have hinj : Function.Injective A := (injective_iff_map_eq_zero A).mpr fun u hu =>
    Subtype.ext (h u u.property (LinearMap.congr_fun hu u).le)
  obtain ⟨u, hu⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).mp hinj l
  exact ⟨u, fun v => LinearMap.congr_fun hu v, fun w hw =>
    hinj ((LinearMap.ext hw : A w = l).trans hu.symm)⟩

end NumericalAnalysis
