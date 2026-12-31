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
