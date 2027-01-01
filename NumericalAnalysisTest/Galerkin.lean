/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Variational.AubinNitsche
public import NumericalAnalysis.Variational.Babuska
public import NumericalAnalysis.Variational.Cea
public import NumericalAnalysis.Variational.HeatGalerkin
public import NumericalAnalysis.Variational.InfSup
public import NumericalAnalysis.Variational.InteriorPenalty
public import NumericalAnalysis.Variational.LaxMilgram
public import NumericalAnalysis.Variational.Strang
public import NumericalAnalysis.Variational.VirtualElement
public import NumericalAnalysisTest.Tensors

/-!
# Galerkin's method with numbers

The space is the plane and the discrete space is the first axis: every solution can be written by
hand.
-/

@[expose] public section

open scoped InnerProductSpace

namespace NumericalAnalysis.Test

/-- The bilinear form `⟪A u, v⟫` of an operator. -/
noncomputable def bil (A : Plane →L[ℝ] Plane) : Plane →L[ℝ] Plane →L[ℝ] ℝ := (innerSL ℝ).comp A

@[simp] theorem bil_apply (A : Plane →L[ℝ] Plane) (u v : Plane) : bil A u v = ⟪A u, v⟫_ℝ := rfl

theorem norm_bil (A : Plane →L[ℝ] Plane) : ‖bil A‖ = ‖A‖ := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun u => ?_)
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u => ?_)
  · exact (innerSL_apply_norm ℝ (A u)).trans_le (A.le_opNorm u)
  · exact (innerSL_apply_norm ℝ (A u)).symm.trans_le ((bil A).le_opNorm u)

/-- The first axis. -/
def axis : Submodule ℝ Plane where
  carrier := {x | x 1 = 0}
  add_mem' ha hb := by simp_all
  zero_mem' := by simp
  smul_mem' c x hx := by simp_all

@[simp] theorem mem_axis {x : Plane} : x ∈ axis ↔ x 1 = 0 := Iff.rfl

theorem inner_mat (a b c d : ℝ) (u v : Plane) :
    ⟪mat a b c d u, v⟫_ℝ = (a * u 0 + b * u 1) * v 0 + (c * u 0 + d * u 1) * v 1 := inner_plane _ _

/-! ### The lemma of Céa -/

/-- The matrix `2 1; 1 2` is coercive with constant one, and its norm is three. -/
theorem full_coercive (v : Plane) : 1 * ‖v‖ ^ 2 ≤ bil (mat 2 1 1 2) v v := by
  rw [bil_apply, inner_mat, norm_sq_plane]
  nlinarith [sq_nonneg (v 0 + v 1)]

theorem norm_full_le : ‖bil (mat 2 1 1 2)‖ ≤ 3 := by
  rw [norm_bil]
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v =>
    abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, norm_sq_plane, norm_sq_plane]
  simp
  nlinarith [sq_nonneg (v 0 - v 1)]

/-- **The Galerkin solution for the solution `(0, 1)`** is `(1 / 2, 0)`, not the best approximation
`(0, 0)`; the error is in the bound of Céa. -/
theorem cea_numbers : ‖(!₂[0, 1] - !₂[1 / 2, 0] : Plane)‖ ≤
      ‖bil (mat 2 1 1 2)‖ / 1 * ‖(!₂[0, 1] - 0 : Plane)‖ ∧
    ‖(!₂[0, 1] - !₂[1 / 2, 0] : Plane)‖ ^ 2 = 5 / 4 ∧ ‖(!₂[0, 1] - 0 : Plane)‖ = 1 := by
  refine ⟨cea (bil (mat 2 1 1 2)) (bil (mat 2 1 1 2) !₂[0, 1]) axis one_pos full_coercive
    (fun _ => rfl) (by simp) (fun v hv => ?_) 0 axis.zero_mem, ?_, ?_⟩
  · have h1 : v 1 = 0 := hv
    rw [bil_apply, bil_apply, inner_mat, inner_mat, h1]
    simp
  · rw [norm_sq_plane]
    norm_num
  · rw [norm_plane]
    simp

/-- **For a symmetric form the Galerkin solution is the best one in the energy**: with the numbers
`3 / 2` and `2`. -/
theorem cea_symmetric_numbers :
    bil (mat 2 1 1 2) (!₂[0, 1] - !₂[1 / 2, 0]) (!₂[0, 1] - !₂[1 / 2, 0]) ≤
      bil (mat 2 1 1 2) (!₂[0, 1] - 0) (!₂[0, 1] - 0) ∧
    bil (mat 2 1 1 2) (!₂[0, 1] - !₂[1 / 2, 0]) (!₂[0, 1] - !₂[1 / 2, 0]) = 3 / 2 ∧
    bil (mat 2 1 1 2) (!₂[0, 1] - 0) (!₂[0, 1] - 0) = 2 := by
  refine ⟨(cea_symmetric (bil (mat 2 1 1 2)) (bil (mat 2 1 1 2) !₂[0, 1]) axis one_pos
    (fun v w => ?_) full_coercive (fun _ => rfl) (by simp) (fun v hv => ?_) 0 axis.zero_mem).1,
    ?_, ?_⟩
  · rw [bil_apply, bil_apply, inner_mat, inner_mat]
    ring
  · have h1 : v 1 = 0 := hv
    rw [bil_apply, bil_apply, inner_mat, inner_mat, h1]
    simp
  · rw [bil_apply, inner_mat]
    norm_num
  · rw [bil_apply, inner_mat]
    norm_num

/-- **The constant of Céa is attained when it is one**: for the identity the Galerkin solution is
the orthogonal projection. -/
theorem cea_projection (u : Plane) {v : Plane} (hv : v ∈ axis) :
    ‖u - !₂[u 0, 0]‖ ≤ ‖u - v‖ := by
  have hid (v : Plane) : bil (diag 1 1) v v = ‖v‖ ^ 2 := by
    rw [bil_apply, inner_plane, norm_sq_plane, diag_zero, diag_one]
    ring
  have h := cea (bil (diag 1 1)) (bil (diag 1 1) u) axis (uh := !₂[u 0, 0]) one_pos
    (fun v => by rw [hid, one_mul]) (fun _ => rfl) (by simp) (fun w hw => by
      have h1 : w 1 = 0 := hw
      rw [bil_apply, bil_apply, inner_plane, inner_plane, h1]
      simp) v hv
  refine h.trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
  rw [div_one, norm_bil, norm_diag zero_le_one le_rfl]

/-- The Galerkin problem with the same numbers has only that solution. -/
theorem galerkin_unique {w : Plane} (hw : w ∈ axis)
    (h : ∀ v ∈ axis, bil (mat 2 1 1 2) w v = bil (mat 2 1 1 2) !₂[0, 1] v) :
    w = !₂[1 / 2, 0] := by
  obtain ⟨uh, -, -, -, hu⟩ := galerkin_exists_unique (bil (mat 2 1 1 2))
    (bil (mat 2 1 1 2) !₂[0, 1]) axis one_pos fun v _ => full_coercive v
  rw [hu w hw h, hu !₂[1 / 2, 0] (by simp) fun v hv => ?_]
  have h1 : v 1 = 0 := hv
  rw [bil_apply, bil_apply, inner_mat, inner_mat, h1]
  simp

/-- **Lax-Milgram for a matrix that is not symmetric**: the solution for the datum `(1, 0)` is
`(1 / 2, 1 / 2)`. -/
theorem lax_milgram_rotation {u : Plane} (h : ∀ v, bil (mat 1 1 (-1) 1) u v = v 0) :
    u = !₂[1 / 2, 1 / 2] := by
  obtain ⟨w, -, -, hw⟩ := lax_milgram (bil (mat 1 1 (-1) 1)) (EuclideanSpace.proj 0) one_pos
    fun v => by
      rw [bil_apply, inner_mat, norm_sq_plane]
      exact le_of_eq (by ring)
  rw [hw u h, hw !₂[1 / 2, 1 / 2] fun v => ?_]
  rw [bil_apply, inner_mat]
  simp
  ring

/-- **Without coercivity the problem can have no solution.** -/
theorem no_lax_milgram : ¬ ∃ u : Plane, ∀ v, bil (diag 1 0) u v = v 1 := by
  rintro ⟨u, h⟩
  have h1 := h !₂[0, 1]
  rw [bil_apply, inner_plane, diag_zero, diag_one] at h1
  simp at h1

/-! ### The duality argument of Aubin and Nitsche -/

/-- The estimate with the weaker norm `|ε x₁|`, for the projection on the axis: the two sides are
equal. -/
theorem aubin_nitsche_diag {ε : ℝ} (hε : 0 ≤ ε) :
    ‖diag 1 ε !₂[0, 1]‖ ≤ ‖bil (diag 1 1)‖ * ε * ‖(!₂[0, 1] : Plane)‖ ∧
    ‖diag 1 ε !₂[0, 1]‖ = ε := by
  have hn : ‖diag 1 ε !₂[0, 1]‖ = ε := by
    rw [norm_plane, diag_zero, diag_one]
    simp [Real.sqrt_sq hε]
  refine ⟨?_, hn⟩
  have h := aubin_nitsche (bil (diag 1 1)) (diag 1 ε) axis (u := !₂[0, 1]) (uh := 0)
    (z := !₂[0, ε ^ 2]) (zh := 0) hε (fun v hv => by
      have h1 : v 1 = 0 := hv
      rw [bil_apply, inner_plane, diag_zero, diag_one, h1]
      simp) (fun v => by
      rw [bil_apply, inner_plane, inner_plane]
      simp
      ring) axis.zero_mem (by
      rw [sub_zero, sub_zero, hn, norm_plane, ← sq]
      simp [Real.sqrt_sq (sq_nonneg ε)])
  simpa using h

/-- With a shear in the form, for the error `(-1 / 2, 1)` of the Galerkin solution and the first
component as output: the dual solution is in the discrete space up to `1 / 3`. -/
theorem aubin_nitsche_output : ‖bil (mat 2 1 1 2)‖ * (2 / 3) * ‖(!₂[-1 / 2, 1] : Plane)‖ ≥
    1 / 2 := by
  have h := aubin_nitsche (bil (mat 2 1 1 2)) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) axis
    (u := !₂[0, 1]) (uh := !₂[1 / 2, 0]) (z := !₂[-1 / 3, 1 / 6]) (zh := !₂[-1 / 3, 0])
    (ε := 2 / 3) (by norm_num) (fun v hv => by
      have h1 : v 1 = 0 := hv
      rw [bil_apply, inner_mat, h1]
      norm_num) (fun v => by
      rw [bil_apply, inner_mat]
      norm_num
      ring) (by simp) (by
      rw [norm_plane]
      norm_num [abs_of_pos])
  refine ge_iff_le.2 (le_of_eq_of_le ?_ (h.trans_eq ?_))
  · norm_num [abs_of_pos]
  · congr 2
    ext i
    fin_cases i <;> norm_num

/-! ### Inf-sup conditions -/

/-- **Babuska's theorem for a rotation**, which is not coercive: every problem is solvable with
constant one. -/
theorem babuska_rotation (f : Plane →L[ℝ] ℝ) : ∃ u, (∀ w, bil (mat 0 (-1) 1 0) u w = f w) ∧
    ‖u‖ ≤ ‖f‖ / 1 ∧ ∀ v, (∀ w, bil (mat 0 (-1) 1 0) v w = f w) → v = u := by
  refine (babuska_iff (bil (mat 0 (-1) 1 0)) one_pos).2 ⟨fun v => ?_, fun w h => ?_⟩ f
  · rw [one_mul, show ‖bil (mat 0 (-1) 1 0) v‖ = ‖mat 0 (-1) 1 0 v‖ from innerSL_apply_norm ℝ _,
      norm_plane, norm_plane]
    refine le_of_eq (congrArg _ ?_)
    simp
    ring
  · have h0 := h !₂[0, 1]
    have h1 := h !₂[1, 0]
    rw [bil_apply, inner_mat] at h0 h1
    apply ext_plane
    · simpa using h0
    · simpa using h1

/-- **The constant of the inf-sup condition of a diagonal matrix** is at most the smallest entry. -/
theorem babuska_diag {β : ℝ} (hβ : 0 < β) (h : ∀ f : Plane →L[ℝ] ℝ, ∃ u,
    (∀ w, bil (diag 3 2) u w = f w) ∧ ‖u‖ ≤ ‖f‖ / β ∧
      ∀ v, (∀ w, bil (diag 3 2) v w = f w) → v = u) : β ≤ 2 := by
  have h1 := ((babuska_iff _ hβ).1 h).1 !₂[0, 1]
  rw [show ‖bil (diag 3 2) !₂[0, 1]‖ = ‖diag 3 2 !₂[0, 1]‖ from innerSL_apply_norm ℝ _,
    norm_plane, norm_plane, diag_zero, diag_one] at h1
  norm_num at h1
  exact h1

/-- The norm of a functional on the axis. -/
theorem norm_on_axis (x : Plane) : |x 0| ≤ ‖((innerSL ℝ) x).comp axis.subtypeL‖ := by
  have h := (((innerSL ℝ) x).comp axis.subtypeL).le_opNorm ⟨!₂[1, 0], by simp⟩
  have h1 : ‖(⟨!₂[1, 0], by simp⟩ : axis)‖ = 1 := by
    change ‖(!₂[1, 0] : Plane)‖ = 1
    rw [norm_plane]
    simp
  have h2 : (((innerSL ℝ) x).comp axis.subtypeL) ⟨!₂[1, 0], by simp⟩ = x 0 := by
    change ⟪x, !₂[1, 0]⟫_ℝ = _
    rw [inner_plane]
    simp
  rwa [h1, h2, mul_one] at h

theorem norm_of_mem_axis {x : Plane} (hx : x ∈ axis) : ‖x‖ = |x 0| := by
  have h1 : x 1 = 0 := hx
  rw [norm_plane, h1]
  simp [Real.sqrt_sq_eq_abs]

theorem axis_ne_bot : axis ≠ ⊥ := fun h => by
  have h1 : (!₂[1, 0] : Plane) ∈ axis := by simp
  rw [h, Submodule.mem_bot] at h1
  simpa using congrArg (fun x : Plane => x 0) h1

/-- **The error without coercivity**: the form `1 2; 2 -1` has the inf-sup constant one on the axis.
For the solution `(0, 1)` the discrete solution is `(2, 0)`. -/
theorem quasi_optimal_indefinite :
    ‖(!₂[0, 1] - !₂[2, 0] : Plane)‖ ≤ ‖bil (mat 1 2 2 (-1))‖ / 1 * ‖(!₂[0, 1] - 0 : Plane)‖ ∧
    ‖(!₂[0, 1] - !₂[2, 0] : Plane)‖ ≤
      (1 + ‖bil (mat 1 2 2 (-1))‖ / 1) * ‖(!₂[0, 1] - 0 : Plane)‖ ∧
    ‖(!₂[0, 1] - !₂[2, 0] : Plane)‖ = √5 := by
  have h1 (v : Plane) (hv : v ∈ axis) :
      1 * ‖v‖ ≤ ‖(bil (mat 1 2 2 (-1)) v).comp axis.subtypeL‖ := by
    refine le_of_eq_of_le ?_ (norm_on_axis (mat 1 2 2 (-1) v))
    have h1 : v 1 = 0 := hv
    rw [norm_of_mem_axis hv, mat_zero, h1]
    simp
  have h2 (w : Plane) (hw : w ∈ axis) :
      bil (mat 1 2 2 (-1)) (!₂[0, 1] - !₂[2, 0]) w = 0 := by
    have h1 : w 1 = 0 := hw
    rw [bil_apply, inner_mat, h1]
    norm_num
  refine ⟨quasi_optimal_of_inner _ axis axis axis_ne_bot one_pos h1 (by simp) h2 axis.zero_mem,
    quasi_optimal _ axis axis one_pos h1 (by simp) h2 0 axis.zero_mem, ?_⟩
  rw [norm_plane]
  norm_num

/-- For the identity the discrete solution is the projection, with the better constant `1` and with
the constant `2`. -/
theorem quasi_optimal_id (u : Plane) {v : Plane} (hv : v ∈ axis) :
    ‖u - !₂[u 0, 0]‖ ≤ 1 / 1 * ‖u - v‖ ∧ ‖u - !₂[u 0, 0]‖ ≤ (1 + 1 / 1) * ‖u - v‖ := by
  have h0 : ‖bil (diag 1 1)‖ = 1 := by
    rw [norm_bil, norm_diag zero_le_one le_rfl]
  have h1 (v : Plane) (hv : v ∈ axis) : 1 * ‖v‖ ≤ ‖(bil (diag 1 1) v).comp axis.subtypeL‖ := by
    refine le_of_eq_of_le ?_ (norm_on_axis (diag 1 1 v))
    rw [norm_of_mem_axis hv, diag_zero, one_mul, one_mul]
  have h2 (w : Plane) (hw : w ∈ axis) : bil (diag 1 1) (u - !₂[u 0, 0]) w = 0 := by
    have h1 : w 1 = 0 := hw
    rw [bil_apply, inner_plane, diag_zero, diag_one, h1]
    simp
  have h3 := quasi_optimal_of_inner _ axis axis axis_ne_bot one_pos h1 (by simp) h2 hv
  have h4 := quasi_optimal _ axis axis one_pos h1 (by simp) h2 v hv
  rw [h0] at h3 h4
  exact ⟨h3, h4⟩

/-- A family of spaces with the same constant, and a form for which the constant goes to zero. -/
theorem uniformInfSup_axis : UniformInfSup (bil (diag 1 1)) (fun _ : ℕ => axis) fun _ => axis := by
  refine ⟨1, one_pos, fun _ q hq => ?_⟩
  have h : (bil (diag 1 1)).flip q = innerSL ℝ q := by
    ext v
    change ⟪diag 1 1 v, q⟫_ℝ = ⟪q, v⟫_ℝ
    rw [inner_plane, inner_plane, diag_zero, diag_one]
    ring
  rw [h, one_mul, norm_of_mem_axis hq]
  exact norm_on_axis q

theorem not_uniformInfSup_zero :
    ¬ UniformInfSup (0 : Plane →L[ℝ] Plane →L[ℝ] ℝ) (fun _ : ℕ => axis) fun _ => axis := by
  rintro ⟨β, hβ, h⟩
  have h1 := h 0 !₂[1, 0] (by simp)
  have h2 : ‖(!₂[1, 0] : Plane)‖ = 1 := by
    rw [norm_plane]
    simp
  have h3 : ((0 : Plane →L[ℝ] Plane →L[ℝ] ℝ).flip !₂[1, 0]).comp axis.subtypeL = 0 := rfl
  rw [h2, h3, norm_zero, mul_one] at h1
  exact absurd h1 (not_le.2 hβ)

/-! ### Strang's lemmas -/

/-- The form of a number on the axis. -/
noncomputable def axisForm (c : ℝ) : axis →L[ℝ] axis →L[ℝ] ℝ := c • innerSL ℝ

theorem axisForm_apply (c : ℝ) (u v : axis) :
    axisForm c u v = c * ((u : Plane) 0 * (v : Plane) 0) := by
  change c * ⟪(u : Plane), (v : Plane)⟫_ℝ = _
  rw [inner_plane, mem_axis.1 u.property, zero_mul, add_zero]

theorem norm_axisForm {c : ℝ} (hc : 0 ≤ c) (v : axis) : ‖axisForm c v‖ = c * ‖v‖ := by
  change ‖c • innerSL ℝ v‖ = _
  rw [norm_smul, innerSL_apply_norm, Real.norm_of_nonneg hc]

/-- **A form with an error** `2 (1 + δ)` in place of `2`, for the problem whose discrete solution is
`(1 / 2, 0)`: the distance from the exact solution is bounded by the best approximation and by the
error of the form. -/
theorem strang_first_numbers {δ : ℝ} (hδ : 0 ≤ δ) :
    ‖(!₂[0, 1] - !₂[1 / (2 * (1 + δ)), 0] : Plane)‖ ≤
      (1 + ‖bil (mat 2 1 1 2)‖ / 2) * ‖(!₂[0, 1] - 0 : Plane)‖ := by
  have h := strang_first (Vh := axis) (a := bil (mat 2 1 1 2)) (ah := axisForm (2 * (1 + δ)))
    (f := bil (mat 2 1 1 2) !₂[0, 1]) (u := !₂[0, 1]) (γ := 2)
    (lh := (bil (mat 2 1 1 2) !₂[0, 1]).comp axis.subtypeL)
    (uh := ⟨!₂[1 / (2 * (1 + δ)), 0], by simp⟩) two_pos (fun v => by
      rw [norm_axisForm (by positivity)]
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg v)) (fun _ _ => rfl) (by
      ext v
      rw [axisForm_apply]
      change _ = ⟪mat 2 1 1 2 !₂[0, 1], (v : Plane)⟫_ℝ
      rw [inner_mat, mem_axis.1 v.property]
      simp
      field_simp) 0
  simpa using h

/-- With an error in the datum: the solution moves by `δ / 2`. -/
theorem strang_first_datum (δ : ℝ) : ‖(!₂[1, 0] - !₂[1 + δ / 2, 0] : Plane)‖ = |δ| / 2 ∧
    ‖(!₂[1, 0] - !₂[1 + δ / 2, 0] : Plane)‖ ≤
      ‖δ • (innerSL ℝ !₂[1, 0]).comp axis.subtypeL‖ / 2 := by
  refine ⟨?_, ?_⟩
  · rw [norm_plane]
    simp [Real.sqrt_sq_eq_abs, abs_div]
  have h := strang_first (Vh := axis) (a := bil (diag 2 2)) (ah := axisForm 2)
    (f := bil (diag 2 2) !₂[1, 0]) (u := !₂[1, 0]) (γ := 2)
    (lh := (bil (diag 2 2) !₂[1, 0]).comp axis.subtypeL +
      δ • (innerSL ℝ !₂[1, 0]).comp axis.subtypeL)
    (uh := ⟨!₂[1 + δ / 2, 0], by simp⟩) two_pos (fun v => (norm_axisForm zero_le_two v).ge)
    (fun _ _ => rfl) (by
      ext v
      rw [axisForm_apply]
      change _ = ⟪diag 2 2 !₂[1, 0], (v : Plane)⟫_ℝ + δ * ⟪!₂[1, 0], (v : Plane)⟫_ℝ
      rw [inner_plane, inner_plane, diag_zero, diag_one, mem_axis.1 v.property]
      simp
      ring) ⟨!₂[1, 0], by simp⟩
  have h1 : (bil (diag 2 2) !₂[1, 0]).comp axis.subtypeL - axisForm 2 ⟨!₂[1, 0], by simp⟩ = 0 := by
    ext v
    change ⟪diag 2 2 !₂[1, 0], (v : Plane)⟫_ℝ - axisForm 2 _ v = 0
    rw [axisForm_apply, inner_plane, diag_zero, diag_one, mem_axis.1 v.property]
    simp
  have h2 : bil (diag 2 2) !₂[1, 0] ∘SL axis.subtypeL -
      (bil (diag 2 2) !₂[1, 0] ∘SL axis.subtypeL + δ • innerSL ℝ !₂[1, 0] ∘SL axis.subtypeL) =
      -(δ • innerSL ℝ !₂[1, 0] ∘SL axis.subtypeL) := by abel
  simpa only [h1, h2, sub_self, norm_zero, mul_zero, zero_add, norm_neg] using h

end NumericalAnalysis.Test
