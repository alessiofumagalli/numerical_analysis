/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FiniteDifference.Mimetic
public import NumericalAnalysis.LinearAlgebra.MimeticInnerProduct
public import NumericalAnalysisTest.Tensors

/-!
# Mimetic finite differences with numbers

The cells are an interval and a square. In one dimension the whole scheme can be solved by hand,
with the mass matrix of Raviart and Thomas and with the diagonal one.
-/

@[expose] public section

open Finset MeasureTheory
open scoped InnerProductSpace

namespace NumericalAnalysis.Test

/-- The bilinear form of a matrix of order two. -/
noncomputable def matForm (a b c d : ℝ) : LinearMap.BilinForm ℝ Plane :=
  (innerₗ Plane).compl₁₂ (mat a b c d).toLinearMap LinearMap.id

theorem matForm_apply (a b c d : ℝ) (x y : Plane) :
    matForm a b c d x y = (a * x 0 + b * x 1) * y 0 + (c * x 0 + d * x 1) * y 1 :=
  inner_plane _ _

/-! ### The cell `(0, 1)` -/

/-- The normal vectors of an interval. -/
def segNormal : Fin 2 → ℝ := ![-1, 1]

/-- The distances of the faces from the centre of the interval. -/
noncomputable def segArm : Fin 2 → ℝ := ![-(1 / 2), 1 / 2]

theorem segNormal_apply (y : ℝ) :
    cellNormal (LinearEquiv.refl ℝ ℝ) segNormal y = !₂[-y, y] := by
  ext f
  rw [cellNormal_apply]
  fin_cases f <;> simp [segNormal]

theorem segMoment_apply (x : Plane) : cellMoment (fun _ => 1) segArm x = (x 1 - x 0) / 2 := by
  rw [cellMoment_apply, Fin.sum_univ_two]
  simp [segArm]
  ring

theorem seg_geo (y : ℝ) : ∑ f, ((fun _ : Fin 2 => (1 : ℝ)) f * ⟪segNormal f, y⟫_ℝ) • segArm f =
    (1 : ℝ) • y := by
  simp [segNormal, segArm, Fin.sum_univ_two]
  ring

theorem segMoment_normal (y : ℝ) :
    cellMoment (fun _ => 1) segArm (cellNormal (LinearEquiv.refl ℝ ℝ) segNormal y) =
      LinearEquiv.refl ℝ ℝ y := by
  simpa using cellMoment_cellNormal (K := LinearEquiv.refl ℝ ℝ) seg_geo y

theorem inner_refl_symm (t : ℝ) : ⟪(LinearEquiv.refl ℝ ℝ).symm t, t⟫_ℝ = t ^ 2 := by
  change ⟪t, t⟫_ℝ = _
  rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

/-- **The mass matrix of Raviart and Thomas is mimetic**, with the stabilization
`(x₀ + x₁)² / 12`. -/
theorem rt_mimetic : ∃ s : LinearMap.BilinForm ℝ Plane, (∀ x, s x x = (x 0 + x 1) ^ 2 / 12) ∧
    matForm (1 / 3) (-1 / 6) (-1 / 6) (1 / 3) =
      mimeticForm (LinearEquiv.refl ℝ ℝ) (cellMoment (fun _ => 1) segArm) s := by
  obtain ⟨s, -, -, -, hs⟩ := exists_eq_mimeticForm
    (B := matForm (1 / 3) (-1 / 6) (-1 / 6) (1 / 3)) (S := LinearEquiv.refl ℝ ℝ)
    (T := cellMoment (fun _ => 1) segArm) (N := cellNormal (LinearEquiv.refl ℝ ℝ) segNormal)
    (fun x y => by rw [matForm_apply, matForm_apply]; ring)
    (fun x => by rw [matForm_apply]; nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0 + x 1)])
    segMoment_normal fun y x => by
      rw [matForm_apply, segMoment_apply, segNormal_apply]
      simp
      ring
  refine ⟨s, fun x => ?_, hs⟩
  have h := congrArg (fun B => B x x) hs
  simp only [matForm_apply, mimeticForm_apply, segMoment_apply] at h
  rw [inner_refl_symm] at h
  linarith

/-- **The diagonal matrix `1 / 2` is mimetic too**, with the stabilization `(x₀ + x₁)² / 4`, three
times larger. -/
theorem diagonal_mimetic : ∃ s : LinearMap.BilinForm ℝ Plane, (∀ x, s x x = (x 0 + x 1) ^ 2 / 4) ∧
    matForm (1 / 2) 0 0 (1 / 2) =
      mimeticForm (LinearEquiv.refl ℝ ℝ) (cellMoment (fun _ => 1) segArm) s := by
  obtain ⟨s, -, -, -, hs⟩ := exists_eq_mimeticForm
    (B := matForm (1 / 2) 0 0 (1 / 2)) (S := LinearEquiv.refl ℝ ℝ)
    (T := cellMoment (fun _ => 1) segArm) (N := cellNormal (LinearEquiv.refl ℝ ℝ) segNormal)
    (fun x y => by rw [matForm_apply, matForm_apply]; ring)
    (fun x => by rw [matForm_apply]; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)])
    segMoment_normal fun y x => by
      rw [matForm_apply, segMoment_apply, segNormal_apply]
      simp
      ring
  refine ⟨s, fun x => ?_, hs⟩
  have h := congrArg (fun B => B x x) hs
  simp only [matForm_apply, mimeticForm_apply, segMoment_apply] at h
  rw [inner_refl_symm] at h
  linarith

/-- **A matrix without consistency**: the identity gives twice the right value for a constant
field. -/
theorem not_consistent : matForm 1 0 0 1 (cellNormal (LinearEquiv.refl ℝ ℝ) segNormal 1)
    (cellNormal (LinearEquiv.refl ℝ ℝ) segNormal 1) = 2 *
      ⟪(1 : ℝ), cellMoment (fun _ => 1) segArm
        (cellNormal (LinearEquiv.refl ℝ ℝ) segNormal 1)⟫_ℝ := by
  rw [segMoment_normal, matForm_apply, segNormal_apply]
  norm_num

/-- **The projection of the interval**: what remains is the mean of the two values. -/
theorem segStab (γ : ℝ) (hγ : 0 ≤ γ) (x : Plane) :
    projStabilization (cellNormal (LinearEquiv.refl ℝ ℝ) segNormal) γ x x =
      γ * (x 0 + x 1) ^ 2 / 2 := by
  obtain ⟨h1, h2, -, h4⟩ := projStabilization_spec
    (cellNormal (LinearEquiv.refl ℝ ℝ) segNormal) hγ
  set z : Plane := !₂[(x 0 + x 1) / 2, (x 0 + x 1) / 2] with hz
  have hx : x = cellNormal (LinearEquiv.refl ℝ ℝ) segNormal ((x 1 - x 0) / 2) + z := by
    rw [segNormal_apply]
    apply ext_plane <;> simp [hz] <;> ring
  have h5 := h4 z fun y => by
    rw [segNormal_apply, inner_plane]
    simp [hz]
  have h6 (y : ℝ) : projStabilization (cellNormal (LinearEquiv.refl ℝ ℝ) segNormal) γ
      (cellNormal (LinearEquiv.refl ℝ ℝ) segNormal y + z)
      (cellNormal (LinearEquiv.refl ℝ ℝ) segNormal y + z) = γ * ‖z‖ ^ 2 := by
    rw [LinearMap.map_add₂, h2, zero_add, map_add, h1 z, h2, zero_add, h5]
  have h7 := h6 ((x 1 - x 0) / 2)
  rw [← hx, norm_sq_plane] at h7
  rw [h7]
  simp [hz]
  ring

theorem cellStab_numbers :
    cellStab 2 1 1 (1 / 2) 1 = 1 / 4 ∧ cellStab 4 1 4 (1 / 2) 1 = 1 / 48 := by
  norm_num [cellStab]

/-- **The bounds for the interval**: the eigenvalues of the form are `1 / 2` and `1`, the constants
of the theorem are `1 / 4` and `3 / 2`. -/
theorem seg_stable (x : Plane) :
    mimeticForm ((LinearEquiv.refl ℝ ℝ).trans (LinearEquiv.smulOfNeZero ℝ ℝ 1 one_ne_zero))
        (cellMoment (fun _ => 1) segArm)
        (projStabilization (cellNormal (LinearEquiv.refl ℝ ℝ) segNormal) (1 * 1)) x x =
      (x 1 - x 0) ^ 2 / 4 + (x 0 + x 1) ^ 2 / 2 ∧
    1 / 4 * ‖x‖ ^ 2 ≤ (x 1 - x 0) ^ 2 / 4 + (x 0 + x 1) ^ 2 / 2 ∧
      (x 1 - x 0) ^ 2 / 4 + (x 0 + x 1) ^ 2 / 2 ≤ 3 / 2 * ‖x‖ ^ 2 := by
  have h := mimeticCell_stable (K := LinearEquiv.refl ℝ ℝ) (n := segNormal) (r := segArm)
    (A := fun _ => 1) (v := 1) (km := 1) (kp := 1) (ρ := 1 / 2) (g := 1) one_pos (fun _ _ => rfl)
    one_pos (fun y => by simp [sq]) one_pos (fun y => by simp [sq])
    (fun f => by fin_cases f <;> simp [segNormal]) (by norm_num)
    (fun f => by fin_cases f <;> norm_num [segArm]) seg_geo one_pos x
  have h1 : mimeticForm
      ((LinearEquiv.refl ℝ ℝ).trans (LinearEquiv.smulOfNeZero ℝ ℝ 1 one_ne_zero))
      (cellMoment (fun _ => 1) segArm)
      (projStabilization (cellNormal (LinearEquiv.refl ℝ ℝ) segNormal) (1 * 1)) x x =
      (x 1 - x 0) ^ 2 / 4 + (x 0 + x 1) ^ 2 / 2 := by
    have h2 : ((LinearEquiv.refl ℝ ℝ).trans (LinearEquiv.smulOfNeZero ℝ ℝ 1 one_ne_zero)) =
      LinearEquiv.refl ℝ ℝ := by ext; simp
    rw [mimeticForm_apply, segStab _ (by norm_num), h2, segMoment_apply, inner_refl_symm]
    ring
  have h3 := cellStab_numbers.1
  simp only [Fintype.card_fin, Nat.cast_ofNat, h1, h3] at h
  exact ⟨h1, h.1.trans' (by linarith), h.2.trans (by linarith)⟩

/-- The constant of stability is positive for every shape and every bound of the tensor, and it
decreases when the cell has more faces. -/
theorem cellStab_faces : 0 < cellStab 6 1 1 1 1 ∧ cellStab 6 1 1 1 1 < cellStab 4 1 1 1 1 :=
  ⟨cellStab_pos (by norm_num) one_pos one_pos one_pos, by norm_num [cellStab]⟩

theorem cellStab_tensor {k : ℝ} (hk : 0 < k) : 0 < cellStab 4 k k 1 1 :=
  cellStab_pos (by norm_num) hk hk one_pos

/-! ### The square -/

/-- A matrix as a linear equivalence, from the two matrices. -/
noncomputable def matEquiv {a b c d a' b' c' d' : ℝ}
    (h : ∀ x, mat a b c d (mat a' b' c' d' x) = x) (h' : ∀ x, mat a' b' c' d' (mat a b c d x) = x) :
    Plane ≃ₗ[ℝ] Plane :=
  LinearEquiv.ofLinearMap (mat a b c d).toLinearMap (mat a' b' c' d').toLinearMap
    (LinearMap.ext h) (LinearMap.ext h')

/-- The tensor with entries `1` and `4` on the diagonal. -/
noncomputable def tensorDiag : Plane ≃ₗ[ℝ] Plane :=
  matEquiv (a := 1) (b := 0) (c := 0) (d := 4) (a' := 1) (b' := 0) (c' := 0) (d' := 1 / 4)
    (fun x => by apply ext_plane <;> simp) fun x => by apply ext_plane <;> simp

/-- The full tensor with entries `2`, `1`, `1`, `2`. -/
noncomputable def tensorFull : Plane ≃ₗ[ℝ] Plane :=
  matEquiv (a := 2) (b := 1) (c := 1) (d := 2) (a' := 2 / 3) (b' := -1 / 3) (c' := -1 / 3)
    (d' := 2 / 3) (fun x => by apply ext_plane <;> simp <;> ring)
    fun x => by apply ext_plane <;> simp <;> ring

/-- The normal vectors of a square. -/
noncomputable def sqNormal : Fin 4 → Plane :=
  ![!₂[-1, 0], !₂[1, 0], !₂[0, -1], !₂[0, 1]]

/-- The distances of the faces from the centre of the square. -/
noncomputable def sqArm : Fin 4 → Plane := fun f => (1 / 2 : ℝ) • sqNormal f

theorem sq_geo (y : Plane) :
    ∑ f, ((fun _ : Fin 4 => (1 : ℝ)) f * ⟪sqNormal f, y⟫_ℝ) • sqArm f = (1 : ℝ) • y := by
  apply ext_plane <;> simp [sqArm, sqNormal, Fin.sum_univ_four, inner_plane] <;> ring

theorem norm_sqNormal (f : Fin 4) : ‖sqNormal f‖ = 1 := by
  rw [norm_plane]
  fin_cases f <;> simp [sqNormal]

/-- **The bounds for the square with an anisotropic tensor**: the ratio of the constants depends
only on the number of faces and on the tensor. -/
theorem sq_stable (x : EuclideanSpace ℝ (Fin 4)) :
    let B := mimeticForm (tensorDiag.trans (LinearEquiv.smulOfNeZero ℝ Plane 1 one_ne_zero))
      (cellMoment (fun _ => 1) sqArm) (projStabilization (cellNormal tensorDiag sqNormal) (1 * 1))
    1 / 48 * ‖x‖ ^ 2 ≤ B x x ∧ B x x ≤ 2 * ‖x‖ ^ 2 := by
  have hK (y : Plane) : tensorDiag y = !₂[y 0, 4 * y 1] := by
    apply ext_plane <;> simp [tensorDiag, matEquiv]
  have h := mimeticCell_stable (K := tensorDiag) (n := sqNormal) (r := sqArm)
    (A := fun _ => 1) (v := 1) (km := 1) (kp := 4) (ρ := 1 / 2) (g := 1) one_pos
    (fun y z => by rw [hK, hK, inner_plane, inner_plane]; simp; ring) one_pos
    (fun y => by
      rw [hK, norm_sq_plane, inner_plane]
      simp
      nlinarith [sq_nonneg (y 1)]) four_pos
    (fun y => by
      rw [hK, norm_sq_plane, inner_plane]
      simp
      nlinarith [sq_nonneg (y 0)])
    (fun f => (norm_sqNormal f).le) (by norm_num)
    (fun f => by rw [sqArm, norm_smul, norm_sqNormal]; norm_num) sq_geo one_pos x
  have h3 := cellStab_numbers.2
  intro B
  simp only [Fintype.card_fin, Nat.cast_ofNat, h3] at h
  exact ⟨h.1.trans' (by linarith), h.2.trans (by linarith)⟩

/-- The stabilization of the square for a flow that enters and goes out with the same intensity from
each pair of opposite faces is zero; the sum of two opposite fluxes is penalized. -/
theorem sqStab {γ : ℝ} (hγ : 0 ≤ γ) :
    projStabilization (cellNormal tensorDiag sqNormal) γ !₂[1, 1, 0, 0] !₂[1, 1, 0, 0] =
      2 * γ := by
  rw [(projStabilization_spec _ hγ).2.2.2 _ fun y => ?_, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_four]
  · norm_num
    ring
  · rw [PiLp.inner_apply, Fin.sum_univ_four]
    simp only [cellNormal_apply]
    simp [sqNormal, inner_plane]

/-- **The diagonal weights of the interval** are `1 / 2`, and only these. -/
theorem seg_diagonal (w : Fin 2 → ℝ) :
    (∀ (y : ℝ) (x : Plane), ∑ f, w f * cellNormal (LinearEquiv.refl ℝ ℝ) segNormal y f * x f =
      ⟪y, cellMoment (fun _ => 1) segArm x⟫_ℝ) ↔ w 0 = 1 / 2 ∧ w 1 = 1 / 2 := by
  rw [diagonal_consistent_iff fun _ _ => rfl, Fin.forall_fin_two]
  simp [segNormal, segArm]

/-- **With a full tensor no diagonal matrix is consistent on a square**: the two-point flux
approximation is wrong, also on a grid of squares. -/
theorem sq_no_diagonal (w : Fin 4 → ℝ) :
    ¬ ∀ y x, ∑ f, w f * cellNormal tensorFull sqNormal y f * x f =
      ⟪y, cellMoment (fun _ => 1) sqArm x⟫_ℝ := by
  have hK (y : Plane) : tensorFull y = !₂[2 * y 0 + y 1, y 0 + 2 * y 1] := by
    apply ext_plane <;> simp [tensorFull, matEquiv]
  rw [diagonal_consistent_iff fun y z => by rw [hK, hK, inner_plane, inner_plane]; simp; ring]
  intro h
  have h0 := congrArg (fun z : Plane => z 0) (h 1)
  have h1 := congrArg (fun z : Plane => z 1) (h 1)
  simp [hK, sqNormal, sqArm] at h0 h1
  simp [h1] at h0

/-! ### The scheme on two cells of the line -/

/-- The faces of two cells of the line. -/
def lineFace : ∀ P : Fin 2, (fun _ : Fin 2 => Fin 2) P → Fin 3 := ![![0, 1], ![1, 2]]

/-- The normal vector goes out from the right and comes in from the left. -/
def lineSign : ∀ P : Fin 2, (fun _ : Fin 2 => Fin 2) P → ℝ := fun _ => ![-1, 1]

theorem localFlux_line (G : Fin 3 → ℝ) : localFlux lineFace lineSign G 0 = !₂[-G 0, G 1] ∧
    localFlux lineFace lineSign G 1 = !₂[-G 1, G 2] := by
  constructor <;> ext f <;> rw [localFlux_apply] <;> fin_cases f <;> simp [lineFace, lineSign]

theorem cellFlux_line (G : Fin 3 → ℝ) :
    cellFlux lineFace lineSign (fun _ => 1) G = ![G 1 - G 0, G 2 - G 1] := by
  ext P
  rw [cellFlux_apply, Fin.sum_univ_two]
  fin_cases P
  · simp [localFlux_line, neg_add_eq_sub]
  · simp [localFlux_line, neg_add_eq_sub]

/-- The form of the scheme for a symmetric matrix with equal entries on the diagonal. -/
theorem brokenForm_line (a b : ℝ) (F G : Fin 3 → ℝ) :
    brokenForm (fun _ : Fin 2 => matForm a b b a) (localFlux lineFace lineSign F)
      (localFlux lineFace lineSign G) = a * (F 0 * G 0 + 2 * (F 1 * G 1) + F 2 * G 2) -
        b * (F 0 * G 1 + F 1 * G 0 + F 1 * G 2 + F 2 * G 1) := by
  rw [brokenForm_apply, Fin.sum_univ_two, (localFlux_line F).1, (localFlux_line F).2,
    (localFlux_line G).1, (localFlux_line G).2, matForm_apply, matForm_apply]
  simp
  ring

/-- The matrix of Raviart and Thomas in each cell. -/
noncomputable abbrev rtLine : Fin 2 → LinearMap.BilinForm ℝ Plane :=
  fun _ => matForm (1 / 3) (-1 / 6) (-1 / 6) (1 / 3)

/-- The diagonal matrix in each cell. -/
noncomputable abbrev diagLine : Fin 2 → LinearMap.BilinForm ℝ Plane :=
  fun _ => matForm (1 / 2) 0 0 (1 / 2)

theorem fluxNorm_rt (G : Fin 3 → ℝ) : fluxNorm rtLine lineFace lineSign G =
    √((G 0 ^ 2 + 2 * G 1 ^ 2 + G 2 ^ 2 + G 0 * G 1 + G 1 * G 2) / 3) := by
  rw [fluxNorm, formNorm, brokenForm_line]
  congr 1
  ring

theorem fluxNorm_diag (G : Fin 3 → ℝ) : fluxNorm diagLine lineFace lineSign G =
    √((G 0 ^ 2 + 2 * G 1 ^ 2 + G 2 ^ 2) / 2) := by
  rw [fluxNorm, formNorm, brokenForm_line]
  congr 1
  ring

/-- **The scheme of Raviart and Thomas** for `-u'' = 1` in `(0, 2)`: the fluxes are exact and the
pressures are the exact means `1 / 3`. -/
theorem rt_solution : IsMimeticSolution rtLine lineFace lineSign (fun _ => 1) 0 (fun _ => 1)
    ![-1, 0, 1] ![1 / 3, 1 / 3] := by
  refine ⟨fun G => ?_, ?_⟩
  · rw [brokenForm_line, zero_mul G, cellFlux_line, map_zero, Fin.sum_univ_two, Fin.sum_univ_two]
    simp
    ring
  · rw [cellFlux_line]
    ext P
    fin_cases P <;> simp

/-- With the diagonal matrix the fluxes are the same and the pressures are `1 / 2`. -/
theorem diag_solution : IsMimeticSolution diagLine lineFace lineSign (fun _ => 1) 0 (fun _ => 1)
    ![-1, 0, 1] ![1 / 2, 1 / 2] := by
  refine ⟨fun G => ?_, ?_⟩
  · rw [brokenForm_line, zero_mul G, cellFlux_line, map_zero, Fin.sum_univ_two, Fin.sum_univ_two]
    simp
    ring
  · rw [cellFlux_line]
    ext P
    fin_cases P <;> simp

theorem rt_bounds (x : Plane) : 1 / 6 * ‖x‖ ^ 2 ≤ matForm (1 / 3) (-1 / 6) (-1 / 6) (1 / 3) x x ∧
    matForm (1 / 3) (-1 / 6) (-1 / 6) (1 / 3) x x ≤ 1 / 2 * ‖x‖ ^ 2 := by
  rw [matForm_apply, norm_sq_plane]
  constructor <;> nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0 + x 1)]

theorem diag_eq (x : Plane) : matForm (1 / 2) 0 0 (1 / 2) x x = 1 / 2 * ‖x‖ ^ 2 := by
  rw [matForm_apply, norm_sq_plane]
  ring

theorem line_faces (e : Fin 3) : ∃ P f, lineFace P f = e ∧ lineSign P f ≠ 0 := by
  fin_cases e
  exacts [⟨0, 0, rfl, by simp [lineSign]⟩, ⟨0, 1, rfl, by simp [lineSign]⟩,
    ⟨1, 1, rfl, by simp [lineSign]⟩]

theorem line_surjective : Function.Surjective (cellFlux lineFace lineSign fun _ => 1) :=
  fun q => ⟨![0, q 0, q 0 + q 1], by
    rw [cellFlux_line]
    ext P
    fin_cases P <;> simp⟩

theorem eq_zero_of_norm_le {c : ℝ} (hc : 0 < c) {x : Plane} (h : c * ‖x‖ ^ 2 ≤ 0) : x = 0 := by
  by_contra h0
  have := norm_pos_iff.2 h0
  exact absurd h (not_le.2 (by positivity))

theorem rt_unique {F : Fin 3 → ℝ} {p : Fin 2 → ℝ}
    (h : IsMimeticSolution rtLine lineFace lineSign (fun _ => 1) 0 (fun _ => 1) F p) :
    F = ![-1, 0, 1] ∧ p = ![1 / 3, 1 / 3] := by
  have h1 := (existsUnique_mimetic (B := rtLine) (face := lineFace) (σ := lineSign)
    (A := fun _ => 1) (fun _ x => (rt_bounds x).1.trans' (by positivity))
    (fun _ x hx => eq_zero_of_norm_le (by norm_num) ((rt_bounds x).1.trans_eq hx)) line_faces
    line_surjective 0 fun _ => 1).unique (y₁ := (F, p))
      (y₂ := (![-1, 0, 1], ![1 / 3, 1 / 3])) h rt_solution
  exact Prod.ext_iff.1 h1

/-- The scheme has a solution for every source and for every value at the two ends. -/
theorem diag_exists (g : Fin 3 → ℝ) (b : Fin 2 → ℝ) : ∃ (F : Fin 3 → ℝ) (p : Fin 2 → ℝ),
    IsMimeticSolution diagLine lineFace lineSign (fun _ => 1) g b F p := by
  obtain ⟨⟨F, p⟩, h, -⟩ := existsUnique_mimetic (B := diagLine) (face := lineFace)
    (σ := lineSign) (A := fun _ => 1) (fun _ x => (diag_eq x).ge.trans' (by positivity))
    (fun _ x hx => eq_zero_of_norm_le (by norm_num) ((diag_eq x).ge.trans_eq hx)) line_faces
    line_surjective g b
  exact ⟨F, p, h⟩

/-- **The diagonal matrix gives two-point fluxes**: the difference of the two pressures, and twice
the difference from the value at the boundary. -/
theorem diag_flux {g F : Fin 3 → ℝ} {b p : Fin 2 → ℝ}
    (h : IsMimeticSolution diagLine lineFace lineSign (fun _ => 1) g b F p) :
    F 1 = p 0 - p 1 ∧ F 0 = 2 * (g 0 - p 0) := by
  have h1 := diagonal_flux_eq (w := fun _ _ => 1 / 2)
    (fun _ x y => by rw [matForm_apply, Fin.sum_univ_two]; ring) h 1
  have h0 := diagonal_flux_eq (w := fun _ _ => 1 / 2)
    (fun _ x y => by rw [matForm_apply, Fin.sum_univ_two]; ring) h 0
  norm_num [lineFace, lineSign, Fin.sum_univ_two, sum_filter] at h0 h1
  constructor <;> linarith

theorem diag_flux_numbers : (∑ P : Fin 2, ∑ f with lineFace P f = 2,
    (1 / 2 : ℝ) * lineSign P f ^ 2) * 1 = 1 / 2 := by
  have h := diagonal_flux_eq (w := fun _ _ => 1 / 2)
    (fun _ x y => by rw [matForm_apply, Fin.sum_univ_two]; ring) diag_solution 2
  have h2 : (![-1, 0, 1] : Fin 3 → ℝ) 2 = 1 := rfl
  rw [h2] at h
  rw [h]
  norm_num [lineFace, lineSign, Fin.sum_univ_two, sum_filter]

/-- **The values of the datum at the interior faces have no effect.** -/
theorem line_datum (c : ℝ) (G : Fin 3 → ℝ) :
    ∑ P, cellFlux lineFace lineSign (fun _ => 1) (![0, c, 0] * G) P = 0 := by
  rw [sum_cellFlux_mul_eq (l := 0) fun e => ?_]
  · simp
  · fin_cases e <;> simp [lineFace, lineSign, Fin.sum_univ_two, sum_filter]

theorem line_datum_boundary (c : ℝ) (G : Fin 3 → ℝ) :
    ∑ P, cellFlux lineFace lineSign (fun _ => 1) (![1, c, 2] * G) P = 2 * G 2 - G 0 := by
  rw [sum_cellFlux_mul_eq (l := ![1, 0, 2]) fun e => ?_]
  · rw [cellFlux_line, Fin.sum_univ_two]
    simp
    ring
  · fin_cases e <;> simp [lineFace, lineSign, Fin.sum_univ_two, sum_filter]

/-! ### Errors -/

/-- A flux with given divergence, and its norm. -/
theorem line_lift {a b : ℝ} (ha : 0 ≤ a) (hb : |b| ≤ a) (ha1 : a ≤ 1 / 2) (q : Fin 2 → ℝ) :
    ∃ G, (∀ P, cellFlux lineFace lineSign (fun _ => 1) G P = 1 * q P) ∧
      1 / 2 * fluxNorm (fun _ => matForm a b b a) lineFace lineSign G ≤
        √(∑ P, 1 * q P ^ 2) := by
  refine ⟨![0, q 0, q 0 + q 1], fun P => ?_, Real.le_sqrt_of_sq_le ?_⟩
  · rw [cellFlux_line]
    fin_cases P <;> simp
  · obtain ⟨h1, h2⟩ := abs_le.1 hb
    rw [mul_pow, fluxNorm, formNorm_sq, brokenForm_line, Fin.sum_univ_two]
    · simp
      nlinarith [sq_nonneg (q 0), sq_nonneg (q 1), sq_nonneg (q 0 + q 1), sq_nonneg (q 0 - q 1),
        mul_nonneg ha (sq_nonneg (q 0)), mul_nonneg ha (sq_nonneg (q 1))]
    · rw [brokenForm_line]
      simp
      nlinarith [mul_nonneg (sub_nonneg.2 h2) (sq_nonneg (q 0 + (q 0 + q 1))),
        mul_nonneg (by linarith : 0 ≤ a + b) (sq_nonneg (q 0 - (q 0 + q 1))),
        mul_nonneg ha (sq_nonneg (q 0))]

/-- **With a consistent matrix and no residual the pressures are exact.** -/
theorem rt_pressure {F : Fin 3 → ℝ} {p : Fin 2 → ℝ}
    (h : IsMimeticSolution rtLine lineFace lineSign (fun _ => 1) 0 (fun _ => 1) F p) :
    ∑ P, 1 * (p P - (![1 / 3, 1 / 3] : Fin 2 → ℝ) P) ^ 2 = 0 := by
  have h1 := mimetic_pressure_error (v := fun _ => 1) (R := 0) (β := 1 / 2)
    (FI := ![-1, 0, 1]) (pI := ![1 / 3, 1 / 3]) le_rfl (by norm_num) (fun _ => one_pos)
    (fun _ x => (rt_bounds x).1.trans' (by positivity))
    (fun _ x y => by rw [matForm_apply, matForm_apply]; ring)
    (fun G => by
      have h2 := rt_solution.1 G
      rw [zero_mul, map_zero] at h2 ⊢
      rw [h2]
      simp)
    (line_lift (by norm_num) (by norm_num [abs_le]) (by norm_num)) h rt_solution.2
  have h0 : 0 ≤ ∑ P, 1 * (p P - (![1 / 3, 1 / 3] : Fin 2 → ℝ) P) ^ 2 :=
    sum_nonneg fun P _ => by positivity
  rw [mul_zero] at h1
  exact (Real.sqrt_eq_zero h0).1 (le_antisymm (by linarith) (Real.sqrt_nonneg _))

/-- **The residual of the diagonal scheme for the parabola** `x (2 - x) / 2`, with the values
`3 / 8` at the centres. -/
theorem diag_residual (G : Fin 3 → ℝ) :
    brokenForm diagLine (localFlux lineFace lineSign ![-1, 0, 1]) (localFlux lineFace lineSign G) -
      ∑ P, cellFlux lineFace lineSign (fun _ => 1) G P * (![3 / 8, 3 / 8] : Fin 2 → ℝ) P +
        ∑ P, cellFlux lineFace lineSign (fun _ => 1) (0 * G) P = (G 2 - G 0) / 8 := by
  rw [brokenForm_line, zero_mul G, cellFlux_line, map_zero, Fin.sum_univ_two, Fin.sum_univ_two]
  simp
  ring

/-- **The error of the pressures with the diagonal matrix**: `1 / 8` in each cell. -/
theorem diag_pressure : 1 / 2 * √(∑ P : Fin 2, 1 * ((![1 / 2, 1 / 2] : Fin 2 → ℝ) P -
    (![3 / 8, 3 / 8] : Fin 2 → ℝ) P) ^ 2) ≤ 2 * (1 / 4) := by
  refine mimetic_pressure_error (v := fun _ => 1) (R := 1 / 4) (β := 1 / 2)
    (FI := ![-1, 0, 1]) (by norm_num) (by norm_num) (fun _ => one_pos)
    (fun _ x => (diag_eq x).ge.trans' (by positivity))
    (fun _ x y => by rw [matForm_apply, matForm_apply]; ring)
    (fun G => ?_) (line_lift (by norm_num) (by norm_num) le_rfl) diag_solution diag_solution.2
  rw [diag_residual, fluxNorm_diag]
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  nlinarith [sq_nonneg (G 0 + G 2), sq_nonneg (G 1)]

/-- The defects of the parabola `x (2 - x) / 2`: for the fluxes `1 / 2`, for the values at the faces
`1 / 8`. -/
theorem parabola_defects (P f : Fin 2) :
    fluxDefect lineFace lineSign (fun _ => LinearEquiv.refl ℝ ℝ) (fun _ => segNormal)
      ![1 / 2, -(1 / 2)] ![-1, 0, 1] P f = 1 / 2 ∧
    traceDefect lineFace (fun _ => segArm) ![1 / 2, -(1 / 2)] ![0, 1 / 2, 0] ![3 / 8, 3 / 8] P f =
      -(1 / 8) := by
  rw [fluxDefect, PiLp.add_apply, localFlux_apply, segNormal_apply, traceDefect]
  fin_cases P <;> fin_cases f <;> norm_num [lineFace, lineSign, segArm]

/-- For the line `u = x` the defects are zero. -/
theorem line_defects (P f : Fin 2) :
    fluxDefect lineFace lineSign (fun _ => LinearEquiv.refl ℝ ℝ) (fun _ => segNormal)
      (fun _ => 1) (fun _ => -1) P f = 0 ∧
    traceDefect lineFace (fun _ => segArm) (fun _ => 1) ![0, 1, 2] ![1 / 2, 3 / 2] P f = 0 := by
  rw [fluxDefect, PiLp.add_apply, localFlux_apply, segNormal_apply, traceDefect]
  fin_cases P <;> fin_cases f <;> norm_num [lineFace, lineSign, segArm]

/-- **The bound of the residual for the parabola**, to be compared with its value
`(G₂ - G₀) / 8`. -/
theorem diag_rate (G : Fin 3 → ℝ) : |(G 2 - G 0) / 8 + (1 / 2 * G 1 - 1 / 2 * G 1)| ≤
    √(2 * 2) * (√(1 / 2) * (1 / 2) + 1 * (1 / 8) / √(1 / 2)) * 1 *
      fluxNorm diagLine lineFace lineSign G := by
  have h := mimetic_rate (B := diagLine) (face := lineFace) (σ := lineSign) (A := fun _ => 1)
    (K := fun _ => LinearEquiv.refl ℝ ℝ) (n := fun _ => segNormal) (r := fun _ => segArm)
    (v := fun _ => 1) (s := 1 / 2) (s' := 1 / 2) (FI := ![-1, 0, 1]) (l := ![0, 1 / 2, 0])
    (pI := ![3 / 8, 3 / 8]) (y := ![1 / 2, -(1 / 2)]) (d := 1 / 2) (e := 1 / 8) (h := 1) (m := 2)
    (ρ := 1) (ω := 2) (by norm_num) (by norm_num) (fun _ => one_pos) (fun _ => zero_le_one)
    zero_le_one (by norm_num) (by norm_num) zero_le_one (fun _ => by simp) (by simp)
    (fun _ x y => by rw [matForm_apply, matForm_apply]; ring)
    (fun _ x => by rw [diag_eq, mul_one]) (fun _ x => by rw [diag_eq, mul_one])
    (fun _ y x => by
      rw [matForm_apply, segMoment_apply, segNormal_apply]
      simp
      ring)
    (fun _ _ => by norm_num) (fun P f => by rw [(parabola_defects P f).1]; norm_num [abs_le])
    (fun P f => by rw [(parabola_defects P f).2]; norm_num [abs_le]) G
  refine h.trans_eq' (congrArg _ ?_)
  rw [brokenForm_line, cellFlux_line, cellFlux_line, Fin.sum_univ_two, Fin.sum_univ_two]
  simp
  ring

/-- **The scheme is exact for a line**: the residual is zero for every flux. -/
theorem rt_line (G : Fin 3 → ℝ) :
    brokenForm rtLine (localFlux lineFace lineSign fun _ => -1) (localFlux lineFace lineSign G) -
      ∑ P, cellFlux lineFace lineSign (fun _ => 1) G P * (![1 / 2, 3 / 2] : Fin 2 → ℝ) P +
        ∑ P, cellFlux lineFace lineSign (fun _ => 1) (![0, 1, 2] * G) P = 0 := by
  have h := mimetic_rate (B := rtLine) (face := lineFace) (σ := lineSign) (A := fun _ => 1)
    (K := fun _ => LinearEquiv.refl ℝ ℝ) (n := fun _ => segNormal) (r := fun _ => segArm)
    (v := fun _ => 1) (s := 1 / 6) (s' := 1 / 2) (FI := fun _ => -1) (l := ![0, 1, 2])
    (pI := ![1 / 2, 3 / 2]) (y := fun _ => 1) (d := 0) (e := 0) (h := 1) (m := 2)
    (ρ := 1) (ω := 2) (by norm_num) (by norm_num) (fun _ => one_pos) (fun _ => zero_le_one)
    zero_le_one le_rfl le_rfl zero_le_one (fun _ => by simp) (by simp)
    (fun _ x y => by rw [matForm_apply, matForm_apply]; ring)
    (fun _ x => by rw [mul_one]; exact (rt_bounds x).1)
    (fun _ x => by rw [mul_one]; exact (rt_bounds x).2)
    (fun _ y x => by
      rw [matForm_apply, segMoment_apply, segNormal_apply]
      simp
      ring)
    (fun _ _ => by norm_num) (fun P f => by rw [(line_defects P f).1]; simp)
    (fun P f => by rw [(line_defects P f).2]; simp) G
  simpa using h

/-! ### Consistency of the data -/

theorem hasGradientAt_sq (x : ℝ) : HasGradientAt (fun x : ℝ => x ^ 2) (2 * x) x :=
  ((hasDerivAt_pow 2 x).congr_deriv (by norm_num)).hasGradientAt'

/-- **The value of a parabola at a point**: the error `(a - b)²` is half of the bound. -/
theorem trace_dirac {a b h : ℝ} (hab : |a - b| ≤ h) : |a ^ 2 - b ^ 2 - 2 * b * (a - b)| ≤
    2 * h ^ 2 := by
  have hc : ∀ᵐ x ∂Measure.dirac a, x ∈ Metric.closedBall b h := by
    rw [ae_dirac_eq]
    simpa [Real.dist_eq] using hab
  have hd : ∀ᵐ x ∂Measure.dirac b, x ∈ Metric.closedBall b h := by
    rw [ae_dirac_eq]
    simpa using (abs_nonneg _).trans hab
  have h1 := abs_trace_consistency_le (μ := Measure.dirac a) (ν := Measure.dirac b)
    (u := fun x : ℝ => x ^ 2) (g := fun x => 2 * x) (T := Metric.closedBall b h) (x₀ := b)
    (x₁ := a) (L := 2) (h := h)
    ((convex_closedBall b h).starConvex (by simpa using (abs_nonneg _).trans hab))
    (fun x _ => hasGradientAt_sq x) (fun x _ => by rw [← mul_sub, norm_mul]; norm_num)
    zero_le_two (fun x hx => by simpa [Real.dist_eq] using hx) hc hd
    (integrable_dirac (by simp)) (integrable_dirac (by simp)) (integrable_dirac (by simp))
    (integrable_dirac (by simp)) (by simp) (by simp)
  simpa [mul_comm] using h1

/-- The uniform measure of the interval `(0, 1)`. -/
noncomputable abbrev unif : Measure ℝ := volume.restrict (Set.Icc 0 1)

instance : IsProbabilityMeasure unif := ⟨by simp [unif]⟩

theorem integral_unif (f : ℝ → ℝ) : ∫ x, f x ∂unif = ∫ x in (0)..1, f x := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]

theorem integrable_unif {f : ℝ → ℝ} (hf : Continuous f) : Integrable f unif :=
  hf.continuousOn.integrableOn_Icc

/-- **The mean value of a parabola in the cell and its value at a face**: the error is
`1 - 1 / 3 - 1 / 2 = 1 / 6`, the bound is `1 / 2`. -/
theorem trace_unif : |(1 : ℝ) - 1 / 3 - 1 / 2| ≤ 2 * (1 / 2) ^ 2 := by
  have h1 := abs_trace_consistency_le (μ := Measure.dirac 1) (ν := unif)
    (u := fun x : ℝ => x ^ 2) (g := fun x => 2 * x) (T := Set.Icc 0 1) (x₀ := 1 / 2)
    (x₁ := 1) (L := 2) (h := 1 / 2) ((convex_Icc 0 1).starConvex (by norm_num))
    (fun x _ => hasGradientAt_sq x) (fun x _ => by rw [← mul_sub, norm_mul]; norm_num)
    zero_le_two
    (fun x hx => by rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hx.1, hx.2])
    (by rw [ae_dirac_eq]; simp) (ae_restrict_mem measurableSet_Icc)
    (integrable_dirac (by simp)) (integrable_unif continuous_id) (integrable_dirac (by simp))
    (integrable_unif (by fun_prop)) (by simp) (by rw [integral_unif]; norm_num)
  have h2 : ∫ x, x ^ 2 ∂unif = 1 / 3 := by
    rw [integral_unif]
    norm_num
  rw [h2] at h1
  norm_num at h1 ⊢

/-- **The bound for the flux is attained**: the field `x` at a distance one from the centre. -/
theorem flux_dirac :
    |-(∫ x, ⟪(1 : ℝ), x⟫_ℝ ∂Measure.dirac (1 : ℝ)) + ⟪(1 : ℝ), (0 : ℝ)⟫_ℝ| ≤ 1 * 1 ∧
      |-(∫ x, ⟪(1 : ℝ), x⟫_ℝ ∂Measure.dirac (1 : ℝ)) + ⟪(1 : ℝ), (0 : ℝ)⟫_ℝ| = 1 * 1 :=
  ⟨abs_flux_consistency_le (q := fun x => x) (T := Set.Icc 0 1) (by simp) (fun x _ => by simp)
    zero_le_one (fun x hx => by simpa [abs_le] using ⟨by linarith [hx.1], hx.2⟩)
    (by rw [ae_dirac_eq]; simp) (integrable_dirac (by simp)), by simp⟩

/-- The mean flux of `x²`, with the value at the origin: `1 / 3 ≤ 1`. -/
theorem flux_unif : |-(1 / 3 : ℝ) + 0| ≤ 1 * 1 := by
  have h := abs_flux_consistency_le (μ := unif) (q := fun x => x ^ 2) (M := 1) (n := (1 : ℝ))
    (T := Set.Icc 0 1) (x₀ := 0) (h := 1) (by simp)
    (fun x hx => by
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, one_mul,
        norm_pow, Real.norm_eq_abs, abs_of_nonneg hx.1]
      nlinarith [hx.1, hx.2]) zero_le_one
    (fun x hx => by simpa [abs_le] using ⟨by linarith [hx.1], hx.2⟩)
    (ae_restrict_mem measurableSet_Icc) (integrable_unif (by fun_prop))
  have h2 : ∫ x, ⟪(1 : ℝ), x ^ 2⟫_ℝ ∂unif = 1 / 3 := by
    rw [integral_unif]
    norm_num
  rw [h2] at h
  simpa using h

end NumericalAnalysis.Test
