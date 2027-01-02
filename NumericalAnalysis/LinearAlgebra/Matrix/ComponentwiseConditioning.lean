/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.LinearAlgebra.Conditioning

/-!
# Perturbations of a linear system by components

The norm of the vectors is the maximum, the one of the matrices is the induced norm, and `|A|` is
the matrix of the absolute values.

## Main definitions

* `skeelCond`: the condition number of Bauer and Skeel, `‖ |A⁻¹| |A| ‖`.

## Main results

* `norm_sub_le_of_abs_le`: error of the solution for perturbations bounded by components.
* `norm_sub_le_skeelCond`: the case of small relative perturbations of each entry.
* `skeelCond_le`, `skeelCond_diagonal_mul`: it is at most the usual condition number, and it does
  not change if the equations are scaled.
-/

@[expose] public section

open Matrix Finset
open scoped Matrix.Norms.Operator

namespace NumericalAnalysis

variable {l m n : Type*} [Fintype n]

theorem abs_mulVec_le (A : Matrix m n ℝ) (v : n → ℝ) : |A *ᵥ v| ≤ A.map abs *ᵥ |v| := fun _ =>
  (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun _ _ => abs_mul _ _)

variable [Fintype l] [Fintype m]

theorem norm_map_abs (A : Matrix m n ℝ) : ‖A.map abs‖ = ‖A‖ := by
  simp [linfty_opNorm_def]

/-- Bound by components of `s`, then a bound in norm of `B s`. -/
theorem norm_mulVec_le_of_abs_le {B : Matrix l m ℝ} {s w : m → ℝ} (h : |s| ≤ w) :
    ‖B *ᵥ s‖ ≤ ‖B.map abs *ᵥ w‖ := by
  refine norm_le_norm_of_abs_le_abs ((abs_mulVec_le B s).trans (le_trans (fun i => ?_)
    (le_abs_self _)))
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (abs_nonneg _)

/-- **Perturbations by components**: `A x = b` and `(A + E) y = b + e`, with `|E| ≤ ε G` and
`|e| ≤ ε g`. Only a left inverse `B` of `A` is used. -/
theorem norm_sub_le_of_abs_le {A E G : Matrix m n ℝ} {B : Matrix n m ℝ} [DecidableEq n]
    (hB : B * A = 1) {b e g : m → ℝ} {x y : n → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hE : ∀ i j, |E i j| ≤ ε * G i j) (he : ∀ i, |e i| ≤ ε * g i)
    (hθ : ε * ‖B.map abs * G‖ < 1) (hx : A *ᵥ x = b) (hy : (A + E) *ᵥ y = b + e) :
    ‖y - x‖ ≤ ε / (1 - ε * ‖B.map abs * G‖) * ‖B.map abs *ᵥ (G *ᵥ |x| + g)‖ := by
  have hEv : ∀ v : n → ℝ, |E *ᵥ v| ≤ ε • (G *ᵥ |v|) := fun v i => by
    refine (abs_mulVec_le E v i).trans ?_
    rw [Pi.smul_apply, smul_eq_mul]
    change ∑ j, |E i j| * |v j| ≤ ε * ∑ j, G i j * |v j|
    rw [mul_sum]
    exact sum_le_sum fun j _ => by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hE i j) (abs_nonneg _)
  have h1 : ‖B *ᵥ (e - E *ᵥ x)‖ ≤ ε * ‖B.map abs *ᵥ (G *ᵥ |x| + g)‖ := by
    rw [← abs_of_nonneg hε, ← Real.norm_eq_abs, ← norm_smul, ← mulVec_smul]
    refine norm_mulVec_le_of_abs_le fun i => ?_
    have h2 := hEv x i
    have h3 := he i
    simp only [Pi.abs_apply, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_add] at *
    exact (abs_sub _ _).trans (by linarith)
  have h4 : ‖B *ᵥ (E *ᵥ (y - x))‖ ≤ ε * ‖B.map abs * G‖ * ‖y - x‖ := by
    refine (norm_mulVec_le_of_abs_le (hEv _)).trans ?_
    rw [mulVec_smul, mulVec_mulVec, norm_smul, Real.norm_eq_abs, abs_of_nonneg hε, mul_assoc]
    gcongr
    exact (linfty_opNorm_mulVec _ _).trans_eq (by rw [norm_abs_eq_norm])
  refine (norm_sub_le_of_leftInverse (A := A.mulVecLin) (E := E.mulVecLin) (B := B.mulVecLin)
    (fun v => by simp [mulVec_mulVec, hB]) hθ h4 hx (by rw [← mulVecLin_add]; exact hy)).trans ?_
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right h1 (sub_nonneg.mpr hθ.le)

variable [DecidableEq n]

/-- **Condition number of Bauer and Skeel**, `‖ |A⁻¹| |A| ‖` in the norm of the maximum. -/
noncomputable def skeelCond (A : Matrix n n ℝ) : ℝ :=
  ‖A⁻¹.map abs * A.map abs‖

/-- Relative perturbations of each entry, at most `ε`. -/
theorem norm_sub_le_skeelCond {A E : Matrix n n ℝ} (hA : IsUnit A.det) {b e x y : n → ℝ} {ε : ℝ}
    (hε : 0 ≤ ε) (hE : ∀ i j, |E i j| ≤ ε * |A i j|) (he : ∀ i, |e i| ≤ ε * |b i|)
    (hθ : ε * skeelCond A < 1) (hx : A *ᵥ x = b) (hy : (A + E) *ᵥ y = b + e) :
    ‖y - x‖ ≤ 2 * ε / (1 - ε * skeelCond A) * skeelCond A * ‖x‖ := by
  have h1 := norm_sub_le_of_abs_le (G := A.map abs) (g := |b|) (nonsing_inv_mul A hA) hε
    hE he hθ hx hy
  have h2 : ‖A⁻¹.map abs *ᵥ (A.map abs *ᵥ |x| + |b|)‖ ≤ 2 * (skeelCond A * ‖x‖) := by
    have h3 : A⁻¹.map abs *ᵥ (A.map abs *ᵥ |x| + |b|) ≤
        (2 : ℝ) • (A⁻¹.map abs * A.map abs) *ᵥ |x| := by
      rw [← mulVec_mulVec, ← mulVec_smul]
      refine fun i => sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have h4 := abs_mulVec_le A x j
      rw [hx] at h4
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    have h5 : 0 ≤ A⁻¹.map abs *ᵥ (A.map abs *ᵥ |x| + |b|) := fun i =>
      sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (add_nonneg (sum_nonneg fun k _ =>
        mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _))
    refine (norm_le_norm_of_abs_le_abs (abs_le_abs_of_nonneg h5 h3)).trans ?_
    rw [norm_smul, Real.norm_two]
    gcongr
    exact (linfty_opNorm_mulVec _ _).trans_eq (by rw [norm_abs_eq_norm, skeelCond])
  refine h1.trans ?_
  calc _ ≤ ε / (1 - ε * skeelCond A) * (2 * (skeelCond A * ‖x‖)) :=
        mul_le_mul_of_nonneg_left h2 (div_nonneg hε (sub_nonneg.mpr hθ.le))
    _ = _ := by ring

/-- The condition number by components is at most the one in norm. -/
theorem skeelCond_le (A : Matrix n n ℝ) : skeelCond A ≤ ‖A⁻¹‖ * ‖A‖ :=
  (linfty_opNorm_mul _ _).trans_eq (by rw [norm_map_abs, norm_map_abs])

theorem one_le_skeelCond [Nonempty n] {A : Matrix n n ℝ} (hA : IsUnit A.det) :
    1 ≤ skeelCond A := by
  have h1 : ‖(1 : Matrix n n ℝ)‖ = 1 := by
    rw [← diagonal_one, linfty_opNorm_diagonal]
    exact norm_one
  rw [← h1, ← nonsing_inv_mul A hA, skeelCond, linfty_opNorm_def, linfty_opNorm_def]
  refine NNReal.coe_le_coe.mpr (sup_mono_fun fun i _ => sum_le_sum fun j _ => ?_)
  rw [← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm, Real.norm_eq_abs, Real.norm_eq_abs]
  refine (abs_sum_le_sum_abs _ _).trans ((le_abs_self _).trans_eq ?_)
  congr 1
  exact sum_congr rfl fun k _ => abs_mul _ _

/-- The condition number by components does not change if the equations are scaled. -/
theorem skeelCond_diagonal_mul {d : n → ℝ} (hd : ∀ i, d i ≠ 0) (A : Matrix n n ℝ) :
    skeelCond (diagonal d * A) = skeelCond A := by
  have h1 : (diagonal d * A)⁻¹.map abs * (diagonal d * A).map abs =
      A⁻¹.map abs * A.map abs := by
    have h2 : (diagonal d)⁻¹ = diagonal d⁻¹ := by
      refine inv_eq_left_inv ?_
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      ext i
      simp [hd i]
    ext i j
    rw [Matrix.mul_inv_rev, h2, Matrix.mul_apply, Matrix.mul_apply]
    refine sum_congr rfl fun k _ => ?_
    simp only [map_apply, mul_diagonal, diagonal_mul, abs_mul, Pi.inv_apply, abs_inv]
    have := abs_ne_zero.mpr (hd k)
    field_simp
  rw [skeelCond, h1, skeelCond]

end NumericalAnalysis
