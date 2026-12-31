/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.LinearAlgebra.AffineBasis
public import NumericalAnalysis.MeasureTheory.StokesSimplex

/-!
# Whitney forms

The finite elements of lowest order for differential forms on a simplex of any dimension: linear
elements for `k = 0`, Nédélec's edge elements of the first kind for `k = 1`, Raviart-Thomas elements
for the forms of degree `d - 1`, constants for degree `d`. The vertices are an affine basis `b`, and
a face of dimension `k` is given by a list `σ : Fin (k + 1) → ι` of vertices.

## Main results

* `formIntegral_whitneyForm`: the integrals on the faces are the dual degrees of freedom.
* `existsUnique_whitneyForm`: unisolvence.
* `extDeriv_whitneyForm`: the exterior derivative of a Whitney form is a sum of Whitney forms.
* `extDeriv_whitneyInterp`: the interpolant commutes with the exterior derivative.
* `mem_whitneySpace_iff`: the space is that of the forms `α + ι_x β` with `α` and `β` constant.
-/

@[expose] public section

open Finset
open scoped Nat

namespace NumericalAnalysis

variable {ι X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {k : ℕ}

/-- The determinant as a continuous alternating map of the rows. -/
noncomputable def detForm (k : ℕ) : (Fin k → ℝ) [⋀^Fin k]→L[ℝ] ℝ :=
  { Matrix.detRowAlternating (R := ℝ) (n := Fin k) with
    cont := Continuous.matrix_det continuous_id }

theorem detForm_apply (M : Fin k → Fin k → ℝ) : detForm k M = Matrix.det (Matrix.of M) := rfl

variable [FiniteDimensional ℝ X]

/-- The derivatives of the barycentric coordinates of the list `σ`. -/
noncomputable def coordDeriv (b : AffineBasis ι ℝ X) (σ : Fin (k + 1) → ι) :
    X →L[ℝ] Fin (k + 1) → ℝ :=
  ContinuousLinearMap.pi fun i => (b.coord (σ i)).linear.toContinuousLinearMap

/-- **The Whitney form** of the face `σ`:
`k ! ∑ i, (-1) ^ i λ_{σ i} dλ_{σ 0} ∧ ... (without i) ... ∧ dλ_{σ k}`, written as a determinant. -/
noncomputable def whitneyForm (b : AffineBasis ι ℝ X) (σ : Fin (k + 1) → ι) (x : X) :
    X [⋀^Fin k]→L[ℝ] ℝ :=
  (k ! : ℝ) • ((detForm (k + 1)).curryLeft fun i => b.coord (σ i) x).compContinuousLinearMap
    (coordDeriv b σ)

theorem whitneyForm_apply (b : AffineBasis ι ℝ X) (σ : Fin (k + 1) → ι) (x : X) (v : Fin k → X) :
    whitneyForm b σ x v = k ! * Matrix.det (Matrix.of (Fin.cons (fun i => b.coord (σ i) x)
      fun j i => (b.coord (σ i)).linear (v j) : Fin (k + 1) → Fin (k + 1) → ℝ)) := rfl

/-- The derivative of a Whitney form. -/
noncomputable def whitneyFormDeriv (b : AffineBasis ι ℝ X) (σ : Fin (k + 1) → ι) :
    X →L[ℝ] X [⋀^Fin k]→L[ℝ] ℝ :=
  (k ! : ℝ) • ((detForm (k + 1)).compContinuousLinearMap (coordDeriv b σ)).curryLeft

theorem hasFDerivAt_whitneyForm (b : AffineBasis ι ℝ X) (σ : Fin (k + 1) → ι) (x : X) :
    HasFDerivAt (whitneyForm b σ) (whitneyFormDeriv b σ) x := by
  have h : whitneyForm b σ = fun x => whitneyFormDeriv b σ x + whitneyForm b σ 0 := by
    ext x v
    have h1 : (fun i => b.coord (σ i) x) = coordDeriv b σ x + fun i => b.coord (σ i) 0 := by
      ext i; exact congrFun (b.coord (σ i)).decomp x
    have h2 := congrArg (fun A => A v) (ContinuousAlternatingMap.curryLeft_compContinuousLinearMap
      (detForm (k + 1)) (coordDeriv b σ) x)
    simp only [whitneyForm, h1, map_add, whitneyFormDeriv]
    exact (mul_add (k ! : ℝ)
      ((detForm (k + 1)).curryLeft (coordDeriv b σ x) fun j => coordDeriv b σ (v j))
      ((detForm (k + 1)).curryLeft (fun i => b.coord (σ i) 0) fun j => coordDeriv b σ (v j))).trans
      (congrArg (fun t => (k ! : ℝ) * t + _) h2.symm)
  rw [h]
  exact (whitneyFormDeriv b σ).hasFDerivAt.add_const _

theorem contDiff_whitneyForm (b : AffineBasis ι ℝ X) (σ : Fin (k + 1) → ι) :
    ContDiff ℝ 1 (whitneyForm b σ) :=
  contDiff_one_iff_hasFDerivAt.mpr ⟨_, continuous_const, hasFDerivAt_whitneyForm b σ⟩

/-- The exterior derivative is `(k + 1)! dλ_{σ 0} ∧ ... ∧ dλ_{σ k}`. -/
theorem extDeriv_whitneyForm_eq (b : AffineBasis ι ℝ X) (σ : Fin (k + 1) → ι) (x : X) :
    extDeriv (whitneyForm b σ) x =
      ((k + 1)! : ℝ) • (detForm (k + 1)).compContinuousLinearMap (coordDeriv b σ) := by
  rw [extDeriv, (hasFDerivAt_whitneyForm b σ x).fderiv, whitneyFormDeriv,
    ContinuousAlternatingMap.alternatizeUncurryFin_smul,
    ContinuousAlternatingMap.alternatizeUncurryFin_curryLeft, Nat.factorial_succ,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  congr 1
  push_cast
  ring

variable [Fintype ι]

/-- **The exterior derivative of a Whitney form** is the sum of the Whitney forms of the lists with
one vertex more. -/
theorem extDeriv_whitneyForm (b : AffineBasis ι ℝ X) (σ : Fin (k + 1) → ι) (x : X) :
    extDeriv (whitneyForm b σ) x =
      ∑ j, whitneyForm b (Fin.cons j σ : Fin (k + 2) → ι) x := by
  rw [extDeriv_whitneyForm_eq]
  ext v
  rw [_root_.sum_apply]
  simp only [whitneyForm_apply]
  rw [← mul_sum]
  change ((k + 1)! : ℝ) * _ = _
  congr 1
  rw [sum_congr rfl fun j _ => Matrix.det_succ_column_zero _, sum_comm]
  -- the minors do not depend on the new vertex
  have hminor : ∀ (j : ι) (i : Fin (k + 2)), (Matrix.of (Fin.cons
      (fun i => b.coord ((Fin.cons j σ : Fin (k + 2) → ι) i) x)
      fun l i => (b.coord ((Fin.cons j σ : Fin (k + 2) → ι) i)).linear (v l) :
        Fin (k + 2) → Fin (k + 2) → ℝ)).submatrix i.succAbove Fin.succ =
      (Matrix.of (Fin.cons (fun i => b.coord (σ i) x) fun l i => (b.coord (σ i)).linear (v l) :
        Fin (k + 2) → Fin (k + 1) → ℝ)).submatrix i.succAbove id := fun j i => by
    ext l m
    simp only [Matrix.submatrix_apply, Matrix.of_apply, id]
    generalize i.succAbove l = r
    refine Fin.cases ?_ (fun r => ?_) r <;> simp only [Fin.cons_zero, Fin.cons_succ]
  simp only [hminor, ← sum_mul, ← mul_sum]
  rw [Fin.sum_univ_succ, sum_eq_zero (s := (univ : Finset (Fin (k + 1)))), add_zero]
  · simp only [Fin.val_zero, pow_zero, one_mul, Matrix.of_apply, Fin.cons_zero,
      b.sum_coord_apply_eq_one, Fin.succAbove_zero]
    rfl
  · intro i _
    simp only [Matrix.of_apply, Fin.cons_succ, Fin.cons_zero, sum_coord_linear, mul_zero, zero_mul]

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [Fintype ι] in
/-- On the edges from `u 0` the first argument can be any affine combination of the points. -/
theorem map_cons_sum_smul {M : Type*} [AddCommGroup M] [Module ℝ M]
    (A : M [⋀^Fin (k + 1)]→ₗ[ℝ] ℝ) (u : Fin (k + 1) → M) {t : Fin (k + 1) → ℝ} (ht : ∑ j, t j = 1) :
    A (Fin.cons (∑ j, t j • u j) fun j => u j.succ - u 0) = A u := by
  have h3 : ∀ w, A (Fin.cons w fun j => u j.succ - u 0) = A.curryLeft w fun j => u j.succ - u 0 :=
    fun _ => rfl
  have h5 : A.curryLeft (u 0) (fun j => u j.succ - u 0) = A u := by
    rw [← h3, map_cons_sub]
    congr 1
    exact Fin.cons_self_tail u
  have h4 : ∀ j, A.curryLeft (u j) (fun j => u j.succ - u 0) = A u := by
    refine Fin.cases h5 fun j => ?_
    have h6 : A.curryLeft (u j.succ - u 0) (fun j => u j.succ - u 0) = 0 := by
      rw [← h3]
      exact A.map_eq_zero_of_eq _ (i := 0) (j := j.succ) (by simp) (Fin.succ_ne_zero j).symm
    rw [map_sub, sub_apply, sub_eq_zero] at h6
    rw [h6, h5]
  rw [h3, map_sum, _root_.sum_apply]
  simp only [map_smul, smul_apply, h4, ← sum_smul, ht, one_smul]

omit [Fintype ι] in
/-- On the simplex with vertices `τ` the integral is an incidence determinant. -/
theorem formIntegral_whitneyForm (b : AffineBasis ι ℝ X) [DecidableEq ι] (σ τ : Fin (k + 1) → ι) :
    formIntegral (b ∘ τ) (whitneyForm b σ) =
      Matrix.det (Matrix.of fun j i => if σ i = τ j then (1 : ℝ) else 0) := by
  set u : Fin (k + 1) → Fin (k + 1) → ℝ := fun j i => if σ i = τ j then (1 : ℝ) else 0 with hu
  have hcoord : ∀ j i, b.coord (σ i) (b (τ j)) = u j i := fun j i => b.coord_apply _ _
  set A := (detForm (k + 1)).toAlternatingMap
  have hval : ∀ y : Fin k → ℝ, whitneyForm b σ (simplexPoint (b ∘ τ) y)
      (fun j => (b ∘ τ) j.succ - (b ∘ τ) 0) = k ! * A u := fun y => by
    have h1 : (fun i => b.coord (σ i) (simplexPoint (b ∘ τ) y)) = ∑ j, bary y j • u j := by
      ext i
      rw [simplexPoint, affine_sum_smul _ (sum_bary y)]
      simp [← hcoord]
    have h2 : (fun j i => (b.coord (σ i)).linear ((b ∘ τ) (Fin.succ j) - (b ∘ τ) 0)) =
        fun j : Fin k => u j.succ - u 0 := by
      ext j i
      rw [Pi.sub_apply, ← hcoord, ← hcoord]
      exact coord_linear_sub b (σ i) _ _
    rw [whitneyForm_apply, h1, h2]
    congr 1
    exact map_cons_sum_smul A u (sum_bary y)
  have hf : (k ! : ℝ) ≠ 0 := by positivity
  have h := simplexAverage_const (n := k) (b ∘ τ) ((k ! : ℝ) * A u)
  rw [formIntegral, simplexAverage]
  simp only [hval]
  rw [simplexAverage] at h
  rw [h, smul_eq_mul, inv_mul_cancel_left₀ hf]
  rfl

/-! ### Alternating cochains -/

/-- The sum of an alternating cochain against the incidence determinants. -/
theorem sum_det_smul [DecidableEq ι] {F : Type*} [AddCommGroup F] [Module ℝ F]
    {G : (Fin (k + 1) → ι) → F} (hG : ∀ σ (π : Equiv.Perm (Fin (k + 1))),
      G (σ ∘ π) = Equiv.Perm.sign π • G σ) (σ : Fin (k + 1) → ι) :
    ∑ τ, Matrix.det (Matrix.of fun j i => if σ i = τ j then (1 : ℝ) else 0) • G τ =
      ((k + 1)! : ℝ) • G σ := by
  have h1 : ∀ τ : Fin (k + 1) → ι,
      Matrix.det (Matrix.of fun j i => if σ i = τ j then (1 : ℝ) else 0) =
        ∑ π : Equiv.Perm (Fin (k + 1)), if τ = σ ∘ π then ((Equiv.Perm.sign π : ℤ) : ℝ) else 0 :=
    fun τ => by
      rw [← Matrix.det_transpose, Matrix.det_apply']
      refine sum_congr rfl fun π _ => ?_
      simp only [Matrix.transpose_apply, Matrix.of_apply, Fintype.prod_ite_zero, prod_const_one,
        mul_ite, mul_one, mul_zero]
      congr 1
      rw [eq_iff_iff, funext_iff]
      exact forall_congr' fun i => eq_comm
  simp only [h1, sum_smul]
  rw [sum_comm]
  have h2 : ∀ π : Equiv.Perm (Fin (k + 1)),
      ∑ τ, (if τ = σ ∘ π then ((Equiv.Perm.sign π : ℤ) : ℝ) else 0) • G τ = G σ := fun π => by
    simp only [ite_smul, zero_smul, sum_ite_eq', mem_univ, ite_true, hG]
    rw [Int.cast_smul_eq_zsmul, Units.smul_def, smul_smul]
    simp
  simp only [h2, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [Nat.cast_smul_eq_nsmul]

omit [Fintype ι] in
theorem whitneyForm_comp_perm (b : AffineBasis ι ℝ X) (σ : Fin (k + 1) → ι)
    (π : Equiv.Perm (Fin (k + 1))) :
    whitneyForm b (σ ∘ π) = Equiv.Perm.sign π • whitneyForm b σ := by
  ext x v
  have h := Matrix.det_permute' π (Matrix.of (Fin.cons (fun i => b.coord (σ i) x)
    fun j i => (b.coord (σ i)).linear (v j) : Fin (k + 1) → Fin (k + 1) → ℝ))
  have h1 : (Matrix.of (Fin.cons (fun i => b.coord (σ i) x)
      fun j i => (b.coord (σ i)).linear (v j) : Fin (k + 1) → Fin (k + 1) → ℝ)).submatrix id π =
      Matrix.of (Fin.cons (fun i => b.coord ((σ ∘ π) i) x)
        fun j i => (b.coord ((σ ∘ π) i)).linear (v j) : Fin (k + 1) → Fin (k + 1) → ℝ) := by
    ext i j
    refine Fin.cases ?_ (fun i => ?_) i <;> simp
  rw [h1] at h
  have h2 : (Equiv.Perm.sign π • whitneyForm b σ) x v =
      ((Equiv.Perm.sign π : ℤ) : ℝ) * whitneyForm b σ x v := by
    rw [← zsmul_eq_mul]; rfl
  rw [h2, whitneyForm_apply, whitneyForm_apply, h]
  ring

/-! ### The space, the interpolant and unisolvence -/

/-- The space of the Whitney forms of degree `k`. -/
noncomputable def whitneySpace (b : AffineBasis ι ℝ X) (k : ℕ) :
    Submodule ℝ (X → X [⋀^Fin k]→L[ℝ] ℝ) :=
  Submodule.span ℝ (Set.range fun σ : Fin (k + 1) → ι => whitneyForm b σ)

/-- The Whitney form with integrals `c τ` on the faces. The factor removes the repetitions, because
the sum is on all the lists of vertices. -/
noncomputable def whitneyField (b : AffineBasis ι ℝ X) (c : (Fin (k + 1) → ι) → ℝ) :
    X → X [⋀^Fin k]→L[ℝ] ℝ :=
  ((k + 1)! : ℝ)⁻¹ • ∑ τ, c τ • whitneyForm b τ

/-- The interpolant: the Whitney form with the same integrals on the faces. -/
noncomputable def whitneyInterp (b : AffineBasis ι ℝ X) (ω : X → X [⋀^Fin k]→L[ℝ] ℝ) :
    X → X [⋀^Fin k]→L[ℝ] ℝ :=
  whitneyField b fun τ => formIntegral (b ∘ τ) ω

variable {b : AffineBasis ι ℝ X}

theorem whitneyField_mem (c : (Fin (k + 1) → ι) → ℝ) : whitneyField b c ∈ whitneySpace b k :=
  Submodule.smul_mem _ _ (Submodule.sum_mem _ fun τ _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨τ, rfl⟩))

omit [Fintype ι] in
theorem contDiff_of_mem_whitneySpace {ω : X → X [⋀^Fin k]→L[ℝ] ℝ} (hω : ω ∈ whitneySpace b k) :
    ContDiff ℝ 1 ω := by
  induction hω using Submodule.span_induction with
  | mem ω h => obtain ⟨σ, rfl⟩ := h; exact contDiff_whitneyForm b σ
  | zero => exact contDiff_const
  | add ω η _ _ h1 h2 => exact h1.add h2
  | smul c ω _ h => exact h.const_smul c

omit [Fintype ι] [FiniteDimensional ℝ X] in
theorem formIntegral_add {p : Fin (k + 1) → X} {ω η : X → X [⋀^Fin k]→L[ℝ] ℝ} (hω : Continuous ω)
    (hη : Continuous η) : formIntegral p (ω + η) = formIntegral p ω + formIntegral p η := by
  let ev := ContinuousAlternatingMap.apply ℝ X ℝ fun j : Fin k => p j.succ - p 0
  rw [formIntegral, formIntegral, formIntegral, ← smul_add]
  congr 1
  exact simplexAverage_add (ev.continuous.comp hω).continuousOn (ev.continuous.comp hη).continuousOn

omit [Fintype ι] [FiniteDimensional ℝ X] in
theorem formIntegral_smul (p : Fin (k + 1) → X) (c : ℝ) (ω : X → X [⋀^Fin k]→L[ℝ] ℝ) :
    formIntegral p (c • ω) = c * formIntegral p ω := by
  rw [formIntegral, formIntegral, smul_eq_mul, smul_eq_mul, mul_left_comm]
  congr 1
  exact simplexAverage_smul p c fun x => ω x fun j => p j.succ - p 0

/-- **A Whitney form is determined by its integrals on the faces of dimension `k`.** -/
theorem whitneyInterp_eq_self {ω : X → X [⋀^Fin k]→L[ℝ] ℝ} (hω : ω ∈ whitneySpace b k) :
    whitneyInterp b ω = ω := by
  classical
  have hf : ((k + 1)! : ℝ) ≠ 0 := by positivity
  induction hω using Submodule.span_induction with
  | mem ω h =>
    obtain ⟨σ, rfl⟩ := h
    simp only [whitneyInterp, whitneyField, formIntegral_whitneyForm]
    rw [sum_det_smul (whitneyForm_comp_perm b), smul_smul, inv_mul_cancel₀ hf, one_smul]
  | zero =>
    have h : ∀ τ : Fin (k + 1) → ι, formIntegral (b ∘ τ) (0 : X → X [⋀^Fin k]→L[ℝ] ℝ) = 0 :=
      fun τ => by simpa using formIntegral_smul (b ∘ τ) 0 0
    simp [whitneyInterp, whitneyField, h]
  | add ω η h1 h2 e1 e2 =>
    simp only [whitneyInterp, whitneyField] at e1 e2 ⊢
    simp only [formIntegral_add (contDiff_of_mem_whitneySpace h1).continuous
      (contDiff_of_mem_whitneySpace h2).continuous, add_smul, sum_add_distrib, smul_add, e1, e2]
  | smul c ω _ e =>
    simp only [whitneyInterp, whitneyField] at e ⊢
    simp only [formIntegral_smul, mul_smul, ← smul_sum]
    rw [smul_comm, e]

/-- The integrals of `whitneyField b c` on the faces, for an alternating `c`. -/
theorem formIntegral_whitneyField {c : (Fin (k + 1) → ι) → ℝ}
    (hc : ∀ σ (π : Equiv.Perm (Fin (k + 1))), c (σ ∘ π) = Equiv.Perm.sign π • c σ)
    (σ : Fin (k + 1) → ι) : formIntegral (b ∘ σ) (whitneyField b c) = c σ := by
  classical
  have hsum : ∀ s : Finset (Fin (k + 1) → ι),
      formIntegral (b ∘ σ) (∑ τ ∈ s, c τ • whitneyForm b τ) =
      ∑ τ ∈ s, c τ * formIntegral (b ∘ σ) (whitneyForm b τ) := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using formIntegral_smul (b ∘ σ) 0 (0 : X → X [⋀^Fin k]→L[ℝ] ℝ)
    | insert τ s hτ ih =>
      have h1 : ∀ τ, Continuous (c τ • whitneyForm b τ) := fun τ =>
        (contDiff_whitneyForm b τ).continuous.const_smul (c τ)
      rw [sum_insert hτ, sum_insert hτ, formIntegral_add (h1 τ) (by
        have := continuous_finsetSum s fun τ _ => h1 τ
        convert this using 1
        ext x; simp), formIntegral_smul, ih]
  rw [whitneyField, formIntegral_smul, hsum]
  have h := sum_det_smul hc σ
  have h1 : ∀ τ : Fin (k + 1) → ι, c τ * formIntegral (b ∘ σ) (whitneyForm b τ) =
      Matrix.det (Matrix.of fun j i => if σ i = τ j then (1 : ℝ) else 0) • c τ := fun τ => by
    rw [formIntegral_whitneyForm, ← Matrix.det_transpose, smul_eq_mul, mul_comm]
    congr 2
    ext i j
    simp [eq_comm]
  rw [sum_congr rfl fun τ _ => h1 τ, h, smul_eq_mul, inv_mul_cancel_left₀ (by positivity)]

omit [Fintype ι] in
/-- **Unisolvence of the Whitney forms**: for every alternating cochain there is one form of the
space with these integrals on the faces. -/
theorem existsUnique_whitneyForm [Finite ι] {c : (Fin (k + 1) → ι) → ℝ}
    (hc : ∀ σ (π : Equiv.Perm (Fin (k + 1))), c (σ ∘ π) = Equiv.Perm.sign π • c σ) :
    ∃! ω, ω ∈ whitneySpace b k ∧ ∀ σ, formIntegral (b ∘ σ) ω = c σ := by
  cases nonempty_fintype ι
  refine ⟨whitneyField b c, ⟨whitneyField_mem c, formIntegral_whitneyField hc⟩, fun ω hω => ?_⟩
  rw [← whitneyInterp_eq_self hω.1, whitneyInterp]
  congr 1
  exact funext hω.2

/-- The interpolant has the same integrals on the faces. -/
theorem formIntegral_whitneyInterp (ω : X → X [⋀^Fin k]→L[ℝ] ℝ) (σ : Fin (k + 1) → ι) :
    formIntegral (b ∘ σ) (whitneyInterp b ω) = formIntegral (b ∘ σ) ω :=
  formIntegral_whitneyField (fun σ π => formIntegral_comp_perm (b ∘ σ) π ω) σ

omit [Fintype ι] in
/-- The exterior derivative maps the Whitney forms to Whitney forms. -/
theorem extDeriv_mem_whitneySpace [Finite ι] {ω : X → X [⋀^Fin k]→L[ℝ] ℝ}
    (hω : ω ∈ whitneySpace b k) :
    extDeriv ω ∈ whitneySpace b (k + 1) := by
  cases nonempty_fintype ι
  induction hω using Submodule.span_induction with
  | mem ω h =>
    obtain ⟨σ, rfl⟩ := h
    have h1 : extDeriv (whitneyForm b σ) = ∑ j, whitneyForm b (Fin.cons j σ : Fin (k + 2) → ι) := by
      ext1 x; rw [extDeriv_whitneyForm, Finset.sum_apply]
    rw [h1]
    exact Submodule.sum_mem _ fun j _ => Submodule.subset_span ⟨_, rfl⟩
  | zero =>
    have h : extDeriv (0 : X → X [⋀^Fin k]→L[ℝ] ℝ) = 0 := by
      ext1 x
      have h1 := extDeriv_smul (𝕜 := ℝ) (x := x) (0 : ℝ) (0 : X → X [⋀^Fin k]→L[ℝ] ℝ)
      simpa using h1
    rw [h]
    exact Submodule.zero_mem _
  | add ω η h1 h2 e1 e2 =>
    have h : extDeriv (ω + η) = extDeriv ω + extDeriv η := by
      ext1 x
      exact extDeriv_add ((contDiff_of_mem_whitneySpace h1).differentiable one_ne_zero x)
        ((contDiff_of_mem_whitneySpace h2).differentiable one_ne_zero x)
    rw [h]
    exact Submodule.add_mem _ e1 e2
  | smul c ω _ e =>
    have h : extDeriv (c • ω) = c • extDeriv ω := by
      ext1 x; exact extDeriv_smul c ω
    rw [h]
    exact Submodule.smul_mem _ _ e

/-- **The interpolant commutes with the exterior derivative**, for a form with derivative `ω'`
continuous on the simplex. -/
theorem extDeriv_whitneyInterp {ω : X → X [⋀^Fin k]→L[ℝ] ℝ} {ω' : X → X →L[ℝ] X [⋀^Fin k]→L[ℝ] ℝ}
    (hω : ∀ x ∈ convexHull ℝ (Set.range b),
      HasFDerivWithinAt ω (ω' x) (convexHull ℝ (Set.range b)) x)
    (hω' : ContinuousOn ω' (convexHull ℝ (Set.range b))) :
    extDeriv (whitneyInterp b ω) =
      whitneyInterp b fun x => ContinuousAlternatingMap.alternatizeUncurryFin (ω' x) := by
  have hmem : whitneyInterp b ω ∈ whitneySpace b k := whitneyField_mem _
  rw [← whitneyInterp_eq_self (extDeriv_mem_whitneySpace hmem), whitneyInterp]
  conv_rhs => rw [whitneyInterp]
  congr 1
  ext τ
  have hsub : convexHull ℝ (Set.range (b ∘ τ)) ⊆ convexHull ℝ (Set.range b) :=
    convexHull_mono (Set.range_comp_subset_range _ _)
  rw [formIntegral_extDeriv (b ∘ τ) (contDiff_of_mem_whitneySpace hmem),
    formIntegral_alternatizeUncurryFin (fun x hx => (hω x (hsub hx)).mono hsub) (hω'.mono hsub)]
  refine sum_congr rfl fun i _ => ?_
  rw [Function.comp_assoc, formIntegral_whitneyInterp]

/-! ### Characterization of the space -/

omit [Fintype ι] [FiniteDimensional ℝ X] in
/-- A form `α + ι_x β` with zero integrals on the faces of dimension `k` is zero. -/
theorem eq_zero_of_formIntegral_eq_zero [Finite ι] {α : X [⋀^Fin k]→L[ℝ] ℝ}
    {β : X [⋀^Fin (k + 1)]→L[ℝ] ℝ}
    (h : ∀ τ : Fin (k + 1) → ι, formIntegral (b ∘ τ) (fun x => α + β.curryLeft x) = 0) (x : X) :
    α + β.curryLeft x = 0 := by
  cases nonempty_fintype ι
  have hf : (k ! : ℝ) ≠ 0 := by positivity
  -- the value on the edges from the first vertex
  have hvertex : ∀ (i : ι) (s : Fin k → ι),
      (α + β.curryLeft (b i)) (fun j => b (s j) - b i) = 0 := by
    intro i s
    set u : Fin (k + 1) → X := b ∘ (Fin.cons i s : Fin (k + 1) → ι) with hu
    have hval : ∀ y : Fin k → ℝ, (α + β.curryLeft (simplexPoint u y)) (fun j => u j.succ - u 0) =
        α (fun j => u j.succ - u 0) + β u := fun y =>
      congrArg (α (fun j => u j.succ - u 0) + ·)
        (map_cons_sum_smul β.toAlternatingMap u (sum_bary y))
    have h1 := h (Fin.cons i s)
    have h2 := simplexAverage_const (n := k) u (α (fun j => u j.succ - u 0) + β u)
    rw [formIntegral, ← hu, simplexAverage] at h1
    simp only [hval] at h1
    rw [simplexAverage] at h2
    rw [h2, smul_eq_zero_iff_right (inv_ne_zero hf)] at h1
    have h3 : β (Fin.cons (u 0) fun j => u j.succ - u 0) = β u := by
      have h4 := map_cons_sub β.toAlternatingMap (u 0) fun j : Fin k => u j.succ
      exact h4.trans (congrArg β (Fin.cons_self_tail u))
    rw [← h3] at h1
    exact h1
  have hzero : ∀ i, α + β.curryLeft (b i) = 0 := fun i => by
    ext v
    have h1 : v = fun j => ∑ l, (b.coord l).linear (v j) • (b l - b i) := by
      ext1 j; exact (sum_coord_linear_smul_sub b (v j) (b i)).symm
    rw [h1, ContinuousAlternatingMap.map_sum]
    refine sum_eq_zero fun s _ => ?_
    rw [ContinuousAlternatingMap.map_smul_univ, hvertex, smul_zero]
  have h2 : α + β.curryLeft x = ∑ i, b.coord i x • (α + β.curryLeft (b i)) := by
    simp only [smul_add, sum_add_distrib, ← sum_smul, b.sum_coord_apply_eq_one, one_smul,
      ← map_smul, ← map_sum, b.linear_combination_coord_eq_self]
  simp only [h2, hzero, smul_zero, sum_const_zero]

omit [Fintype ι] in
/-- **The space of the Whitney forms** is that of the forms `α + ι_x β`, with `α` and `β` constant
forms of degree `k` and `k + 1`; in particular it does not depend on the simplex. -/
theorem mem_whitneySpace_iff [Finite ι] {ω : X → X [⋀^Fin k]→L[ℝ] ℝ} :
    ω ∈ whitneySpace b k ↔ ∃ (α : X [⋀^Fin k]→L[ℝ] ℝ) (β : X [⋀^Fin (k + 1)]→L[ℝ] ℝ),
      ω = fun x => α + β.curryLeft x := by
  cases nonempty_fintype ι
  have key : ∀ {ω : X → X [⋀^Fin k]→L[ℝ] ℝ}, ω ∈ whitneySpace b k →
      ∃ (α : X [⋀^Fin k]→L[ℝ] ℝ) (β : X [⋀^Fin (k + 1)]→L[ℝ] ℝ),
        ω = fun x => α + β.curryLeft x := by
    intro ω hω
    induction hω using Submodule.span_induction with
    | mem ω h =>
      obtain ⟨σ, rfl⟩ := h
      refine ⟨whitneyForm b σ 0,
        (k ! : ℝ) • (detForm (k + 1)).compContinuousLinearMap (coordDeriv b σ), ?_⟩
      ext x v
      have h1 : (fun i => b.coord (σ i) x) = (fun i => b.coord (σ i) 0) + coordDeriv b σ x := by
        ext i; rw [add_comm]; exact congrFun (b.coord (σ i)).decomp x
      have h2 := congrArg (fun A => A v) (ContinuousAlternatingMap.curryLeft_compContinuousLinearMap
        (detForm (k + 1)) (coordDeriv b σ) x)
      simp only [whitneyForm, h1, map_add]
      exact (mul_add (k ! : ℝ)
        ((detForm (k + 1)).curryLeft (fun i => b.coord (σ i) 0) fun j => coordDeriv b σ (v j))
        ((detForm (k + 1)).curryLeft (coordDeriv b σ x) fun j => coordDeriv b σ (v j))).trans
        (congrArg (fun t => _ + (k ! : ℝ) * t) h2.symm)
    | zero => exact ⟨0, 0, by ext; simp⟩
    | add ω η _ _ e1 e2 =>
      obtain ⟨α, β, rfl⟩ := e1
      obtain ⟨α', β', rfl⟩ := e2
      refine ⟨α + α', β + β', ?_⟩
      ext x v
      simp only [Pi.add_apply, ContinuousAlternatingMap.curryLeft_add, add_apply]
      ring
    | smul c ω _ e =>
      obtain ⟨α, β, rfl⟩ := e
      refine ⟨c • α, c • β, ?_⟩
      ext x v
      simp only [Pi.smul_apply, ContinuousAlternatingMap.curryLeft_smul, add_apply, smul_apply,
        smul_eq_mul]
      ring
  refine ⟨key, ?_⟩
  rintro ⟨α, β, rfl⟩
  set η : X → X [⋀^Fin k]→L[ℝ] ℝ := fun x => α + β.curryLeft x with hη
  have hmem : whitneyInterp b η ∈ whitneySpace b k := whitneyField_mem _
  obtain ⟨α', β', h'⟩ := key hmem
  have hηc : Continuous η := continuous_const.add β.curryLeft.continuous
  have hdiff : (fun x => (α - α') + (β - β').curryLeft x) = η + (-1 : ℝ) • whitneyInterp b η := by
    rw [h']
    ext x v
    have h1 : (β - β').curryLeft x v = β.curryLeft x v - β'.curryLeft x v := rfl
    simp only [hη, Pi.add_apply, Pi.smul_apply, add_apply, sub_apply, smul_apply, h1, smul_eq_mul]
    ring
  have h0 := eq_zero_of_formIntegral_eq_zero (b := b) (α := α - α') (β := β - β') fun τ => by
    rw [hdiff, formIntegral_add hηc
      ((contDiff_of_mem_whitneySpace hmem).continuous.const_smul (-1 : ℝ)), formIntegral_smul,
      formIntegral_whitneyInterp]
    ring
  have h2 : η = whitneyInterp b η := by
    ext1 x
    have h3 := (congrFun hdiff x).symm.trans (h0 x)
    simpa [← sub_eq_add_neg, sub_eq_zero] using h3
  rw [h2]
  exact hmem

end NumericalAnalysis
