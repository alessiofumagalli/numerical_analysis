/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.MeasureTheory.SimplexIntegral

/-!
# Stokes' theorem on a simplex

A `k`-form with values in `F` is a map `ω : X → X [⋀^Fin k]→L[ℝ] F`, as in mathlib. Its integral on
an oriented simplex of dimension `k`, with vertices `p` in a space of any dimension, is the average
of `ω` on the edges from `p 0`, over `k !`.

## Main results

* `formIntegral_comp_perm`: a permutation of the vertices changes the integral by its sign.
* `formIntegral_alternatizeUncurryFin`, `formIntegral_extDeriv`: Stokes' theorem.
-/

@[expose] public section

open Finset
open scoped Nat

namespace NumericalAnalysis

section Algebra

variable {M F : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup F] [Module ℝ F] {k : ℕ}

/-- An alternating map does not change if the first vector is subtracted from the others. -/
theorem map_cons_sub (A : M [⋀^Fin (k + 1)]→ₗ[ℝ] F) (u : M) (w : Fin k → M) :
    A (Fin.cons u fun j => w j - u) = A (Fin.cons u w) := by
  have h := (A.curryLeft u).toMultilinearMap.map_add_univ (fun j => w j - u) fun _ => u
  rw [Finset.sum_eq_single univ] at h
  · have h1 : ((fun j => w j - u) + fun _ => u) = w := by ext j; simp
    rw [h1, Finset.piecewise_univ] at h
    exact h.symm
  · intro s _ hs
    obtain ⟨j, hj⟩ : ∃ j, j ∉ s := by
      by_contra! h1
      exact hs (Finset.eq_univ_of_forall h1)
    refine A.map_eq_zero_of_eq _ (i := 0) (j := j.succ) ?_ (Fin.succ_ne_zero j).symm
    simp [hj]
  · simp

/-- The alternating map `v ↦ ∑ i, (-1) ^ i * (v i).2 • f (v without v i)` on `M × ℝ`. -/
noncomputable def coneMap (f : M [⋀^Fin k]→ₗ[ℝ] F) : (M × ℝ) [⋀^Fin (k + 1)]→ₗ[ℝ] F :=
  AlternatingMap.alternatizeUncurryFin
    ((LinearMap.snd ℝ M ℝ).smulRight (f.compLinearMap (LinearMap.fst ℝ M ℝ)))

theorem coneMap_apply (f : M [⋀^Fin k]→ₗ[ℝ] F) (e : Fin (k + 1) → M) :
    coneMap f (fun i => (e i, 1)) = ∑ i : Fin (k + 1), (-1) ^ i.val • f (i.removeNth e) := by
  rw [coneMap, AlternatingMap.alternatizeUncurryFin_apply]
  refine sum_congr rfl fun i _ => ?_
  simp only [LinearMap.smulRight_apply, LinearMap.snd_apply, one_smul,
    AlternatingMap.compLinearMap_apply]
  rfl

/-- The value on the edges from the first point is the alternating sum of the values on the lists
without a point. -/
theorem coneMap_eq_map_sub (f : M [⋀^Fin k]→ₗ[ℝ] F) (e : Fin (k + 1) → M) :
    coneMap f (fun i => (e i, 1)) = f fun j => e j.succ - e 0 := by
  have h : (fun i => (e i, (1 : ℝ))) = Fin.cons (e 0, 1) fun j : Fin k => (e j.succ, (1 : ℝ)) := by
    ext i <;> refine Fin.cases ?_ (fun j => ?_) i <;> simp
  rw [h, ← map_cons_sub, coneMap, AlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_succ,
    Finset.sum_eq_zero, add_zero]
  · simp only [Fin.val_zero, pow_zero, one_smul, Fin.cons_zero, LinearMap.smulRight_apply,
      LinearMap.snd_apply, AlternatingMap.compLinearMap_apply]
    congr 1
  · intro i _
    simp

end Algebra

variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {k : ℕ}

/-- The integral of a `k`-form on the oriented simplex with vertices `p`. -/
noncomputable def formIntegral (p : Fin (k + 1) → X) (ω : X → X [⋀^Fin k]→L[ℝ] F) : F :=
  (k ! : ℝ)⁻¹ • simplexAverage p fun x => ω x fun j => p j.succ - p 0

/-- A permutation of the vertices changes the integral by its sign. -/
theorem formIntegral_comp_perm (p : Fin (k + 1) → X) (π : Equiv.Perm (Fin (k + 1)))
    (ω : X → X [⋀^Fin k]→L[ℝ] F) :
    formIntegral (p ∘ π) ω = Equiv.Perm.sign π • formIntegral p ω := by
  have h : ∀ x, ω x (fun j => (p ∘ π) j.succ - (p ∘ π) 0) =
      ((Equiv.Perm.sign π : ℤ) : ℝ) • ω x fun j => p j.succ - p 0 := fun x => by
    have h1 := coneMap_eq_map_sub (ω x).toAlternatingMap (p ∘ π)
    have h2 := coneMap_eq_map_sub (ω x).toAlternatingMap p
    have h3 := (coneMap (ω x).toAlternatingMap).map_perm (fun i => (p i, 1)) π
    rw [Int.cast_smul_eq_zsmul]
    exact h1.symm.trans (h3.trans (congrArg _ h2))
  rw [formIntegral, simplexAverage_comp_perm]
  simp only [h]
  rw [simplexAverage_smul, smul_comm, Int.cast_smul_eq_zsmul]
  rfl

/-- **Stokes' theorem on a simplex** of dimension `k + 1` in a normed space of any dimension, for a
form of class `C¹` on the simplex. -/
theorem formIntegral_alternatizeUncurryFin [CompleteSpace F] {p : Fin (k + 2) → X}
    {ω : X → X [⋀^Fin k]→L[ℝ] F} {ω' : X → X →L[ℝ] X [⋀^Fin k]→L[ℝ] F}
    (hω : ∀ x ∈ convexHull ℝ (Set.range p),
      HasFDerivWithinAt ω (ω' x) (convexHull ℝ (Set.range p)) x)
    (hω' : ContinuousOn ω' (convexHull ℝ (Set.range p))) :
    formIntegral p (fun x => ContinuousAlternatingMap.alternatizeUncurryFin (ω' x)) =
      ∑ i : Fin (k + 2), (-1 : ℝ) ^ i.val • formIntegral (p ∘ i.succAbove) ω := by
  set K := convexHull ℝ (Set.range p)
  set e : Fin (k + 1) → X := fun i => p i.succ - p 0 with he
  -- evaluation on fixed vectors
  let ev : (Fin k → X) → (X [⋀^Fin k]→L[ℝ] F) →L[ℝ] F := fun w =>
    ContinuousAlternatingMap.apply ℝ X F w
  have hωc : ContinuousOn ω K := fun x hx => (hω x hx).continuousWithinAt
  have hstep : ∀ i : Fin (k + 1), simplexAverage p (fun x => ω' x (e i) (i.removeNth e)) =
      ((k + 1 : ℕ) : ℝ) • (simplexAverage (p ∘ Fin.succAbove 0) (fun x => ω x (i.removeNth e)) -
        simplexAverage (p ∘ i.succ.succAbove) fun x => ω x (i.removeNth e)) := fun i =>
    simplexAverage_fderiv_sub (f := fun x => ω x (i.removeNth e))
      (f' := fun x => (ev (i.removeNth e)).comp (ω' x))
      (fun x hx => (ev (i.removeNth e)).hasFDerivAt.comp_hasFDerivWithinAt x (hω x hx))
      (continuousOn_const.clm_comp hω') i.succ 0
  have hedge : ∀ i : Fin (k + 1), (fun j : Fin k => (p ∘ i.succ.succAbove) j.succ -
      (p ∘ i.succ.succAbove) 0) = i.removeNth e := fun i => by
    ext j
    simp [e, Fin.removeNth, Fin.succ_succAbove_succ]
  have hedge0 : ∀ x, ω x (fun j : Fin k => (p ∘ Fin.succAbove 0) j.succ - (p ∘ Fin.succAbove 0) 0) =
      ∑ i : Fin (k + 1), (-1 : ℝ) ^ i.val • ω x (i.removeNth e) := fun x => by
    have h1 := coneMap_eq_map_sub (ω x).toAlternatingMap e
    rw [coneMap_apply] at h1
    have h2 : (fun j : Fin k => (p ∘ Fin.succAbove 0) j.succ - (p ∘ Fin.succAbove 0) 0) =
        fun j => e j.succ - e 0 := by
      ext j; simp [e]
    rw [h2]
    refine h1.symm.trans (sum_congr rfl fun i _ => ?_)
    rw [← Int.cast_smul_eq_zsmul ℝ]
    push_cast
    rfl
  have hcomp : ∀ i : Fin (k + 1),
      ContinuousOn (fun x => (-1 : ℝ) ^ i.val • ω' x (e i) (i.removeNth e)) K := fun i =>
    ((ev (i.removeNth e)).continuous.comp_continuousOn
      (hω'.clm_apply continuousOn_const)).const_smul _
  have hsub : convexHull ℝ (Set.range (p ∘ Fin.succAbove 0)) ⊆ K :=
    convexHull_mono (Set.range_comp_subset_range _ _)
  have h0 : simplexAverage (p ∘ Fin.succAbove 0) (fun x => ω x fun j : Fin k =>
      (p ∘ Fin.succAbove 0) j.succ - (p ∘ Fin.succAbove 0) 0) = ∑ i : Fin (k + 1),
        (-1 : ℝ) ^ i.val • simplexAverage (p ∘ Fin.succAbove 0) fun x => ω x (i.removeNth e) := by
    simp only [hedge0]
    rw [simplexAverage_sum _
      (f := fun (i : Fin (k + 1)) x => (-1 : ℝ) ^ i.val • ω x (i.removeNth e)) fun i _ =>
      ((ev (i.removeNth e)).continuous.comp_continuousOn (hωc.mono hsub)).const_smul _]
    simp only [simplexAverage_smul]
  have hd : ∀ x, ContinuousAlternatingMap.alternatizeUncurryFin (ω' x) e =
      ∑ i : Fin (k + 1), (-1 : ℝ) ^ i.val • ω' x (e i) (i.removeNth e) := fun x => by
    rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
    refine sum_congr rfl fun i _ => ?_
    rw [← Int.cast_smul_eq_zsmul ℝ]
    push_cast
    rfl
  have hfac : ((k + 1)! : ℝ)⁻¹ * ((k + 1 : ℕ) : ℝ) = (k ! : ℝ)⁻¹ := by
    rw [Nat.factorial_succ]
    have h1 : (k ! : ℝ) ≠ 0 := by positivity
    have h2 : (k : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
  rw [formIntegral]
  simp only [← he, hd]
  rw [simplexAverage_sum _ fun i _ => hcomp i, Fin.sum_univ_succ (n := k + 1)]
  simp only [formIntegral]
  rw [h0]
  simp only [hedge, simplexAverage_smul, hstep, Fin.val_zero, pow_zero, one_smul,
    Fin.val_succ, smul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← hfac, pow_succ]
  module

/-- **Stokes' theorem** for the exterior derivative of mathlib. -/
theorem formIntegral_extDeriv [CompleteSpace F] (p : Fin (k + 2) → X)
    {ω : X → X [⋀^Fin k]→L[ℝ] F} (hω : ContDiff ℝ 1 ω) :
    formIntegral p (extDeriv ω) =
      ∑ i : Fin (k + 2), (-1 : ℝ) ^ i.val • formIntegral (p ∘ i.succAbove) ω :=
  formIntegral_alternatizeUncurryFin
    (fun x _ => (hω.differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt)
    (hω.continuous_fderiv one_ne_zero).continuousOn

end NumericalAnalysis
