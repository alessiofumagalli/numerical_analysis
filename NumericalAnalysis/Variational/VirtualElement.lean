/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Analysis.Inequalities
public import NumericalAnalysis.LinearAlgebra.FormNorm

/-!
# Virtual element methods: the abstract theory

`W` is the space of the functions that are defined element by element, `A` the exact form, sum of
the forms of the elements, `Ah` the computable one. `L ≤ W` contains the functions that are in the
local virtual space on every element, `P` those that are polynomials on every element, and `Vh ≤ L`
is the discrete space. The norm is the energy norm of `A`.

## Main results

* `IsVirtualForm`: consistency on `P` and stability on `L`.
* `isVirtualForm_sum`: it is enough to check them on each element.
* `isVirtualForm_stabilized`: the form with projection and stabilization.
* `existsUnique_virtual`, `virtual_error`: solvability and error estimate.
-/

@[expose] public section

namespace NumericalAnalysis

variable {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- `Ah` is symmetric on `L`, equal to `A` if one argument is in `P`, and equivalent to `A` on `L`
with constants `αl` and `αu`. -/
structure IsVirtualForm (A Ah : LinearMap.BilinForm ℝ W) (L P : Submodule ℝ W) (αl αu : ℝ) :
    Prop where
  symm : ∀ v ∈ L, ∀ w ∈ L, Ah v w = Ah w v
  consistent : ∀ p ∈ P, ∀ v ∈ L, Ah p v = A p v
  lower : ∀ v ∈ L, αl * A v v ≤ Ah v v
  upper : ∀ v ∈ L, Ah v v ≤ αu * A v v

variable {A Ah : LinearMap.BilinForm ℝ W} {L P Vh : Submodule ℝ W} {αl αu : ℝ}

/-- **Local conditions are enough**: `W i` is the space of the functions on the element `i`. -/
theorem isVirtualForm_sum {ι : Type*} [Fintype ι] {W : ι → Type*} [∀ i, AddCommGroup (W i)]
    [∀ i, Module ℝ (W i)] {a ah : ∀ i, LinearMap.BilinForm ℝ (W i)} {L P : ∀ i, Submodule ℝ (W i)}
    (h : ∀ i, IsVirtualForm (a i) (ah i) (L i) (P i) αl αu) :
    IsVirtualForm (∑ i, (a i).compl₁₂ (LinearMap.proj i) (LinearMap.proj i))
      (∑ i, (ah i).compl₁₂ (LinearMap.proj i) (LinearMap.proj i))
      (Submodule.pi Set.univ L) (Submodule.pi Set.univ P) αl αu := by
  have hs : ∀ (c : ∀ i, LinearMap.BilinForm ℝ (W i)) (v w : ∀ i, W i),
      (∑ i, (c i).compl₁₂ (LinearMap.proj i) (LinearMap.proj i) :
        LinearMap.BilinForm ℝ (∀ i, W i)) v w = ∑ i, c i (v i) (w i) := fun c v w => by
    simp only [LinearMap.sum_apply, LinearMap.compl₁₂_apply, LinearMap.proj_apply]
  constructor
  · intro v hv w hw
    rw [hs, hs]
    exact Finset.sum_congr rfl fun i _ => (h i).symm _ (hv i trivial) _ (hw i trivial)
  · intro p hp v hv
    rw [hs, hs]
    exact Finset.sum_congr rfl fun i _ => (h i).consistent _ (hp i trivial) _ (hv i trivial)
  · intro v hv
    rw [hs, hs, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (h i).lower _ (hv i trivial)
  · intro v hv
    rw [hs, hs, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (h i).upper _ (hv i trivial)

/-- **The form with projection and stabilization** `A (Π v, Π w) + S (v - Π v, w - Π w)`, where `Π`
is the energy projection on `P` and `S` is equivalent to `A` on the kernel of `Π`. -/
theorem isVirtualForm_stabilized {S : LinearMap.BilinForm ℝ W} {Pi : W →ₗ[ℝ] W} {cl cu : ℝ}
    (hs : A.IsSymm) (hp : ∀ v, 0 ≤ A v v) (hPL : P ≤ L) (hmem : ∀ v, Pi v ∈ P)
    (hid : ∀ p ∈ P, Pi p = p) (horth : ∀ v ∈ L, ∀ p ∈ P, A p (v - Pi v) = 0)
    (hS : ∀ v ∈ L, ∀ w ∈ L, S v w = S w v) (hl : ∀ v ∈ L, Pi v = 0 → cl * A v v ≤ S v v)
    (hu : ∀ v ∈ L, Pi v = 0 → S v v ≤ cu * A v v) :
    IsVirtualForm A (A.compl₁₂ Pi Pi + S.compl₁₂ (LinearMap.id - Pi) (LinearMap.id - Pi)) L P
      (min 1 cl) (max 1 cu) := by
  have hap : ∀ v w, (A.compl₁₂ Pi Pi + S.compl₁₂ (LinearMap.id - Pi) (LinearMap.id - Pi) :
      LinearMap.BilinForm ℝ W) v w = A (Pi v) (Pi w) + S (v - Pi v) (w - Pi w) := fun _ _ => rfl
  have hker : ∀ v, Pi (v - Pi v) = 0 := fun v => by rw [map_sub, hid _ (hmem v), sub_self]
  have hL : ∀ v ∈ L, v - Pi v ∈ L := fun v hv => L.sub_mem hv (hPL (hmem v))
  -- Pythagoras
  have hpyth : ∀ v ∈ L, A v v = A (Pi v) (Pi v) + A (v - Pi v) (v - Pi v) := fun v hv => by
    have h1 := horth v hv _ (hmem v)
    have h2 : A (v - Pi v) (Pi v) = A (Pi v) (v - Pi v) := hs.eq _ _
    have h3 : A v v = A (Pi v + (v - Pi v)) (Pi v + (v - Pi v)) := by rw [add_sub_cancel]
    rw [h3, LinearMap.BilinForm.add_left, LinearMap.BilinForm.add_right,
      LinearMap.BilinForm.add_right, h2, h1]
    ring
  constructor
  · intro v hv w hw
    rw [hap, hap, hS _ (hL v hv) _ (hL w hw)]
    congr 1
    exact hs.eq _ _
  · intro p hp' v hv
    have h1 := horth v hv p hp'
    rw [map_sub, sub_eq_zero] at h1
    rw [hap, hid p hp', sub_self, LinearMap.BilinForm.zero_left, add_zero, h1]
  · intro v hv
    rw [hap, hpyth v hv, mul_add]
    refine add_le_add (mul_le_of_le_one_left (hp _) (min_le_left _ _)) ?_
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (hp _)).trans (hl _ (hL v hv) (hker v))
  · intro v hv
    rw [hap, hpyth v hv, mul_add]
    refine add_le_add (le_mul_of_one_le_left (hp _) (le_max_left _ _)) ?_
    exact (hu _ (hL v hv) (hker v)).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hp _))

/-- **The virtual element problem has exactly one solution** if `A` is definite on `Vh`. -/
theorem existsUnique_virtual [FiniteDimensional ℝ Vh] (h : IsVirtualForm A Ah L P αl αu)
    (hα : 0 < αl) (hVh : Vh ≤ L) (hA : ∀ v ∈ Vh, A v v ≤ 0 → v = 0) (l : Module.Dual ℝ Vh) :
    ∃! u : Vh, ∀ v : Vh, Ah u v = l v :=
  existsUnique_of_pos Vh (fun v hv hv0 => hA v hv
    (nonpos_of_mul_nonpos_right ((h.lower v (hVh hv)).trans hv0) hα)) l

/-- On `L` the discrete form is bounded by `αu` in the energy norm. -/
theorem IsVirtualForm.abs_le (h : IsVirtualForm A Ah L P αl αu) (hp : ∀ v, 0 ≤ A v v)
    (hα : 0 ≤ αl) (hαu : 0 ≤ αu) {v w : W} (hv : v ∈ L) (hw : w ∈ L) :
    |Ah v w| ≤ αu * (formNorm A v * formNorm A w) := by
  have h1 := (Ah.restrict L).apply_sq_le_of_symm
    (fun x => (mul_nonneg hα (hp x)).trans (h.lower x x.property))
    ⟨fun x y => h.symm x x.property y y.property⟩ ⟨v, hv⟩ ⟨w, hw⟩
  change Ah v w ^ 2 ≤ Ah v v * Ah w w at h1
  have h2 : 0 ≤ Ah w w := (mul_nonneg hα (hp w)).trans (h.lower w hw)
  refine abs_le_of_sq_le_sq ?_
    (mul_nonneg hαu (mul_nonneg (formNorm_nonneg v) (formNorm_nonneg w)))
  calc Ah v w ^ 2 ≤ Ah v v * Ah w w := h1
    _ ≤ (αu * A v v) * (αu * A w w) :=
        mul_le_mul (h.upper v hv) (h.upper w hw) h2 (mul_nonneg hαu (hp v))
    _ = _ := by rw [mul_pow, mul_pow, formNorm_sq (hp v), formNorm_sq (hp w)]; ring

/-- **Error estimate for virtual element methods**: `u` is the exact solution, `uI` any element of
the discrete space, `up` any piecewise polynomial function and `F` bounds the error on the load. -/
theorem virtual_error (h : IsVirtualForm A Ah L P αl αu) (hs : A.IsSymm) (hp : ∀ v, 0 ≤ A v v)
    (hα : 0 < αl) (hαu : 0 ≤ αu) (hVh : Vh ≤ L) (hPL : P ≤ L) {f fh : W → ℝ} {F : ℝ} (hF0 : 0 ≤ F)
    {u uh : W} (huh : uh ∈ Vh) (hu : ∀ v ∈ Vh, A u v = f v) (hh : ∀ v ∈ Vh, Ah uh v = fh v)
    (hF : ∀ v ∈ Vh, |f v - fh v| ≤ F * formNorm A v) {uI up : W} (hI : uI ∈ Vh) (hup : up ∈ P) :
    formNorm A (u - uh) ≤ (1 + αu / αl) * formNorm A (u - uI) +
      (1 + αu) / αl * formNorm A (u - up) + F / αl := by
  have hd : uh - uI ∈ Vh := Vh.sub_mem huh hI
  set d := uh - uI
  -- the error equation
  have h1 : Ah d d = -(f d - fh d) + A (u - up) d - Ah (uI - up) d := by
    have h2 := h.consistent up hup d (hVh hd)
    have e1 : Ah d d = Ah uh d - Ah uI d := LinearMap.BilinForm.sub_left uh uI d
    rw [e1, LinearMap.BilinForm.sub_left, LinearMap.BilinForm.sub_left, h2, hu d hd, hh d hd]
    ring
  have h3 : |A (u - up) d| ≤ formNorm A (u - up) * formNorm A d := abs_le_formNorm_mul hs hp _ _
  have h4 := h.abs_le hp hα.le hαu (L.sub_mem (hVh hI) (hPL hup)) (hVh hd)
  have h5 : formNorm A (uI - up) ≤ formNorm A (u - uI) + formNorm A (u - up) := by
    rw [formNorm_sub_comm u uI]
    exact formNorm_sub_le hs hp uI u up
  have hn := fun v => formNorm_nonneg (B := A) v
  have h6 : αl * formNorm A d ^ 2 ≤ (F + formNorm A (u - up) +
      αu * (formNorm A (u - uI) + formNorm A (u - up))) * formNorm A d := by
    rw [formNorm_sq (hp d)]
    have h7 : αu * (formNorm A (uI - up) * formNorm A d) ≤
        αu * ((formNorm A (u - uI) + formNorm A (u - up)) * formNorm A d) := by
      gcongr
      exact hn d
    calc αl * A d d ≤ Ah d d := h.lower d (hVh hd)
      _ ≤ |f d - fh d| + |A (u - up) d| + |Ah (uI - up) d| := by
          rw [h1]
          linarith [neg_le_abs (f d - fh d), le_abs_self (A (u - up) d),
            neg_le_abs (Ah (uI - up) d)]
      _ ≤ _ := by linarith [hF d hd]
  have h8 := mul_le_of_mul_sq_le (hn d) (by have := hn (u - up); have := hn (u - uI); positivity) h6
  have h9 : formNorm A (u - uh) ≤ formNorm A (u - uI) + formNorm A d := by
    rw [formNorm_sub_comm uh uI]
    exact formNorm_sub_le hs hp u uI uh
  have h10 : formNorm A d ≤ (F + formNorm A (u - up) +
      αu * (formNorm A (u - uI) + formNorm A (u - up))) / αl := by
    rw [le_div_iff₀ hα, mul_comm]
    exact h8
  calc _ ≤ _ := h9
    _ ≤ _ := add_le_add_right h10 _
    _ = _ := by ring

end NumericalAnalysis
