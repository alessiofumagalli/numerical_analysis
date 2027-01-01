/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FiniteElement.ArnoldFalkWinther
public import NumericalAnalysisTest.DivFree
public import NumericalAnalysisTest.FaceValues

/-!
# Quasi-interpolation and the fields of the stable pairs: values by hand

On the two intervals `(0, 1)` and `(1, 2)`, for the parabola `x (2 - x)`: the value in the node, the
coefficients of the bubbles of MINI and of Bernardi and Raugel, the fluxes of Arnold, Falk and
Winther. On every mesh in any dimension, for the constants: all the corrections are zero.
-/

@[expose] public section

open Finset MeasureTheory
open scoped InnerProductSpace

namespace NumericalAnalysis.Test

attribute [-simp] AffineBasis.linear_eq_sumCoords

/-! ## The constants, on every mesh -/

section Constants

variable {n : ℕ} {𝒯 V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) (σ : V → 𝒯)

theorem nodalAverage_const [FiniteDimensional ℝ V] (e : V) (a : V) :
    nodalAverage b ∅ σ (fun _ => e) a = e := by
  rw [nodalAverage, ite_eq_right (Set.notMem_empty a), simplexAverage_const]

/-- **The constants are reproduced.** -/
theorem quasiInterp_const [FiniteDimensional ℝ V] (e : V) (K : 𝒯) (x : V) :
    quasiInterp b ∅ σ (fun _ => e) K x = e := by
  rw [quasiInterp, vertexAffine_apply]
  simp only [nodalAverage_const]
  rw [← sum_smul, (b K).sum_coord_apply_eq_one, one_smul]

/-- The bubbles of MINI are not used. -/
theorem miniInterpCoeff_const [FiniteDimensional ℝ V] (e : V) (K : 𝒯) :
    miniInterpCoeff b ∅ σ (fun _ => e) K = 0 := by
  rw [miniInterpCoeff]
  simp only [quasiInterp_const, sub_self]
  rw [simplexAverage_const, smul_zero]

/-- The bubbles of the faces are not used. -/
theorem brInterpCoeff_const [FiniteDimensional ℝ V] (ν : Set V → V) (e : V) (K : 𝒯)
    (i : Fin (n + 2)) : brInterpCoeff b ν ∅ σ (fun _ => e) K i = 0 := by
  rw [brInterpCoeff]
  simp only [quasiInterp_const, sub_self, map_zero]
  rw [simplexAverage_const, mul_zero]

/-- The fluxes are zero. -/
theorem afwFlux_const [FiniteDimensional ℝ V] (e : V) (K : 𝒯) (i : Fin (n + 2)) :
    afwFlux b ∅ σ (fun _ => e) K i = 0 := by
  rw [afwFlux]
  simp only [quasiInterp_const, sub_self]
  rw [simplexAverage_const, map_zero, mul_zero]

/-- There is no stress of the faces. -/
theorem afwFaceStress_const [FiniteDimensional ℝ V] (Ω : V →L[ℝ] V) (e : V) (K : 𝒯) (x : V) :
    afwFaceStress b ∅ σ (fun _ => e) Ω K x = 0 := by
  rw [afwFaceStress, faceStress, vertexAffine_apply]
  simp [afwFlux_const]

/-- The two fields are the constant. -/
theorem miniMeshField_const [FiniteDimensional ℝ V] (e : V) (K : 𝒯) (x : V) :
    miniMeshField b (quasiInterp b ∅ σ fun _ => e) (miniInterpCoeff b ∅ σ fun _ => e) K x = e := by
  rw [miniMeshField, quasiInterp_const, miniInterpCoeff_const, smul_zero, add_zero]

theorem brMeshField_const [FiniteDimensional ℝ V] (ν : Set V → V) (e : V) (K : 𝒯) (x : V) :
    brMeshField b ν (quasiInterp b ∅ σ fun _ => e) (brInterpCoeff b ν ∅ σ fun _ => e) K x = e := by
  rw [brMeshField, brField, quasiInterp_const]
  simp [brInterpCoeff_const]

end Constants

/-! ## The parabola on two intervals -/

/-- The parabola, zero at the ends of `(0, 2)`. -/
def para (x : ℝ) : ℝ := x * (2 - x)

/-- The ends are nodes of the boundary, the point in the middle is not. -/
theorem ends_two : (0 : ℝ) ∈ ⋃₀ twoBoundary unitSeg ∧ (2 : ℝ) ∈ ⋃₀ twoBoundary unitSeg ∧
    (1 : ℝ) ∉ ⋃₀ twoBoundary unitSeg := by
  refine ⟨⟨_, ⟨false, 1, one_ne_zero, rfl⟩, 0, unitSeg_zero⟩,
    ⟨_, ⟨true, 1, one_ne_zero, rfl⟩, 0, mirror_unitSeg.1⟩, fun ⟨F, hF, h⟩ => ?_⟩
  have h1 := zero_on_twoBoundary F hF 1 (subset_convexHull ℝ F h)
  norm_num at h1

theorem average_para (K : Bool) : simplexAverage (twoMesh unitSeg K) para = 2 / 3 := by
  have h : Continuous para := by unfold para; fun_prop
  have h1 (a c : ℝ) : ∫ t in a..c, para t = c ^ 2 - a ^ 2 - (c ^ 3 - a ^ 3) / 3 := by
    have h2 : para = fun t => 2 * t - t ^ 2 := funext fun t => by rw [para]; ring
    rw [h2, intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun t : ℝ => 2 * t).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun t : ℝ => t ^ 2).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, integral_id, integral_pow]
    norm_num
    ring
  cases K
  · rw [average_two_false h.continuousOn, h1]
    norm_num
  · rw [average_two_true h.continuousOn, h1]
    norm_num

/-- **The value in the node** is the average, `2 / 3` and not `1`, for both choices of the
interval. -/
theorem nodalAverage_para (σ : ℝ → Bool) :
    nodalAverage (twoMesh unitSeg) (⋃₀ twoBoundary unitSeg) σ para 1 = 2 / 3 ∧
      nodalAverage (twoMesh unitSeg) (⋃₀ twoBoundary unitSeg) σ para 0 = 0 ∧
        nodalAverage (twoMesh unitSeg) (⋃₀ twoBoundary unitSeg) σ para 2 = 0 := by
  rw [nodalAverage, nodalAverage, nodalAverage, ite_eq_right ends_two.2.2,
    ite_eq_left ends_two.1, ite_eq_left ends_two.2.1]
  exact ⟨average_para _, rfl, rfl⟩

/-- **The quasi-interpolant** is the hat with height `2 / 3`. -/
theorem quasiInterp_para (σ : ℝ → Bool) (K : Bool) (x : ℝ) :
    quasiInterp (twoMesh unitSeg) (⋃₀ twoBoundary unitSeg) σ para K x = hatV (2 / 3) K x := by
  have h := nodalAverage_para σ
  rw [quasiInterp, vertexAffine_apply]
  refine (sum_two _).trans ?_
  cases K
  · change unitSeg.coord 0 x • nodalAverage _ _ σ para (unitSeg 0) +
      unitSeg.coord 1 x • nodalAverage _ _ σ para (unitSeg 1) = _
    rw [unitSeg_zero, unitSeg_one, h.1, h.2.1, coord_unitSeg_one]
    simp [hatV]
    ring
  · change (mirror unitSeg).coord 0 x • nodalAverage _ _ σ para (mirror unitSeg 0) +
      (mirror unitSeg).coord 1 x • nodalAverage _ _ σ para (mirror unitSeg 1) = _
    have h3 := (mirror unitSeg).sum_coord_apply_eq_one x
    rw [Fin.sum_univ_two, coord_mirror_zero, coord_unitSeg_zero] at h3
    rw [mirror_unitSeg.1, mirror_unitSeg.2, h.1, h.2.2,
      show (mirror unitSeg).coord 1 x = 2 - x by linarith]
    simp [hatV]
    ring

/-- **The quasi-interpolation does not reproduce the linear functions**: the value of `x` in the
middle node is the average on an interval. -/
theorem nodalAverage_id :
    nodalAverage (twoMesh unitSeg) ∅ (fun _ => false) (fun x => x) 1 = 1 / 2 ∧
      nodalAverage (twoMesh unitSeg) ∅ (fun _ => true) (fun x => x) 1 = 3 / 2 := by
  have h (K : Bool) : nodalAverage (twoMesh unitSeg) ∅ (fun _ => K) (fun x : ℝ => x) 1 =
      simplexAverage (twoMesh unitSeg K) fun x => x := by
    rw [nodalAverage, ite_eq_right (Set.notMem_empty _)]
  rw [h, h]
  refine ⟨?_, average_mirror_id⟩
  have h1 := (average_line 0 1).1
  simp only [zero_add, one_mul] at h1
  exact h1

/-! ### The hypotheses on the nodes -/

/-- **The parabola satisfies the hypotheses** with the nodes of the boundary. -/
theorem isNodal_para (K : Bool) :
    IsNodal (twoMesh unitSeg) (⋃₀ twoBoundary unitSeg) (fun _ => K) para where
  mem L i hi := by
    have h : twoMesh unitSeg L i = 1 := by
      fin_cases i
      · refine absurd ?_ hi
        change twoMesh unitSeg L 0 ∈ _
        rw [(nodes_two L).1]
        cases L
        · exact ends_two.1
        · exact ends_two.2.1
      · exact (nodes_two L).2
    rw [h]
    exact ⟨1, (nodes_two K).2⟩
  connected := preconnected_twoMesh unitSeg
  average_eq_zero L i hi := by
    refine ⟨L, 1, ⟨i, rfl⟩, (average_face_line L 1 para).trans ?_⟩
    cases L <;> simp [para]

/-- **The constant one does not**: it is not zero on the boundary. -/
theorem not_isNodal_one (σ : ℝ → Bool) :
    ¬IsNodal (twoMesh unitSeg) (⋃₀ twoBoundary unitSeg) σ fun _ => (1 : ℝ) := fun h => by
  obtain ⟨L, j, -, h1⟩ := h.average_eq_zero false 0 ((nodes_two false).1 ▸ ends_two.1)
  rw [simplexAverage_const] at h1
  exact one_ne_zero h1

/-- On one simplex in any dimension, without conditions on the boundary, every function is
admitted. -/
theorem isNodal_one {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (c : AffineBasis (Fin (n + 2)) ℝ V) (u : V → V) :
    IsNodal (oneMesh c) ∅ (fun _ => ()) u where
  mem _ i _ := ⟨i, rfl⟩
  connected := preconnected_oneMesh c
  average_eq_zero _ _ h := absurd h (Set.notMem_empty _)

/-! ### The corrections -/

theorem bubble_line (x : ℝ) : NumericalAnalysis.bubble (twoMesh unitSeg false) x = x * (1 - x) ∧
    NumericalAnalysis.bubble (twoMesh unitSeg true) x = (x - 1) * (2 - x) := by
  have h3 := (mirror unitSeg).sum_coord_apply_eq_one x
  rw [Fin.sum_univ_two, coord_mirror_zero, coord_unitSeg_zero] at h3
  constructor
  · refine (bubble_unitSeg x).trans (mul_comm _ _)
  · change ∏ i, (mirror unitSeg).coord i x = _
    rw [Fin.prod_univ_two, coord_mirror_zero, coord_unitSeg_zero,
      show (mirror unitSeg).coord 1 x = 2 - x by linarith]
    ring

/-- **The bubble of MINI** has coefficient `2`: the average of the difference is `1 / 3`, the one of
the bubble `1 / 6`. -/
theorem miniInterpCoeff_para (σ : ℝ → Bool) (K : Bool) :
    miniInterpCoeff (twoMesh unitSeg) (⋃₀ twoBoundary unitSeg) σ para K = 2 := by
  have h1 : simplexAverage (twoMesh unitSeg K) (fun x => para x - hatV (2 / 3) K x) = 1 / 3 := by
    have h2 : Continuous para := by unfold para; fun_prop
    have h3 : Continuous (hatV (2 / 3) K) := by
      cases K
      · exact (by fun_prop : Continuous fun x : ℝ => 2 / 3 * x)
      · exact (by fun_prop : Continuous fun x : ℝ => 2 / 3 * (2 - x))
    rw [simplexAverage_sub h2.continuousOn h3.continuousOn, average_para]
    cases K
    · rw [show hatV (2 / 3) false = fun x => 0 + 2 / 3 * x from funext fun x => by simp [hatV],
        (average_line _ _).1]
      norm_num
    · rw [show hatV (2 / 3) true = fun x => 4 / 3 + -(2 / 3) * x from funext fun x => by
        simp [hatV]
        ring, (average_line _ _).2]
      norm_num
  rw [miniInterpCoeff]
  simp only [quasiInterp_para]
  rw [h1]
  have h2 : simplexAverage (twoMesh unitSeg K) (NumericalAnalysis.bubble (twoMesh unitSeg K)) =
      1 / 6 := by
    rw [simplexAverage_bubble]
    norm_num [Nat.factorial]
  rw [h2]
  norm_num

/-- **The bubbles of the faces**: the flux of the difference in the middle is `1 / 3`, at the ends
it is zero. -/
theorem brInterpCoeff_para (σ : ℝ → Bool) (K : Bool) :
    brInterpCoeff (twoMesh unitSeg) (fun _ => 1) (⋃₀ twoBoundary unitSeg) σ para K 0 = 1 / 3 ∧
      brInterpCoeff (twoMesh unitSeg) (fun _ => 1) (⋃₀ twoBoundary unitSeg) σ para K 1 = 0 := by
  constructor
  all_goals
    rw [brInterpCoeff]
    simp only [quasiInterp_para]
    refine (congrArg _ (average_face_line K _ _)).trans ?_
    cases K <;> norm_num [para, hatV]

/-- **The fluxes** of the two sides are opposite. -/
theorem afwFlux_para (σ : ℝ → Bool) :
    afwFlux (twoMesh unitSeg) (⋃₀ twoBoundary unitSeg) σ para false 0 = 2 / 3 ∧
      afwFlux (twoMesh unitSeg) (⋃₀ twoBoundary unitSeg) σ para true 0 = -(2 / 3) ∧
        ∀ K, afwFlux (twoMesh unitSeg) (⋃₀ twoBoundary unitSeg) σ para K 1 = 0 := by
  have h (K : Bool) (i : Fin 2) :
      afwFlux (twoMesh unitSeg) (⋃₀ twoBoundary unitSeg) σ para K i =
        -2 * (faceGrad (twoMesh unitSeg) (K, i) *
          (para (if i = 0 then 1 else if K then 2 else 0) -
            hatV (2 / 3) K (if i = 0 then 1 else if K then 2 else 0))) := by
    rw [afwFlux]
    simp only [quasiInterp_para]
    refine (congrArg (fun t => -(((0 : ℕ) + 1) * ((0 : ℕ) + 2)) *
      ((twoMesh unitSeg K).coord i).linear t) (average_face_line K i _)).trans ?_
    rw [← inner_affineGrad ((twoMesh unitSeg K).coord i), faceGrad]
    simp
    ring
  refine ⟨?_, ?_, fun K => ?_⟩
  · rw [h, faceGrad_line.1]
    norm_num [para, hatV]
  · rw [h, faceGrad_line.2.2.1]
    norm_num [para, hatV]
  · rw [h]
    cases K <;> norm_num [para, hatV]

/-- The stress of the first interval in the common point. -/
theorem afwFaceStress_para (σ : ℝ → Bool) (t w : ℝ) :
    afwFaceStress (twoMesh unitSeg) (⋃₀ twoBoundary unitSeg) σ para (toMap t) false 1 w =
      -(2 / 3) * t * w := by
  refine (faceStress_line t _ w).trans ?_
  rw [(afwFlux_para σ).1]
  ring

/-! ## Conforming fields on two intervals -/

/-- The faces are points. -/
theorem face_two {K : Bool} {i : Fin 2} {x : ℝ}
    (hx : x ∈ convexHull ℝ (meshFace (n := 0) (twoMesh unitSeg) K i)) :
    x = if i = 0 then 1 else if K then 2 else 0 := by
  have h : meshFace (n := 0) (twoMesh unitSeg) K i = {twoMesh unitSeg K (i.succAbove 0)} := by
    ext y
    simp [meshFace, eq_comm]
  rw [h, convexHull_singleton, Set.mem_singleton_iff] at hx
  rw [hx]
  fin_cases i
  · exact (nodes_two K).2
  · exact (nodes_two K).1

/-- **The conditions on the faces**: zero at the ends, one value in the middle. -/
theorem traces_two_iff {v : Bool → ℝ → ℝ} :
    ((∀ K L i j, meshFace (n := 0) (twoMesh unitSeg) K i = meshFace (twoMesh unitSeg) L j →
      ∀ x ∈ convexHull ℝ (meshFace (n := 0) (twoMesh unitSeg) K i), v K x = v L x) ∧
        ∀ K i, meshFace (n := 0) (twoMesh unitSeg) K i ∈ twoBoundary unitSeg →
          ∀ x ∈ convexHull ℝ (meshFace (n := 0) (twoMesh unitSeg) K i), v K x = 0) ↔
      v false 0 = 0 ∧ v true 2 = 0 ∧ v false 1 = v true 1 := by
  constructor
  · rintro ⟨h1, h2⟩
    have h3 (K : Bool) := h2 K 1 ⟨K, 1, one_ne_zero, rfl⟩ _
      (subset_convexHull ℝ _ ⟨0, (nodes_two K).1⟩)
    exact ⟨h3 false, h3 true, h1 false true 0 0 (meshFace_zero unitSeg false true) _
      (subset_convexHull ℝ _ ⟨0, (nodes_two false).2⟩)⟩
  · rintro ⟨h0, h2, h1⟩
    refine ⟨fun K L i j h x hx => ?_, fun K i h x hx => ?_⟩
    · by_cases hKL : K = L
      · rw [hKL]
      · have h3 := face_two hx
        rw [ite_eq_left (eq_zero_of_meshFace_eq unitSeg hKL h)] at h3
        rw [h3]
        cases K <;> cases L <;> simp_all
    · obtain ⟨L, j, hj, h3⟩ := h
      have h4 : i ≠ 0 := by
        rintro rfl
        by_cases hKL : K = L
        · subst hKL
          exact hj (eq_of_meshFace_eq unitSeg h3).symm
        · exact hj (eq_zero_of_meshFace_eq unitSeg (Ne.symm hKL) h3.symm)
      rw [face_two hx, ite_eq_right h4]
      cases K
      · exact h0
      · exact h2

/-- **The conforming velocities** on two intervals. -/
theorem isVelocity_two_iff {v : Bool → ℝ → ℝ} :
    IsVelocity (n := 0) (twoMesh unitSeg) (twoBoundary unitSeg) v ↔
      (∀ K, ContDiff ℝ 1 (v K)) ∧ v false 0 = 0 ∧ v true 2 = 0 ∧ v false 1 = v true 1 :=
  ⟨fun h => ⟨h.contDiff, traces_two_iff.1 ⟨h.trace_eq, h.trace_eq_zero⟩⟩,
    fun h => ⟨h.1, (traces_two_iff.2 h.2).1, (traces_two_iff.2 h.2).2⟩⟩

/-- A jump is not admitted, and neither is a value different from zero at the ends. -/
theorem not_isVelocity_two : ¬IsVelocity (n := 0) (twoMesh unitSeg) (twoBoundary unitSeg)
      (fun K x => if K then 0 else x) ∧
    ¬IsVelocity (n := 0) (twoMesh unitSeg) (twoBoundary unitSeg) fun _ _ => (1 : ℝ) := by
  rw [isVelocity_two_iff, isVelocity_two_iff]
  exact ⟨fun h => one_ne_zero (h.2.2.2 : (1 : ℝ) = 0), fun h => one_ne_zero h.2.1⟩

/-- **The field of MINI** for the parabola: the values `2 / 3` in the middle, `5 / 6` at the
midpoints of the intervals. -/
theorem miniMeshField_para (σ : ℝ → Bool) (x : ℝ) :
    miniMeshField (twoMesh unitSeg) (quasiInterp (twoMesh unitSeg) (⋃₀ twoBoundary unitSeg) σ para)
        (miniInterpCoeff (twoMesh unitSeg) (⋃₀ twoBoundary unitSeg) σ para) false x =
      2 / 3 * x + 2 * (x * (1 - x)) ∧
    miniMeshField (twoMesh unitSeg) (quasiInterp (twoMesh unitSeg) (⋃₀ twoBoundary unitSeg) σ para)
        (miniInterpCoeff (twoMesh unitSeg) (⋃₀ twoBoundary unitSeg) σ para) true x =
      2 / 3 * (2 - x) + 2 * ((x - 1) * (2 - x)) := by
  simp only [miniMeshField, quasiInterp_para, miniInterpCoeff_para, (bubble_line x).1,
    (bubble_line x).2]
  simp [hatV, mul_comm]

/-- **The field of Bernardi and Raugel** is the hat with height one: the fluxes in the middle are
those of the parabola. -/
theorem brMeshField_para (σ : ℝ → Bool) (K : Bool) (x : ℝ) :
    brMeshField (twoMesh unitSeg) (fun _ => 1)
        (quasiInterp (twoMesh unitSeg) (⋃₀ twoBoundary unitSeg) σ para)
        (brInterpCoeff (twoMesh unitSeg) (fun _ => 1) (⋃₀ twoBoundary unitSeg) σ para) K x =
      hatV 1 K x := by
  rw [brMeshField, brField, quasiInterp_para, sum_two, (brInterpCoeff_para σ K).1,
    (brInterpCoeff_para σ K).2, faceBubble, Fin.prod_univ_one]
  have h3 := (mirror unitSeg).sum_coord_apply_eq_one x
  rw [Fin.sum_univ_two, coord_mirror_zero, coord_unitSeg_zero] at h3
  cases K
  · change hatV (2 / 3) false x + ((1 / 3 * unitSeg.coord 1 x) • (1 : ℝ) + _) = _
    rw [coord_unitSeg_one]
    simp [hatV]
    ring
  · change hatV (2 / 3) true x + ((1 / 3 * (mirror unitSeg).coord 1 x) • (1 : ℝ) + _) = _
    rw [show (mirror unitSeg).coord 1 x = 2 - x by linarith]
    simp [hatV]
    ring

/-- **The families of MINI**: no condition on the bubbles. -/
theorem isMiniFamily_two_iff {g : Bool → ℝ →ᵃ[ℝ] ℝ} {e : Bool → ℝ} :
    IsMiniFamily (n := 0) (twoMesh unitSeg) (twoBoundary unitSeg) g e ↔
      g false 0 = 0 ∧ g true 2 = 0 ∧ g false 1 = g true 1 := by
  have h (x : ℝ) := bubble_line x
  refine Iff.trans ⟨fun h => ⟨h.trace_eq, h.trace_eq_zero⟩, fun h => ⟨h.1, h.2⟩⟩
    (traces_two_iff.trans ?_)
  simp [miniMeshField, (h _).1, (h _).2]

/-- **The families of Bernardi and Raugel**: also the bubble of the middle point has one
coefficient, if the affine parts are equal there. -/
theorem isBRFamily_two_iff {g : Bool → ℝ →ᵃ[ℝ] ℝ} {e : Bool → Fin 2 → ℝ} :
    IsBRFamily (n := 0) (twoMesh unitSeg) (fun _ => 1) (twoBoundary unitSeg) g e ↔
      g false 0 + e false 1 = 0 ∧ g true 2 + e true 1 = 0 ∧
        g false 1 + e false 0 = g true 1 + e true 0 := by
  have h (x : ℝ) : brMeshField (n := 0) (twoMesh unitSeg) (fun _ => 1) g e false x =
      g false x + (e false 0 * x + e false 1 * (1 - x)) :=
    (brField_line _ _ _ x).trans (by rw [mul_one, mul_one])
  have h1 (x : ℝ) : brMeshField (n := 0) (twoMesh unitSeg) (fun _ => 1) g e true x =
      g true x + (e true 0 * (2 - x) + e true 1 * (x - 1)) := by
    have h3 := (mirror unitSeg).sum_coord_apply_eq_one x
    rw [Fin.sum_univ_two, coord_mirror_zero, coord_unitSeg_zero] at h3
    rw [brMeshField, brField, sum_two, faceBubble, faceBubble, Fin.prod_univ_one,
      Fin.prod_univ_one]
    change _ + ((_ * (mirror unitSeg).coord 1 x) • (1 : ℝ) +
      (_ * (mirror unitSeg).coord 0 x) • (1 : ℝ)) = _
    rw [show (mirror unitSeg).coord 1 x = 2 - x by linarith, coord_mirror_zero, coord_unitSeg_zero]
    simp
  refine Iff.trans ⟨fun h => ⟨h.trace_eq, h.trace_eq_zero⟩, fun h => ⟨h.1, h.2⟩⟩
    (traces_two_iff.trans ?_)
  rw [h, h, h1, h1]
  norm_num

/-- **The discrete velocities are conforming**: the two elements on two intervals. -/
theorem mini_line {v : Bool → ℝ → ℝ}
    (hv : v ∈ miniVelocity (n := 0) (twoMesh unitSeg) (twoBoundary unitSeg)) :
    v false 0 = 0 ∧ v true 2 = 0 ∧ v false 1 = v true 1 :=
  (isVelocity_two_iff.1 (isVelocity_of_mem_mini hv)).2

theorem br_line {ν : Set ℝ → ℝ} {v : Bool → ℝ → ℝ}
    (hv : v ∈ brVelocity (n := 0) (twoMesh unitSeg) ν (twoBoundary unitSeg)) :
    v false 0 = 0 ∧ v true 2 = 0 ∧ v false 1 = v true 1 :=
  (isVelocity_two_iff.1 (isVelocity_of_mem_br hv)).2

/-! ## Any dimension -/

section Any

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **The discrete velocities on one simplex** are zero in the vertices. -/
theorem mini_vertex (c : AffineBasis (Fin (n + 2)) ℝ V) {v : Unit → V → V}
    (hv : v ∈ miniVelocity (oneMesh c) (oneBoundary c)) (i : Fin (n + 2)) : v () (c i) = 0 := by
  obtain ⟨j, hj⟩ := exists_ne i
  obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hj.symm
  exact (isVelocity_of_mem_mini hv).trace_eq_zero () j ⟨j, rfl⟩ _
    (subset_convexHull ℝ _ ⟨k, congrArg c hk⟩)

theorem br_vertex (c : AffineBasis (Fin (n + 2)) ℝ V) {ν : Set V → V} {v : Unit → V → V}
    (hv : v ∈ brVelocity (oneMesh c) ν (oneBoundary c)) (i : Fin (n + 2)) : v () (c i) = 0 := by
  obtain ⟨j, hj⟩ := exists_ne i
  obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hj.symm
  exact (isVelocity_of_mem_br hv).trace_eq_zero () j ⟨j, rfl⟩ _
    (subset_convexHull ℝ _ ⟨k, congrArg c hk⟩)

/-! ### The bubbles of the edges -/

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] in
/-- Without boundary every edge is inside. -/
theorem innerEdge_empty (x y : V) : innerEdge ∅ x y = 1 := by
  rw [innerEdge, ite_eq_right fun ⟨_, h, _⟩ => Set.notMem_empty _ h]

/-- **On one simplex** of dimension at least two every edge is on the boundary. -/
theorem innerEdge_oneMesh (c : AffineBasis (Fin (n + 3)) ℝ V) (i j : Fin (n + 3)) :
    innerEdge (oneBoundary c) (c i) (c j) = 0 := by
  have h : ∃ k, i ≠ k ∧ j ≠ k := by
    by_contra! h
    have h1 : (univ : Finset (Fin (n + 3))) ⊆ {i, j} := fun k _ => by
      by_cases h2 : i = k
      · simp [h2]
      · simp [h k h2]
    have h2 := (card_le_card h1).trans card_le_two
    rw [card_univ, Fintype.card_fin] at h2
    omega
  obtain ⟨k, hi, hj⟩ := h
  obtain ⟨i', hi'⟩ := Fin.exists_succAbove_eq hi
  obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hj
  rw [innerEdge, ite_eq_left ⟨_, ⟨k, rfl⟩, ⟨i', congrArg c hi'⟩, ⟨j', congrArg c hj'⟩⟩]

/-- Thus there is no bubble. -/
theorem edgeBubbleFamily_oneMesh (c : AffineBasis (Fin (n + 3)) ℝ V) (q : Unit → V →ᵃ[ℝ] ℝ)
    (x : V) : edgeBubbleFamily (n := n + 1) (oneMesh c) (oneBoundary c) q () x = 0 := by
  rw [edgeBubbleFamily, edgeBubbleField]
  simp [innerEdge_oneMesh]

/-- On two intervals the edges are the intervals, which are inside; the ends are on the
boundary. -/
theorem innerEdge_two : innerEdge (twoBoundary unitSeg) 0 1 = 1 ∧
    innerEdge (twoBoundary unitSeg) 0 0 = 0 := by
  constructor
  · rw [innerEdge, ite_eq_right]
    rintro ⟨F, hF, -, h⟩
    exact ends_two.2.2 ⟨F, hF, h⟩
  · obtain ⟨F, hF, h⟩ := ends_two.1
    rw [innerEdge, ite_eq_left ⟨F, hF, h, h⟩]

/-- **The bubble of the first interval** for the pressure `x`. -/
theorem edgeBubbleFamily_two (x : ℝ) :
    edgeBubbleFamily (n := 0) (twoMesh unitSeg) (twoBoundary unitSeg) (fun _ => .id ℝ ℝ) false x =
      -2 * (x * (1 - x)) := by
  have h := edgeBubbleField_line ![0, 1] x
  refine Eq.trans ?_ (h.trans (by simp))
  rw [edgeBubbleFamily, edgeBubbleField, edgeBubbleField]
  simp only [sum_two]
  change -(((_ * (unitSeg 0 - unitSeg 0) * _) • _ +
    (innerEdge _ (unitSeg 0) (unitSeg 1) * (unitSeg 0 - unitSeg 1) * _) • _) +
      ((innerEdge _ (unitSeg 1) (unitSeg 0) * (unitSeg 1 - unitSeg 0) * _) • _ +
        (_ * (unitSeg 1 - unitSeg 1) * _) • _)) = _
  rw [innerEdge_comm (unitSeg 1), unitSeg_zero, unitSeg_one, innerEdge_two.1]
  simp [twoMesh]

/-! ### The velocity with given divergence of Bernardi and Raugel -/

variable {𝒯 κ : Type*} [Fintype 𝒯] [Fintype κ] {b : 𝒯 → AffineBasis (Fin (n + 3)) ℝ V}
  {𝓑 : Set (Set V)} {ν : Set V → V}

theorem IsFixture.br_lift (hb : IsFixture b 𝓑) (hν : IsFaceNormal b ν) (o : OrthonormalBasis κ ℝ V)
    {u : V → V} (hu : ContDiff ℝ 1 u) (h0 : ∀ F ∈ 𝓑, ∀ x ∈ convexHull ℝ F, u x = 0) :
    ∃ C, ∀ β : ℝ, β ^ 2 * ∑ K, 1 * simplexAverage (b K) (fun x => ‖fderiv ℝ u x‖ ^ 2) ≤
        ∑ K, 1 * simplexAverage (b K) (fun x => LinearMap.trace ℝ V (fderiv ℝ u x)) ^ 2 →
      ∃ g e, IsBRFamily b ν 𝓑 g e ∧
        (∀ K, simplexAverage (b K) (fun x =>
          LinearMap.trace ℝ V (fderiv ℝ (brMeshField b ν g e K) x)) =
            simplexAverage (b K) fun x => LinearMap.trace ℝ V (fderiv ℝ u x)) ∧
        β ^ 2 * ∑ K, 1 * ∑ k, simplexAverage (b K) (fun x =>
          ‖lineDeriv ℝ (brMeshField b ν g e K) x (o k)‖ ^ 2) ≤
            C * ∑ K, 1 * simplexAverage (b K)
              (fun x => LinearMap.trace ℝ V (fderiv ℝ u x)) ^ 2 := by
  obtain ⟨h, N, ρ, γ, hr⟩ := exists_isRegularMesh b o (ω := fun _ => 1) fun _ => one_pos
  exact ⟨brStability n N ρ γ, fun β hβ => br_inf_sup hν hr
    ⟨fun _ x _ => (hu.differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt,
      fun _ => (hu.continuous_fderiv one_ne_zero).continuousOn⟩ hb.star hb.face h0
    (fun _ => rfl) hβ⟩

/-- **On two simplices**: the velocity `φ e`, where `φ` is a polynomial that is positive inside the
common face and zero on the boundary, has a discrete one with the same divergences. -/
theorem br_lift_two [FiniteDimensional ℝ V] (c : AffineBasis (Fin (n + 3)) ℝ V) (e : V) :
    ∃ ν g a, IsBRFamily (twoMesh c) ν (twoBoundary c) g a ∧
      ∀ K, simplexAverage (twoMesh c K) (fun x =>
        LinearMap.trace ℝ V (fderiv ℝ (brMeshField (twoMesh c) ν g a K) x)) =
          simplexAverage (twoMesh c K) fun x =>
            LinearMap.trace ℝ V (fderiv ℝ (fun y => twoBubble c y • e) x) := by
  obtain ⟨ν, hν⟩ := exists_faceNormal (twoMesh c)
  have hu : ContDiff ℝ 1 fun y => twoBubble c y • e := (contDiff_twoBubble c).smul contDiff_const
  have h0 : ∀ F ∈ twoBoundary c, ∀ x ∈ convexHull ℝ F, twoBubble c x • e = 0 := by
    rintro _ ⟨K, i, hi, rfl⟩ x hx
    have h := coord_eq_zero_of_mem_meshFace hx
    have h1 : twoBubble c x = 0 := by
      refine prod_eq_zero (mem_erase.2 ⟨hi, mem_univ i⟩) ?_
      cases K
      · rw [show c.coord i x = 0 from h, zero_mul]
      · rw [show (mirror c).coord i x = 0 from h, mul_zero]
    rw [h1, zero_smul]
  obtain ⟨C, h⟩ := (isFixture_twoMesh c).br_lift hν (stdOrthonormalBasis ℝ V) hu h0
  obtain ⟨g, a, h1, h2, -⟩ := h 0 (by
    rw [zero_pow two_ne_zero, zero_mul]
    positivity)
  exact ⟨ν, g, a, h1, h2⟩

/-- **On one simplex**: a discrete velocity with the mean divergence of the bubble times `e`. -/
theorem br_lift_one [FiniteDimensional ℝ V] (c : AffineBasis (Fin (n + 3)) ℝ V) (e : V) :
    ∃ ν g a, IsBRFamily (oneMesh c) ν (oneBoundary c) g a ∧
      ∀ K, simplexAverage (oneMesh c K) (fun x =>
        LinearMap.trace ℝ V (fderiv ℝ (brMeshField (oneMesh c) ν g a K) x)) =
          simplexAverage (oneMesh c K) fun x =>
            LinearMap.trace ℝ V (fderiv ℝ (fun y => NumericalAnalysis.bubble c y • e) x) := by
  obtain ⟨ν, hν⟩ := exists_faceNormal (oneMesh c)
  have hu : ContDiff ℝ 1 fun y => NumericalAnalysis.bubble c y • e :=
    (contDiff_bubble' c).smul contDiff_const
  have h0 : ∀ F ∈ oneBoundary c, ∀ x ∈ convexHull ℝ F, NumericalAnalysis.bubble c x • e = 0 := by
    rintro _ ⟨i, rfl⟩ x hx
    have h1 : c.coord i x = 0 := coord_eq_zero_of_mem_meshFace (b := oneMesh c) (K := ()) hx
    have h2 : NumericalAnalysis.bubble c x = 0 := prod_eq_zero (mem_univ i) h1
    rw [h2, zero_smul]
  obtain ⟨C, h⟩ := (isFixture_oneMesh c).br_lift hν (stdOrthonormalBasis ℝ V) hu h0
  obtain ⟨g, a, h1, h2, -⟩ := h 0 (by
    rw [zero_pow two_ne_zero, zero_mul]
    positivity)
  exact ⟨ν, g, a, h1, h2⟩

end Any

end NumericalAnalysis.Test
