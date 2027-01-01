/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FiniteElement.CrouzeixRaviartMixed
public import NumericalAnalysis.FiniteElement.RaviartThomasStability
public import NumericalAnalysisTest.LineMesh
public import NumericalAnalysisTest.SecondVectorElements

/-!
# The problem of Poisson on meshes with one and two elements

On two simplices with a common face the space of Crouzeix-Raviart with zero boundary values has
dimension one, in any dimension, thus the discrete solution has a formula. In dimension one the
discrete solutions are compared with the exact one.
-/

@[expose] public section

open Finset MeasureTheory
open scoped Nat InnerProductSpace

namespace NumericalAnalysis.Test

attribute [-simp] AffineBasis.linear_eq_sumCoords

variable {n : ℕ} {V J : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-! ## The discrete space on two simplices -/

/-- **The space of Crouzeix-Raviart on two simplices** with zero values on the boundary: one number,
the average on the common face. -/
theorem isCRFamily_two (b : AffineBasis (Fin (n + 2)) ℝ V) {g : Bool → V →ᵃ[ℝ] ℝ} :
    IsCRFamily (twoMesh b) (twoBoundary b) g ↔
      ∃ s, ∀ K, g K = crAffine (twoMesh b K) (Pi.single 0 s) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨faceAverage b (g false) 0, fun K => ?_⟩
    rw [← crAffine_faceAverage (b := twoMesh b K) (g K)]
    congr 1
    ext i
    by_cases hi : i = 0
    · subst hi
      rw [Pi.single_eq_same]
      exact h1 K false 0 0 (meshFace_zero b K false)
    · rw [Pi.single_eq_of_ne hi]
      exact h2 K i ⟨K, i, hi, rfl⟩
  · rintro ⟨s, hs⟩
    refine ⟨fun K L i j h => ?_, fun K i h => ?_⟩
    · rw [hs, hs, faceAverage_crAffine, faceAverage_crAffine]
      by_cases hKL : K = L
      · subst hKL
        rw [eq_of_meshFace_eq b h]
      · rw [eq_zero_of_meshFace_eq b hKL h, eq_zero_of_meshFace_eq b (Ne.symm hKL) h.symm]
    · rw [hs, faceAverage_crAffine, Pi.single_eq_of_ne]
      rintro rfl
      obtain ⟨L, j, hj, h1⟩ := h
      by_cases hKL : K = L
      · subst hKL
        exact hj (eq_of_meshFace_eq b h1).symm
      · exact hj (eq_zero_of_meshFace_eq b (Ne.symm hKL) h1.symm)

/-- On one simplex with zero values on the boundary there is only the zero. -/
theorem isCRFamily_one {b : AffineBasis (Fin (n + 2)) ℝ V} {g : Unit → V →ᵃ[ℝ] ℝ}
    (hg : IsCRFamily (oneMesh b) (oneBoundary b) g) (K : Unit) : g K = 0 := by
  rw [← crAffine_faceAverage (b := b) (g K), show faceAverage b (g K) = 0 from
    funext fun i => hg.2 K i (mem_oneBoundary b K i)]
  ext x
  simp [crAffine_apply]

/-! ## The problem on the interval `(0, 2)` -/

/-- The hat function on the two intervals. -/
theorem hat_unitSeg (s x : ℝ) : crAffine (twoMesh unitSeg false) (Pi.single 0 s) x = s * x ∧
    crAffine (twoMesh unitSeg true) (Pi.single 0 s) x = s * (2 - x) := by
  have h (b : AffineBasis (Fin 2) ℝ ℝ) :
      crAffine b (Pi.single 0 s) x = (1 - b.coord 0 x) * s := by
    rw [crAffine_apply, sum_eq_single 0 (fun i _ hi => by simp [hi]) (by simp)]
    simp
  constructor
  · rw [h, show twoMesh unitSeg false = unitSeg from rfl, coord_unitSeg_zero]
    ring
  · rw [h, show twoMesh unitSeg true = mirror unitSeg from rfl, coord_mirror_zero,
      coord_unitSeg_zero]
    ring

theorem hat_linear (s : ℝ) (v : ℝ) :
    (crAffine (twoMesh unitSeg false) (Pi.single 0 s)).linear v = s * v ∧
      (crAffine (twoMesh unitSeg true) (Pi.single 0 s)).linear v = -(s * v) := by
  have h (b : AffineBasis (Fin 2) ℝ ℝ) :
      (crAffine b (Pi.single 0 s)).linear v = -((b.coord 0).linear v * s) := by
    rw [crAffine_linear, sum_eq_single 0 (fun i _ hi => by simp [hi]) (by simp)]
    simp
  constructor
  · rw [h, show twoMesh unitSeg false = unitSeg from rfl, linear_coord_unitSeg_zero]
    ring
  · rw [h, show twoMesh unitSeg true = mirror unitSeg from rfl, linear_coord_mirror_zero,
      linear_coord_unitSeg_zero]
    ring

/-- The sum on an orthonormal basis, in dimension one. -/
theorem sum_basis [Fintype J] (e : OrthonormalBasis J ℝ ℝ) (g w : ℝ →ᵃ[ℝ] ℝ) :
    ∑ k, g.linear (e k) * w.linear (e k) = g.linear 1 * w.linear 1 := by
  have h (A : ℝ →ₗ[ℝ] ℝ) (x : ℝ) : A x = x * A 1 := by
    conv_lhs => rw [← mul_one x, ← smul_eq_mul, map_smul, smul_eq_mul]
  rw [sum_linear_mul_linear, h w.linear (affineGrad g), ← inner_affineGrad g 1]
  simp

/-- **The discrete solution of `-u'' = f` on `(0, 2)`** with two elements: the value in the middle
is `(∫ t f (t) + ∫ t f (2 - t)) / 2`, the one of the exact solution. -/
theorem cr_solution_two [Fintype J] (e : OrthonormalBasis J ℝ ℝ) {f : ℝ → ℝ} (hf : Continuous f)
    {g : Bool → ℝ →ᵃ[ℝ] ℝ}
    (hg : IsCRSolution volume (twoMesh unitSeg) (twoBoundary unitSeg) e (fun _ => 1)
      (fun _ => f) g) :
    g false 1 = ((∫ t in (0 : ℝ)..1, t * f t) + ∫ t in (0 : ℝ)..1, t * f (2 - t)) / 2 ∧
      g true 1 = g false 1 := by
  obtain ⟨s, hs⟩ := (isCRFamily_two unitSeg).1 hg.mem
  have h := hg.eq _ ((isCRFamily_two unitSeg).2 ⟨1, fun K => rfl⟩)
  simp only [volume_two, sum_basis, hs, one_mul, Fintype.sum_bool, (hat_linear _ _).1,
    (hat_linear _ _).2, (hat_unitSeg _ _).1, (hat_unitSeg _ _).2] at h
  rw [show twoMesh unitSeg false = unitSeg from rfl, show twoMesh unitSeg true = mirror unitSeg
    from rfl, average_unitSeg (by fun_prop), average_mirror (by fun_prop)] at h
  simp only [sub_sub_cancel] at h
  rw [hs, hs, (hat_unitSeg _ _).1, (hat_unitSeg _ _).2]
  constructor <;> linarith

/-- For a constant force `c` it is `c / 2`. -/
theorem cr_solution_const [Fintype J] (e : OrthonormalBasis J ℝ ℝ) (c : ℝ) {g : Bool → ℝ →ᵃ[ℝ] ℝ}
    (hg : IsCRSolution volume (twoMesh unitSeg) (twoBoundary unitSeg) e (fun _ => 1)
      (fun _ _ => c) g) (x : ℝ) : g false x = c / 2 * x ∧ g true x = c / 2 * (2 - x) := by
  obtain ⟨s, hs⟩ := (isCRFamily_two unitSeg).1 hg.mem
  have h := (cr_solution_two e continuous_const hg).1
  rw [hs, (hat_unitSeg _ _).1, intervalIntegral.integral_mul_const, integral_id] at h
  rw [hs, hs, (hat_unitSeg _ _).1, (hat_unitSeg _ _).2, ← mul_one s, h]
  constructor <;> ring

/-- **The solution exists and is unique**, and it has the formula of above. -/
theorem exists_cr_solution [Fintype J] (e : OrthonormalBasis J ℝ ℝ) :
    ∃ g, IsCRSolution volume (twoMesh unitSeg) (twoBoundary unitSeg) e (fun _ => 1)
      (fun _ _ => 6) g ∧ g false 1 = 3 := by
  obtain ⟨g, hg, -⟩ := existsUnique_cr_poisson (b := twoMesh unitSeg) (𝓑 := twoBoundary unitSeg)
    (e := e) volume (fun _ => one_pos) (fun _ => continuousOn_const) (reachable_twoMesh unitSeg)
    (f := fun _ _ => 6)
  exact ⟨g, hg, by rw [(cr_solution_const e 6 hg 1).1]; norm_num⟩

/-- **The exact solution** for a constant force, in divergence form, on both meshes. -/
theorem isPoissonSolution_line {𝒯 : Type*} {b : 𝒯 → AffineBasis (Fin 2) ℝ ℝ} {𝓑 : Set (Set ℝ)}
    (L c : ℝ) (h : ∀ s ∈ 𝓑, ∀ x ∈ convexHull ℝ s, x * (L - x) = 0) :
    IsPoissonSolution b 𝓑 (fun _ => 1) (fun _ _ => c) (fun x => c / 2 * (x * (L - x)))
      (fun _ x => c / 2 * (L - 2 * x)) fun _ _ => -c • ContinuousLinearMap.id ℝ ℝ where
  eq_zero s hs x hx := by rw [h s hs x hx, mul_zero]
  hasFDerivWithinAt K x _ := by
    have h1 : HasDerivAt (fun x => c / 2 * (x * (L - x))) (c / 2 * (1 * (L - x) + x * -1)) x :=
      ((hasDerivAt_id x).mul ((hasDerivAt_id x).const_sub L)).const_mul _
    rw [show c / 2 * (1 * (L - x) + x * -1) = c / 2 * (L - 2 * x) by ring] at h1
    refine (h1.hasFDerivAt.congr_fderiv ?_).hasFDerivWithinAt
    ext
    simp
  hasFDerivWithinAt_flux K x _ := by
    have h1 : HasDerivAt (fun x => c / 2 * (L - 2 * x)) (c / 2 * -(2 * 1)) x :=
      (((hasDerivAt_id x).const_mul 2).const_sub L).const_mul _
    refine (h1.hasFDerivAt.congr_fderiv ?_).hasFDerivWithinAt
    ext
    simp
  continuousOn _ := continuousOn_const
  normal _ _ _ _ _ := rfl
  divergence K x _ := by simp

/-! ## The estimates of the errors -/

/-- The norms on the meshes of the line: sums of integrals. -/
theorem brokenNorm_unit (a : ℝ) {q : ℝ → ℝ} (hq : Continuous q) :
    brokenNorm volume (oneMesh unitSeg) (fun _ => a) (fun _ => q) =
      √(a * ∫ t in (0 : ℝ)..1, q t ^ 2) := by
  rw [brokenNorm, Fintype.sum_unique, volume_unitSeg, average_unitSeg (by fun_prop), one_mul]

theorem brokenNorm_two {a : ℝ} (ha : 0 ≤ a) {q : Bool → ℝ → ℝ} (hq : ∀ K, Continuous (q K)) :
    brokenNorm volume (twoMesh unitSeg) (fun _ => a) q ^ 2 =
      a * (∫ t in (0 : ℝ)..1, q true (2 - t) ^ 2) + a * ∫ t in (0 : ℝ)..1, q false t ^ 2 := by
  have h0 := hq true
  have h1 := hq false
  rw [brokenNorm_sq volume fun _ => ha, Fintype.sum_bool, volume_two, volume_two, one_mul, one_mul,
    show twoMesh unitSeg false = unitSeg from rfl, show twoMesh unitSeg true = mirror unitSeg
    from rfl, average_unitSeg (by fun_prop), average_mirror (by fun_prop)]

theorem norm_neg_smul_id (c : ℝ) : ‖-c • ContinuousLinearMap.id ℝ ℝ‖ = |c| := by
  rw [norm_smul, ContinuousLinearMap.norm_id, norm_neg, mul_one, Real.norm_eq_abs]

theorem integral_affine_sq (a b : ℝ) :
    ∫ t in (0 : ℝ)..1, (a + b * t) ^ 2 = a ^ 2 + a * b + b ^ 2 / 3 := by
  rw [← average_unitSeg (by fun_prop)]
  have h := simplexAverage_affine_sq unitSeg
    (AffineMap.const ℝ ℝ a + b • (AffineMap.id ℝ ℝ : ℝ →ᵃ[ℝ] ℝ))
  have h1 (t : ℝ) : (AffineMap.const ℝ ℝ a + b • (AffineMap.id ℝ ℝ : ℝ →ᵃ[ℝ] ℝ)) t = a + b * t := by
    simp
  simp only [h1, Fin.sum_univ_succ] at h
  rw [h]
  simp
  ring

/-- **The estimate with one element**, where the discrete solution is zero: the energy of
`x (1 - x)` is `1 / 3`, and the bound is `4 log 2 + 4`. -/
theorem cr_error_one : (1 / 3 : ℝ) ≤ Real.log 2 * 4 + 4 := by
  have e := OrthonormalBasis.singleton (Fin 1) ℝ
  obtain ⟨g, hg, -⟩ := existsUnique_cr_poisson (b := oneMesh unitSeg) (𝓑 := oneBoundary unitSeg)
    (e := e) volume (fun _ => one_pos) (fun _ => continuousOn_const) (reachable_oneMesh unitSeg)
    (f := fun _ _ => 2) (κ := fun _ => 1)
  have h := cr_poisson_error (h := fun _ => 1) (ρ := 1) volume (isConformingMesh_oneMesh unitSeg)
    (fun _ => one_pos) (isPoissonSolution_line 1 2 zero_on_oneBoundary) hg
    (fun _ => norm_unitSeg_sub_le) fun _ i => by
      rw [one_mul]
      exact (norm_coord_two false i).le
  have h0 : g = fun _ => 0 := funext (isCRFamily_one hg.mem)
  have h1 (x : ℝ) : ‖(1 : ℝ)⁻¹ • innerSL ℝ (2 / 2 * (1 - 2 * x)) -
      (0 : ℝ →ᵃ[ℝ] ℝ).linear.toContinuousLinearMap‖ = |1 + -2 * x| := by
    rw [AffineMap.zero_linear, map_zero, sub_zero, inv_one, one_smul, innerSL_apply_norm]
    norm_num
    ring_nf
  simp only [h0, h1, norm_neg_smul_id, simplexAverage_const, sub_self] at h
  rw [brokenNorm_unit 1 (by fun_prop), brokenNorm_unit _ continuous_const,
    brokenNorm_unit _ continuous_const] at h
  simp only [sq_abs, integral_affine_sq] at h
  norm_num [poincareConstant_line] at h
  exact h

theorem linear_one (w : ℝ →ᵃ[ℝ] ℝ) : w.linear 1 = w 1 - w 0 := by
  have h := w.linear_apply_vsub 1 0
  rwa [vsub_eq_sub, vsub_eq_sub, sub_zero] at h

/-- **The estimate with two elements** on `(0, 2)`: the square of the error is `c ^ 2 / 6`, and its
bound is `2 c ^ 2 (log 2 + 1)`. -/
theorem cr_error_two [Fintype J] (e : OrthonormalBasis J ℝ ℝ) (c : ℝ) {g : Bool → ℝ →ᵃ[ℝ] ℝ}
    (hg : IsCRSolution volume (twoMesh unitSeg) (twoBoundary unitSeg) e (fun _ => 1)
      (fun _ _ => c) g) :
    brokenNorm volume (twoMesh unitSeg) (fun _ => 1) (fun K x => ‖(1 : ℝ)⁻¹ •
      innerSL ℝ (c / 2 * (2 - 2 * x)) - (g K).linear.toContinuousLinearMap‖) ^ 2 = c ^ 2 / 6 ∧
    c ^ 2 / 6 ≤ Real.log 2 * (2 * c ^ 2) + 2 * c ^ 2 := by
  have h0 : brokenNorm volume (twoMesh unitSeg) (fun _ => 1) (fun K x => ‖(1 : ℝ)⁻¹ •
      innerSL ℝ (c / 2 * (2 - 2 * x)) - (g K).linear.toContinuousLinearMap‖) ^ 2 = c ^ 2 / 6 := by
    have h1 (K : Bool) (x : ℝ) : ‖(1 : ℝ)⁻¹ • innerSL ℝ (c / 2 * (2 - 2 * x)) -
        (g K).linear.toContinuousLinearMap‖ = |c / 2 * (2 - 2 * x) - (g K).linear 1| := by
      rw [show (1 : ℝ)⁻¹ • innerSL ℝ (c / 2 * (2 - 2 * x)) - (g K).linear.toContinuousLinearMap =
        toMap (c / 2 * (2 - 2 * x) - (g K).linear 1) by ext; simp,
        ContinuousLinearMap.norm_toSpanSingleton, Real.norm_eq_abs]
    have h2 (K : Bool) : (g K).linear 1 = if K then -(c / 2) else c / 2 := by
      have h4 := cr_solution_const e c hg
      cases K
      · rw [linear_one, (h4 1).1, (h4 0).1]
        simp
      · rw [linear_one, (h4 1).2, (h4 0).2]
        simp
        ring
    simp only [h1, h2]
    rw [brokenNorm_two zero_le_one fun K => by fun_prop]
    have h5 (t : ℝ) : c / 2 * (2 - 2 * (2 - t)) - -(c / 2) = -(c / 2) + c * t := by ring
    have h6 (t : ℝ) : c / 2 * (2 - 2 * t) - c / 2 = c / 2 + -c * t := by ring
    simp only [ite_true, Bool.false_eq_true, ite_false, sq_abs, h5, h6, integral_affine_sq]
    ring
  refine ⟨h0, ?_⟩
  have h := cr_poisson_error (h := fun _ => 1) (ρ := 1) volume (isConformingMesh_twoMesh unitSeg)
    (fun _ => one_pos) (isPoissonSolution_line 2 c zero_on_twoBoundary) hg
    norm_twoMesh_sub_le fun K i => by rw [one_mul, norm_coord_two]
  have h7 : brokenNorm volume (twoMesh unitSeg) (fun _ => (1 : ℝ) ^ 2 / 1)
      (fun _ _ => ‖-c • ContinuousLinearMap.id ℝ ℝ‖) ^ 2 = 2 * c ^ 2 := by
    rw [brokenNorm_two (by norm_num) fun _ => continuous_const]
    simp only [norm_neg_smul_id, sq_abs, intervalIntegral.integral_const]
    norm_num
    ring
  have h8 : brokenNorm volume (twoMesh unitSeg) (fun _ => (1 : ℝ) ^ 2 / 1)
      (fun K _ => c - simplexAverage (twoMesh unitSeg K) fun _ => c) = 0 := by
    simp [brokenNorm, simplexAverage_const]
  rw [h0, h8, mul_zero, add_zero, one_mul, h7] at h
  rwa [zero_add, poincareConstant_line] at h

/-- **In dimension one the interpolation is the discrete solution**: both are exact in the nodes. -/
theorem cr_superclose_two [Fintype J] (e : OrthonormalBasis J ℝ ℝ) (c : ℝ) {g : Bool → ℝ →ᵃ[ℝ] ℝ}
    (hg : IsCRSolution volume (twoMesh unitSeg) (twoBoundary unitSeg) e (fun _ => 1)
      (fun _ _ => c) g) (K : Bool) :
    crInterp (twoMesh unitSeg K) (fun x => c / 2 * (x * (2 - x))) = g K := by
  have h1 := isCRFamily_crInterp (b := twoMesh unitSeg) (Γ := twoBoundary unitSeg)
    (u := fun x => c / 2 * (x * (2 - x))) fun s hs x hx => by
      rw [zero_on_twoBoundary s hs x hx, mul_zero]
  obtain ⟨s, hs⟩ := (isCRFamily_two unitSeg).1 h1
  obtain ⟨r, hr⟩ := (isCRFamily_two unitSeg).1 hg.mem
  have h2 : s = c / 2 := by
    have h3 : crInterp (twoMesh unitSeg false) _ 1 = _ := congrArg (fun g => g 1) (hs false)
    rw [(hat_unitSeg _ _).1, show twoMesh unitSeg false = unitSeg from rfl, crInterp_unitSeg] at h3
    linarith
  have h4 := (cr_solution_const e c hg 1).1
  rw [hr, (hat_unitSeg _ _).1] at h4
  exact (hs K).trans (by rw [hr, h2, show r = c / 2 by linarith])

/-! ## The mixed form -/

/-- **The flux from the discrete solution** is the exact one, `c (1 - x)`. -/
theorem mariniFlux_line [Fintype J] (e : OrthonormalBasis J ℝ ℝ) (c : ℝ) {g : Bool → ℝ →ᵃ[ℝ] ℝ}
    (hg : IsCRSolution volume (twoMesh unitSeg) (twoBoundary unitSeg) e (fun _ => 1)
      (fun _ _ => c) g) (K : Bool) (x : ℝ) :
    mariniFlux (twoMesh unitSeg) (fun _ => 1) (fun _ => c) g K x = c * (1 - x) := by
  have h1 (w : ℝ →ᵃ[ℝ] ℝ) : affineGrad w = w 1 - w 0 := by
    rw [← linear_one, ← inner_affineGrad w 1]
    simp
  have h4 := cr_solution_const e c hg
  have h5 : simplexAverage unitSeg (fun x => x) = 1 / 2 := by
    rw [average_unitSeg (by fun_prop), integral_id]
    norm_num
  rw [mariniFlux, h1]
  cases K
  · rw [show twoMesh unitSeg false = unitSeg from rfl, h5, (h4 1).1, (h4 0).1]
    simp
    ring
  · rw [show twoMesh unitSeg true = mirror unitSeg from rfl, average_mirror_id, (h4 1).2,
      (h4 0).2]
    simp
    ring

/-- **The mixed method on two intervals**: the flux is exact, and the pressures are the averages
`c / 3` of the exact solution. -/
theorem rt0_solution_two (c : ℝ) {v : Bool → ℝ → ℝ} {p : Bool → ℝ}
    (h : IsRT0Solution volume (twoMesh unitSeg) (fun _ => 1) (fun _ => c) v p) (K : Bool) (x : ℝ) :
    v K x = c * (1 - x) ∧ p K = c / 3 := by
  have e := OrthonormalBasis.singleton (Fin 1) ℝ
  obtain ⟨g, hg, -⟩ := existsUnique_cr_poisson (b := twoMesh unitSeg) (𝓑 := twoBoundary unitSeg)
    (e := e) volume (fun _ => one_pos) (fun _ => continuousOn_const) (reachable_twoMesh unitSeg)
    (f := fun _ _ => c) (κ := fun _ => 1)
  have h1 := IsCRSolution.isRT0Solution volume (isConformingMesh_twoMesh unitSeg)
    (boundary_twoMesh unitSeg) (fun _ => one_ne_zero) hg
  have h2 := (existsUnique_rt0_mixed volume (isConformingMesh_twoMesh unitSeg)
    (boundary_twoMesh unitSeg) (fun _ => one_pos) (reachable_twoMesh unitSeg) fun _ => c).unique
    (y₁ := (v, p)) (y₂ := (_, _)) h h1
  rw [Prod.mk.injEq] at h2
  refine ⟨(congrFun (congrFun h2.1 K) x).trans (mariniFlux_line e c hg K x), ?_⟩
  refine (congrFun h2.2 K).trans ?_
  have h3 (a : ℝ) : ∫ t in (0 : ℝ)..1, ‖t - a‖ ^ 2 = 1 / 3 - a + a ^ 2 := by
    have h4 := integral_affine_sq (-a) 1
    rw [← show (fun t => ‖t - a‖ ^ 2) = fun t => (-a + 1 * t) ^ 2 by
      ext t; rw [Real.norm_eq_abs, sq_abs]; ring] at h4
    rw [h4]
    ring
  have h5 := cr_solution_const e c hg
  cases K
  · rw [show twoMesh unitSeg false = unitSeg from rfl]
    rw [show ⇑(g false) = fun x => c / 2 * x from funext fun x => (h5 x).1,
      average_unitSeg (by fun_prop), average_unitSeg (f := fun x => x) (by fun_prop),
      average_unitSeg (by fun_prop), integral_id, h3, intervalIntegral.integral_const_mul,
      integral_id]
    norm_num
    ring
  · have h6 (t : ℝ) : ‖2 - t - 3 / 2‖ ^ 2 = ‖t - 1 / 2‖ ^ 2 := by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      ring
    have h7 (t : ℝ) : 2 - (2 - t) = t := by ring
    rw [show twoMesh unitSeg true = mirror unitSeg from rfl]
    rw [show ⇑(g true) = fun x => c / 2 * (2 - x) from funext fun x => (h5 x).2,
      average_mirror_id, average_mirror (by fun_prop), average_mirror (by fun_prop)]
    simp only [h6, h7]
    rw [h3, intervalIntegral.integral_const_mul, integral_id]
    norm_num
    ring

/-- **No force, no flux**, on two simplices of any dimension and with any conductivities. -/
theorem rt0_solution_zero [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (μ : Measure V) [μ.IsAddHaarMeasure] (b : AffineBasis (Fin (n + 2)) ℝ V) {κ : Bool → ℝ}
    (hκ : ∀ K, 0 < κ K) {v : Bool → V → V} {p : Bool → ℝ}
    (h : IsRT0Solution μ (twoMesh b) κ (fun _ => 0) v p) : v = 0 ∧ p = 0 := by
  have h1 := (existsUnique_rt0_mixed μ (isConformingMesh_twoMesh b) (boundary_twoMesh b) hκ
    (reachable_twoMesh b) fun _ => 0).unique (y₁ := (v, p)) (y₂ := (0, 0)) h
    ⟨⟨fun _ => Submodule.zero_mem _, fun _ _ _ _ _ _ _ => rfl⟩, fun K x => by simp, fun q _ => by
      simp [simplexAverage]⟩
  exact Prod.mk.inj h1

/-! ## Stability of RT0 -/

/-- The constant of the stability, in dimension one and two. -/
theorem rt0Stability_values (γ R : ℝ) : rt0Stability 0 γ R = 24 * γ * R ^ 2 ∧
    rt0Stability 1 γ R = 21 / 2 * γ * R ^ 2 := by
  constructor <;> rw [rt0Stability] <;> norm_num <;> ring

theorem heights_two [Fintype J] (o : OrthonormalBasis J ℝ ℝ) (K : Bool) :
    ∑ k, ∑ i, ((twoMesh unitSeg K).coord i).linear (o k) ^ 2 = 2 := by
  rw [sum_comm]
  have h (i : Fin 2) : ∑ k, ((twoMesh unitSeg K).coord i).linear (o k) ^ 2 = 1 := by
    have h1 (c : ℝ) : ‖toMap c‖ = |c| := by
      rw [ContinuousLinearMap.norm_toSpanSingleton, Real.norm_eq_abs]
    have h2 := norm_coord_two K i
    rw [show ((twoMesh unitSeg K).coord i).linear.toContinuousLinearMap =
      toMap (((twoMesh unitSeg K).coord i).linear 1) by ext; simp, h1] at h2
    simp only [sq]
    rw [sum_basis, ← sq, ← sq_abs, h2, one_pow]
  simp only [h]
  simp

/-- **RT0 and the constants are a stable pair on two intervals**, without hypotheses left: the
constant is `49`. -/
theorem rt0_stable_two (q : Bool → ℝ) : ∃ (v : Bool → ℝ → ℝ) (g : Bool → ℝ),
    IsRT0Family (twoMesh unitSeg) v ∧
      (∀ K x, LinearMap.trace ℝ ℝ (fderiv ℝ (v K) x) = g K) ∧
      q true * g true + q false * g false = q true ^ 2 + q false ^ 2 ∧
      simplexAverage (twoMesh unitSeg true) (fun x => ‖v true x‖ ^ 2) +
        simplexAverage (twoMesh unitSeg false) (fun x => ‖v false x‖ ^ 2) ≤
          49 * (q true ^ 2 + q false ^ 2) := by
  have o := OrthonormalBasis.singleton (Fin 1) ℝ
  obtain ⟨v, g, h1, h2, h3, h4⟩ := rt0_inf_sup (o := o) (x₀ := 1) (R := 1) (γ := 2) (β := 1)
    (h := fun _ => 1) (isConformingMesh_twoMesh unitSeg) (fun K i => by
      have h := norm_twoMesh_sub_le K i 1
      rwa [twoMesh_of_ne unitSeg K one_ne_zero, unitSeg_one] at h)
    norm_twoMesh_sub_le (fun K => by rw [heights_two o K]; norm_num) one_pos
    (hasInfSup_two.mono le_top) q
  simp only [Fintype.sum_bool, volume_two, one_mul] at h3 h4
  refine ⟨v, g, h1, h2, h3, h4.trans_eq ?_⟩
  rw [(rt0Stability_values _ _).1]
  norm_num

/-- **The pressures `a` and `-a`**: the flux with this divergence, zero on the boundary on the
average. -/
theorem rt0_lift_two (a : ℝ) : ∃ (v : Bool → ℝ → ℝ) (g : Bool → ℝ),
    IsRT0Family (twoMesh unitSeg) v ∧
      (∀ K x, LinearMap.trace ℝ ℝ (fderiv ℝ (v K) x) = g K) ∧ g true + g false = 0 ∧
        -a * g true + a * g false = 2 * a ^ 2 := by
  have o := OrthonormalBasis.singleton (Fin 1) ℝ
  let q : brokenContinuous (twoMesh unitSeg) ℝ :=
    ⟨fun K _ => if K then -a else a, fun _ => continuousOn_const⟩
  have hq : BrokenL2.integral volume q = 0 := by
    change ∑ K, volume.real (convexHull ℝ (Set.range (twoMesh unitSeg K))) *
      simplexAverage (twoMesh unitSeg K) (fun _ => if K then -a else a) = 0
    simp [volume_two, simplexAverage_const]
  obtain ⟨v, g, h1, h2, h3, h4, -⟩ := exists_rt0_of_lift (o := o) (x₀ := 1) (R := 1) (γ := 2)
    (β := 1) (h := fun _ => 1) (isConformingMesh_twoMesh unitSeg) (fun K i => by
      have h := norm_twoMesh_sub_le K i 1
      rwa [twoMesh_of_ne unitSeg K one_ne_zero, unitSeg_one] at h)
    norm_twoMesh_sub_le (fun K => by rw [heights_two o K]; norm_num)
    (hasInfSup_two q Submodule.mem_top hq)
  simp only [Fintype.sum_bool, volume_two, one_mul] at h3 h4
  refine ⟨v, g, h1, h2, h3, ?_⟩
  have h5 : -a * g true + a * g false = (-a) ^ 2 + a ^ 2 := h4
  rw [h5]
  ring

end NumericalAnalysis.Test
