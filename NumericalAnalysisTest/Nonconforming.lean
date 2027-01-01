/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysisTest.Galerkin

/-!
# Nonconforming methods with numbers

Strang's second and third lemmas, interior penalty, virtual elements and the theta method, in the
plane with the first axis as discrete space.
-/

@[expose] public section

open scoped InnerProductSpace

namespace NumericalAnalysis.Test

/-! ### The second and the third lemma of Strang -/

/-- The scalar product of a vector of the plane with the vectors of the axis. -/
noncomputable def brokenInner : Plane →L[ℝ] axis →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp (ContinuousLinearMap.id ℝ Plane) axis.subtypeL

theorem brokenInner_apply (u : Plane) (v : axis) : brokenInner u v = u 0 * (v : Plane) 0 := by
  change ⟪u, (v : Plane)⟫_ℝ = _
  rw [inner_plane, mem_axis.1 v.property, mul_zero, add_zero]

theorem le_norm_brokenInner (v : axis) : 1 * ‖v‖ ≤ ‖brokenInner (v : Plane)‖ := by
  rw [one_mul]
  exact (norm_of_mem_axis v.property).trans_le (norm_on_axis (v : Plane))

/-- **The consistency error**: for the datum `c v₀` and `u = (0, 1)` the discrete solution is
`(c, 0)`; the bound contains the best approximation and the consistency error, which is also a lower
bound. -/
theorem strang_second_numbers (c : ℝ) :
    ‖(!₂[0, 1] - !₂[c, 0] : Plane)‖ ≤ (1 + ‖brokenInner‖ / 1) * ‖(!₂[0, 1] - 0 : Plane)‖ +
      ‖brokenInner !₂[c, 0] - brokenInner !₂[0, 1]‖ / 1 ∧
    ‖brokenInner !₂[c, 0] - brokenInner !₂[0, 1]‖ ≤
      ‖brokenInner‖ * ‖(!₂[0, 1] - !₂[c, 0] : Plane)‖ :=
  strang_second_of_bounded (Vh := axis) (ah := brokenInner) (u := !₂[0, 1])
    (uh := ⟨!₂[c, 0], by simp⟩) one_pos le_norm_brokenInner rfl 0

/-- Without consistency error only the best approximation remains. -/
theorem strang_second_consistent (u : Plane) :
    ‖u - !₂[u 0, 0]‖ ≤ (1 + ‖brokenInner‖) * ‖u‖ := by
  have h := (strang_second_of_bounded (Vh := axis) (ah := brokenInner) (u := u)
    (lh := brokenInner u) (uh := ⟨!₂[u 0, 0], by simp⟩) one_pos le_norm_brokenInner (by
      ext v
      rw [brokenInner_apply, brokenInner_apply]
      rfl) 0).1
  simpa using h

/-- **The error of an output from a dual problem**: for the identity the error of the first
component is the one of the datum, with equality. -/
theorem strang_third_output (l z : Plane) :
    ‖(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) (l - z)‖ ≤ 0 * ‖l - z‖ + |l 0 - z 0| := by
  refine strang_third_dual (ah := bil (diag 1 1)) (uh := l) (l := bil (diag 1 1) l)
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) rfl z fun g hg => ⟨!₂[g 1, 0], ?_, ?_⟩
  · refine le_of_eq (norm_eq_zero.2 ?_)
    ext v
    have h1 : g (v 0) = v 0 * g 1 := by
      rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
    change g (v 0) - ⟪diag 1 1 v, !₂[g 1, 0]⟫_ℝ = 0
    rw [inner_plane, h1]
    simp
  · change |⟪diag 1 1 l, !₂[g 1, 0]⟫_ℝ - ⟪diag 1 1 z, !₂[g 1, 0]⟫_ℝ| ≤ _
    have h1 : |g 1| ≤ 1 := by simpa using (g.le_opNorm 1).trans (by simpa using hg)
    rw [inner_plane, inner_plane]
    simp only [diag_zero, diag_one, one_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_zero, add_zero]
    rw [← sub_mul, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) h1

/-- With the matrix `2 1; 1 2` the dual solution is `(2, -1) / 3`. -/
theorem strang_third_full (u z : Plane) :
    ‖(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) (u - z)‖ ≤
      0 * ‖u - z‖ + |2 * (mat 2 1 1 2 (u - z)) 0 - (mat 2 1 1 2 (u - z)) 1| / 3 := by
  refine strang_third_dual (ah := bil (mat 2 1 1 2)) (uh := u) (l := bil (mat 2 1 1 2) u)
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) rfl z
    fun g hg => ⟨!₂[2 / 3 * g 1, -1 / 3 * g 1], ?_, ?_⟩
  · refine le_of_eq (norm_eq_zero.2 ?_)
    ext v
    have h1 : g (v 0) = v 0 * g 1 := by
      rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
    change g (v 0) - ⟪mat 2 1 1 2 v, !₂[2 / 3 * g 1, -1 / 3 * g 1]⟫_ℝ = 0
    rw [inner_mat, h1]
    simp
    ring
  · have h1 : |g 1| ≤ 1 := by simpa using (g.le_opNorm 1).trans (by simpa using hg)
    rw [← map_sub]
    change |⟪mat 2 1 1 2 (u - z), !₂[2 / 3 * g 1, -1 / 3 * g 1]⟫_ℝ| ≤ _
    rw [inner_plane]
    generalize mat 2 1 1 2 (u - z) = w
    have h2 : w 0 * (!₂[2 / 3 * g 1, -1 / 3 * g 1] : Plane) 0 +
        w 1 * (!₂[2 / 3 * g 1, -1 / 3 * g 1] : Plane) 1 = (2 * w 0 - w 1) / 3 * g 1 := by
      simp
      ring
    rw [h2, abs_mul, abs_div, abs_of_pos (three_pos (α := ℝ))]
    exact mul_le_of_le_one_right (by positivity) h1

/-! ### Interior penalty -/

/-- A component of a vector of the plane, as a linear map. -/
noncomputable abbrev comp (i : Fin 2) : Plane →ₗ[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap

/-- The form when the gradient and its mean are the first component and the jump is the second. -/
theorem ipForm_plane (θ η : ℝ) (u v : Plane) : ipForm (comp 0) (comp 0) (comp 1) θ η u v =
    u 0 * v 0 - u 0 * v 1 - θ * (u 1 * v 0) + η * (u 1 * v 1) := by
  simp [ipForm, comp]
  ring

theorem ipMap_plane (v : Plane) : ipMap (comp 0) (comp 1) v = WithLp.toLp 2 (v 0, v 1) := rfl

theorem ipNorm_plane (v : Plane) : ipNorm (comp 0) (comp 1) v = ‖v‖ := by
  rw [← sq_eq_sq₀ (ipNorm_nonneg v) (norm_nonneg v), ipNorm_sq, norm_sq_plane]
  simp [comp]

theorem ipMap_norm : ‖ipMap (comp 0) (comp 1) !₂[3, 4]‖ = 5 ∧
    ipNorm (comp 0) (comp 1) !₂[3, 4] = 5 := by
  have h : ipNorm (comp 0) (comp 1) !₂[3, 4] = 5 := by
    rw [ipNorm_plane, norm_plane]
    norm_num [show (25 : ℝ) = 5 ^ 2 by norm_num]
  exact ⟨h, h⟩

/-- **With a small penalty the symmetric form is not coercive**: it is negative on `(1, 1)`. -/
theorem ipForm_negative :
    ipForm (comp 0) (comp 0) (comp 1) 1 (1 / 2) !₂[1, 1] !₂[1, 1] = -1 / 2 := by
  rw [ipForm_plane]
  norm_num

/-- **The symmetric method** with penalty `2`, for the solution `(0, 1)`: the discrete solution is
`(-1, 0)`, with error `√2`, and the bound is `13`. -/
theorem ip_symmetric : ‖(!₂[0, 1] - !₂[-1, 0] : Plane)‖ ≤ 13 ∧
    ‖(!₂[0, 1] - !₂[-1, 0] : Plane)‖ = √2 := by
  constructor
  · have h := ip_error (G := comp 0) (T := comp 0) (J := comp 1) (θ := 1) (η := 2) (C := 1)
      (Vh := axis) (u := !₂[0, 1]) (uh := !₂[-1, 0]) (vh := 0) zero_le_one (by norm_num)
      (by norm_num) (fun v _ => by rw [one_mul]) (by simp) (fun w hw => by
        rw [ipForm_plane, mem_axis.1 hw]
        norm_num) axis.zero_mem
    rw [ipNorm_plane, ipNorm_plane, sub_zero] at h
    have h1 : ‖(!₂[0, 1] : Plane)‖ = 1 := by
      rw [norm_plane]
      simp
    have h2 : ‖comp 0 !₂[0, 1]‖ = 0 := by simp [comp]
    rw [h1, h2] at h
    exact h.trans (by norm_num)
  · rw [norm_plane]
    norm_num

/-- **The method without symmetry is stable for every positive penalty**: the bound for the same
solution, with the discrete solution `(1, 0)`. -/
theorem ip_nonsymmetric {η : ℝ} (hη : 0 < η) : ‖(!₂[0, 1] - !₂[1, 0] : Plane)‖ ≤
    1 + (1 + η) / η * (2 + η) := by
  have h := ip_error (G := comp 0) (T := comp 0) (J := comp 1) (θ := -1) (η := η) (C := 1)
    (Vh := axis) (u := !₂[0, 1]) (uh := !₂[1, 0]) (vh := 0) zero_le_one (by norm_num)
    (by norm_num [hη]) (fun v _ => by rw [one_mul]) (by simp) (fun w hw => by
      rw [ipForm_plane, mem_axis.1 hw]
      norm_num) axis.zero_mem
  rw [ipNorm_plane, ipNorm_plane, sub_zero] at h
  have h1 : ‖(!₂[0, 1] : Plane)‖ = 1 := by
    rw [norm_plane]
    simp
  have h2 : ‖comp 0 !₂[0, 1]‖ = 0 := by simp [comp]
  rw [h1, h2] at h
  refine h.trans_eq ?_
  norm_num

/-! ### Virtual elements -/

/-- The scalar product of the plane as a bilinear form. -/
noncomputable abbrev dot : LinearMap.BilinForm ℝ Plane := innerₗ Plane

theorem dot_self (v : Plane) : dot v v = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v

theorem dot_symm : dot.IsSymm := ⟨fun u v => real_inner_comm v u⟩

theorem dot_nonneg (v : Plane) : 0 ≤ dot v v := (dot_self v).ge.trans' (sq_nonneg _)

/-- The projection on the axis. -/
noncomputable abbrev onAxis : Plane →ₗ[ℝ] Plane := (diag 1 0).toLinearMap

/-- The form computed from the projection, with a stabilization `c`. -/
noncomputable def vemForm (c : ℝ) : LinearMap.BilinForm ℝ Plane :=
  dot.compl₁₂ onAxis onAxis + (c • dot).compl₁₂ (LinearMap.id - onAxis) (LinearMap.id - onAxis)

theorem vemForm_apply (c : ℝ) (u v : Plane) : vemForm c u v = u 0 * v 0 + c * (u 1 * v 1) := by
  change ⟪diag 1 0 u, diag 1 0 v⟫_ℝ + c * ⟪u - diag 1 0 u, v - diag 1 0 v⟫_ℝ = _
  rw [inner_plane, inner_plane]
  simp

/-- **The constants are the smallest and the largest of one and of the stabilization.** -/
theorem isVirtual_vem (c : ℝ) : IsVirtualForm dot (vemForm c) ⊤ axis (min 1 c) (max 1 c) := by
  refine isVirtualForm_stabilized dot_symm
    dot_nonneg le_top (fun v => ?_) (fun p hp => ?_) (fun v _ p hp => ?_)
    (fun v _ w _ => ?_) (fun v _ _ => le_rfl) fun v _ _ => le_rfl
  · rw [mem_axis]
    simp
  · apply ext_plane
    · simp
    · simpa using (mem_axis.1 hp).symm
  · change ⟪p, v - diag 1 0 v⟫_ℝ = 0
    rw [inner_plane, mem_axis.1 hp]
    simp
  · change c * ⟪v, w⟫_ℝ = c * ⟪w, v⟫_ℝ
    rw [real_inner_comm]

/-- **Without stabilization the lower constant is zero**: no positive constant is possible. -/
theorem not_isVirtual_zero {αl αu : ℝ} (hα : 0 < αl) :
    ¬ IsVirtualForm dot (vemForm 0) ⊤ axis αl αu := fun h => by
  have h1 := h.lower !₂[0, 1] trivial
  rw [vemForm_apply] at h1
  change αl * ⟪(!₂[0, 1] : Plane), !₂[0, 1]⟫_ℝ ≤ _ at h1
  rw [inner_plane] at h1
  norm_num at h1
  exact absurd h1 (not_le.2 hα)

/-- Two elements with the same bounds, and different stabilizations. -/
theorem isVirtual_two : IsVirtualForm
    (∑ i : Fin 2, dot.compl₁₂ (LinearMap.proj i) (LinearMap.proj i))
    (∑ i, (![vemForm 2, vemForm (1 / 2)] i).compl₁₂ (LinearMap.proj i) (LinearMap.proj i))
    (Submodule.pi Set.univ fun _ => ⊤) (Submodule.pi Set.univ fun _ => axis) (1 / 2) 2 := by
  refine isVirtualForm_sum (a := fun _ => dot) (ah := ![vemForm 2, vemForm (1 / 2)]) fun i => ?_
  have h0 := dot_nonneg
  fin_cases i
  · have h := isVirtual_vem 2
    norm_num at h
    exact ⟨h.symm, h.consistent, fun v hv => (h.lower v hv).trans' (by linarith [h0 v]), h.upper⟩
  · have h := isVirtual_vem (1 / 2)
    norm_num at h
    exact ⟨h.symm, h.consistent, by simpa using h.lower,
      fun v hv => (h.upper v hv).trans (by linarith [h0 v])⟩

/-- On a mesh of equal elements the constants are the ones of a single element. -/
theorem isVirtual_mesh (n : ℕ) (c : ℝ) : IsVirtualForm
    (∑ i : Fin n, dot.compl₁₂ (LinearMap.proj i) (LinearMap.proj i))
    (∑ i : Fin n, (vemForm c).compl₁₂ (LinearMap.proj i) (LinearMap.proj i))
    (Submodule.pi Set.univ fun _ => ⊤) (Submodule.pi Set.univ fun _ => axis) (min 1 c)
    (max 1 c) :=
  isVirtualForm_sum (a := fun _ => dot) (ah := fun _ => vemForm c) fun _ => isVirtual_vem c

theorem dot_definite (v : Plane) (h : dot v v ≤ 0) : v = 0 := by
  rw [dot_self] at h
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h (sq_nonneg _)))

/-- The virtual problem for the datum `v₀ + v₁` has only the solution `(1, 1 / c)`. -/
theorem vem_unique {c : ℝ} (hc : 0 < c) {u : Plane} (h : ∀ v, vemForm c u v = v 0 + v 1) :
    u = !₂[1, 1 / c] := by
  have h1 := (existsUnique_virtual (Vh := ⊤) (isVirtual_vem c) (lt_min one_pos hc) le_rfl
    (fun v _ => dot_definite v) ((comp 0 + comp 1).comp (Submodule.subtype ⊤))).unique
    (y₁ := ⟨u, trivial⟩) (y₂ := ⟨!₂[1, 1 / c], trivial⟩) (fun v => h v) fun v => by
      rw [vemForm_apply]
      change _ = (v : Plane) 0 + (v : Plane) 1
      simp
      field_simp
  exact congrArg Subtype.val h1

/-- On the discrete space of the polynomials the stabilization has no effect. -/
theorem vem_axis {c : ℝ} (hc : 0 < c) {u : axis} (h : ∀ v : axis, vemForm c u v = (v : Plane) 0) :
    u = ⟨!₂[1, 0], by simp⟩ :=
  (existsUnique_virtual (Vh := axis) (isVirtual_vem c) (lt_min one_pos hc) le_top
    (fun v _ => dot_definite v) ((comp 0).comp axis.subtype)).unique h fun v => by
      rw [vemForm_apply]
      change _ = (v : Plane) 0
      simp

theorem formNorm_dot (v : Plane) : formNorm dot v = ‖v‖ := (norm_eq_sqrt_real_inner v).symm

/-- **The error of the virtual element method** with the stabilization `2`, for the solution
`(1, 1)`: it is `1 / 2`, and the bound is `3`. -/
theorem vem_error : ‖(!₂[1, 1] - !₂[1, 1 / 2] : Plane)‖ ≤ 3 ∧
    ‖(!₂[1, 1] - !₂[1, 1 / 2] : Plane)‖ = 1 / 2 := by
  constructor
  · have h := virtual_error (isVirtual_vem 2) dot_symm
      dot_nonneg (by norm_num) (by norm_num) (Vh := ⊤) le_rfl le_top
      (f := fun v => v 0 + v 1) (fh := fun v => v 0 + v 1) (F := 0) le_rfl (u := !₂[1, 1])
      (uh := !₂[1, 1 / 2]) (uI := !₂[1, 1]) (up := !₂[1, 0]) trivial (fun v _ => by
        change ⟪(!₂[1, 1] : Plane), v⟫_ℝ = _
        rw [inner_plane]
        simp) (fun v _ => by
        rw [vemForm_apply]
        norm_num
        ring) (fun v _ => by simp) trivial (by simp)
    rw [formNorm_dot, formNorm_dot, formNorm_dot] at h
    have h1 : ‖(!₂[1, 1] - !₂[1, 0] : Plane)‖ = 1 := by
      rw [norm_plane]
      simp
    rw [h1, sub_self, norm_zero] at h
    exact h.trans (by norm_num)
  · rw [norm_plane]
    norm_num [show (4 : ℝ) = 2 ^ 2 by norm_num]

/-- **The patch test**: if the solution is a polynomial the method is exact, for every
stabilization. -/
theorem vem_patch {c a : ℝ} (hc : 0 < c) {uh : Plane}
    (h : ∀ v, vemForm c uh v = a * v 0) : uh = !₂[a, 0] := by
  have h1 := virtual_error (isVirtual_vem c) dot_symm
    dot_nonneg (lt_min one_pos hc) (zero_le_one.trans (le_max_left _ _))
    (Vh := ⊤) le_rfl le_top (f := fun v => a * v 0) (fh := fun v => a * v 0) (F := 0) le_rfl
    (u := !₂[a, 0]) (uh := uh) (uI := !₂[a, 0]) (up := !₂[a, 0]) trivial (fun v _ => by
      change ⟪(!₂[a, 0] : Plane), v⟫_ℝ = _
      rw [inner_plane]
      simp) (fun v _ => h v) (fun v _ => by simp) trivial (by simp)
  rw [formNorm_dot, sub_self, formNorm_dot, norm_zero, mul_zero, mul_zero, zero_div, add_zero,
    add_zero] at h1
  exact (sub_eq_zero.1 (norm_le_zero_iff.1 h1)).symm

/-! ### The theta method for the heat equation -/

/-- **A stationary solution** `(0, 1)` of the problem with the matrix `2 1; 1 2`: if the method
starts from the elliptic projection `(1 / 2, 0)` the error is always the one of the projection. -/
theorem heat_stationary {θ k : ℝ} (hθ : 1 / 2 ≤ θ) (hθ1 : θ ≤ 1) (hk : 0 < k) {U : ℕ → Plane}
    (h0 : U 0 = !₂[1 / 2, 0]) (hUh : ∀ n, U n ∈ axis) (hU : ∀ n, ∀ v ∈ axis,
      ⟪U (n + 1) - U n, v⟫_ℝ + k * bil (mat 2 1 1 2) (θ • U (n + 1) + (1 - θ) • U n) v =
        k * ⟪θ • (!₂[1, 2] : Plane) + (1 - θ) • !₂[1, 2], v⟫_ℝ) (N : ℕ) :
    ‖U N - !₂[0, 1]‖ ≤ √5 / 2 := by
  have h5 : ‖(!₂[1 / 2, 0] - !₂[0, 1] : Plane)‖ = √5 / 2 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), norm_sq_plane, div_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num
  have h := norm_galerkin_theta_sub_le (J := ContinuousLinearMap.id ℝ Plane)
    (a := bil (mat 2 1 1 2)) (Vh := axis) (u := fun _ => !₂[0, 1]) (u' := fun _ => 0)
    (f := fun _ => !₂[1, 2]) (r := fun _ => !₂[1 / 2, 0]) (ρ := √5 / 2) (σ := 0) (T := 0)
    (N := N) hθ hθ1 hk (fun v _ => (full_coercive v).trans' (by positivity)) (fun n _ v _ => by
      rw [inner_zero_left, zero_add, bil_apply]
      congr 1
      apply ext_plane <;> simp) (fun n _ => by
      rw [sub_self, smul_zero, smul_zero, add_zero, smul_zero, sub_self, norm_zero, mul_zero])
    (fun n => by simp) (fun n _ v hv => by
      rw [bil_apply, inner_mat, mem_axis.1 hv]
      norm_num) h5.le (fun n _ => by rw [sub_self, norm_zero, mul_zero]) hUh
    fun n _ v hv => hU n v hv
  simpa [h0] using h

/-- **The theta method is exact for a solution that is linear in time**: `u = t` for the equation
`u' + u = 1 + t`. -/
theorem theta_linear {θ k : ℝ} (hθ : 1 / 2 ≤ θ) (hθ1 : θ ≤ 1) (hk : 0 < k) {U : ℕ → ℝ}
    (h0 : U 0 = 0) (hU : ∀ n, U (n + 1) - U n + k * (θ * U (n + 1) + (1 - θ) * U n) =
      k * (θ * (1 + (n * k + k)) + (1 - θ) * (1 + n * k))) (N : ℕ) : U N = N * k := by
  have h := norm_galerkin_theta_sub_le (J := ContinuousLinearMap.id ℝ ℝ)
    (a := ContinuousLinearMap.mul ℝ ℝ) (Vh := ⊤) (u := fun t => t) (u' := fun _ => 1)
    (f := fun t => 1 + t) (r := fun n => n * k) (ρ := 0) (σ := 0) (T := 0) (U := U)
    (N := N) hθ hθ1 hk (fun v _ => mul_self_nonneg v) (fun n _ v _ => by
      simp
      ring) (fun n _ => by
      refine le_of_eq ?_
      simp) (fun n => trivial) (fun n _ v _ => by simp) (by simp) (fun n _ => by
      refine le_of_eq ?_
      simp
      ring_nf) (fun _ => trivial) fun n _ v _ => by
      have h1 := congrArg (· * v) (hU n)
      change v * (U (n + 1) - U n) + k * ((θ * U (n + 1) + (1 - θ) * U n) * v) =
        k * (v * (θ * (1 + (n * k + k)) + (1 - θ) * (1 + n * k)))
      linarith
  have h1 : ‖U N - N * k‖ ≤ 0 := by simpa [h0] using h
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)

end NumericalAnalysis.Test
