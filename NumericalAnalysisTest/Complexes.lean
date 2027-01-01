/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Variational.HilbertComplex
public import NumericalAnalysis.Variational.HodgeLaplacian
public import NumericalAnalysis.Variational.Maxwell
public import NumericalAnalysisTest.Galerkin

/-!
# Hilbert complexes with numbers

The complex `ℝ → plane → ℝ` with `d₀ τ = (τ / 2, 0)` and `d₁ v = c v₁`. For `c = 0` the second
component is harmonic, for `c ≠ 0` the complex is exact.
-/

@[expose] public section

open scoped InnerProductSpace

namespace NumericalAnalysis.Test

/-- The first operator, `τ ↦ (τ / 2, 0)`. -/
noncomputable def dGrad : ℝ →L[ℝ] Plane := ContinuousLinearMap.toSpanSingleton ℝ !₂[1 / 2, 0]

/-- The second operator, `v ↦ c v₁`. -/
noncomputable def dCurl (c : ℝ) : Plane →L[ℝ] ℝ := c • EuclideanSpace.proj (𝕜 := ℝ) 1

@[simp] theorem dGrad_zero (τ : ℝ) : dGrad τ 0 = τ / 2 := by
  change τ * (1 / 2) = _
  ring

@[simp] theorem dGrad_one (τ : ℝ) : dGrad τ 1 = 0 := mul_zero τ

@[simp] theorem dCurl_apply (c : ℝ) (v : Plane) : dCurl c v = c * v 1 := rfl

theorem dCurl_dGrad (c τ : ℝ) : dCurl c (dGrad τ) = 0 := by simp

theorem inner_dGrad (τ : ℝ) (v : Plane) : ⟪dGrad τ, v⟫_ℝ = τ / 2 * v 0 := by
  rw [inner_plane]
  simp

theorem norm_dGrad (τ : ℝ) : ‖dGrad τ‖ = |τ| / 2 := by
  rw [norm_plane]
  simp [Real.sqrt_sq_eq_abs, abs_div]

theorem norm_dGrad_le (τ : ℝ) : ‖dGrad τ‖ ≤ ‖τ‖ := by
  rw [norm_dGrad, Real.norm_eq_abs]
  linarith [abs_nonneg τ]

theorem norm_dCurl_le {c : ℝ} (h0 : 0 ≤ c) (hc : c ≤ 1) (v : Plane) : ‖dCurl c v‖ ≤ ‖v‖ := by
  rw [dCurl_apply, norm_mul, Real.norm_of_nonneg h0]
  exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans (PiLp.norm_apply_le v 1)

/-! ### Poincaré's inequality -/

/-- **The best constant of the first operator is `2`.** -/
theorem poincare_dGrad : HasPoincare dGrad 2 ∧ ∀ c, HasPoincare dGrad c → 2 ≤ c := by
  refine ⟨fun τ _ => ?_, fun c h => ?_⟩
  · rw [norm_dGrad, Real.norm_eq_abs]
    linarith
  · have h1 := h 1 fun τ hτ => by
      have h2 : dGrad τ = 0 := hτ
      have h3 := congrArg (fun v : Plane => v 0) h2
      have h4 : τ = 0 := by simpa using h3
      rw [h4, inner_zero_left]
    rw [norm_dGrad, norm_one, abs_one] at h1
    linarith

theorem ker_dCurl {c : ℝ} {v : Plane} (hv : v ∈ (dCurl c).kerᗮ) : v 0 = 0 := by
  have h := hv !₂[1, 0] (by
    change dCurl c !₂[1, 0] = 0
    simp)
  rw [inner_plane] at h
  simpa using h

theorem poincare_dCurl {c : ℝ} (hc : 0 < c) : HasPoincare (dCurl c) (1 / c) := fun v hv => by
  rw [norm_plane, ker_dCurl hv, dCurl_apply, norm_mul, Real.norm_of_nonneg hc.le,
    zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs, Real.norm_eq_abs, ← mul_assoc,
    one_div_mul_cancel hc.ne', one_mul]

/-- The zero operator has every constant. -/
theorem poincare_dCurl_zero (c : ℝ) : HasPoincare (dCurl 0) c := fun v hv => by
  have h0 : dCurl 0 v = 0 := by simp
  have h1 : ⟪v, v⟫_ℝ = 0 := hv v h0
  rw [inner_self_eq_zero.1 h1, map_zero, norm_zero, norm_zero, mul_zero]

/-- In finite dimension every operator has a constant. -/
theorem poincare_exists (A : Plane →L[ℝ] Plane) : ∃ c, 0 < c ∧ HasPoincare A c :=
  exists_hasPoincare (Submodule.isClosed_of_finiteDimensional A.range)

/-- A constant gives a closed range, and a closed range gives a constant. -/
theorem poincare_closed : IsClosed (dGrad.range : Set Plane) ∧ ∃ c, 0 < c ∧ HasPoincare dGrad c :=
  ⟨poincare_dGrad.1.isClosed_range two_pos,
    exists_hasPoincare (poincare_dGrad.1.isClosed_range two_pos)⟩

/-! ### Harmonic vectors -/

/-- **For `c = 0` the harmonic space is the second axis.** -/
theorem mem_harmonic_zero (v : Plane) : v ∈ harmonic dGrad (dCurl 0) ↔ v 0 = 0 := by
  rw [mem_harmonic]
  refine ⟨fun h => ?_, fun h => ⟨by simp, fun τ => by rw [inner_dGrad, h, mul_zero]⟩⟩
  have h1 := h.2 2
  rw [inner_dGrad] at h1
  simpa using h1

/-- For `c ≠ 0` it is zero. -/
theorem harmonic_exact {c : ℝ} (hc : c ≠ 0) : harmonic dGrad (dCurl c) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
  obtain ⟨h1, h2⟩ := mem_harmonic.1 hv
  have h3 := h2 2
  rw [inner_dGrad] at h3
  exact ext_plane (by simpa using h3) (by simpa [hc] using h1)

/-! ### Discrete complexes -/

/-- The identity is a cochain projection on the whole complex. -/
theorem cochain_id (c : ℝ) : IsCochainProjection dGrad (dCurl c) ⊤ ⊤ (ContinuousLinearMap.id ℝ ℝ)
    (ContinuousLinearMap.id ℝ Plane) :=
  ⟨fun _ => trivial, fun _ => trivial, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ h => h⟩

/-- The projection on the first axis is a cochain projection. -/
theorem cochain_axis (c : ℝ) : IsCochainProjection dGrad (dCurl c) ⊤ axis
    (ContinuousLinearMap.id ℝ ℝ) (diag 1 0) := by
  refine ⟨fun _ => trivial, fun v => by simp, fun _ _ => rfl, fun v hv => ?_, fun τ => ?_,
    fun v _ => by simp⟩
  · exact ext_plane (by simp) (by simpa using (mem_axis.1 hv).symm)
  · exact ext_plane (by simp) (by simp)

/-- The projection on the second axis is not: it does not contain the gradients. -/
theorem not_cochain (π₀ : ℝ →L[ℝ] ℝ) {V₁h : Submodule ℝ Plane} (h : ∀ v ∈ V₁h, v 0 = 0) :
    ¬ IsCochainProjection dGrad (dCurl 1) ⊤ V₁h π₀ (diag 0 1) := fun hπ => by
  have h1 := h _ (hπ.map_mem (τ := 2) trivial)
  simp at h1

theorem cochain_mem (τ : ℝ) : dGrad τ ∈ axis := (cochain_axis 1).map_mem trivial

/-- **The dimension of the harmonic spaces is the same**: it is one for the whole complex, and zero
for the exact complex on the axis. -/
theorem harmonic_dim : Module.finrank ℝ (harmonic (restrictD dGrad ⊤ ⊤ fun _ _ => trivial)
    ((dCurl 0).comp (⊤ : Submodule ℝ Plane).subtypeL)) =
      Module.finrank ℝ (harmonic dGrad (dCurl 0)) :=
  finrank_harmonic_eq _ (dCurl_dGrad 0) two_pos poincare_dGrad.1 (cochain_id 0) fun q _ hq => by
    simpa using hq

theorem harmonic_dim_axis : Module.finrank ℝ (harmonic (restrictD dGrad ⊤ axis
    fun τ _ => cochain_mem τ) ((dCurl 1).comp axis.subtypeL)) = 0 := by
  rw [finrank_harmonic_eq _ (dCurl_dGrad 1) two_pos poincare_dGrad.1 (cochain_axis 1)
    fun q hq h0 => ?_, harmonic_exact one_ne_zero, finrank_bot]
  rw [harmonic_exact one_ne_zero, Submodule.mem_bot] at hq
  exact absurd hq h0

/-- **Without the condition on the projection the dimension can be wrong**: for `c = 0` on the axis
there are no harmonic vectors. -/
theorem harmonic_lost {v : axis} (hv : v ∈ harmonic (restrictD dGrad ⊤ axis
    fun τ _ => cochain_mem τ) ((dCurl 0).comp axis.subtypeL)) : v = 0 := by
  have h := ((mem_harmonic_restrict _).1 hv).2 2 trivial
  rw [inner_dGrad] at h
  exact Subtype.ext (ext_plane (by simpa using h) (by simpa using mem_axis.1 v.property))

/-! ### The Hodge Laplacian -/

theorem hodgeForm_plane (c σ τ : ℝ) (u p v q : Plane) : hodgeForm dGrad (dCurl c) σ u p τ v q =
    3 / 4 * (σ * τ) - τ / 2 * u 0 - σ / 2 * v 0 - c ^ 2 * (u 1 * v 1) - ⟪p, v⟫_ℝ - ⟪u, q⟫_ℝ := by
  rw [hodgeForm, inner_dGrad, inner_dGrad, real_inner_comm (dGrad τ) u, inner_dGrad]
  simp
  ring

/-- The form is negative on `(0, (0, 1), 0)` and positive on `(1, 0, 0)`. -/
theorem hodgeForm_signs : hodgeForm dGrad (dCurl 1) 1 0 0 1 0 0 = 3 / 4 ∧
    hodgeForm dGrad (dCurl 1) 0 !₂[0, 1] 0 0 !₂[0, 1] 0 = -1 := by
  rw [hodgeForm_plane, hodgeForm_plane]
  constructor <;> norm_num

/-- **The solution for the load `(a, b)`**, when the second component is harmonic: `σ = 2 a`,
`u = (3 a, 0)` and the harmonic part of the load is `(0, b)`. -/
theorem hodge_solution (a b : ℝ) : IsHodgeSolution dGrad (dCurl 0) (innerSL ℝ !₂[a, b]) (2 * a)
    !₂[3 * a, 0] !₂[0, b] := by
  refine ⟨(mem_harmonic_zero _).2 (by simp), fun τ => ?_, fun v => ?_, fun q hq => ?_⟩
  · rw [inner_dGrad, real_inner_comm (dGrad τ), inner_dGrad]
    simp
    ring
  · change _ = ⟪!₂[a, b], v⟫_ℝ
    rw [inner_dGrad, inner_plane, inner_plane]
    simp
  · rw [inner_plane, (mem_harmonic_zero q).1 hq]
    simp

/-- **It is the only one.** -/
theorem hodge_unique {a b σ : ℝ} {u p : Plane}
    (h : IsHodgeSolution dGrad (dCurl 0) (innerSL ℝ !₂[a, b]) σ u p) :
    σ = 2 * a ∧ u = !₂[3 * a, 0] ∧ p = !₂[0, b] := by
  obtain ⟨σ', u', p', -, -, hu⟩ := existsUnique_hodge (dCurl_dGrad 0) norm_dGrad_le one_le_two
    poincare_dGrad.1 (poincare_dCurl_zero 2) (innerSL ℝ !₂[a, b])
  obtain ⟨h1, h2, h3⟩ := hu _ _ _ h
  obtain ⟨h4, h5, h6⟩ := hu _ _ _ (hodge_solution a b)
  exact ⟨h1.trans h4.symm, h2.trans h5.symm, h3.trans h6.symm⟩

/-- For an exact complex there is no harmonic part, and the bound of the solution is explicit. -/
theorem hodge_exact (F : Plane →L[ℝ] ℝ) : ∃ (σ : ℝ) (u : Plane),
    IsHodgeSolution dGrad (dCurl 1) F σ u 0 ∧ ‖σ‖ ^ 2 + ‖u‖ ^ 2 ≤ (24 * ‖F‖) ^ 2 := by
  obtain ⟨σ, u, p, h, h1, -⟩ := existsUnique_hodge (dCurl_dGrad 1) norm_dGrad_le one_le_two
    poincare_dGrad.1 ((poincare_dCurl one_pos).mono (by norm_num)) F
  have hp := h.harmonic
  rw [harmonic_exact one_ne_zero, Submodule.mem_bot] at hp
  rw [hp] at h h1
  refine ⟨σ, u, h, ?_⟩
  rw [norm_zero, zero_pow two_ne_zero, add_zero] at h1
  exact h1.trans_eq (by norm_num)

/-- The discrete complex on the first axis. -/
noncomputable abbrev dGradAxis : (⊤ : Submodule ℝ ℝ) →L[ℝ] axis :=
  restrictD dGrad ⊤ axis fun τ _ => cochain_mem τ

/-- **The discrete `σ` is exact on the axis**, because its space is the whole one. -/
theorem hodge_sigma {a b : ℝ} {σh : (⊤ : Submodule ℝ ℝ)} {uh ph : axis}
    (hh : IsHodgeSolution dGradAxis ((dCurl 0).comp axis.subtypeL)
      ((innerSL ℝ !₂[a, b]).comp axis.subtypeL) σh uh ph) : (σh : ℝ) = 2 * a := by
  have h := hodge_norm_d_sigma_sub_le (fun τ _ => cochain_mem τ) (dCurl_dGrad 0)
    (hodge_solution a b) hh (τ := 2 * a) trivial
  rw [sub_self, norm_zero, ← map_sub, norm_dGrad] at h
  have h1 := abs_nonpos_iff.1 (by linarith : |2 * a - (σh : ℝ)| ≤ 0)
  linarith

/-- With the zero space for `σ` the error is the whole `d σ`, and the bound is attained. -/
theorem hodge_sigma_zero {a b : ℝ} {σh : (⊥ : Submodule ℝ ℝ)} {uh ph : (⊤ : Submodule ℝ Plane)}
    (hh : IsHodgeSolution (restrictD dGrad ⊥ ⊤ fun _ _ => trivial)
      ((dCurl 0).comp (⊤ : Submodule ℝ Plane).subtypeL)
      ((innerSL ℝ !₂[a, b]).comp (⊤ : Submodule ℝ Plane).subtypeL) σh uh ph) :
    ‖dGrad (2 * a) - dGrad σh‖ ≤ ‖dGrad (2 * a) - dGrad 0‖ ∧
      ‖dGrad (2 * a) - dGrad σh‖ = ‖dGrad (2 * a) - dGrad 0‖ :=
  ⟨hodge_norm_d_sigma_sub_le (fun _ _ => trivial) (dCurl_dGrad 0) (hodge_solution a b) hh
    (Submodule.zero_mem _), by rw [(Submodule.mem_bot ℝ).1 σh.property]⟩

theorem norm_diag_axis : ‖diag 1 0‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => le_of_sq_le_sq ?_ ?_
  · rw [one_mul, norm_sq_plane, norm_sq_plane, diag_zero, diag_one]
    nlinarith [sq_nonneg (v 1)]
  · positivity

theorem potential_zero (a : ℝ) : (!₂[3 * a, 0] - dGrad (6 * a) : Plane) 0 = 0 := by
  simp
  ring

/-- **The error for a harmonic space that the discrete spaces do not see**: on the axis the error is
at most `84 |b|`, and the harmonic part `(0, b)` is lost. -/
theorem hodge_lost {a b : ℝ} {σh : (⊤ : Submodule ℝ ℝ)} {uh ph : axis}
    (hh : IsHodgeSolution dGradAxis ((dCurl 0).comp axis.subtypeL)
      ((innerSL ℝ !₂[a, b]).comp axis.subtypeL) σh uh ph) :
    ‖2 * a - σh‖ + ‖!₂[3 * a, 0] - (uh : Plane)‖ + ‖!₂[0, b] - (ph : Plane)‖ ≤ 84 * |b| := by
  have h := hodge_error_projection (fun τ _ => cochain_mem τ) (dCurl_dGrad 0) norm_dGrad_le
    (fun v => by simp) one_le_two poincare_dGrad.1 (poincare_dCurl_zero 2) (cochain_axis 0) le_rfl
    ContinuousLinearMap.norm_id.le norm_diag_axis zero_le_one (μ := 1) (fun q hq => by
      have h1 : diag 1 0 q = 0 := ext_plane (by simp [(mem_harmonic_zero q).1 hq]) (by simp)
      rw [h1, sub_zero, one_mul]) (hodge_solution a b) hh (ρ := 6 * a) fun τ => by
      rw [real_inner_comm, inner_dGrad, potential_zero, mul_zero]
  refine h.trans_eq ?_
  have h1 : diag 1 0 !₂[3 * a, 0] = !₂[3 * a, 0] := ext_plane (by simp) (by simp)
  have h2 : diag 1 0 !₂[0, b] = 0 := ext_plane (by simp) (by simp)
  have h3 : diag 1 0 (dGrad (6 * a)) = dGrad (6 * a) := ext_plane (by simp) (by simp)
  have h4 : ‖(!₂[0, b] : Plane)‖ = |b| := by
    rw [norm_plane]
    simp [Real.sqrt_sq_eq_abs]
  simp only [h1, h2, h3, h4, ContinuousLinearMap.id_apply, sub_self, sub_zero, norm_zero]
  ring

/-- **On the whole complex the method is exact.** -/
theorem hodge_whole {a b : ℝ} {σh : (⊤ : Submodule ℝ ℝ)} {uh ph : (⊤ : Submodule ℝ Plane)}
    (hh : IsHodgeSolution (restrictD dGrad ⊤ ⊤ fun _ _ => trivial)
      ((dCurl 0).comp (⊤ : Submodule ℝ Plane).subtypeL)
      ((innerSL ℝ !₂[a, b]).comp (⊤ : Submodule ℝ Plane).subtypeL) σh uh ph) :
    (uh : Plane) = !₂[3 * a, 0] := by
  have h := hodge_error_projection (fun _ _ => trivial) (dCurl_dGrad 0) norm_dGrad_le
    (fun v => by simp) one_le_two poincare_dGrad.1 (poincare_dCurl_zero 2) (cochain_id 0) le_rfl
    ContinuousLinearMap.norm_id.le ContinuousLinearMap.norm_id.le le_rfl (μ := 0)
    (fun q _ => by simp) (hodge_solution a b) hh (ρ := 6 * a) fun τ => by
      rw [real_inner_comm, inner_dGrad, potential_zero, mul_zero]
  simp only [ContinuousLinearMap.id_apply, sub_self, norm_zero, mul_zero, add_zero] at h
  have h1 : ‖!₂[3 * a, 0] - (uh : Plane)‖ ≤ 0 :=
    h.trans' (by linarith [norm_nonneg (2 * a - (σh : ℝ)), norm_nonneg (!₂[0, b] - (ph : Plane))])
  exact (sub_eq_zero.1 (norm_le_zero_iff.1 h1)).symm

/-! ### Maxwell's equations -/

/-- The equations for the two components. -/
theorem curlCurl_plane (c κ a b : ℝ) (u : Plane) :
    IsCurlCurlSolution (dCurl c) κ (innerSL ℝ !₂[a, b]) u ↔
      κ * u 0 = a ∧ (c ^ 2 + κ * (1 - c ^ 2)) * u 1 = b := by
  have h (v : Plane) : ⟪dCurl c u, dCurl c v⟫_ℝ + κ * (⟪u, v⟫_ℝ - ⟪dCurl c u, dCurl c v⟫_ℝ) =
      κ * u 0 * v 0 + (c ^ 2 + κ * (1 - c ^ 2)) * u 1 * v 1 := by
    rw [inner_plane]
    simp
    ring
  have hF (v : Plane) : innerSL ℝ !₂[a, b] v = a * v 0 + b * v 1 := inner_plane _ _
  refine ⟨fun hu => ⟨?_, ?_⟩, fun ⟨h1, h2⟩ v => by rw [h, hF, h1, h2]⟩
  · have h1 := hu !₂[1, 0]
    rw [h, hF] at h1
    simpa using h1
  · have h1 := hu !₂[0, 1]
    rw [h, hF] at h1
    simpa using h1

/-- **The solution is unique**, and its bound contains the smallest of `1` and `κ`. -/
theorem curlCurl_bound {κ : ℝ} (hκ : 0 < κ) {u : Plane}
    (hu : IsCurlCurlSolution (dCurl 1) κ (innerSL ℝ !₂[1, 0]) u) : ‖u‖ ≤ 1 / min 1 κ ∧
      u = !₂[1 / κ, 0] := by
  obtain ⟨w, -, h2, h3⟩ := existsUnique_curlCurl (norm_dCurl_le zero_le_one le_rfl) hκ
    (innerSL ℝ !₂[1, 0])
  have h4 : ‖innerSL ℝ (!₂[1, 0] : Plane)‖ = 1 := by
    rw [innerSL_apply_norm, norm_plane]
    simp
  rw [h4, ← h3 u hu] at h2
  refine ⟨h2, (h3 u hu).trans (h3 _ ((curlCurl_plane _ _ _ _ _).2 ⟨?_, by simp⟩)).symm⟩
  simp [hκ.ne']

theorem curlCurl_one (a b : ℝ) : ∃ u, IsCurlCurlSolution (dCurl (1 / 2)) 1 (innerSL ℝ !₂[a, b]) u ∧
    u = !₂[a, b] := by
  obtain ⟨u, h, -⟩ := existsUnique_curlCurl (norm_dCurl_le (c := 1 / 2) (by norm_num)
    (by norm_num)) one_pos (innerSL ℝ !₂[a, b])
  obtain ⟨h1, h2⟩ := (curlCurl_plane _ _ _ _ _).1 h
  exact ⟨u, h, ext_plane (by simpa using h1) (by norm_num at h2; simpa using h2)⟩

/-- **Without the term of order zero the solution is not unique.** -/
theorem curlCurl_not_unique (t : ℝ) :
    IsCurlCurlSolution (dCurl 1) 0 (innerSL ℝ !₂[0, 1]) !₂[t, 1] :=
  (curlCurl_plane _ _ _ _ _).2 (by norm_num)

/-- **The Galerkin error on the axis**, for the solution `(a, b)`. -/
theorem curlCurl_axis {κ a b : ℝ} (hκ : 0 < κ) {uh : axis} (huh : IsCurlCurlSolution
    ((dCurl 1).comp axis.subtypeL) κ ((innerSL ℝ !₂[κ * a, b]).comp axis.subtypeL) uh) :
    min 1 κ * ‖!₂[a, b] - (uh : Plane)‖ ^ 2 ≤ max 1 κ * b ^ 2 := by
  have h := curlCurl_galerkin_error (norm_dCurl_le zero_le_one le_rfl) hκ
    ((curlCurl_plane 1 κ (κ * a) b !₂[a, b]).2 (by norm_num)) huh (v := !₂[a, 0]) (by simp)
  refine h.trans_eq (congrArg _ ?_)
  rw [norm_sq_plane]
  simp

theorem curlCurl_axis_exact {κ a : ℝ} (hκ : 0 < κ) {uh : axis} (huh : IsCurlCurlSolution
    ((dCurl 1).comp axis.subtypeL) κ ((innerSL ℝ !₂[κ * a, 0]).comp axis.subtypeL) uh) :
    (uh : Plane) = !₂[a, 0] := by
  have h := curlCurl_galerkin_error (norm_dCurl_le zero_le_one le_rfl) hκ
    ((curlCurl_plane 1 κ (κ * a) 0 !₂[a, 0]).2 (by norm_num)) huh (v := !₂[a, 0]) (by simp)
  rw [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero] at h
  have h1 : ‖!₂[a, 0] - (uh : Plane)‖ ^ 2 ≤ 0 :=
    nonpos_of_mul_nonpos_right h (lt_min one_pos hκ)
  exact (sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
    (le_antisymm h1 (sq_nonneg _))))).symm

/-- **The error of the regularization is of order one**: with the constant of Poincaré `2` the bound
is `16 κ`, and the error is `12 κ / (1 + 3 κ)`. -/
theorem curlCurl_regular {κ : ℝ} (hκ : 0 < κ) :
    ‖(!₂[0, 4 / (1 + 3 * κ)] - !₂[0, 4] : Plane)‖ ≤ κ * (1 / (1 / 2)) ^ 4 * 1 ∧
      ‖(!₂[0, 4 / (1 + 3 * κ)] - !₂[0, 4] : Plane)‖ = 12 * κ / (1 + 3 * κ) := by
  have h0 : 1 + 3 * κ ≠ 0 := by positivity
  have h4 : ‖innerSL ℝ (!₂[0, 1] : Plane)‖ = 1 := by
    rw [innerSL_apply_norm, norm_plane]
    simp
  constructor
  · have h := curlCurl_regularization (d := dCurl (1 / 2)) (F := innerSL ℝ !₂[0, 1])
      (norm_dCurl_le (by norm_num) (by norm_num)) (poincare_dCurl (by norm_num)) hκ
      (fun z hz => by
        have h1 : z 1 = 0 := by simpa using hz
        change ⟪!₂[0, 1], z⟫_ℝ = 0
        rw [inner_plane, h1]
        simp) (u := !₂[0, 4 / (1 + 3 * κ)]) ((curlCurl_plane _ _ _ _ _).2 ⟨by simp, by
        simp
        field_simp
        ring⟩) (u₀ := !₂[0, 4]) (fun z hz => by
        have h1 : z 1 = 0 := by
          have h2 : dCurl (1 / 2) z = 0 := hz
          simpa using h2
        rw [inner_plane, h1]
        simp) ((curlCurl_plane _ _ _ _ _).2 (by norm_num))
    rwa [h4] at h
  · have h1 : (4 / (1 + 3 * κ) - 4) ^ 2 = (12 * κ / (1 + 3 * κ)) ^ 2 := by
      field_simp
      ring
    rw [norm_plane]
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, sub_self]
    rw [zero_pow two_ne_zero, zero_add, h1, Real.sqrt_sq (by positivity)]

/-- When the operator is an isometry outside the kernel there is no error. -/
theorem curlCurl_regular_exact {κ b : ℝ} (hκ : 0 < κ) {u : Plane}
    (hu : IsCurlCurlSolution (dCurl 1) κ (innerSL ℝ !₂[0, b]) u) :
    ‖u - !₂[0, b]‖ ≤ κ * (1 / 1) ^ 4 * ‖innerSL ℝ (!₂[0, b] : Plane)‖ ∧ u = !₂[0, b] := by
  refine ⟨curlCurl_regularization (norm_dCurl_le zero_le_one le_rfl) (poincare_dCurl one_pos) hκ
    (fun z hz => ?_) hu (fun z hz => ?_) ((curlCurl_plane _ _ _ _ _).2 (by norm_num)), ?_⟩
  · have h1 : z 1 = 0 := by simpa using hz
    change ⟪!₂[0, b], z⟫_ℝ = 0
    rw [inner_plane, h1]
    simp
  · have h1 : z 1 = 0 := by
      have h2 : dCurl 1 z = 0 := hz
      simpa using h2
    rw [inner_plane, h1]
    simp
  · obtain ⟨h1, h2⟩ := (curlCurl_plane _ _ _ _ _).1 hu
    exact ext_plane (by simpa [hκ.ne'] using h1) (by simpa using h2)

/-- **The eigenvalues of the model**: zero with the kernel, and `c² / (1 - c²)`. -/
theorem maxwell_eigen {c : ℝ} (h1 : c ^ 2 < 1) :
    IsMaxwellEigen (dCurl c) (c ^ 2 / (1 - c ^ 2)) !₂[0, 1] := by
  refine ⟨fun h => by simpa using congrArg (fun v : Plane => v 1) h, fun v => ?_⟩
  have h2 : 1 - c ^ 2 ≠ 0 := by linarith
  rw [inner_plane]
  simp
  field_simp

theorem maxwell_kernel : IsMaxwellEigen (dCurl 1) 0 !₂[1, 0] :=
  isMaxwellEigen_zero_iff.2 ⟨fun h => by simpa using congrArg (fun v : Plane => v 0) h, by simp⟩

theorem not_maxwell_kernel (t : ℝ) : ¬ IsMaxwellEigen (dCurl 1) 0 !₂[t, 1] := fun h => by
  simpa using (isMaxwellEigen_zero_iff.1 h).2

/-- **The lower bound of the eigenvalues is attained**: for `c = 1 / 2` every eigenvalue that is not
zero is at least `1 / 3`, and `1 / 3` is an eigenvalue. -/
theorem maxwell_sharp : IsMaxwellEigen (dCurl (1 / 2)) (1 / 3) !₂[0, 1] ∧
    ∀ (l : ℝ) (u : (⊤ : Submodule ℝ Plane)), l ≠ 0 →
      IsMaxwellEigen ((dCurl (1 / 2)).comp (⊤ : Submodule ℝ Plane).subtypeL) l u → 1 / 3 ≤ l := by
  constructor
  · have h := maxwell_eigen (c := 1 / 2) (by norm_num)
    norm_num at h ⊢
    exact h
  · intro l u hl hu
    have h := maxwell_no_spurious (cochain_id (1 / 2)) (poincare_dCurl (by norm_num))
      (norm_dCurl_le (by norm_num) (by norm_num)) hl hu
    rw [ContinuousLinearMap.norm_id] at h
    norm_num at h
    linarith

/-- The second axis is a discrete space without kernel, with the zero space of the potentials. -/
theorem cochain_second (c : ℝ) : IsCochainProjection dGrad (dCurl c) ⊥ (harmonic dGrad (dCurl 0))
    0 (diag 0 1) := by
  refine ⟨fun _ => rfl, fun v => (mem_harmonic_zero _).2 (by simp), fun τ hτ => ?_, fun v hv => ?_,
    fun τ => ?_, fun v hv => by simpa using hv⟩
  · exact ((Submodule.mem_bot ℝ).1 hτ).symm
  · exact ext_plane (by simpa using ((mem_harmonic_zero v).1 hv).symm) (by simp)
  · have h : dGrad ((0 : ℝ →L[ℝ] ℝ) τ) = 0 := map_zero dGrad
    rw [h]
    exact ext_plane (by simp) (by simp)

/-- **There are no spurious eigenvalues on the second axis**, with the norm of the projection. -/
theorem maxwell_second {l : ℝ} {u : harmonic dGrad (dCurl 0)} (hl : l ≠ 0)
    (hu : IsMaxwellEigen ((dCurl (3 / 5)).comp (harmonic dGrad (dCurl 0)).subtypeL) l u) :
    9 / 16 ≤ l := by
  have h := maxwell_no_spurious (cochain_second (3 / 5)) (poincare_dCurl (by norm_num))
    (norm_dCurl_le (by norm_num) (by norm_num)) hl hu
  rw [norm_diag le_rfl zero_le_one] at h
  norm_num at h
  linarith

end NumericalAnalysis.Test
