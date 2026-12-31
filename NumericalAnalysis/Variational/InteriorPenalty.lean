/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Analysis.Inequalities

/-!
# Interior penalty discontinuous Galerkin methods

The methods are written with three linear maps on a space `W` that contains the exact solution and
the discrete space `Vh`: `G v` is the broken gradient, `T v` the average of the normal derivative on
the faces times `h ^ (1 / 2)` and `J v` the jump times `h ^ (-1 / 2)`. The form is
`(G v, G w) - (T v, J w) - θ (J v, T w) + η (J v, J w)`: symmetric for `θ = 1`, incomplete for
`θ = 0`, nonsymmetric for `θ = -1`. What is used of the discrete space is the trace inequality
`‖T v‖ ≤ C ‖G v‖`.

## Main results

* `ipForm_coercive`: coercivity for `η > ((1 + θ) C / 2) ^ 2`, with the constant.
* `abs_ipForm_le`: boundedness.
* `ip_error`: quasi-optimality in the energy norm.
-/

@[expose] public section

open scoped InnerProductSpace

namespace NumericalAnalysis

/-- The quadratic form `x ^ 2 - 2 β x y + η y ^ 2` is coercive for `η > β ^ 2`. -/
theorem sq_sub_mul_add_sq_ge {β η : ℝ} (hη : β ^ 2 ≤ η) (x y : ℝ) :
    (η - β ^ 2) / (1 + η) * (x ^ 2 + y ^ 2) ≤ x ^ 2 - 2 * β * x * y + η * y ^ 2 := by
  have h1 : 0 < 1 + η := by nlinarith [sq_nonneg β]
  have h2 : 0 < 1 + β ^ 2 := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ h1, ← sub_nonneg]
  refine nonneg_of_mul_nonneg_right (a := 1 + β ^ 2) ?_ h2
  have h3 : (1 + β ^ 2) * ((x ^ 2 - 2 * β * x * y + η * y ^ 2) * (1 + η) -
      (η - β ^ 2) * (x ^ 2 + y ^ 2)) =
      ((1 + β ^ 2) * x - β * (1 + η) * y) ^ 2 + ((η - β ^ 2) * y) ^ 2 := by ring
  rw [h3]
  positivity

variable {W H₁ H₂ : Type*} [AddCommGroup W] [Module ℝ W] [NormedAddCommGroup H₁]
  [InnerProductSpace ℝ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- The interior penalty form. -/
noncomputable def ipForm (G : W →ₗ[ℝ] H₁) (T J : W →ₗ[ℝ] H₂) (θ η : ℝ) (v w : W) : ℝ :=
  ⟪G v, G w⟫_ℝ - ⟪T v, J w⟫_ℝ - θ * ⟪J v, T w⟫_ℝ + η * ⟪J v, J w⟫_ℝ

/-- The gradient and the jump, in the space with the energy norm. -/
noncomputable def ipMap (G : W →ₗ[ℝ] H₁) (J : W →ₗ[ℝ] H₂) : W →ₗ[ℝ] WithLp 2 (H₁ × H₂) :=
  (WithLp.linearEquiv 2 ℝ (H₁ × H₂)).symm.toLinearMap ∘ₗ G.prod J

/-- The energy norm `(‖G v‖ ^ 2 + ‖J v‖ ^ 2) ^ (1 / 2)`. -/
noncomputable def ipNorm (G : W →ₗ[ℝ] H₁) (J : W →ₗ[ℝ] H₂) (v : W) : ℝ := ‖ipMap G J v‖

variable {G : W →ₗ[ℝ] H₁} {T J : W →ₗ[ℝ] H₂} {θ η C : ℝ}

theorem ipNorm_sq (G : W →ₗ[ℝ] H₁) (J : W →ₗ[ℝ] H₂) (v : W) :
    ipNorm G J v ^ 2 = ‖G v‖ ^ 2 + ‖J v‖ ^ 2 := by
  rw [ipNorm, WithLp.prod_norm_sq_eq_of_L2]
  rfl

theorem ipNorm_nonneg (v : W) : 0 ≤ ipNorm G J v := norm_nonneg _

theorem ipNorm_sub_le (u v w : W) :
    ipNorm G J (u - w) ≤ ipNorm G J (u - v) + ipNorm G J (w - v) := by
  simp only [ipNorm, map_sub]
  rw [norm_sub_rev (ipMap G J w)]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

theorem norm_le_ipNorm (v : W) : ‖G v‖ ≤ ipNorm G J v ∧ ‖J v‖ ≤ ipNorm G J v := by
  have h := ipNorm_sq G J v
  exact ⟨abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ‖J v‖]) (ipNorm_nonneg v) |>.2,
    abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ‖G v‖]) (ipNorm_nonneg v) |>.2⟩

/-- **Coercivity of the interior penalty form** at `v` with the trace inequality, with constant
`(η - β ^ 2) / (1 + η)`, `β = (1 + θ) C / 2`. -/
theorem ipForm_coercive {v : W} (hθ : 0 ≤ 1 + θ) (hη : ((1 + θ) * C / 2) ^ 2 ≤ η)
    (hT : ‖T v‖ ≤ C * ‖G v‖) :
    (η - ((1 + θ) * C / 2) ^ 2) / (1 + η) * ipNorm G J v ^ 2 ≤ ipForm G T J θ η v v := by
  have h1 : ⟪T v, J v⟫_ℝ ≤ C * ‖G v‖ * ‖J v‖ :=
    (real_inner_le_norm _ _).trans (by gcongr)
  have h2 := sq_sub_mul_add_sq_ge hη ‖G v‖ ‖J v‖
  have h3 := mul_le_mul_of_nonneg_left h1 hθ
  rw [ipNorm_sq, ipForm, real_inner_comm (T v) (J v), real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]
  linarith

/-- **Boundedness**: the first argument is measured also with `‖T v‖`, the second one satisfies the
trace inequality. -/
theorem abs_ipForm_le {v w : W} (hC : 0 ≤ C) (hη : 0 ≤ η) (hT : ‖T w‖ ≤ C * ‖G w‖) :
    |ipForm G T J θ η v w| ≤
      ((1 + |θ| * C + η) * ipNorm G J v + ‖T v‖) * ipNorm G J w := by
  obtain ⟨hGv, hJv⟩ := norm_le_ipNorm (G := G) (J := J) v
  obtain ⟨hGw, hJw⟩ := norm_le_ipNorm (G := G) (J := J) w
  have nv := ipNorm_nonneg (G := G) (J := J) v
  have nw := ipNorm_nonneg (G := G) (J := J) w
  have h1 : |⟪G v, G w⟫_ℝ| ≤ ipNorm G J v * ipNorm G J w :=
    (abs_real_inner_le_norm _ _).trans (by gcongr)
  have h2 : |⟪T v, J w⟫_ℝ| ≤ ‖T v‖ * ipNorm G J w :=
    (abs_real_inner_le_norm _ _).trans (by gcongr)
  have h3 : |θ * ⟪J v, T w⟫_ℝ| ≤ |θ| * (ipNorm G J v * (C * ipNorm G J w)) := by
    rw [abs_mul]
    gcongr
    exact (abs_real_inner_le_norm _ _).trans (by gcongr; exact hT.trans (by gcongr))
  have h4 : |η * ⟪J v, J w⟫_ℝ| ≤ η * (ipNorm G J v * ipNorm G J w) := by
    rw [abs_mul, abs_of_nonneg hη]
    gcongr
    exact (abs_real_inner_le_norm _ _).trans (by gcongr)
  rw [ipForm]
  calc _ ≤ |⟪G v, G w⟫_ℝ| + |⟪T v, J w⟫_ℝ| + |θ * ⟪J v, T w⟫_ℝ| + |η * ⟪J v, J w⟫_ℝ| :=
        (abs_add_le _ _).trans (by gcongr; exact (abs_sub _ _).trans (by gcongr; exact abs_sub _ _))
    _ ≤ ipNorm G J v * ipNorm G J w + ‖T v‖ * ipNorm G J w +
          |θ| * (ipNorm G J v * (C * ipNorm G J w)) + η * (ipNorm G J v * ipNorm G J w) := by gcongr
    _ = _ := by ring

/-- The form is linear in the first argument. -/
theorem ipForm_sub_left (u v w : W) :
    ipForm G T J θ η (u - v) w = ipForm G T J θ η u w - ipForm G T J θ η v w := by
  simp only [ipForm, map_sub, inner_sub_left]
  ring

/-- **Quasi-optimality of the interior penalty method** for a consistent method: the error is
bounded by the distance from any `vh`, measured also with `‖T (u - vh)‖`. -/
theorem ip_error {Vh : Submodule ℝ W} (hC : 0 ≤ C) (hθ : 0 ≤ 1 + θ)
    (hη : ((1 + θ) * C / 2) ^ 2 < η) (hT : ∀ v ∈ Vh, ‖T v‖ ≤ C * ‖G v‖) {u uh : W}
    (huh : uh ∈ Vh) (horth : ∀ w ∈ Vh, ipForm G T J θ η (u - uh) w = 0) {vh : W} (hvh : vh ∈ Vh) :
    ipNorm G J (u - uh) ≤ ipNorm G J (u - vh) + (1 + η) / (η - ((1 + θ) * C / 2) ^ 2) *
      ((1 + |θ| * C + η) * ipNorm G J (u - vh) + ‖T (u - vh)‖) := by
  have hη0 : 0 ≤ η := (sq_nonneg _).trans hη.le
  have hγ : 0 < (η - ((1 + θ) * C / 2) ^ 2) / (1 + η) := div_pos (sub_pos.mpr hη) (by linarith)
  have hmem : uh - vh ∈ Vh := Vh.sub_mem huh hvh
  have h1 : ipForm G T J θ η (uh - vh) (uh - vh) = ipForm G T J θ η (u - vh) (uh - vh) := by
    have h2 := horth _ hmem
    rw [ipForm_sub_left] at h2 ⊢
    rw [ipForm_sub_left (u := u)]
    linarith
  have h3 := mul_le_of_mul_sq_le (ipNorm_nonneg (uh - vh))
    (by have := ipNorm_nonneg (G := G) (J := J) (u - vh); positivity)
    ((ipForm_coercive hθ hη.le (hT _ hmem)).trans (h1.le.trans
      ((le_abs_self _).trans (abs_ipForm_le (v := u - vh) hC hη0 (hT _ hmem)))))
  refine (ipNorm_sub_le u vh uh).trans ?_
  gcongr
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith), mul_comm] at h3
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hη)]
  linarith

end NumericalAnalysis
