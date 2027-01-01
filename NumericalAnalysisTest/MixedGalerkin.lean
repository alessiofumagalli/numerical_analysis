/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysisTest.SaddlePoint

/-!
# Approximation of saddle point problems with numbers

The problem is `u + (0, p) = f`, `u₁ = g` in the plane, and the discrete space is a line: errors of
the mixed method and Fortin's operator.
-/

@[expose] public section

open scoped InnerProductSpace

namespace NumericalAnalysis.Test

/-! ### The line `x₀ = t x₁` -/

/-- The line with the vectors `(t s, s)`. -/
def line (t : ℝ) : Submodule ℝ Plane where
  carrier := {x | x 0 = t * x 1}
  add_mem' ha hb := by simp_all [mul_add]
  zero_mem' := by simp
  smul_mem' c x hx := by
    have h : x 0 = t * x 1 := hx
    simp [h, mul_left_comm]

@[simp] theorem mem_line {t : ℝ} {x : Plane} : x ∈ line t ↔ x 0 = t * x 1 := Iff.rfl

theorem norm_bil_id : ‖bil (diag 1 1)‖ = 1 := by
  rw [norm_bil, norm_diag zero_le_one le_rfl]

theorem bil_id (u v : Plane) : bil (diag 1 1) u v = u 0 * v 0 + u 1 * v 1 := by
  rw [bil_apply, inner_plane, diag_zero, diag_one, one_mul, one_mul]

theorem bil_id_self (v : Plane) : bil (diag 1 1) v v = 1 * ‖v‖ ^ 2 := by
  rw [bil_id, norm_sq_plane]
  ring

/-- The inf-sup condition on the line, with a constant that does not depend on `t`. -/
theorem line_infsup {t : ℝ} (ht : |t| ≤ 1) (q : ℝ) :
    1 / 2 * ‖q‖ ≤ ‖((constr 1).flip q).comp (line t).subtypeL‖ := by
  have h := (((constr 1).flip q).comp (line t).subtypeL).le_opNorm ⟨!₂[t, 1], by simp⟩
  have h1 : ‖(⟨!₂[t, 1], by simp⟩ : line t)‖ ≤ 2 := by
    change ‖(!₂[t, 1] : Plane)‖ ≤ 2
    refine le_of_sq_le_sq ?_ zero_le_two
    rw [norm_sq_plane]
    simp
    nlinarith [sq_abs t, abs_nonneg t]
  have h2 : (((constr 1).flip q).comp (line t).subtypeL) ⟨!₂[t, 1], by simp⟩ = q := by
    change constr 1 !₂[t, 1] q = q
    simp
  rw [h2] at h
  have h3 := h.trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
  linarith

/-- **The discrete solution on the line**: the constraint gives `(t g, g)`, and the error of the
multiplier is `t (f - t g)`. -/
theorem line_momentum (t f g p : ℝ) {v : Plane} (hv : v ∈ line t) :
    bil (diag 1 1) (!₂[f, g] - !₂[t * g, g]) v + constr 1 v (p - (p + t * (f - t * g))) = 0 := by
  rw [bil_id, constr_apply, mem_line.1 hv]
  simp
  ring

theorem line_constraint (t f g q : ℝ) : constr 1 (!₂[f, g] - !₂[t * g, g]) q = 0 := by simp

theorem line_error (t f g : ℝ) : ‖(!₂[f, g] - !₂[t * g, g] : Plane)‖ = |f - t * g| := by
  rw [norm_plane]
  simp [Real.sqrt_sq_eq_abs]

/-! ### Errors of the mixed method -/

/-- **The estimate with the best approximations**, for every vector of the line. -/
theorem mixed_line {t : ℝ} (ht : |t| ≤ 1) (f g p : ℝ) {v : Plane} (hv : v ∈ line t) :
    |f - t * g| ≤ 6 * ‖!₂[f, g] - v‖ ∧ |t * (f - t * g)| ≤ 2 * |f - t * g| := by
  have h := mixed_galerkin_error (bil (diag 1 1)) (constr 1) (line t) ⊤ (α := 1) (β := 1 / 2)
    (u := !₂[f, g]) (uh := !₂[t * g, g]) (p := p) (ph := p + t * (f - t * g)) one_pos
    (by norm_num) (fun v _ _ => (bil_id_self v).ge) (fun q _ => line_infsup ht q) (by simp)
    trivial (fun v hv => line_momentum t f g p hv) (fun q _ => line_constraint t f g q) hv
    (qh := p) trivial
  rw [norm_bil_id, norm_constr zero_le_one, sub_self, norm_zero, line_error] at h
  refine ⟨h.1.trans_eq (by ring), ?_⟩
  have h1 : ‖p - (p + t * (f - t * g))‖ = |t * (f - t * g)| := by
    rw [sub_add_cancel_left, norm_neg, Real.norm_eq_abs]
  rw [h1] at h
  exact h.2.trans_eq (by ring)

/-- **The two errors with numbers**: for `f = (1, 0)` and `g = 0` on the line `x₀ = x₁` both are
equal to one, and the best approximation is `1 / √2`. -/
theorem mixed_diagonal : ‖(!₂[1, 0] - 0 : Plane)‖ ≤
      (1 + ‖bil (diag 1 1)‖ / 1) * (1 + ‖constr 1‖ / (1 / 2)) *
        ‖(!₂[1, 0] - !₂[1 / 2, 1 / 2] : Plane)‖ + ‖constr 1‖ / 1 * ‖(0 : ℝ) - 0‖ ∧
    ‖(!₂[1, 0] - !₂[1 / 2, 1 / 2] : Plane)‖ ^ 2 = 1 / 2 := by
  refine ⟨(mixed_galerkin_error (bil (diag 1 1)) (constr 1) (line 1) ⊤ (u := !₂[1, 0]) (uh := 0)
    (p := 0) (ph := 1) one_pos (by norm_num) (fun v _ _ => (bil_id_self v).ge)
    (fun q _ => line_infsup (by simp) q) (line 1).zero_mem trivial (fun v hv => ?_)
    (fun q _ => by simp) (by simp) trivial).1, ?_⟩
  · rw [bil_id, constr_apply, mem_line.1 hv]
    simp
  · rw [norm_sq_plane]
    norm_num

/-- **With a vector that satisfies the constraint** the inf-sup constant is not in the bound. -/
theorem mixed_affine {t : ℝ} (f g p : ℝ) : |f - t * g| ≤ 2 * |f - t * g| := by
  have h := norm_sub_le_of_mem_affine_kernel (a := bil (diag 1 1)) (b := constr 1) (Vh := line t)
    (Qh := ⊤) (u := !₂[f, g]) (uh := !₂[t * g, g]) (p := p) (ph := p + t * (f - t * g)) one_pos
    (fun v _ _ => (bil_id_self v).ge) (by simp) trivial (fun v hv => line_momentum t f g p hv)
    (fun q _ => line_constraint t f g q) (zh := !₂[t * g, g]) (by simp)
    (fun q _ => line_constraint t f g q) (qh := p) trivial
  rw [norm_bil_id, sub_self, norm_zero, line_error] at h
  exact h.trans_eq (by ring)

/-- If the solution is on the line the method is exact. -/
theorem mixed_exact {t g p ph : ℝ} {uh : Plane} (huh : uh ∈ line t)
    (h1 : ∀ v ∈ line t, bil (diag 1 1) (!₂[t * g, g] - uh) v + constr 1 v (p - ph) = 0)
    (h2 : ∀ q, constr 1 (!₂[t * g, g] - uh) q = 0) : uh = !₂[t * g, g] := by
  have h := norm_sub_le_of_mem_affine_kernel (a := bil (diag 1 1)) (b := constr 1) (Vh := line t)
    (Qh := ⊤) one_pos (fun v _ _ => (bil_id_self v).ge) huh trivial h1 (fun q _ => h2 q)
    (zh := !₂[t * g, g]) (by simp) (fun q _ => by simp) (qh := p) trivial
  rw [sub_self, sub_self, norm_zero, norm_zero, mul_zero, mul_zero, add_zero] at h
  exact (sub_eq_zero.1 (norm_le_zero_iff.1 h)).symm

/-- The estimate with the inf-sup constant and without the multiplier. -/
theorem mixed_kernel {t : ℝ} (ht : |t| ≤ 1) (f g p : ℝ) {v : Plane} (hv : v ∈ line t) :
    |f - t * g| ≤ (1 + 1 / 1) * (1 + 1 / (1 / 2)) * ‖!₂[f, g] - v‖ := by
  have h := norm_sub_le_of_kernel_le (a := bil (diag 1 1)) (b := constr 1) (Vh := line t)
    (Qh := ⊤) (u := !₂[f, g]) (uh := !₂[t * g, g]) (p := p) (ph := p + t * (f - t * g)) one_pos
    (by norm_num) (fun v _ _ => (bil_id_self v).ge) (fun q _ => line_infsup ht q)
    (fun _ _ h q => h q trivial) (by simp) (fun v hv => line_momentum t f g p hv)
    (fun q _ => line_constraint t f g q) hv
  rwa [norm_bil_id, norm_constr zero_le_one, line_error] at h

theorem mixed_kernel_zero (f g p : ℝ) : |f| ≤ 6 * ‖(!₂[f, g] - !₂[0, g] : Plane)‖ := by
  have h := mixed_kernel (t := 0) (by simp) f g p (v := !₂[0, g]) (by simp)
  norm_num at h ⊢
  exact h

/-- **The multiplier is near its projection**: here they differ by `t (f - t g)`, and the bound is
`2 |f - t g|`. -/
theorem multiplier_line {t : ℝ} (ht : |t| ≤ 1) (f g p : ℝ) :
    ‖p + t * (f - t * g) - p‖ ≤ 1 / (1 / 2) * |f - t * g| := by
  have h := norm_multiplier_sub_projection_le (a := bil (diag 1 1)) (b := constr 1)
    (Vh := line t) (Qh := ⊤) (u := !₂[f, g]) (uh := !₂[t * g, g]) (p := p)
    (ph := p + t * (f - t * g)) (by norm_num) (fun q _ => line_infsup ht q) trivial
    (fun v hv => line_momentum t f g p hv) (rh := p) trivial (fun v _ => by simp)
  rwa [norm_bil_id, line_error] at h

/-- On the line `x₀ = 0` the multiplier is exact when `f = 0`. -/
theorem multiplier_exact {g p ph : ℝ} (h : ∀ v ∈ line 0,
    bil (diag 1 1) (!₂[0, g] - !₂[0, g]) v + constr 1 v (p - ph) = 0) : ph = p := by
  have h1 := norm_multiplier_sub_projection_le (a := bil (diag 1 1)) (b := constr 1)
    (Vh := line 0) (Qh := ⊤) (by norm_num) (fun q _ => line_infsup (by simp) q) trivial h (rh := p)
    trivial (fun v _ => by simp)
  rw [sub_self, norm_zero, mul_zero] at h1
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)

/-- **The error of the first component with the dual problem**, whose solution is `(1, 0)`. -/
theorem dual_first (t f g p : ℝ) : |f - t * g| ≤
    ‖bil (diag 1 1)‖ * |f - t * g| * ‖(!₂[1, 0] - 0 : Plane)‖ +
      ‖constr 1‖ * |f - t * g| * ‖(0 : ℝ) - 0‖ +
        ‖constr 1‖ * ‖(!₂[1, 0] - 0 : Plane)‖ * ‖p - (p + t * (f - t * g))‖ := by
  have h := abs_dual_error_le (a := bil (diag 1 1)) (b := constr 1) (Vh := line t) (Qh := ⊤)
    (u := !₂[f, g]) (uh := !₂[t * g, g]) (p := p) (ph := p + t * (f - t * g))
    (fun v hv => line_momentum t f g p hv) (fun q _ => line_constraint t f g q)
    (l := fun z => z.1 0) (w := !₂[1, 0]) (wh := 0) (r := 0) (rh := 0)
    (fun v q => by rw [bil_id]; simp) (line t).zero_mem trivial
  rw [line_error] at h
  refine h.trans_eq' ?_
  simp

/-- **If the dual solution is in the discrete spaces the output is exact**: the multiplier on the
line `x₀ = 0`. -/
theorem dual_exact (f g p : ℝ) : |p - (p + 0 * (f - 0 * g))| ≤ 0 := by
  have h := abs_dual_error_le (a := bil (diag 1 1)) (b := constr 1) (Vh := line 0) (Qh := ⊤)
    (u := !₂[f, g]) (uh := !₂[0 * g, g]) (p := p) (ph := p + 0 * (f - 0 * g))
    (fun v hv => line_momentum 0 f g p hv) (fun q _ => line_constraint 0 f g q)
    (l := fun z => z.2) (w := !₂[0, 1]) (wh := !₂[0, 1]) (r := -1) (rh := -1)
    (fun v q => by rw [bil_id]; simp) (by simp) trivial
  simpa only [sub_self, norm_zero, mul_zero, zero_mul, add_zero] using h

/-! ### Fortin's operator -/

/-- **Fortin's operator of the line**, `v ↦ (t v₁, v₁)`, with norm at most `√2`. -/
theorem isFortin_line {t : ℝ} (ht : |t| ≤ 1) (Qh : Submodule ℝ ℝ) :
    IsFortin (constr 1) (line t) Qh (mat 0 t 0 1) √2 := by
  refine ⟨fun v => by simp, fun v q _ => by simp, fun v => ?_⟩
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt zero_le_two, norm_sq_plane, norm_sq_plane]
  have h1 : t ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg t) ht
  simp
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sq_nonneg (v 1)), sq_nonneg (v 0)]

/-- The constant is attained on the line `x₀ = x₁`. -/
theorem isFortin_sharp {C : ℝ} (h : IsFortin (constr 1) (line 1) ⊤ (mat 0 1 0 1) C) : √2 ≤ C := by
  have h1 := h.bound !₂[0, 1]
  rw [norm_plane, norm_plane] at h1
  norm_num at h1
  exact h1

/-- **A uniform inf-sup condition from Fortin's operators**, for lines that depend on a
parameter. -/
theorem uniform_lines : UniformInfSup (constr 1) (fun n : ℕ => line (1 / (n + 1))) fun _ => ⊤ := by
  refine uniformInfSup_of_isFortin (Pi := fun n => mat 0 (1 / (n + 1)) 0 1) (C := √2)
    (by positivity) one_pos (constr_infsup zero_le_one) fun n => isFortin_line ?_ ⊤
  rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
  linarith [n.cast_nonneg (α := ℝ)]

theorem uniform_signs : UniformInfSup (constr 2) (fun s : ℤˣ => line (s : ℤ)) fun _ => ⊤ := by
  refine uniformInfSup_of_isFortin (Pi := fun s => mat 0 (s : ℤ) 0 1) (C := √2)
    (by positivity) two_pos (constr_infsup zero_le_two) fun s => ?_
  have h := isFortin_line (t := (s : ℤ)) (by rcases Int.units_eq_one_or s with h | h <;> simp [h]) ⊤
  exact ⟨h.mem, fun v q _ => by simp, h.bound⟩

/-- **Spaces that are not uniformly stable**: the lines that go to the kernel of the constraint. -/
theorem not_uniform_lines : ¬ UniformInfSup (constr 1) (fun n : ℕ => line n) fun _ => ⊤ := by
  rintro ⟨β, hβ, h⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / β)
  have h1 := h n 1 trivial
  have h2 : ‖((constr 1).flip 1).comp (line n).subtypeL‖ ≤ 1 / n := by
    have hn0 : 0 < (n : ℝ) := (by positivity : 0 < 1 / β).trans hn
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    change ‖constr 1 (v : Plane) 1‖ ≤ 1 / n * ‖(v : Plane)‖
    rw [constr_apply, one_mul, mul_one, div_mul_eq_mul_div, one_mul, le_div_iff₀ hn0]
    refine le_of_eq_of_le ?_ (PiLp.norm_apply_le (v : Plane) 0)
    rw [mem_line.1 v.property, norm_mul, Real.norm_of_nonneg hn0.le, mul_comm]
  rw [norm_one, mul_one] at h1
  have h3 := h1.trans h2
  have hn0 : 0 < (n : ℝ) := (by positivity : 0 < 1 / β).trans hn
  rw [div_lt_iff₀ hβ] at hn
  rw [le_div_iff₀ hn0] at h3
  linarith

/-- The error with Fortin's operator: for the solution `(1, 0)` both sides are known, `1` and
`2`. -/
theorem fortin_error (f g p : ℝ) :
    |f - 1 * g| ≤ (1 + 1 / 1) * ‖!₂[f, g] - mat 0 1 0 1 !₂[f, g]‖ := by
  have h := (isFortin_line (t := 1) (by simp) ⊤).norm_sub_le (a := bil (diag 1 1))
    (u := !₂[f, g]) (uh := !₂[1 * g, g]) (p := p) (ph := p + 1 * (f - 1 * g)) one_pos
    (fun v _ _ => (bil_id_self v).ge) (fun _ _ h q => h q trivial) (by simp)
    (fun v hv => line_momentum 1 f g p hv) fun q _ => line_constraint 1 f g q
  rwa [norm_bil_id, line_error] at h

/-- If the operator does not change the solution the method is exact. -/
theorem fortin_exact {t g p ph : ℝ} (ht : |t| ≤ 1) {uh : Plane} (huh : uh ∈ line t)
    (h1 : ∀ v ∈ line t, bil (diag 1 1) (!₂[t * g, g] - uh) v + constr 1 v (p - ph) = 0)
    (h2 : ∀ q, constr 1 (!₂[t * g, g] - uh) q = 0) : ‖!₂[t * g, g] - uh‖ = 0 := by
  have h := (isFortin_line ht ⊤).norm_sub_le (a := bil (diag 1 1)) one_pos
    (fun v _ _ => (bil_id_self v).ge) (fun _ _ h q => h q trivial) huh h1 fun q _ => h2 q
  have h3 : mat 0 t 0 1 !₂[t * g, g] = !₂[t * g, g] := by apply ext_plane <;> simp
  rw [h3, sub_self, norm_zero, mul_zero] at h
  exact le_antisymm h (norm_nonneg _)

/-- **Fortin's trick**: the orthogonal projection on the line `x₀ = x₁`, with a correction of the
constraint; the constant is the sum of the two. -/
theorem fortin_correction : IsFortin (constr 1) (line 1) ⊤ (mat (1 / 2) (1 / 2) (1 / 2) (1 / 2) +
    (mat 0 1 0 1).comp (ContinuousLinearMap.id ℝ Plane - mat (1 / 2) (1 / 2) (1 / 2) (1 / 2)))
      (1 + 1) := by
  refine isFortin_add_correction (fun v => by simp) (fun v => by simp) (fun v q _ => by simp)
    (fun v => ?_) fun v => ?_
  · refine le_of_sq_le_sq ?_ (by positivity)
    rw [one_mul, norm_sq_plane, norm_sq_plane]
    simp
    nlinarith [sq_nonneg (v 0 - v 1)]
  · refine le_of_sq_le_sq ?_ (by positivity)
    rw [one_mul, norm_sq_plane, norm_sq_plane]
    simp
    nlinarith [sq_nonneg (v 0 + v 1)]

/-- Without a first approximation the correction is enough. -/
theorem fortin_correction_zero {t : ℝ} (ht : |t| ≤ 1) : IsFortin (constr 1) (line t) ⊤
    (0 + (mat 0 t 0 1).comp (ContinuousLinearMap.id ℝ Plane - 0)) (0 + √2) :=
  isFortin_add_correction (fun v => (line t).zero_mem) (isFortin_line ht ⊤).mem
    (fun v q _ => by simp) (fun v => by simp) fun v => by
      have h1 : v - (0 : Plane →L[ℝ] Plane) v = v := sub_zero v
      rw [h1]
      exact (isFortin_line ht ⊤).bound v

end NumericalAnalysis.Test
