/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Analysis.ConvexCombination

/-!
# The element BDM1 on a quadrilateral

The space on the unit square is made of the affine fields and of the two fields without divergence
`(x², -2xy)` and `(2xy, -y²)`. The normal component on each edge is affine, and the eight degrees of
freedom are its values at the ends of the edges. On a general quadrilateral, the image of the square
by a map `F`, the space is the image by the Piola transformation, written here as a pull-back.

## Main results

* `existsUnique_bdm1Square`: unisolvence.
* `integral_divergence_bdm1Square`: commuting property.
* `norm_bdm1SquareInterp_sub_le`: interpolation error on the unit square.
* `divergence_piola`: the divergence of the pull-back is the Jacobian times the divergence.
* `integral_piola_edge`: the pull-back preserves the fluxes through the edges.
* `bilinear_jacobian_pos`: the Jacobian of a bilinear map is positive if it is so at the vertices.
-/

@[expose] public section

open MeasureTheory

namespace NumericalAnalysis

/-! ### The space on the unit square -/

/-- The fields of BDM1 on the unit square. -/
def IsBDM1Square (v : ℝ × ℝ → ℝ × ℝ) : Prop :=
  ∃ a₀ a₁ a₂ b₀ b₁ b₂ r s : ℝ, ∀ x y, v (x, y) =
    (a₀ + a₁ * x + a₂ * y + r * x ^ 2 + 2 * s * x * y,
      b₀ + b₁ * x + b₂ * y - 2 * r * x * y - s * y ^ 2)

/-- The affine function with the values `c 0` at zero and `c 1` at one. -/
def edgeLine (c : Fin 2 → ℝ) (t : ℝ) : ℝ := (1 - t) * c 0 + t * c 1

/-- The field of BDM1 with first component `edgeLine l` on the edge `x = 0` and `edgeLine r` on
`x = 1`, and second component `edgeLine d` on the edge `y = 0` and `edgeLine u` on `y = 1`. -/
noncomputable def bdm1Square (l r d u : Fin 2 → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((1 - p.1) * edgeLine l p.2 + p.1 * edgeLine r p.2 +
      (u 1 - d 1 - u 0 + d 0) / 2 * (p.1 * (1 - p.1)),
    (1 - p.2) * edgeLine d p.1 + p.2 * edgeLine u p.1 +
      (r 1 - l 1 - r 0 + l 0) / 2 * (p.2 * (1 - p.2)))

theorem isBDM1Square_bdm1Square (l r d u : Fin 2 → ℝ) : IsBDM1Square (bdm1Square l r d u) :=
  ⟨l 0, r 0 - l 0 + (u 1 - d 1 - u 0 + d 0) / 2, l 1 - l 0, d 0, d 1 - d 0,
    u 0 - d 0 + (r 1 - l 1 - r 0 + l 0) / 2, -((u 1 - d 1 - u 0 + d 0) / 2),
    (r 1 - l 1 - r 0 + l 0) / 2, fun x y => by
      simp only [bdm1Square, edgeLine, Prod.mk.injEq]
      constructor <;> ring⟩

/-- **Unisolvence of BDM1 on the square**: the normal components on the four edges are arbitrary
affine functions, and they determine the field. -/
theorem existsUnique_bdm1Square (l r d u : Fin 2 → ℝ) :
    ∃! v, IsBDM1Square v ∧ ∀ t, (v (0, t)).1 = edgeLine l t ∧ (v (1, t)).1 = edgeLine r t ∧
      (v (t, 0)).2 = edgeLine d t ∧ (v (t, 1)).2 = edgeLine u t := by
  refine ⟨bdm1Square l r d u, ⟨isBDM1Square_bdm1Square l r d u, fun t => ?_⟩, fun v hv => ?_⟩
  · simp [bdm1Square]
  · obtain ⟨⟨a₀, a₁, a₂, b₀, b₁, b₂, ρ, s, h⟩, he⟩ := hv
    have h0 := he 0
    have h1 := he 1
    simp only [h, edgeLine] at h0 h1
    ext ⟨x, y⟩ <;> simp only [h, bdm1Square, edgeLine]
    · linear_combination (1 - x) * (1 - y) * h0.1 + (1 - x) * y * h1.1 + x * (1 - y) * h0.2.1 +
        x * y * h1.2.1 + x * (1 - x) / 2 * (h1.2.2.2 - h1.2.2.1 - h0.2.2.2 + h0.2.2.1)
    · linear_combination (1 - y) * (1 - x) * h0.2.2.1 + (1 - y) * x * h1.2.2.1 +
        y * (1 - x) * h0.2.2.2 + y * x * h1.2.2.2 +
        y * (1 - y) / 2 * (h1.2.1 - h0.2.1 - h1.1 + h0.1)

/-- **The divergence** is constant: the difference of the mean values on opposite edges. -/
theorem divergence_bdm1Square (l r d u : Fin 2 → ℝ) (x y : ℝ) :
    deriv (fun x => (bdm1Square l r d u (x, y)).1) x +
      deriv (fun y => (bdm1Square l r d u (x, y)).2) y =
      (r 0 + r 1 - l 0 - l 1) / 2 + (u 0 + u 1 - d 0 - d 1) / 2 := by
  have h : ∀ a b c z : ℝ, HasDerivAt (fun x => (1 - x) * a + x * b + c * (x * (1 - x)))
      (b - a + c * (1 - 2 * z)) z := fun a b c z => by
    have h1 := (((hasDerivAt_id z).const_sub 1).mul_const a).add ((hasDerivAt_id z).mul_const b)
    have h2 := ((hasDerivAt_id z).mul ((hasDerivAt_id z).const_sub 1)).const_mul c
    refine (h1.add h2).congr_deriv ?_
    simp only [id]
    ring
  refine (congrArg₂ (· + ·) (h (edgeLine l y) (edgeLine r y) ((u 1 - d 1 - u 0 + d 0) / 2) x).deriv
    (h (edgeLine d x) (edgeLine u x) ((r 1 - l 1 - r 0 + l 0) / 2) y).deriv).trans ?_
  simp only [edgeLine]
  ring

/-! ### Interpolation -/

/-- The functions dual to the values at the ends of `[0, 1]`: `4 - 6 t` and `6 t - 2`. -/
def edgeDual (j : Fin 2) (t : ℝ) : ℝ := if j = 0 then 4 - 6 * t else 6 * t - 2

/-- The end values of the projection of `f` on affine functions in `L²(0, 1)`. -/
noncomputable def edgeDof (f : ℝ → ℝ) (j : Fin 2) : ℝ := ∫ t in (0 : ℝ)..1, f t * edgeDual j t

theorem continuous_edgeDual (j : Fin 2) : Continuous (edgeDual j) := by
  unfold edgeDual; split_ifs <;> fun_prop

theorem integral_quadratic (a b e : ℝ) :
    ∫ t in (0 : ℝ)..1, (a + b * t + e * t ^ 2) = a + b / 2 + e / 3 := by
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id,
    integral_pow, intervalIntegral.integral_const]
  norm_num
  ring

theorem edgeDof_edgeLine (c : Fin 2 → ℝ) : edgeDof (edgeLine c) = c := by
  ext j
  fin_cases j
  · have h1 : ∀ t, edgeLine c t * edgeDual 0 t =
        4 * c 0 + (4 * c 1 - 10 * c 0) * t + (6 * c 0 - 6 * c 1) * t ^ 2 := fun t => by
      simp only [edgeLine, edgeDual, ite_true]; ring
    simp only [edgeDof, Fin.zero_eta, h1, integral_quadratic]
    ring
  · have h1 : ∀ t, edgeLine c t * edgeDual 1 t =
        -2 * c 0 + (8 * c 0 - 2 * c 1) * t + (6 * c 1 - 6 * c 0) * t ^ 2 := fun t => by
      simp only [edgeLine, edgeDual, one_ne_zero, ite_false]; ring
    simp only [edgeDof, Fin.mk_one, h1, integral_quadratic]
    ring

theorem edgeDof_add {f : ℝ → ℝ} (hf : ContinuousOn f (Set.uIcc 0 1)) :
    edgeDof f 0 + edgeDof f 1 = 2 * ∫ t in (0 : ℝ)..1, f t := by
  have h : ∀ j, IntervalIntegrable (fun t => f t * edgeDual j t) volume 0 1 := fun j =>
    (hf.mul (continuous_edgeDual j).continuousOn).intervalIntegrable
  rw [edgeDof, edgeDof, ← intervalIntegral.integral_add (h 0) (h 1),
    ← intervalIntegral.integral_const_mul]
  congr 1
  ext t
  simp only [edgeDual, ite_true, one_ne_zero, ite_false]
  ring

/-- The dual functions have norm two in `L²(0, 1)`, which bounds the degrees of freedom. -/
theorem abs_edgeDof_le {f : ℝ → ℝ} {C : ℝ} (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, |f t| ≤ C) (j : Fin 2) :
    |edgeDof f j| ≤ 2 * C := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hf 0 (by simp))
  have h : ∫ t in (0 : ℝ)..1, C * (edgeDual j t ^ 2 / 4 + 1) = 2 * C := by
    fin_cases j
    · have h2 : ∀ t : ℝ, C * (edgeDual 0 t ^ 2 / 4 + 1) =
          5 * C + -12 * C * t + 9 * C * t ^ 2 := fun t => by
        simp only [edgeDual, ite_true]; ring
      simp only [Fin.zero_eta, h2, integral_quadratic]
      ring
    · have h2 : ∀ t : ℝ, C * (edgeDual 1 t ^ 2 / 4 + 1) =
          2 * C + -6 * C * t + 9 * C * t ^ 2 := fun t => by
        simp only [edgeDual, one_ne_zero, ite_false]; ring
      simp only [Fin.mk_one, h2, integral_quadratic]
      ring
  rw [edgeDof, ← Real.norm_eq_abs, ← h]
  refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Filter.Eventually.of_forall fun t ht => ?_)
    (Continuous.intervalIntegrable (by have := continuous_edgeDual j; fun_prop) _ _)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  refine mul_le_mul (hf t ⟨ht.1.le, ht.2⟩) ?_ (abs_nonneg _) hC
  nlinarith [sq_nonneg (|edgeDual j t| - 2), sq_abs (edgeDual j t)]

/-- The interpolant in BDM1. -/
noncomputable def bdm1SquareInterp (v : ℝ × ℝ → ℝ × ℝ) : ℝ × ℝ → ℝ × ℝ :=
  bdm1Square (edgeDof fun t => (v (0, t)).1) (edgeDof fun t => (v (1, t)).1)
    (edgeDof fun t => (v (t, 0)).2) (edgeDof fun t => (v (t, 1)).2)

/-- The interpolant reproduces the fields of BDM1. -/
theorem bdm1SquareInterp_eq_self {v : ℝ × ℝ → ℝ × ℝ} (hv : IsBDM1Square v) :
    bdm1SquareInterp v = v := by
  obtain ⟨a₀, a₁, a₂, b₀, b₁, b₂, r, s, h⟩ := hv
  have h1 : ∀ f : ℝ → ℝ, ∀ α β, (∀ t, f t = α + β * t) → edgeDof f = ![α, α + β] :=
    fun f α β hf => by
    have h2 : f = edgeLine ![α, α + β] := by
      ext t; rw [hf]; simp only [edgeLine, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    rw [h2, edgeDof_edgeLine]
  rw [bdm1SquareInterp, h1 _ a₀ a₂ fun t => by simp only [h]; ring,
    h1 _ (a₀ + a₁ + r) (a₂ + 2 * s) fun t => by simp only [h]; ring,
    h1 _ b₀ b₁ fun t => by simp only [h]; ring,
    h1 _ (b₀ + b₂ - s) (b₁ - 2 * r) fun t => by simp only [h]; ring]
  ext ⟨x, y⟩ <;>
    simp only [h, bdm1Square, edgeLine, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring

/-- **Commuting property**: the constant divergence of the interpolant is the integral of the
divergence of the field. -/
theorem integral_divergence_bdm1Square {v : ℝ × ℝ → ℝ × ℝ} {v' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ}
    (hv : ∀ p, HasFDerivAt v (v' p) p) (hv' : Continuous v') (x y : ℝ) :
    deriv (fun x => (bdm1SquareInterp v (x, y)).1) x +
      deriv (fun y => (bdm1SquareInterp v (x, y)).2) y =
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ((v' (x, y) (1, 0)).1 + (v' (x, y) (0, 1)).2) := by
  have hc : Continuous v := continuous_iff_continuousAt.mpr fun p => (hv p).continuousAt
  have hdiv : Continuous fun p => (v' p (1, 0)).1 + (v' p (0, 1)).2 := by fun_prop
  have hD := integral2_divergence_prod_of_hasFDerivAt (fun p => (v p).1) (fun p => (v p).2)
    (fun p => (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (v' p))
    (fun p => (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (v' p)) 0 0 1 1
    (by fun_prop) (by fun_prop) (fun p _ => (hv p).fst) (fun p _ => (hv p).snd)
    (hdiv.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc))
  change (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ((v' (x, y) (1, 0)).1 + (v' (x, y) (0, 1)).2)) = _
    at hD
  rw [bdm1SquareInterp, divergence_bdm1Square, hD]
  have h1 := edgeDof_add (f := fun t => (v (0, t)).1) (by fun_prop)
  have h2 := edgeDof_add (f := fun t => (v (1, t)).1) (by fun_prop)
  have h3 := edgeDof_add (f := fun t => (v (t, 0)).2) (by fun_prop)
  have h4 := edgeDof_add (f := fun t => (v (t, 1)).2) (by fun_prop)
  linarith

/-- Stability of the interpolant in the maximum norm. -/
theorem norm_bdm1SquareInterp_le {v : ℝ × ℝ → ℝ × ℝ} {C : ℝ}
    (hC : ∀ p ∈ Set.Icc (0 : ℝ × ℝ) 1, ‖v p‖ ≤ C) {p : ℝ × ℝ} (hp : p ∈ Set.Icc (0 : ℝ × ℝ) 1) :
    ‖bdm1SquareInterp v p‖ ≤ 3 * C := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC p hp)
  have h1 : ∀ x y : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 →
      |(v (x, y)).1| ≤ C ∧ |(v (x, y)).2| ≤ C := fun x y hx hy =>
    have h := hC (x, y) ⟨⟨hx.1, hy.1⟩, ⟨hx.2, hy.2⟩⟩
    ⟨(norm_fst_le _).trans h, (norm_snd_le _).trans h⟩
  have h01 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by simp
  have h11 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by simp
  have hl := abs_edgeDof_le fun t ht => (h1 0 t h01 ht).1
  have hr := abs_edgeDof_le fun t ht => (h1 1 t h11 ht).1
  have hd := abs_edgeDof_le fun t ht => (h1 t 0 ht h01).2
  have hu := abs_edgeDof_le fun t ht => (h1 t 1 ht h11).2
  -- the bound of one component, for arbitrary data below `K`
  have key : ∀ (l r d u : Fin 2 → ℝ) (K x y : ℝ), 0 ≤ K → (∀ j, |l j| ≤ K) → (∀ j, |r j| ≤ K) →
      (∀ j, |d j| ≤ K) → (∀ j, |u j| ≤ K) → x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 →
      |(1 - x) * edgeLine l y + x * edgeLine r y +
        (u 1 - d 1 - u 0 + d 0) / 2 * (x * (1 - x))| ≤ 3 / 2 * K := by
    intro l r d u K x y hK hl hr hd hu hx hy
    have hline : ∀ c : Fin 2 → ℝ, (∀ j, |c j| ≤ K) → |edgeLine c y| ≤ K := fun c hc => by
      have h0 := abs_le.mp (hc 0)
      have h1 := abs_le.mp (hc 1)
      rw [edgeLine, abs_le]
      constructor <;> nlinarith [hy.1, hy.2]
    have h2 := abs_le.mp (hline l hl)
    have h3 := abs_le.mp (hline r hr)
    have h4 : |(u 1 - d 1 - u 0 + d 0) / 2| ≤ 2 * K := by
      have := abs_le.mp (hd 0); have := abs_le.mp (hd 1)
      have := abs_le.mp (hu 0); have := abs_le.mp (hu 1)
      rw [abs_le]; constructor <;> linarith
    have h5 : |(u 1 - d 1 - u 0 + d 0) / 2 * (x * (1 - x))| ≤ 2 * K * (1 / 4) := by
      rw [abs_mul]
      refine mul_le_mul h4 ?_ (abs_nonneg _) (by linarith)
      rw [abs_of_nonneg (mul_nonneg hx.1 (sub_nonneg.mpr hx.2))]
      nlinarith [sq_nonneg (x - 1 / 2)]
    have h6 : |(1 - x) * edgeLine l y + x * edgeLine r y| ≤ K := by
      rw [abs_le]
      constructor <;> nlinarith [hx.1, hx.2]
    refine (abs_add_le _ _).trans ?_
    linarith
  have hx : p.1 ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.1.1, hp.2.1⟩
  have hy : p.2 ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.1.2, hp.2.2⟩
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · refine (key _ _ _ _ (2 * C) _ _ (by linarith) hl hr hd hu hx hy).trans_eq
      (by ring : 3 / 2 * (2 * C) = 3 * C)
  · refine (key _ _ _ _ (2 * C) _ _ (by linarith) hd hu hl hr hy hx).trans_eq
      (by ring : 3 / 2 * (2 * C) = 3 * C)

/-- **Interpolation error of BDM1 on the unit square**, `M` a Lipschitz constant of the derivative
in the maximum norm. -/
theorem norm_bdm1SquareInterp_sub_le {v : ℝ × ℝ → ℝ × ℝ} {v' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ} {M : ℝ}
    (hM0 : 0 ≤ M) (hv : ∀ p ∈ Set.Icc (0 : ℝ × ℝ) 1, HasFDerivAt v (v' p) p)
    (hM : ∀ p ∈ Set.Icc (0 : ℝ × ℝ) 1, ∀ q ∈ Set.Icc (0 : ℝ × ℝ) 1,
      ‖v' q - v' p‖ ≤ M * ‖q - p‖) {p : ℝ × ℝ} (hp : p ∈ Set.Icc (0 : ℝ × ℝ) 1) :
    ‖bdm1SquareInterp v p - v p‖ ≤ 3 / 2 * M := by
  -- the Taylor polynomial at `p`
  set t : ℝ × ℝ → ℝ × ℝ := fun q => v p + v' p (q - p) with ht
  have htb : IsBDM1Square t := by
    refine ⟨(v p - v' p p).1, (v' p (1, 0)).1, (v' p (0, 1)).1, (v p - v' p p).2, (v' p (1, 0)).2,
      (v' p (0, 1)).2, 0, 0, fun x y => ?_⟩
    have h1 : ((x, y) : ℝ × ℝ) = x • (1, 0) + y • (0, 1) := by simp
    simp only [ht]
    rw [map_sub, h1, map_add, map_smul, map_smul]
    ext <;> simp <;> ring
  have hvc : ContinuousOn v (Set.Icc 0 1) := fun q hq => (hv q hq).continuousAt.continuousWithinAt
  have hdof : ∀ (γ : ℝ → ℝ × ℝ) (π : ℝ × ℝ →L[ℝ] ℝ), Continuous γ →
      (∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∈ Set.Icc (0 : ℝ × ℝ) 1) →
      edgeDof (fun s => π (v (γ s))) =
        edgeDof (fun s => π (v (γ s) - t (γ s))) + edgeDof fun s => π (t (γ s)) := by
    intro γ π hγ hm
    have ht' : Continuous t := by fun_prop
    have h1 : ContinuousOn (fun s => π (v (γ s))) (Set.uIcc 0 1) := by
      rw [Set.uIcc_of_le zero_le_one]
      exact π.continuous.comp_continuousOn (hvc.comp hγ.continuousOn hm)
    have h2 : ContinuousOn (fun s => π (t (γ s))) (Set.uIcc 0 1) := by fun_prop
    ext j
    have hj := (continuous_edgeDual j).continuousOn (s := Set.uIcc 0 1)
    simp only [edgeDof, Pi.add_apply, map_sub]
    have h3 : IntervalIntegrable (fun s => (π (v (γ s)) - π (t (γ s))) * edgeDual j s) volume 0 1 :=
      ((h1.sub h2).mul hj).intervalIntegrable
    have h4 : IntervalIntegrable (fun s => π (t (γ s)) * edgeDual j s) volume 0 1 :=
      (h2.mul hj).intervalIntegrable
    rw [← intervalIntegral.integral_add h3 h4]
    congr 1
    ext s
    ring
  have hsplit : bdm1SquareInterp v p - v p = bdm1SquareInterp (fun q => v q - t q) p := by
    have h1 : bdm1SquareInterp v p =
        bdm1SquareInterp (fun q => v q - t q) p + bdm1SquareInterp t p := by
      have e1 := hdof (fun s => (0, s)) (.fst ℝ ℝ ℝ) (by fun_prop)
        fun s hs => ⟨⟨le_rfl, hs.1⟩, ⟨zero_le_one, hs.2⟩⟩
      have e2 := hdof (fun s => (1, s)) (.fst ℝ ℝ ℝ) (by fun_prop)
        fun s hs => ⟨⟨zero_le_one, hs.1⟩, ⟨le_rfl, hs.2⟩⟩
      have e3 := hdof (fun s => (s, 0)) (.snd ℝ ℝ ℝ) (by fun_prop)
        fun s hs => ⟨⟨hs.1, le_rfl⟩, ⟨hs.2, zero_le_one⟩⟩
      have e4 := hdof (fun s => (s, 1)) (.snd ℝ ℝ ℝ) (by fun_prop)
        fun s hs => ⟨⟨hs.1, zero_le_one⟩, ⟨hs.2, le_rfl⟩⟩
      simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd'] at e1 e2 e3 e4
      rw [bdm1SquareInterp, e1, e2, e3, e4]
      ext <;> simp only [bdm1SquareInterp, bdm1Square, edgeLine, Pi.add_apply, Prod.fst_add,
        Prod.snd_add] <;> ring
    rw [h1, bdm1SquareInterp_eq_self htb]
    simp [ht]
  rw [hsplit]
  refine (norm_bdm1SquareInterp_le (C := M / 2) (fun q hq => ?_) hp).trans (by linarith)
  have h1 : ‖q - p‖ ≤ 1 := by
    refine (Prod.norm_def _).trans_le (max_le ?_ ?_) <;>
      rw [Real.norm_eq_abs, abs_le] <;>
      constructor <;>
      simp only [Prod.fst_sub, Prod.snd_sub] <;>
      linarith [hq.1.1, hq.1.2, hq.2.1, hq.2.2, hp.1.1, hp.1.2, hp.2.1, hp.2.2,
        Prod.fst_zero (M := ℝ) (N := ℝ), Prod.snd_zero (M := ℝ) (N := ℝ),
        Prod.fst_one (M := ℝ) (N := ℝ), Prod.snd_one (M := ℝ) (N := ℝ)]
  rw [ht, ← sub_sub]
  refine (norm_sub_sub_fderiv_le (convex_Icc 0 1)
    (fun x hx => (hv x hx).hasFDerivWithinAt) hM hp hq).trans ?_
  have h2 : ‖q - p‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h1
  nlinarith

/-! ### The Piola transformation -/

/-- The determinant of two vectors of the plane. -/
def cross (a b : ℝ × ℝ) : ℝ := a.1 * b.2 - a.2 * b.1

/-- The pull-back of the field `u` by a map `F` with derivative `F'`: `det F' F'⁻¹ (u ∘ F)`, written
without the inverse. -/
def piola (F : ℝ × ℝ → ℝ × ℝ) (F' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ) (u : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) :
    ℝ × ℝ :=
  (cross (u (F p)) (F' p (0, 1)), cross (F' p (1, 0)) (u (F p)))

variable {F : ℝ × ℝ → ℝ × ℝ} {F' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ} {u : ℝ × ℝ → ℝ × ℝ}

/-- The derivative of `F` sends the pull-back to the Jacobian times the field. -/
theorem apply_piola (p : ℝ × ℝ) :
    F' p (piola F F' u p) = cross (F' p (1, 0)) (F' p (0, 1)) • u (F p) := by
  have h : piola F F' u p = (piola F F' u p).1 • (1, 0) + (piola F F' u p).2 • (0, 1) := by simp
  rw [h, map_add, map_smul, map_smul]
  ext <;> simp [piola, cross] <;> ring

/-- **The divergence of the pull-back** is the Jacobian times the divergence of the field. The two
terms with second derivatives of `F` cancel by symmetry. -/
theorem divergence_piola {F'' : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ × ℝ} {u' : ℝ × ℝ →L[ℝ] ℝ × ℝ} {x y : ℝ}
    (hF : ∀ p, HasFDerivAt F (F' p) p) (hF' : HasFDerivAt F' F'' (x, y))
    (hu : HasFDerivAt u u' (F (x, y))) :
    deriv (fun x => (piola F F' u (x, y)).1) x + deriv (fun y => (piola F F' u (x, y)).2) y =
      cross (F' (x, y) (1, 0)) (F' (x, y) (0, 1)) * ((u' (1, 0)).1 + (u' (0, 1)).2) := by
  have hsymm : F'' (1, 0) (0, 1) = F'' (0, 1) (1, 0) := second_derivative_symmetric hF hF' _ _
  have hx : HasDerivAt (fun x : ℝ => (x, y)) ((1, 0) : ℝ × ℝ) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  have hy : HasDerivAt (fun y : ℝ => (x, y)) ((0, 1) : ℝ × ℝ) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  have hcross : ∀ {a b : ℝ → ℝ × ℝ} {a' b' : ℝ × ℝ} {t : ℝ}, HasDerivAt a a' t → HasDerivAt b b' t →
      HasDerivAt (fun t => cross (a t) (b t)) (cross a' (b t) + cross (a t) b') t := by
    intro a b a' b' t ha hb
    have ha₁ : HasDerivAt (fun t => (a t).1) a'.1 t :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t ha
    have ha₂ : HasDerivAt (fun t => (a t).2) a'.2 t :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t ha
    have hb₁ : HasDerivAt (fun t => (b t).1) b'.1 t :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hb
    have hb₂ : HasDerivAt (fun t => (b t).2) b'.2 t :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hb
    refine ((ha₁.mul hb₂).sub (ha₂.mul hb₁)).congr_deriv ?_
    simp only [cross]
    ring
  have hux := (hu.comp (x, y) (hF (x, y))).comp_hasDerivAt x hx
  have huy := (hu.comp (x, y) (hF (x, y))).comp_hasDerivAt y hy
  have hFx := (hF'.comp_hasDerivAt x hx).clm_apply (hasDerivAt_const x ((0, 1) : ℝ × ℝ))
  have hFy := (hF'.comp_hasDerivAt y hy).clm_apply (hasDerivAt_const y ((1, 0) : ℝ × ℝ))
  have h1 := (hcross hux hFx).deriv
  have h2 := (hcross hFy huy).deriv
  have hbasis : ∀ w : ℝ × ℝ, u' w = w.1 • u' (1, 0) + w.2 • u' (0, 1) := fun w => by
    rw [← map_smul, ← map_smul, ← map_add]; simp
  refine (congrArg₂ (· + ·) h1 h2).trans ?_
  simp only [Function.comp_apply, map_zero, add_zero, ContinuousLinearMap.comp_apply, hsymm]
  rw [hbasis (F' (x, y) (1, 0)), hbasis (F' (x, y) (0, 1))]
  simp only [cross, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- **The pull-back preserves the fluxes**: `cross (u (c t)) (c' t)` is the flux density of `u`
through the curve `c`, here the image of a vertical or of a horizontal segment. -/
theorem integral_piola_edge (hF : ∀ p, HasFDerivAt F (F' p) p) (x y : ℝ) :
    (∫ t in (0 : ℝ)..1, (piola F F' u (x, t)).1 =
        ∫ t in (0 : ℝ)..1, cross (u (F (x, t))) (deriv (fun t => F (x, t)) t)) ∧
      ∫ t in (0 : ℝ)..1, (piola F F' u (t, y)).2 =
        -∫ t in (0 : ℝ)..1, cross (u (F (t, y))) (deriv (fun t => F (t, y)) t) := by
  have h1 : ∀ t, deriv (fun t => F (x, t)) t = F' (x, t) (0, 1) := fun t =>
    ((hF (x, t)).comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))).deriv
  have h2 : ∀ t, deriv (fun t => F (t, y)) t = F' (t, y) (1, 0) := fun t =>
    ((hF (t, y)).comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))).deriv
  refine ⟨by simp only [h1, piola], ?_⟩
  rw [← intervalIntegral.integral_neg]
  simp only [h2, piola, cross]
  congr 1
  ext t
  ring

/-- **Commuting property on a quadrilateral** `F([0, 1]²)`: the divergence of the interpolant of the
pull-back is the integral of the divergence of `u` in the reference variables. -/
theorem integral_divergence_bdm1_piola {F'' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ × ℝ}
    {u' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ} (hF : ∀ p, HasFDerivAt F (F' p) p)
    (hF' : ∀ p, HasFDerivAt F' (F'' p) p) (hF'' : Continuous F'')
    (hu : ∀ p, HasFDerivAt u (u' p) p) (hu' : Continuous u') (x y : ℝ) :
    deriv (fun x => (bdm1SquareInterp (piola F F' u) (x, y)).1) x +
      deriv (fun y => (bdm1SquareInterp (piola F F' u) (x, y)).2) y =
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, cross (F' (x, y) (1, 0)) (F' (x, y) (0, 1)) *
        ((u' (F (x, y)) (1, 0)).1 + (u' (F (x, y)) (0, 1)).2) := by
  have hCF : ContDiff ℝ 1 F' := contDiff_one_iff_hasFDerivAt.mpr ⟨F'', hF'', hF'⟩
  have hF1 : ContDiff ℝ 1 F := contDiff_one_iff_hasFDerivAt.mpr ⟨F', hCF.continuous, hF⟩
  have hu1 : ContDiff ℝ 1 u := contDiff_one_iff_hasFDerivAt.mpr ⟨u', hu', hu⟩
  have hP : ContDiff ℝ 1 (piola F F' u) := by
    unfold piola cross
    fun_prop
  have hd := fun p => (hP.differentiable one_ne_zero p).hasFDerivAt
  rw [integral_divergence_bdm1Square hd (hP.continuous_fderiv one_ne_zero)]
  congr 1; ext x; congr 1; ext y
  rw [← divergence_piola hF (hF' (x, y)) (hu (F (x, y)))]
  have hx := (hd (x, y)).comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))
  have hy := (hd (x, y)).comp_hasDerivAt y ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))
  exact (congrArg₂ (· + ·) (hasFDerivAt_fst.comp_hasDerivAt x hx).deriv
    (hasFDerivAt_snd.comp_hasDerivAt y hy).deriv).symm

/-- The Jacobian of the bilinear map `a + x b + y c + x y d` is affine in each variable, hence it is
positive on the square if it is positive at the four vertices, as in a convex quadrilateral. -/
theorem bilinear_jacobian_pos {b c d : ℝ × ℝ} (h00 : 0 < cross b c) (h10 : 0 < cross b (c + d))
    (h01 : 0 < cross (b + d) c) (h11 : 0 < cross (b + d) (c + d)) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    0 < cross (b + y • d) (c + x • d) := by
  have h : cross (b + y • d) (c + x • d) =
      (1 - y) * ((1 - x) * cross b c + x * cross b (c + d)) +
        y * ((1 - x) * cross (b + d) c + x * cross (b + d) (c + d)) := by
    simp only [cross, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have key : ∀ {s a b : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 → 0 < a → 0 < b → 0 < (1 - s) * a + s * b :=
    fun {s a b} hs ha hb => by
      rcases hs.1.eq_or_lt with h | h
      · rw [← h]; linarith
      · have := mul_nonneg (sub_nonneg.mpr hs.2) ha.le
        have := mul_pos h hb
        linarith
  rw [h]
  exact key hy (key hx h00 h10) (key hx h01 h11)

end NumericalAnalysis
