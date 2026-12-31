/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Variational.Babuska

/-!
# Perturbed saddle point problems and the penalty method

The problem is `a (u, v) + b (v, p) = f v`, `b (u, q) - c (p, q) = g q`, with `a` and `c` symmetric
and positive semidefinite, `a` coercive on the kernel of `b` and `b` with inf-sup constant `β`.
The bounds need no lower bound on `c`, and for `c = 0` that of `u` is the one of Brezzi's theorem.

## Main results

* `IsPerturbedSaddlePoint.norm_le`: stability.
* `exists_isPerturbedSaddlePoint`: existence and uniqueness.
* `norm_sub_perturbed_le`: the penalty method converges with order one in `‖c‖`.
-/

@[expose] public section

open scoped InnerProductSpace

namespace NumericalAnalysis

/-- `(u, p)` solves `a u v + b v p = f v` for all `v` and `b u q - c p q = g q` for all `q`. -/
structure IsPerturbedSaddlePoint {V Q : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] (a : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] Q →L[ℝ] ℝ)
    (c : Q →L[ℝ] Q →L[ℝ] ℝ) (f : V →L[ℝ] ℝ) (g : Q →L[ℝ] ℝ) (u : V) (p : Q) : Prop where
  momentum : ∀ v, a u v + b v p = f v
  constraint : ∀ q, b u q - c p q = g q

/-- For a symmetric positive semidefinite form `‖a (u, ·)‖ ^ 2 ≤ ‖a‖ a (u, u)`. -/
theorem sq_norm_apply_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : V →L[ℝ] V →L[ℝ] ℝ) (hsymm : ∀ v w, a v w = a w v) (hpos : ∀ v, 0 ≤ a v v) (u : V) :
    ‖a u‖ ^ 2 ≤ ‖a‖ * a u u := by
  have hcs : ∀ v, (a u v) ^ 2 ≤ a u u * a v v := fun v => by
    have h : ∀ t : ℝ, 0 ≤ a v v * (t * t) + 2 * a u v * t + a u u := fun t => by
      have h1 := hpos (u + t • v)
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hsymm v u] at h1
      linarith
    have h2 := discrim_le_zero h
    rw [discrim] at h2
    linarith
  have h1 : ‖a u‖ ≤ √(‖a‖ * a u u) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v => ?_
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (norm_nonneg a) (hpos u))]
    calc (a u v) ^ 2 ≤ a u u * a v v := hcs v
      _ ≤ a u u * (‖a‖ * ‖v‖ * ‖v‖) := by
          gcongr
          · exact hpos u
          · exact (Real.le_norm_self _).trans (a.le_opNorm₂ v v)
      _ = _ := by ring
  calc ‖a u‖ ^ 2 ≤ √(‖a‖ * a u u) ^ 2 := by gcongr
    _ = _ := Real.sq_sqrt (mul_nonneg (norm_nonneg a) (hpos u))

variable {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
  {a : V →L[ℝ] V →L[ℝ] ℝ} {b : V →L[ℝ] Q →L[ℝ] ℝ} {c : Q →L[ℝ] Q →L[ℝ] ℝ} {α β : ℝ}

/-- The bound `E` of the energy `a (u, u) + c (p, p)`, with `F = ‖f‖` and `G = ‖g‖`. -/
noncomputable def perturbedEnergyBound (a : V →L[ℝ] V →L[ℝ] ℝ) (c : Q →L[ℝ] Q →L[ℝ] ℝ)
    (α β F G : ℝ) : ℝ :=
  2 * F ^ 2 / α + 2 * (2 + ‖a‖ / α) * F * G / β + (1 + ‖a‖ / α) ^ 2 * ‖c‖ * F ^ 2 / β ^ 2 +
    ‖a‖ * G ^ 2 / β ^ 2

/-- **Stability of the perturbed problem**, uniform in `c` as long as `‖c‖` is bounded. -/
theorem IsPerturbedSaddlePoint.norm_le (hsymm : ∀ v w, a v w = a w v) (hpos : ∀ v, 0 ≤ a v v)
    (csymm : ∀ p q, c p q = c q p) (cpos : ∀ q, 0 ≤ c q q) (hα : 0 < α) (hβ : 0 < β)
    (ha : ∀ v, (∀ q, b v q = 0) → α * ‖v‖ ^ 2 ≤ a v v) (hb : ∀ q, β * ‖q‖ ≤ ‖b.flip q‖)
    {f : V →L[ℝ] ℝ} {g : Q →L[ℝ] ℝ} {u : V} {p : Q} (h : IsPerturbedSaddlePoint a b c f g u p) :
    a u u + c p p ≤ perturbedEnergyBound a c α β ‖f‖ ‖g‖ ∧
    ‖u‖ ≤ ‖f‖ / α +
      (1 + ‖a‖ / α) * (‖g‖ + √(‖c‖ * perturbedEnergyBound a c α β ‖f‖ ‖g‖)) / β ∧
    ‖p‖ ≤ (‖f‖ + √(‖a‖ * perturbedEnergyBound a c α β ‖f‖ ‖g‖)) / β := by
  set s := ‖a u‖ with hs
  set t := ‖c p‖ with ht
  have hs2 : s ^ 2 ≤ ‖a‖ * a u u := sq_norm_apply_le a hsymm hpos u
  have ht2 : t ^ 2 ≤ ‖c‖ * c p p := sq_norm_apply_le c csymm cpos p
  have hp : ‖p‖ ≤ (‖f‖ + s) / β := by
    rw [le_div_iff₀ hβ, mul_comm]
    have h1 : b.flip p = f - a u := by
      ext v
      rw [sub_apply, ← h.momentum v]
      simp
    exact (hb p).trans (h1 ▸ norm_sub_le _ _)
  -- a lifting of the constraint
  obtain ⟨w, hw, hwn⟩ := (inf_sup_solve b hβ hb).1 (g + c p)
  have hwn' : ‖w‖ ≤ (‖g‖ + t) / β := hwn.trans (by gcongr; exact norm_add_le _ _)
  have hker : ∀ q, b (u - w) q = 0 := fun q => by
    rw [map_sub, sub_apply, hw, add_apply, ← h.constraint q]
    ring
  have hu0 : ‖u - w‖ ≤ (‖f‖ + ‖a‖ * ‖w‖) / α := by
    rw [le_div_iff₀ hα]
    rcases (norm_nonneg (u - w)).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]; positivity
    · refine le_of_mul_le_mul_right ?_ h0
      have h1 := h.momentum (u - w)
      rw [hker, add_zero] at h1
      calc ‖u - w‖ * α * ‖u - w‖ = α * ‖u - w‖ ^ 2 := by ring
        _ ≤ a (u - w) (u - w) := ha _ hker
        _ = f (u - w) - a w (u - w) := by rw [map_sub a, sub_apply, h1]
        _ ≤ ‖f‖ * ‖u - w‖ + ‖a‖ * ‖w‖ * ‖u - w‖ := by
            have h2 := (Real.le_norm_self _).trans (f.le_opNorm (u - w))
            have h3 := (Real.norm_eq_abs _ ▸ neg_le_abs (a w (u - w))).trans
              (a.le_opNorm₂ w (u - w))
            linarith
        _ = _ := by ring
  have hu : ‖u‖ ≤ ‖f‖ / α + (1 + ‖a‖ / α) * (‖g‖ + t) / β := calc
    ‖u‖ = ‖(u - w) + w‖ := by rw [sub_add_cancel]
    _ ≤ (‖f‖ + ‖a‖ * ‖w‖) / α + ‖w‖ := (norm_add_le _ _).trans (by gcongr)
    _ = ‖f‖ / α + (1 + ‖a‖ / α) * ‖w‖ := by ring
    _ ≤ ‖f‖ / α + (1 + ‖a‖ / α) * ((‖g‖ + t) / β) := by gcongr
    _ = _ := by ring
  have henergy : a u u + c p p ≤ perturbedEnergyBound a c α β ‖f‖ ‖g‖ := by
    have h1 : a u u + c p p = f u - g p := by
      linarith [h.momentum u, h.constraint p]
    have h2 : f u ≤ ‖f‖ * (‖f‖ / α + (1 + ‖a‖ / α) * (‖g‖ + t) / β) :=
      ((Real.le_norm_self _).trans (f.le_opNorm u)).trans (by gcongr)
    have h3 : -g p ≤ ‖g‖ * ((‖f‖ + s) / β) :=
      ((Real.norm_eq_abs _ ▸ neg_le_abs (g p)).trans (g.le_opNorm p)).trans (by gcongr)
    -- Young's inequality absorbs `s` and `t`
    have young : ∀ {n e x k : ℝ}, 0 ≤ n → 0 ≤ e → x ^ 2 ≤ n * e →
        k * x ≤ e / 2 + n * k ^ 2 / 2 := by
      intro n e x k hn he hx
      rcases hn.eq_or_lt with h0 | h0
      · subst h0
        have hx0 : x = 0 := pow_eq_zero_iff two_ne_zero |>.mp
          (le_antisymm (by linarith) (sq_nonneg x))
        rw [hx0]; linarith
      · have h4 : x ^ 2 / n ≤ e := by rw [div_le_iff₀ h0]; linarith
        have h5 : 0 ≤ (x - n * k) ^ 2 / n := by positivity
        have h6 : (x - n * k) ^ 2 / n = x ^ 2 / n - 2 * k * x + n * k ^ 2 := by
          field_simp
          ring
        linarith
    have h4 := young (k := ‖g‖ / β) (norm_nonneg a) (hpos u) hs2
    have h5 := young (k := (1 + ‖a‖ / α) * ‖f‖ / β) (norm_nonneg c) (cpos p) ht2
    have h6 : ‖f‖ * (‖f‖ / α + (1 + ‖a‖ / α) * (‖g‖ + t) / β) + ‖g‖ * ((‖f‖ + s) / β) =
        ‖f‖ ^ 2 / α + (2 + ‖a‖ / α) * ‖f‖ * ‖g‖ / β + ‖g‖ / β * s +
          (1 + ‖a‖ / α) * ‖f‖ / β * t := by ring
    have h7 : perturbedEnergyBound a c α β ‖f‖ ‖g‖ = 2 * (‖f‖ ^ 2 / α +
        (2 + ‖a‖ / α) * ‖f‖ * ‖g‖ / β + ‖a‖ * (‖g‖ / β) ^ 2 / 2 +
        ‖c‖ * ((1 + ‖a‖ / α) * ‖f‖ / β) ^ 2 / 2) := by
      rw [perturbedEnergyBound]; ring
    linarith
  refine ⟨henergy, hu.trans ?_, hp.trans ?_⟩
  · gcongr
    refine Real.le_sqrt_of_sq_le (ht2.trans ?_)
    gcongr
    linarith [hpos u]
  · gcongr
    refine Real.le_sqrt_of_sq_le (hs2.trans ?_)
    gcongr
    linarith [cpos p]

omit [CompleteSpace V] [CompleteSpace Q] in
/-- The energy bound for data of size at most `M`. -/
theorem perturbedEnergyBound_le (hα : 0 < α) (hβ : 0 < β) {F G M : ℝ} (hF : 0 ≤ F) (hG : 0 ≤ G)
    (hFM : F ≤ M) (hGM : G ≤ M) :
    perturbedEnergyBound a c α β F G ≤ M ^ 2 * perturbedEnergyBound a c α β 1 1 := by
  have hM : 0 ≤ M := hF.trans hFM
  calc perturbedEnergyBound a c α β F G ≤ 2 * M ^ 2 / α + 2 * (2 + ‖a‖ / α) * M * M / β +
      (1 + ‖a‖ / α) ^ 2 * ‖c‖ * M ^ 2 / β ^ 2 + ‖a‖ * M ^ 2 / β ^ 2 := by
        rw [perturbedEnergyBound]; gcongr
    _ = _ := by rw [perturbedEnergyBound]; ring

/-- **Existence and uniqueness for the perturbed problem.** -/
theorem exists_isPerturbedSaddlePoint (hsymm : ∀ v w, a v w = a w v) (hpos : ∀ v, 0 ≤ a v v)
    (csymm : ∀ p q, c p q = c q p) (cpos : ∀ q, 0 ≤ c q q) (hα : 0 < α) (hβ : 0 < β)
    (ha : ∀ v, (∀ q, b v q = 0) → α * ‖v‖ ^ 2 ≤ a v v) (hb : ∀ q, β * ‖q‖ ≤ ‖b.flip q‖)
    (f : V →L[ℝ] ℝ) (g : Q →L[ℝ] ℝ) :
    ∃! x : V × Q, IsPerturbedSaddlePoint a b c f g x.1 x.2 := by
  let P := WithLp 2 (V × Q)
  let l := (WithLp.prodContinuousLinearEquiv 2 ℝ V Q).symm
  let i₁ : V →L[ℝ] P := (l : V × Q →L[ℝ] P).comp (ContinuousLinearMap.inl ℝ V Q)
  let i₂ : Q →L[ℝ] P := (l : V × Q →L[ℝ] P).comp (ContinuousLinearMap.inr ℝ V Q)
  let π₁ : P →L[ℝ] V := (ContinuousLinearMap.fst ℝ V Q).comp (l.symm : P →L[ℝ] V × Q)
  let π₂ : P →L[ℝ] Q := (ContinuousLinearMap.snd ℝ V Q).comp (l.symm : P →L[ℝ] V × Q)
  let A : P →L[ℝ] P →L[ℝ] ℝ := a.bilinearComp π₁ π₁ + b.flip.bilinearComp π₂ π₁ +
    b.bilinearComp π₁ π₂ - c.bilinearComp π₂ π₂
  have hA : ∀ x y : P, A x y = a (π₁ x) (π₁ y) + b (π₁ y) (π₂ x) + b (π₁ x) (π₂ y) -
    c (π₂ x) (π₂ y) := fun _ _ => rfl
  have hiff : ∀ (x : P) (F : P →L[ℝ] ℝ), (∀ y, A x y = F y) ↔
      IsPerturbedSaddlePoint a b c (F.comp i₁) (F.comp i₂) (π₁ x) (π₂ x) := fun x F => by
    constructor
    · intro h
      refine ⟨fun v => ?_, fun q => ?_⟩
      · have h1 := h (i₁ v)
        rw [hA, show π₁ (i₁ v) = v from rfl, show π₂ (i₁ v) = 0 from rfl, map_zero, map_zero] at h1
        change a (π₁ x) v + b v (π₂ x) = F (i₁ v)
        rw [← h1]; ring
      · have h1 := h (i₂ q)
        rw [hA, show π₁ (i₂ q) = 0 from rfl, show π₂ (i₂ q) = q from rfl, map_zero, map_zero,
          zero_apply] at h1
        change b (π₁ x) q - c (π₂ x) q = F (i₂ q)
        rw [← h1]; ring
    · intro h y
      have h1 : y = i₁ (π₁ y) + i₂ (π₂ y) := by
        apply l.symm.injective
        ext <;> simp [i₁, i₂, π₁, π₂]
      have h2 : a (π₁ x) (π₁ y) + b (π₁ y) (π₂ x) = F (i₁ (π₁ y)) := h.momentum (π₁ y)
      have h3 : b (π₁ x) (π₂ y) - c (π₂ x) (π₂ y) = F (i₂ (π₂ y)) := h.constraint (π₂ y)
      rw [hA]
      conv_rhs => rw [h1, map_add, ← h2, ← h3]
      ring
  set E := perturbedEnergyBound a c α β 1 1
  set C := (1 / α + (1 + ‖a‖ / α) * (1 + √(‖c‖ * E)) / β) + (1 + √(‖a‖ * E)) / β
  have hC : 0 < C := by positivity
  have hstab : ∀ x, C⁻¹ * ‖x‖ ≤ ‖A x‖ := fun x => by
    rw [inv_mul_le_iff₀ hC]
    set M := ‖A x‖
    have hM : 0 ≤ M := norm_nonneg _
    have hn₁ : ∀ v, ‖i₁ v‖ = ‖v‖ := fun v => WithLp.norm_toLp_fst 2 V Q v
    have hn₂ : ∀ q, ‖i₂ q‖ = ‖q‖ := fun q => WithLp.norm_toLp_snd 2 V Q q
    have hf : ‖(A x).comp i₁‖ ≤ M := ContinuousLinearMap.opNorm_le_bound _ hM fun v => by
      simpa only [hn₁, ContinuousLinearMap.comp_apply] using (A x).le_opNorm (i₁ v)
    have hg : ‖(A x).comp i₂‖ ≤ M := ContinuousLinearMap.opNorm_le_bound _ hM fun q => by
      simpa only [hn₂, ContinuousLinearMap.comp_apply] using (A x).le_opNorm (i₂ q)
    obtain ⟨-, h1, h2⟩ := ((hiff x (A x)).mp fun _ => rfl).norm_le hsymm hpos csymm cpos hα hβ ha hb
    have hE := perturbedEnergyBound_le (a := a) (c := c) hα hβ (norm_nonneg _) (norm_nonneg _) hf hg
    have hroot : ∀ n : ℝ, 0 ≤ n → √(n * perturbedEnergyBound a c α β ‖(A x).comp i₁‖
        ‖(A x).comp i₂‖) ≤ M * √(n * E) := fun n hn => by
      conv_rhs => rw [← Real.sqrt_sq hM, ← Real.sqrt_mul (sq_nonneg M)]
      refine Real.sqrt_le_sqrt ?_
      calc _ ≤ n * (M ^ 2 * E) := by gcongr
        _ = _ := by ring
    have hx : ‖x‖ ≤ ‖π₁ x‖ + ‖π₂ x‖ := by
      have h3 : x = i₁ (π₁ x) + i₂ (π₂ x) := by
        apply l.symm.injective
        ext <;> simp [i₁, i₂, π₁, π₂]
      calc ‖x‖ = ‖i₁ (π₁ x) + i₂ (π₂ x)‖ := by rw [← h3]
        _ ≤ _ := (norm_add_le _ _).trans_eq (by rw [hn₁, hn₂])
    calc ‖x‖ ≤ (M / α + (1 + ‖a‖ / α) * (M + M * √(‖c‖ * E)) / β) + (M + M * √(‖a‖ * E)) / β := by
          refine hx.trans (add_le_add (h1.trans ?_) (h2.trans ?_))
          · gcongr; exact hroot _ (norm_nonneg c)
          · gcongr; exact hroot _ (norm_nonneg a)
      _ = _ := by simp only [C]; ring
  have hAs : ∀ x y, A x y = A y x := fun x y => by
    rw [hA, hA, hsymm, csymm (π₂ x)]; ring
  obtain ⟨x, hx, -, huniq⟩ := babuska A (inv_pos.mpr hC) hstab (fun y hy => by
    have h1 : A y = 0 := by ext z; rw [hAs]; exact hy z
    have h2 := hstab y
    rw [h1, norm_zero] at h2
    exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right h2 (inv_pos.mpr hC)))
    (f.comp π₁ + g.comp π₂)
  have hF₁ : (f.comp π₁ + g.comp π₂).comp i₁ = f := by
    ext v
    change f v + g 0 = f v
    rw [map_zero, add_zero]
  have hF₂ : (f.comp π₁ + g.comp π₂).comp i₂ = g := by
    ext q
    change f 0 + g q = g q
    rw [map_zero, zero_add]
  refine ⟨(π₁ x, π₂ x), ?_, fun y hy => ?_⟩
  · have h1 := (hiff x _).mp hx
    rwa [hF₁, hF₂] at h1
  · have h1 := huniq (l y) ((hiff (l y) _).mpr (by rw [hF₁, hF₂]; exact hy))
    rw [← h1]
    rfl

/-- **The penalty method**: the distance between the solutions with and without `c` is of order one
in `‖c‖`. -/
theorem norm_sub_perturbed_le (hsymm : ∀ v w, a v w = a w v) (hpos : ∀ v, 0 ≤ a v v)
    (csymm : ∀ p q, c p q = c q p) (cpos : ∀ q, 0 ≤ c q q) (hα : 0 < α) (hβ : 0 < β)
    (ha : ∀ v, (∀ q, b v q = 0) → α * ‖v‖ ^ 2 ≤ a v v) (hb : ∀ q, β * ‖q‖ ≤ ‖b.flip q‖)
    {f : V →L[ℝ] ℝ} {g : Q →L[ℝ] ℝ} {u uc : V} {p pc : Q} (h : IsSaddlePoint a b f g u p)
    (hc : IsPerturbedSaddlePoint a b c f g uc pc) :
    ‖u - uc‖ ≤ (1 + ‖a‖ / α) * (1 + √(‖a‖ * ‖c‖) / β) / β * (‖c‖ * ‖p‖) ∧
    ‖p - pc‖ ≤ ‖a‖ / β ^ 2 * (‖c‖ * ‖p‖) := by
  have hd : IsPerturbedSaddlePoint a b c 0 (-c p) (u - uc) (p - pc) := by
    refine ⟨fun v => ?_, fun q => ?_⟩
    · have h1 := h.momentum v
      have h2 := hc.momentum v
      simp only [map_sub, sub_apply, zero_apply]
      linarith
    · have h1 := h.constraint q
      have h2 := hc.constraint q
      simp only [map_sub, sub_apply, neg_apply]
      linarith
  obtain ⟨-, h1, h2⟩ := hd.norm_le hsymm hpos csymm cpos hα hβ ha hb
  set G := ‖-c p‖
  have hG : G ≤ ‖c‖ * ‖p‖ := by simpa [G] using c.le_opNorm p
  have hG0 : 0 ≤ G := norm_nonneg _
  have hE : perturbedEnergyBound a c α β ‖(0 : V →L[ℝ] ℝ)‖ G = ‖a‖ * (G / β) ^ 2 := by
    rw [perturbedEnergyBound, norm_zero]; ring
  rw [hE, norm_zero] at h1 h2
  have h3 : √(‖c‖ * (‖a‖ * (G / β) ^ 2)) = √(‖a‖ * ‖c‖) * (G / β) := by
    rw [← mul_assoc, mul_comm ‖c‖, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have h4 : √(‖a‖ * (‖a‖ * (G / β) ^ 2)) = ‖a‖ * (G / β) := by
    rw [← mul_assoc, ← sq, ← mul_pow, Real.sqrt_sq (by positivity)]
  rw [h3] at h1
  rw [h4] at h2
  constructor
  · calc _ ≤ _ := h1
      _ = (1 + ‖a‖ / α) * (1 + √(‖a‖ * ‖c‖) / β) / β * G := by ring
      _ ≤ _ := by gcongr
  · calc _ ≤ _ := h2
      _ = ‖a‖ / β ^ 2 * G := by ring
      _ ≤ _ := by gcongr

end NumericalAnalysis
