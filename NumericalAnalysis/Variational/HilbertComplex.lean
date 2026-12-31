/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Analysis.Inequalities

/-!
# Hilbert complexes

Two consecutive arrows `V₀ → V₁ → W₂` of the domain complex of a closed Hilbert complex. The spaces
have the graph norms `‖v‖² = |v|² + |d v|²`, so the differentials are contractions, and the product
of the larger spaces is `(v, w) = ⟪v, w⟫ - ⟪d v, d w⟫`. It is the same as `⟪v, w⟫` if one of the
arguments is closed: the orthogonality of the Hodge decomposition is the same for the two products,
and the larger spaces do not appear.

## Main results

* `HasPoincare.isClosed_range`, `exists_hasPoincare`: Poincare's inequality holds if and only if the
  range is closed.
* `hodge_decomposition`: every `u` is the sum of an exact, a harmonic and a coclosed part.
* `HasPoincare.restrict`, `IsCochainProjection.hasPoincare₀`, `IsCochainProjection.hasPoincare₁`:
  the discrete inequality, for a subcomplex with a bounded cochain projection.
* `norm_sub_harmonic_le`, `norm_sub_harmonic_le'`: the gap between harmonic and discrete harmonic
  forms.
* `finrank_harmonic_eq`: the discrete cohomology has the right dimension.
-/

@[expose] public section

namespace NumericalAnalysis

open scoped RealInnerProductSpace

section Poincare

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {d : V →L[ℝ] W} {c : ℝ}

/-- **Poincare's inequality** with constant `c`, on the orthogonal of the kernel. -/
def HasPoincare (d : V →L[ℝ] W) (c : ℝ) : Prop := ∀ v ∈ d.kerᗮ, ‖v‖ ≤ c * ‖d v‖

theorem HasPoincare.mono {c' : ℝ} (h : HasPoincare d c) (hc : c ≤ c') : HasPoincare d c' :=
  fun v hv => (h v hv).trans (by gcongr)

/-- Every value of `d` is taken on the orthogonal of the kernel. -/
theorem exists_mem_orthogonal_ker [CompleteSpace V] (d : V →L[ℝ] W) (v : V) :
    ∃ z ∈ d.kerᗮ, d z = d v := by
  have := d.isClosed_ker.completeSpace_coe
  obtain ⟨y, hy, z, hz, rfl⟩ := d.ker.exists_add_mem_mem_orthogonal v
  exact ⟨z, hz, by rw [map_add, show d y = 0 from hy, zero_add]⟩

/-- Poincare's inequality gives a closed range. -/
theorem HasPoincare.isClosed_range [CompleteSpace V] (h : HasPoincare d c) (hc : 0 < c) :
    IsClosed (d.range : Set W) := by
  have hanti : AntilipschitzWith c.toNNReal (d.comp d.kerᗮ.subtypeL) :=
    AddMonoidHomClass.antilipschitz_of_bound _ fun v => by
      rw [Real.coe_toNNReal _ hc.le]
      exact h v v.property
  have h1 := hanti.isClosed_range (d.comp d.kerᗮ.subtypeL).uniformContinuous
  convert h1 using 1
  ext w
  constructor
  · rintro ⟨v, rfl⟩
    obtain ⟨z, hz, hzv⟩ := exists_mem_orthogonal_ker d v
    exact ⟨⟨z, hz⟩, hzv⟩
  · rintro ⟨v, rfl⟩
    exact ⟨v, rfl⟩

/-- A closed range gives Poincare's inequality, by the open mapping theorem. -/
theorem exists_hasPoincare [CompleteSpace V] [CompleteSpace W]
    (h : IsClosed (d.range : Set W)) : ∃ c, 0 < c ∧ HasPoincare d c := by
  set e := d.comp d.kerᗮ.subtypeL with he
  have hinj : Function.Injective e := (injective_iff_map_eq_zero e).2 fun v hv => by
    have h1 : (v : V) ∈ d.ker := hv
    exact Subtype.ext (inner_self_eq_zero.1 (v.property v h1))
  have hr : (e.range : Set W) = d.range := by
    ext w
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨v, rfl⟩
    · rintro ⟨v, rfl⟩
      obtain ⟨z, hz, hzv⟩ := exists_mem_orthogonal_ker d v
      exact ⟨⟨z, hz⟩, hzv⟩
  obtain ⟨K, hK⟩ := e.antilipschitz_of_injective_of_isClosed_range hinj
    (by convert h using 1; exact hr)
  refine ⟨K + 1, by positivity, fun v hv => ?_⟩
  have h1 := hK.le_mul_norm (map_zero e) ⟨v, hv⟩
  refine h1.trans ?_
  change K * ‖d v‖ ≤ (K + 1) * ‖d v‖
  gcongr
  linarith

/-- **The discrete Poincare inequality.** `π` maps into `Vh` and does not change `d z` when this is
the differential of an element of `Vh`, as for a cochain projection. -/
theorem HasPoincare.restrict [CompleteSpace V] (h : HasPoincare d c) {Vh : Submodule ℝ V}
    (π : V →L[ℝ] V) (hπ : ∀ v, π v ∈ Vh)
    (hd : ∀ z, ∀ v ∈ Vh, d z = d v → d (π z) = d z) :
    HasPoincare (d.comp Vh.subtypeL) (c * ‖π‖) := by
  intro v hv
  obtain ⟨z, hz, hzv⟩ := exists_mem_orthogonal_ker d v
  -- `v - π z` is closed, and `v` is orthogonal to it
  have h1 : ⟪(v : V), v - π z⟫ = 0 := by
    have h2 : v - ⟨π z, hπ z⟩ ∈ (d.comp Vh.subtypeL).ker := by
      change d ((v : V) - π z) = 0
      rw [map_sub, hd z v v.property hzv, hzv, sub_self]
    exact (real_inner_comm _ _).trans (hv _ h2)
  have h3 : 1 * ‖(v : V)‖ ^ 2 ≤ ‖π z‖ * ‖(v : V)‖ := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq, sub_eq_zero] at h1
    rw [one_mul, h1, mul_comm]
    exact real_inner_le_norm _ _
  have h4 : 1 * ‖(v : V)‖ ≤ ‖π z‖ := mul_le_of_mul_sq_le (norm_nonneg _) (norm_nonneg _) h3
  calc ‖v‖ ≤ ‖π z‖ := by simpa using h4
    _ ≤ ‖π‖ * ‖z‖ := π.le_opNorm z
    _ ≤ ‖π‖ * (c * ‖d z‖) := by gcongr; exact h z hz
    _ = c * ‖π‖ * ‖(d.comp Vh.subtypeL) v‖ := by
      rw [hzv]
      change _ = c * ‖π‖ * ‖d v‖
      ring

end Poincare

/-! ### Harmonic forms and Hodge decomposition -/

variable {V₀ V₁ W₂ : Type*} [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀]
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [NormedAddCommGroup W₂] [InnerProductSpace ℝ W₂]
  {d₀ : V₀ →L[ℝ] V₁} {d₁ : V₁ →L[ℝ] W₂} {c : ℝ}

/-- **Cauchy-Schwarz for the product of the larger space**, `(v, w) = ⟪v, w⟫ - ⟪d v, d w⟫`. -/
theorem abs_inner_sub_inner_le {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] {d : V →L[ℝ] W} (hd : ∀ v, ‖d v‖ ≤ ‖v‖)
    (v w : V) : |⟪v, w⟫ - ⟪d v, d w⟫| ≤ ‖v‖ * ‖w‖ := by
  let i₀ : V →L[ℝ] V →L[ℝ] ℝ := innerSL ℝ
  let i₁ : W →L[ℝ] W →L[ℝ] ℝ := innerSL ℝ
  let b := i₀ - i₁.bilinearComp d d
  have hb : ∀ x y, b x y = ⟪x, y⟫ - ⟪d x, d y⟫ := fun _ _ => rfl
  have hb' : ∀ x, b x x = ‖x‖ ^ 2 - ‖d x‖ ^ 2 := fun x => by
    rw [hb, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have h2 : ∀ x, 0 ≤ b x x := fun x => by
    rw [hb', sub_nonneg]
    exact pow_le_pow_left₀ (norm_nonneg _) (hd x) 2
  have h3 : b v w ^ 2 ≤ b v v * b w w :=
    LinearMap.BilinForm.apply_sq_le_of_symm b.toBilinForm h2
      ⟨fun x y => by
        change b x y = b y x
        rw [hb, hb, real_inner_comm x, real_inner_comm (d x)]⟩ v w
  refine abs_le_of_sq_le_sq (h3.trans ?_) (by positivity)
  rw [mul_pow, hb', hb']
  exact mul_le_mul (sub_le_self _ (sq_nonneg _)) (sub_le_self _ (sq_nonneg _)) (hb' w ▸ h2 w)
    (sq_nonneg _)

/-- The harmonic forms: closed and orthogonal to the exact ones. -/
noncomputable def harmonic (d₀ : V₀ →L[ℝ] V₁) (d₁ : V₁ →L[ℝ] W₂) : Submodule ℝ V₁ :=
  d₁.ker ⊓ d₀.rangeᗮ

theorem mem_harmonic {q : V₁} : q ∈ harmonic d₀ d₁ ↔ d₁ q = 0 ∧ ∀ τ, ⟪d₀ τ, q⟫ = 0 := by
  refine and_congr Iff.rfl ⟨fun h τ => h _ ⟨τ, rfl⟩, ?_⟩
  rintro h _ ⟨τ, rfl⟩
  exact h τ

/-- **Hodge decomposition** `u = d₀ ρ + q + t`, with `q` harmonic, `t` orthogonal to the closed
forms and `ρ` to those of `V₀`. The three terms are orthogonal. -/
theorem hodge_decomposition [CompleteSpace V₀] [CompleteSpace V₁] (hdd : ∀ τ, d₁ (d₀ τ) = 0)
    (hc : 0 < c) (hP : HasPoincare d₀ c) (u : V₁) :
    ∃ ρ ∈ d₀.kerᗮ, ∃ q ∈ harmonic d₀ d₁, ∃ t ∈ d₁.kerᗮ, u = d₀ ρ + q + t ∧ ⟪d₀ ρ, q⟫ = 0 ∧
      ⟪d₀ ρ, t⟫ = 0 ∧ ⟪q, t⟫ = 0 ∧ ‖u‖ ^ 2 = ‖d₀ ρ‖ ^ 2 + ‖q‖ ^ 2 + ‖t‖ ^ 2 := by
  have h1 := (hP.isClosed_range hc).completeSpace_coe
  have h2 := d₁.isClosed_ker.completeSpace_coe
  obtain ⟨_, ⟨ρ', rfl⟩, w, hw, hu⟩ := d₀.range.exists_add_mem_mem_orthogonal u
  obtain ⟨q, hq, t, ht, rfl⟩ := d₁.ker.exists_add_mem_mem_orthogonal w
  obtain ⟨ρ, hρ, hρ'⟩ := exists_mem_orthogonal_ker d₀ ρ'
  have ht0 : ∀ τ, ⟪d₀ τ, t⟫ = 0 := fun τ => ht _ (hdd τ)
  have hq0 : ∀ τ, ⟪d₀ τ, q⟫ = 0 := fun τ => by
    have h3 : ⟪d₀ τ, q + t⟫ = 0 := hw _ ⟨τ, rfl⟩
    rwa [inner_add_right, ht0, add_zero] at h3
  have hqt : ⟪q, t⟫ = 0 := ht q hq
  have hu' : u = d₀ ρ + q + t := by rw [hρ', hu, add_assoc]; rfl
  refine ⟨ρ, hρ, q, mem_harmonic.2 ⟨hq, hq0⟩, t, ht, hu', hq0 ρ, ht0 ρ, hqt, ?_⟩
  rw [hu', norm_add_sq_real, norm_add_sq_real, inner_add_left, hq0, ht0, hqt]
  ring

/-! ### Discrete harmonic forms -/

section Discrete

variable {V₀h : Submodule ℝ V₀} {V₁h : Submodule ℝ V₁} {π₀ : V₀ →L[ℝ] V₀}
  {π : V₁ →L[ℝ] V₁}

/-- The first arrow of the subcomplex. -/
def restrictD (d₀ : V₀ →L[ℝ] V₁) (V₀h : Submodule ℝ V₀) (V₁h : Submodule ℝ V₁)
    (hd : ∀ τ ∈ V₀h, d₀ τ ∈ V₁h) : V₀h →L[ℝ] V₁h :=
  (d₀.comp V₀h.subtypeL).codRestrict V₁h fun τ => hd τ τ.property

/-- Poincare's inequality does not depend on the space where `d₀` takes its values. -/
theorem hasPoincare_restrictD (hd : ∀ τ ∈ V₀h, d₀ τ ∈ V₁h)
    (h : HasPoincare (d₀.comp V₀h.subtypeL) c) :
    HasPoincare (restrictD d₀ V₀h V₁h hd) c :=
  fun v hv => h v fun z hz => hv z (Subtype.ext hz)

/-- The discrete harmonic forms, as elements of `V₁`. -/
theorem mem_harmonic_restrict (hd : ∀ τ ∈ V₀h, d₀ τ ∈ V₁h) {q : V₁h} :
    q ∈ harmonic (restrictD d₀ V₀h V₁h hd) (d₁.comp V₁h.subtypeL) ↔
      d₁ q = 0 ∧ ∀ τ ∈ V₀h, ⟪d₀ τ, (q : V₁)⟫ = 0 := by
  rw [mem_harmonic]
  exact and_congr Iff.rfl ⟨fun h τ hτ => h ⟨τ, hτ⟩, fun h τ => h τ τ.property⟩

/-- **Bounded cochain projection** on the subcomplex `V₀h → V₁h`: projections that commute with the
first arrow. Of the commutation with the second arrow only a consequence is kept. -/
structure IsCochainProjection (d₀ : V₀ →L[ℝ] V₁) (d₁ : V₁ →L[ℝ] W₂) (V₀h : Submodule ℝ V₀)
    (V₁h : Submodule ℝ V₁) (π₀ : V₀ →L[ℝ] V₀) (π : V₁ →L[ℝ] V₁) : Prop where
  mem₀ : ∀ τ, π₀ τ ∈ V₀h
  mem₁ : ∀ v, π v ∈ V₁h
  id₀ : ∀ τ ∈ V₀h, π₀ τ = τ
  id₁ : ∀ v ∈ V₁h, π v = v
  comm : ∀ τ, π (d₀ τ) = d₀ (π₀ τ)
  closed : ∀ v, d₁ v = 0 → d₁ (π v) = 0

/-- The image of a cochain projection is a subcomplex. -/
theorem IsCochainProjection.map_mem (hπ : IsCochainProjection d₀ d₁ V₀h V₁h π₀ π) {τ : V₀}
    (hτ : τ ∈ V₀h) : d₀ τ ∈ V₁h := by
  rw [← hπ.id₀ τ hτ, ← hπ.comm]
  exact hπ.mem₁ _

/-- The discrete Poincare inequality for the first arrow. -/
theorem IsCochainProjection.hasPoincare₀ [CompleteSpace V₀]
    (hπ : IsCochainProjection d₀ d₁ V₀h V₁h π₀ π) (hd : ∀ τ ∈ V₀h, d₀ τ ∈ V₁h)
    (h : HasPoincare d₀ c) : HasPoincare (restrictD d₀ V₀h V₁h hd) (c * ‖π₀‖) :=
  hasPoincare_restrictD hd (h.restrict π₀ hπ.mem₀ fun z v hv hz => by
    rw [← hπ.comm, hz, hπ.id₁ _ (hd v hv)])

/-- The discrete Poincare inequality for the second arrow. -/
theorem IsCochainProjection.hasPoincare₁ [CompleteSpace V₁]
    (hπ : IsCochainProjection d₀ d₁ V₀h V₁h π₀ π) (h : HasPoincare d₁ c) :
    HasPoincare (d₁.comp V₁h.subtypeL) (c * ‖π‖) :=
  h.restrict π hπ.mem₁ fun z v hv hz => by
    have h1 := hπ.closed (z - v) (by rw [map_sub, hz, sub_self])
    rwa [map_sub, map_sub, hπ.id₁ v hv, ← hz, sub_eq_zero] at h1

/-- **Harmonic forms are close to discrete harmonic forms**: `r` is the projection of `q` on the
discrete ones. -/
theorem norm_sub_harmonic_le [CompleteSpace V₁] [CompleteSpace V₁h] (hd : ∀ τ ∈ V₀h, d₀ τ ∈ V₁h)
    (hdd : ∀ τ, d₁ (d₀ τ) = 0) (hπ : IsCochainProjection d₀ d₁ V₀h V₁h π₀ π) {q : V₁}
    (hq : q ∈ harmonic d₀ d₁) :
    ∃ r ∈ harmonic (restrictD d₀ V₀h V₁h hd) (d₁.comp V₁h.subtypeL), ‖q - r‖ ≤ ‖q - π q‖ ∧
      ‖q‖ ^ 2 = ‖(r : V₁)‖ ^ 2 + ‖q - r‖ ^ 2 := by
  obtain ⟨hq1, hq2⟩ := mem_harmonic.1 hq
  have hZ : IsClosed ((d₁.ker ⊓ V₁h : Submodule ℝ V₁) : Set V₁) :=
    d₁.isClosed_ker.inter (completeSpace_coe_iff_isComplete.1 inferInstance).isClosed
  have := hZ.completeSpace_coe
  -- the projection of `q` on the discrete closed forms
  obtain ⟨r, hr, w, hw, rfl⟩ := (d₁.ker ⊓ V₁h).exists_add_mem_mem_orthogonal q
  have hrw : ⟪r, w⟫ = 0 := hw r hr
  refine ⟨⟨r, hr.2⟩, (mem_harmonic_restrict hd).2 ⟨hr.1, fun τ hτ => ?_⟩, ?_, ?_⟩
  · have h1 := hq2 τ
    rwa [inner_add_right, hw _ ⟨hdd τ, hd τ hτ⟩, add_zero] at h1
  · have h1 : ⟪r - π (r + w), w⟫ = 0 :=
      hw _ ((d₁.ker ⊓ V₁h).sub_mem hr ⟨hπ.closed _ hq1, hπ.mem₁ _⟩)
    have h2 : r + w - π (r + w) = (r - π (r + w)) + w := by abel
    change ‖r + w - r‖ ≤ _
    rw [add_sub_cancel_left, h2, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_add_sq_real, h1]
    linarith [sq_nonneg ‖r - π (r + w)‖]
  · change ‖r + w‖ ^ 2 = ‖r‖ ^ 2 + ‖r + w - r‖ ^ 2
    rw [add_sub_cancel_left, norm_add_sq_real, hrw]
    ring

/-- **Discrete harmonic forms are close to harmonic forms**: `r` is the projection of `q` on the
harmonic ones, and the difference is exact. -/
theorem norm_sub_harmonic_le' [CompleteSpace V₀] [CompleteSpace V₁]
    (hd : ∀ τ ∈ V₀h, d₀ τ ∈ V₁h) (hdd : ∀ τ, d₁ (d₀ τ) = 0) (hc : 0 < c) (hP : HasPoincare d₀ c)
    (hπ : IsCochainProjection d₀ d₁ V₀h V₁h π₀ π) {q : V₁h}
    (hq : q ∈ harmonic (restrictD d₀ V₀h V₁h hd) (d₁.comp V₁h.subtypeL)) :
    ∃ r ∈ harmonic d₀ d₁, ‖q - r‖ ≤ ‖r - π r‖ ∧ (∃ ρ, q - r = d₀ ρ) ∧
      ‖(q : V₁)‖ ^ 2 = ‖r‖ ^ 2 + ‖q - r‖ ^ 2 := by
  obtain ⟨hq1, hq2⟩ := (mem_harmonic_restrict hd).1 hq
  obtain ⟨ρ, -, r, hr, t, ht, hu, h1, h2, h3, h4⟩ := hodge_decomposition hdd hc hP (q : V₁)
  obtain ⟨hr1, hr2⟩ := mem_harmonic.1 hr
  have ht0 : t = 0 := by
    have h5 : d₁ t = 0 := by simpa [hu, hdd, hr1] using hq1
    exact inner_self_eq_zero.1 (ht t h5)
  rw [ht0, add_zero] at hu
  have h5 : (q : V₁) - r = d₀ ρ := by rw [hu, add_sub_cancel_right]
  refine ⟨r, hr, ?_, ⟨ρ, h5⟩, by rw [h4, h5, ht0, norm_zero]; ring⟩
  -- `π (d₀ ρ)` is a discrete exact form, orthogonal to `q` and to `r`
  have h6 : ⟪d₀ (π₀ ρ), d₀ ρ⟫ = 0 := by
    rw [← h5, inner_sub_right, hq2 _ (hπ.mem₀ ρ), hr2, sub_zero]
  have h7 : r - π r = -(d₀ ρ - d₀ (π₀ ρ)) := by
    have h8 := hπ.id₁ q q.property
    rw [hu, map_add, hπ.comm] at h8
    rw [eq_sub_of_add_eq' h8]
    abel
  rw [h5, h7, norm_neg, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real,
    real_inner_comm, h6]
  linarith [sq_nonneg ‖d₀ (π₀ ρ)‖]

/-- If every nonzero element of `K` is approximated by `L` better than by zero, then `K` has at most
the dimension of `L`. -/
theorem finrank_le_of_norm_sub_lt {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {K L : Submodule ℝ V} [FiniteDimensional ℝ L]
    (h : ∀ x ∈ K, x ≠ 0 → ∃ y ∈ L, ‖x - y‖ < ‖x‖) :
    FiniteDimensional ℝ K ∧ Module.finrank ℝ K ≤ Module.finrank ℝ L := by
  let f : K →ₗ[ℝ] L := L.orthogonalProjectionOnto.toLinearMap ∘ₗ K.subtype
  have hf : Function.Injective f := (injective_iff_map_eq_zero f).2 fun x hx => by
    by_contra h0
    obtain ⟨y, hy, hxy⟩ := h x x.property fun h1 => h0 (Subtype.ext h1)
    have h1 : ⟪y, (x : V)⟫ = 0 := L.orthogonalProjectionOnto_eq_zero_iff.1 hx y hy
    have h2 := pow_lt_pow_left₀ hxy (norm_nonneg _) two_ne_zero
    rw [norm_sub_sq_real, real_inner_comm, h1] at h2
    linarith [sq_nonneg ‖y‖]
  exact ⟨.of_injective f hf, LinearMap.finrank_le_finrank_of_injective hf⟩

/-- **The discrete cohomology has the right dimension**, if the cochain projection `π` moves the
harmonic forms by less than their norm. -/
theorem finrank_harmonic_eq [CompleteSpace V₀] [CompleteSpace V₁] [CompleteSpace V₁h]
    [FiniteDimensional ℝ (harmonic d₀ d₁)]
    (hd : ∀ τ ∈ V₀h, d₀ τ ∈ V₁h) (hdd : ∀ τ, d₁ (d₀ τ) = 0) (hc : 0 < c) (hP : HasPoincare d₀ c)
    (hπ : IsCochainProjection d₀ d₁ V₀h V₁h π₀ π)
    (hlt : ∀ q ∈ harmonic d₀ d₁, q ≠ 0 → ‖q - π q‖ < ‖q‖) :
    Module.finrank ℝ (harmonic (restrictD d₀ V₀h V₁h hd) (d₁.comp V₁h.subtypeL)) =
      Module.finrank ℝ (harmonic d₀ d₁) := by
  set Hh := harmonic (restrictD d₀ V₀h V₁h hd) (d₁.comp V₁h.subtypeL)
  have h1 : FiniteDimensional ℝ (Hh.map V₁h.subtype) ∧
      Module.finrank ℝ (Hh.map V₁h.subtype) ≤ Module.finrank ℝ (harmonic d₀ d₁) := by
    refine finrank_le_of_norm_sub_lt ?_
    rintro _ ⟨q, hq, rfl⟩ hq0
    obtain ⟨r, hr, hqr, -, hn⟩ := norm_sub_harmonic_le' hd hdd hc hP hπ hq
    refine ⟨r, hr, lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_⟩
    have hr0 : r ≠ 0 := by
      rintro rfl
      rw [map_zero, sub_zero, sub_zero, norm_zero] at hqr
      exact hq0 (norm_le_zero_iff.1 hqr)
    change ‖(q : V₁) - r‖ ^ 2 < ‖(q : V₁)‖ ^ 2
    linarith [pow_pos (norm_pos_iff.2 hr0) 2]
  have := h1.1
  have h2 := finrank_le_of_norm_sub_lt (K := harmonic d₀ d₁) (L := Hh.map V₁h.subtype)
    fun q hq hq0 => by
      obtain ⟨r, hr, hqr, -⟩ := norm_sub_harmonic_le hd hdd hπ hq
      exact ⟨r, ⟨r, hr, rfl⟩, hqr.trans_lt (hlt q hq hq0)⟩
  rw [← Submodule.finrank_map_subtype_eq V₁h Hh]
  exact le_antisymm h1.2 h2.2

end Discrete

end NumericalAnalysis
