/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FiniteElement.CrouzeixRaviartPoisson

/-!
# The Crouzeix-Raviart element and the mixed method with RT0

For a source constant on each simplex the solution of the mixed method of lowest order is computed
from the Crouzeix-Raviart one, simplex by simplex.

## Main results

* `isRT0Family_mariniFlux`: **the corrected flux is in RT0**, so that it is conservative.
* `IsCRSolution.isRT0Solution`: **it solves the mixed problem**.
* `existsUnique_rt0_mixed`: hence the mixed problem has exactly one solution.
-/

@[expose] public section

open Finset MeasureTheory

namespace NumericalAnalysis

variable {n : ℕ} {𝒯 V J : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V} {𝓑 : Set (Set V)}

/-- The gradient of an affine function. -/
noncomputable def affineGrad (g : V →ᵃ[ℝ] ℝ) : V :=
  haveI := FiniteDimensional.completeSpace ℝ V
  (InnerProductSpace.toDual ℝ V).symm g.linear.toContinuousLinearMap

theorem inner_affineGrad (g : V →ᵃ[ℝ] ℝ) (v : V) : inner ℝ (affineGrad g) v = g.linear v :=
  haveI := FiniteDimensional.completeSpace ℝ V
  InnerProductSpace.toDual_symm_apply

theorem sum_linear_mul_linear [Fintype J] (e : OrthonormalBasis J ℝ V) (g w : V →ᵃ[ℝ] ℝ) :
    ∑ k, g.linear (e k) * w.linear (e k) = w.linear (affineGrad g) := by
  conv_rhs => rw [← e.sum_repr (affineGrad g), map_sum]
  exact sum_congr rfl fun k _ => by
    rw [map_smul, e.repr_apply_apply, real_inner_comm, inner_affineGrad, smul_eq_mul]

/-- **Marini's flux**: the gradient of the Crouzeix-Raviart solution, with a correction that gives
the divergence `-f`. -/
noncomputable def mariniFlux (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) (κ f : 𝒯 → ℝ)
    (g : 𝒯 → V →ᵃ[ℝ] ℝ) (K : 𝒯) (x : V) : V :=
  κ K • affineGrad (g K) - (f K / (n + 1)) • (x - simplexAverage (b K) fun x => x)

theorem mariniFlux_mem (κ f : 𝒯 → ℝ) (g : 𝒯 → V →ᵃ[ℝ] ℝ) (K : 𝒯) : mariniFlux b κ f g K ∈ rt0 V :=
  ⟨κ K • affineGrad (g K) + (f K / (n + 1)) • simplexAverage (b K) fun x => x, -(f K / (n + 1)), by
    ext x; simp only [mariniFlux]; module⟩

theorem trace_fderiv_mariniFlux (κ f : 𝒯 → ℝ) (g : 𝒯 → V →ᵃ[ℝ] ℝ) (K : 𝒯) (x : V) :
    LinearMap.trace ℝ V (fderiv ℝ (mariniFlux b κ f g K) x) = -f K := by
  have h : HasFDerivAt (mariniFlux b κ f g K) (-((f K / (n + 1)) • ContinuousLinearMap.id ℝ V)) x :=
    (((hasFDerivAt_id x).sub_const _).const_smul _).const_sub _
  rw [h.fderiv]
  have h1 := finrank_eq_of_affineBasis (b K)
  simp [h1]
  field_simp

theorem coord_barycenter (b : AffineBasis (Fin (n + 2)) ℝ V) (i : Fin (n + 2)) :
    b.coord i (simplexAverage b fun x => x) = 1 / (n + 2) := by
  have := FiniteDimensional.completeSpace ℝ V
  have h1 : (simplexAverage b fun x => x) = (1 / ((n + 1 : ℕ) + 1 : ℝ)) • ∑ i, b i :=
    simplexAverage_affine b (AffineMap.id ℝ V)
  rw [h1, smul_sum, affine_sum_smul _ (by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; field_simp; ring)]
  simp [b.coord_apply]
  ring

variable [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure] [Fintype 𝒯]
  [Fintype J] {e : OrthonormalBasis J ℝ V} {κ f : 𝒯 → ℝ} {g : 𝒯 → V →ᵃ[ℝ] ℝ}

/-- **Marini's flux has continuous normal components**: test the discrete problem with the shape
function of a face. The faces of the boundary belong to one simplex. -/
theorem isRT0Family_mariniFlux (hb : IsConformingMesh b 𝓑)
    (hbd : ∀ K L i j, (K, i) ≠ (L, j) → meshFace b K i = meshFace b L j → meshFace b K i ∉ 𝓑)
    (hg : IsCRSolution μ b 𝓑 e κ (fun K _ => f K) g) : IsRT0Family b (mariniFlux b κ f g) := by
  classical
  refine ⟨mariniFlux_mem κ f g, fun K L i j h x hx => ?_⟩
  by_cases hne : (K, i) = (L, j)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hne
    rfl
  set ω : 𝒯 → ℝ := fun K => μ.real (convexHull ℝ (Set.range (b K)))
  have hω : 0 < ω K := by
    have h1 : IsCompact (convexHull ℝ (Set.range (b K))) :=
      (Set.finite_range (b K)).isCompact_convexHull (𝕜 := ℝ)
    exact ENNReal.toReal_pos (Measure.measure_pos_of_nonempty_interior _
      ⟨_, (b K).centroid_mem_interior_convexHull⟩).ne' h1.measure_lt_top.ne
  -- the shape function of the face
  set c : 𝒯 → Fin (n + 2) → ℝ := fun M l => if meshFace b M l = meshFace b K i then 1 else 0
  have hw : IsCRFamily b 𝓑 fun M => crAffine (b M) (c M) :=
    ⟨fun M N l m h1 => by
      simp only [faceAverage_crAffine, c]
      rw [show meshFace b M l = meshFace b N m from h1], fun M l h1 => by
      simp only [faceAverage_crAffine, c]
      refine ite_eq_right fun h2 => hbd K L i j hne h ?_
      rw [← h2]
      exact h1⟩
  have h1 := hg.eq _ hw
  -- the terms of each simplex are the normal components of the flux
  have h2 : ∀ M l, meshFace b M l = meshFace b K i →
      ((b M).coord l).linear (mariniFlux b κ f g M x) =
        ((b M).coord l).linear (κ M • affineGrad (g M)) + f M / ((n + 1) * (n + 2)) :=
    fun M l h3 => by
      have h4 := coord_eq_zero_of_mem_meshFace (b := b) (K := M) (i := l) (h3 ▸ hx)
      rw [mariniFlux, map_sub, map_smul _ (f M / _), coord_linear_sub, h4, coord_barycenter,
        smul_eq_mul]
      field_simp
      ring
  have h3 : ∑ M, ∑ l, c M l * (ω M * ((b M).coord l).linear (mariniFlux b κ f g M x)) = 0 := by
    have h4 : ∀ M, ω M * (κ M * ∑ k, (g M).linear (e k) * (crAffine (b M) (c M)).linear (e k)) -
        ω M * simplexAverage (b M) (fun x => crAffine (b M) (c M) x * f M) =
        -(n + 1) * ∑ l, c M l * (ω M * ((b M).coord l).linear (mariniFlux b κ f g M x)) :=
      fun M => by
        have h5 := simplexAverage_smul (b M) (f M) (crAffine (b M) (c M))
        have h6 : simplexAverage (b M) (crAffine (b M) (c M)) = 1 / (n + 2) * ∑ l, c M l :=
          simplexAverage_crAffine (c M)
        simp only [smul_eq_mul, mul_comm (f M)] at h5
        have h7 : ∀ l, c M l * (ω M * ((b M).coord l).linear (mariniFlux b κ f g M x)) =
            ω M * (κ M * (((b M).coord l).linear (affineGrad (g M)) * c M l)) +
              ω M * f M / ((n + 1) * (n + 2)) * c M l := fun l => by
          by_cases h8 : meshFace b M l = meshFace b K i
          · rw [h2 M l h8, map_smul, smul_eq_mul]
            ring
          · have h9 : c M l = 0 := ite_eq_right h8
            rw [h9]
            ring
        rw [sum_linear_mul_linear, h5, h6, crAffine_linear]
        simp only [h7, sum_add_distrib, ← mul_sum, smul_eq_mul]
        field_simp
        ring
    have h5 := sub_eq_zero.2 h1
    rw [← sum_sub_distrib, sum_congr rfl fun M _ => h4 M, ← mul_sum] at h5
    exact (mul_eq_zero.1 h5).resolve_left (by
      have : (0 : ℝ) < n + 1 := by positivity
      linarith)
  have h4 : ω K * ((b K).coord i).linear (mariniFlux b κ f g K x) +
      ω L * ((b L).coord j).linear (mariniFlux b κ f g L x) = 0 := by
    rw [← Fintype.sum_prod_type fun p : 𝒯 × Fin (n + 2) =>
      c p.1 p.2 * (ω p.1 * ((b p.1).coord p.2).linear (mariniFlux b κ f g p.1 x))] at h3
    rw [← h3]
    simp only [c, ite_mul, one_mul, zero_mul]
    rw [← sum_filter, show (univ.filter fun p : 𝒯 × Fin (n + 2) =>
      meshFace b p.1 p.2 = meshFace b K i) = {(K, i), (L, j)} from ?_, sum_pair hne]
    ext p
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    refine ⟨fun h5 => ?_, ?_⟩
    · by_cases h6 : p = (K, i)
      · exact Or.inl h6
      · exact Or.inr ((hb.existsUnique K i (hbd K L i j hne h)).unique ⟨h6, h5⟩
          ⟨Ne.symm hne, h.symm⟩)
    · rintro (rfl | rfl)
      · rfl
      · exact h.symm
  rw [hb.volume_mul_coord μ hne h, ← sub_eq_add_neg, ← mul_sub] at h4
  exact (sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left hω.ne')).symm

/-! ### The mixed method -/

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Fintype 𝒯] in
theorem IsRT0Family.sub {v w : 𝒯 → V → V} (hv : IsRT0Family b v) (hw : IsRT0Family b w) :
    IsRT0Family b (v - w) :=
  ⟨fun K => (rt0 V).sub_mem (hv.1 K) (hw.1 K), fun K L i j h x hx => by
    simp only [Pi.sub_apply, map_sub, hv.2 K L i j h x hx, hw.2 K L i j h x hx]⟩

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- A field of RT0 and its divergence. -/
theorem exists_rt0_eq {v : V → V} (hv : v ∈ rt0 V) (b : AffineBasis (Fin (n + 2)) ℝ V) :
    ∃ (a : V) (c : ℝ), (v = fun x => a + c • x) ∧
      ∀ x, LinearMap.trace ℝ V (fderiv ℝ v x) = (n + 1) * c := by
  have := b.finiteDimensional
  obtain ⟨a, c, rfl⟩ := hv
  refine ⟨a, c, rfl, fun x => ?_⟩
  have h : HasFDerivAt (fun x => a + c • x) (c • ContinuousLinearMap.id ℝ V) x :=
    ((hasFDerivAt_id x).const_smul c).const_add a
  rw [h.fderiv]
  have h1 := finrank_eq_of_affineBasis b
  simp [h1]
  ring

/-- **The mixed method of lowest order** for `-div (κ ∇ u) = f`: flux in RT0, piecewise constant
pressure, homogeneous Dirichlet condition. -/
structure IsRT0Solution (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) (κ f : 𝒯 → ℝ) (v : 𝒯 → V → V)
    (p : 𝒯 → ℝ) : Prop where
  mem : IsRT0Family b v
  divergence : ∀ K x, LinearMap.trace ℝ V (fderiv ℝ (v K) x) = -f K
  eq : ∀ q, IsRT0Family b q → ∑ K, μ.real (convexHull ℝ (Set.range (b K))) *
    ((κ K)⁻¹ * simplexAverage (b K) (fun x => inner ℝ (v K x) (q K x)) +
      p K * simplexAverage (b K) fun x => LinearMap.trace ℝ V (fderiv ℝ (q K) x)) = 0

/-- **Marini's theorem**: the solution of the mixed method, from the Crouzeix-Raviart one. -/
theorem IsCRSolution.isRT0Solution (hb : IsConformingMesh b 𝓑)
    (hbd : ∀ K L i j, (K, i) ≠ (L, j) → meshFace b K i = meshFace b L j → meshFace b K i ∉ 𝓑)
    (hκ : ∀ K, κ K ≠ 0) (hg : IsCRSolution μ b 𝓑 e κ (fun K _ => f K) g) :
    IsRT0Solution μ b κ f (mariniFlux b κ f g) fun K =>
      simplexAverage (b K) (g K) + f K / (κ K * (n + 1) ^ 2) *
        simplexAverage (b K) fun x => ‖x - simplexAverage (b K) fun x => x‖ ^ 2 := by
  have := FiniteDimensional.completeSpace ℝ V
  refine ⟨isRT0Family_mariniFlux μ hb hbd hg, trace_fderiv_mariniFlux κ f g, fun q hq => ?_⟩
  rw [← sum_cr_rt0 μ hb hq hg.mem]
  refine sum_congr rfl fun K _ => ?_
  congr 1
  obtain ⟨a, c, h1, h2⟩ := exists_rt0_eq (hq.1 K) (b K)
  set m : V := simplexAverage (b K) fun x => x
  have hid : ContinuousOn (fun x : V => x - m) (convexHull ℝ (Set.range (b K))) := by fun_prop
  have h3 : simplexAverage (b K) (fun x => inner ℝ (x - m) (q K x)) =
      c * simplexAverage (b K) fun x => ‖x - m‖ ^ 2 := by
    have h4 : ∀ x, inner ℝ (x - m) (q K x) =
        innerSL ℝ (a + c • m) (x - m) + c • ‖x - m‖ ^ 2 := fun x => by
      rw [show q K x = (a + c • m) + c • (x - m) by simp only [h1]; module, inner_add_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm]
      rfl
    have h5 : simplexAverage (b K) (fun x => x - m) = 0 := by
      rw [simplexAverage_sub (f := fun x => x) (g := fun _ => m) continuousOn_id
        continuousOn_const, simplexAverage_const, sub_self]
    simp only [h4]
    rw [simplexAverage_add (f := fun x => innerSL ℝ (a + c • m) (x - m))
      ((innerSL ℝ _).continuous.comp_continuousOn hid)
      ((hid.norm.fun_pow 2).fun_const_smul c), simplexAverage_clm _ hid, h5, map_zero, zero_add,
      simplexAverage_smul, smul_eq_mul]
  have hqc : ContinuousOn (q K) (convexHull ℝ (Set.range (b K))) := by rw [h1]; fun_prop
  have h4 : ∀ x, inner ℝ (mariniFlux b κ f g K x) (q K x) =
      κ K • (g K).linear (q K x) + (-(f K / (n + 1))) • inner ℝ (x - m) (q K x) := fun x => by
    rw [mariniFlux, inner_sub_left, real_inner_smul_left, real_inner_smul_left, inner_affineGrad,
      smul_eq_mul, smul_eq_mul]
    ring
  have h5 := simplexAverage_smul (b K) ((n + 1) * c) (g K)
  simp only [h2, h4, simplexAverage_const]
  rw [simplexAverage_add (f := fun x => κ K • (g K).linear (q K x))
    (((g K).linear.continuous_of_finiteDimensional.comp_continuousOn hqc).fun_const_smul _)
    ((hid.inner hqc).fun_const_smul _), simplexAverage_smul, simplexAverage_smul, h3]
  simp only [smul_eq_mul, mul_comm ((n + 1) * c)] at h5 ⊢
  rw [h5]
  have := hκ K
  field_simp
  ring

/-- **The mixed problem has exactly one solution.** -/
theorem existsUnique_rt0_mixed (hb : IsConformingMesh b 𝓑)
    (hbd : ∀ K L i j, (K, i) ≠ (L, j) → meshFace b K i = meshFace b L j → meshFace b K i ∉ 𝓑)
    (hκ : ∀ K, 0 < κ K)
    (hc : ∀ K, ∃ L i, (faceGraph b).Reachable K L ∧ meshFace b L i ∈ 𝓑) (f : 𝒯 → ℝ) :
    ∃! vp : (𝒯 → V → V) × (𝒯 → ℝ), IsRT0Solution μ b κ f vp.1 vp.2 := by
  have := FiniteDimensional.completeSpace ℝ V
  let e := stdOrthonormalBasis ℝ V
  have hω : ∀ K, 0 < μ.real (convexHull ℝ (Set.range (b K))) := fun K => by
    have h1 : IsCompact (convexHull ℝ (Set.range (b K))) :=
      (Set.finite_range (b K)).isCompact_convexHull (𝕜 := ℝ)
    exact ENNReal.toReal_pos (Measure.measure_pos_of_nonempty_interior _
      ⟨_, (b K).centroid_mem_interior_convexHull⟩).ne' h1.measure_lt_top.ne
  obtain ⟨g, hg, -⟩ := existsUnique_cr_poisson μ (e := e) (f := fun K _ => f K) hκ
    (fun K => continuousOn_const) hc
  have hv₀ := hg.isRT0Solution μ hb hbd fun K => (hκ K).ne'
  refine ⟨(mariniFlux b κ f g, _), hv₀, fun ⟨v, p⟩ hv => ?_⟩
  set v₀ := mariniFlux b κ f g
  set p₀ : 𝒯 → ℝ := fun K => simplexAverage (b K) (g K) + f K / (κ K * (n + 1) ^ 2) *
    simplexAverage (b K) fun x => ‖x - simplexAverage (b K) fun x => x‖ ^ 2
  change IsRT0Solution μ b κ f v p at hv
  have hvc : ∀ {q : 𝒯 → V → V}, IsRT0Family b q → ∀ K, Continuous (q K) := fun hq K => by
    obtain ⟨a, c, h1, -⟩ := exists_rt0_eq (hq.1 K) (b K)
    rw [h1]
    fun_prop
  -- the difference of the fluxes is constant on each simplex, and orthogonal to itself
  have hz := hv.mem.sub hv₀.mem
  have h1 : ∀ K, ∃ a : V, (v - v₀) K = fun _ => a := fun K => by
    obtain ⟨a, c, h2, h3⟩ := exists_rt0_eq (hz.1 K) (b K)
    have h4 : LinearMap.trace ℝ V (fderiv ℝ ((v - v₀) K) 0) = 0 := by
      have h5 : ∀ {q : 𝒯 → V → V}, IsRT0Family b q → Differentiable ℝ (q K) := fun hq => by
        obtain ⟨a, c, h1, -⟩ := exists_rt0_eq (hq.1 K) (b K)
        rw [h1]
        fun_prop
      rw [Pi.sub_apply, fderiv_sub (h5 hv.mem 0) (h5 hv₀.mem 0)]
      have h6 := hv.divergence K 0
      have h7 := hv₀.divergence K 0
      have h8 : ((fderiv ℝ (v K) 0 - fderiv ℝ (v₀ K) 0 : V →L[ℝ] V) : V →ₗ[ℝ] V) =
        (fderiv ℝ (v K) 0 : V →ₗ[ℝ] V) - (fderiv ℝ (v₀ K) 0 : V →ₗ[ℝ] V) := rfl
      rw [h8, map_sub, h6, h7, sub_self]
    have h5 : c = 0 := by
      rw [h3] at h4
      exact (mul_eq_zero.1 h4).resolve_left (by positivity)
    exact ⟨a, by rw [h2, h5]; simp⟩
  choose a ha using h1
  have hdiv : ∀ K x, LinearMap.trace ℝ V (fderiv ℝ ((v - v₀) K) x) = 0 := fun K x => by
    rw [ha K]; simp
  have h2 : ∀ K, a K = 0 := by
    have h3 := congrArg₂ (· - ·) (hv.eq _ hz) (hv₀.eq _ hz)
    simp only [hdiv, simplexAverage_const, mul_zero, add_zero, sub_self] at h3
    rw [← sum_sub_distrib] at h3
    have h4 : ∀ K, μ.real (convexHull ℝ (Set.range (b K))) *
        ((κ K)⁻¹ * simplexAverage (b K) (fun x => inner ℝ (v K x) ((v - v₀) K x))) -
        μ.real (convexHull ℝ (Set.range (b K))) *
        ((κ K)⁻¹ * simplexAverage (b K) (fun x => inner ℝ (v₀ K x) ((v - v₀) K x))) =
        μ.real (convexHull ℝ (Set.range (b K))) * ((κ K)⁻¹ * ‖a K‖ ^ 2) := fun K => by
      rw [← mul_sub, ← mul_sub, ← simplexAverage_sub
        ((hvc hv.mem K).inner (hvc hz K)).continuousOn
        ((hvc hv₀.mem K).inner (hvc hz K)).continuousOn]
      congr 2
      refine Eq.trans ?_ (simplexAverage_const (b K) (‖a K‖ ^ 2))
      congr 1
      ext x
      have h5 : v K x - v₀ K x = a K := congrFun (ha K) x
      rw [← inner_sub_left, h5, ha K, real_inner_self_eq_norm_sq]
    simp only [h4] at h3
    intro K
    have h5 := (sum_eq_zero_iff_of_nonneg fun K _ => mul_nonneg (hω K).le
      (mul_nonneg (inv_nonneg.2 (hκ K).le) (sq_nonneg _))).1 h3 K (mem_univ K)
    have h6 := (mul_eq_zero.1 ((mul_eq_zero.1 h5).resolve_left (hω K).ne')).resolve_left
      (inv_ne_zero (hκ K).ne')
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h6)
  have h3 : v = v₀ := by
    refine sub_eq_zero.1 (funext fun K => ?_)
    rw [ha K, h2 K]
    rfl
  -- the divergence is surjective, again by Marini's flux
  obtain ⟨g', hg', -⟩ := existsUnique_cr_poisson μ (e := e) (κ := fun _ => 1)
    (f := fun K _ => (p₀ - p) K) (fun _ => one_pos) (fun K => continuousOn_const) hc
  have h4 := hg'.isRT0Solution μ hb hbd fun _ => one_ne_zero
  have h5 := congrArg₂ (· - ·) (hv.eq _ h4.mem) (hv₀.eq _ h4.mem)
  rw [h3] at h5
  simp only [h4.divergence, simplexAverage_const, sub_self] at h5
  rw [← sum_sub_distrib] at h5
  have h6 : ∑ K, μ.real (convexHull ℝ (Set.range (b K))) * (p₀ - p) K ^ 2 = 0 := by
    rw [← h5]
    exact sum_congr rfl fun K _ => by simp only [Pi.sub_apply]; ring
  have h7 : p = p₀ := funext fun K => by
    have h8 := (sum_eq_zero_iff_of_nonneg fun K _ => mul_nonneg (hω K).le (sq_nonneg _)).1 h6 K
      (mem_univ K)
    have h9 := pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 h8).resolve_left (hω K).ne')
    exact (sub_eq_zero.1 h9).symm
  exact Prod.ext h3 h7

end NumericalAnalysis
