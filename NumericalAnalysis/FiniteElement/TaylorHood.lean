/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FiniteElement.Lagrange
public import NumericalAnalysis.FiniteElement.MiniStokes

/-!
# The Taylor-Hood element for the Stokes problem

Continuous velocities of degree two and continuous affine pressures, on simplices of any dimension.
The discrete inf-sup condition is proved with Verfürth's trick: the velocity is a quasi-interpolant
plus a combination of the quadratic bubbles of the edges, which controls the differences of the
pressure along the edges.

## Main results

* `edgeBubbleField`: the combination of the bubbles of the edges.
* `simplexAverage_edgeBubbleField`, `simplexAverage_edgeBubbleDeriv_sq_le`: its product with the
  gradient of the pressure, and its energy.
* `taylorHood_inf_sup`: **the discrete inf-sup condition**, if in every simplex the edges from one
  of the vertices are not in the boundary faces.
-/

@[expose] public section

open Finset MeasureTheory

namespace NumericalAnalysis

/-! ### The bubbles of the edges of a simplex -/

section Local

variable {n : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The quadratic field `-∑ χ i j (q i - q j) λ i λ j (b i - b j)`. -/
noncomputable def edgeBubbleField (b : AffineBasis (Fin (n + 2)) ℝ X)
    (χ : Fin (n + 2) → Fin (n + 2) → ℝ) (q : Fin (n + 2) → ℝ) (x : X) : X :=
  -∑ i, ∑ j, (χ i j * (q i - q j) * (b.coord i x * b.coord j x)) • (b i - b j)

/-- Its derivative in the direction `w`, for a symmetric `χ`. -/
noncomputable def edgeBubbleDeriv (b : AffineBasis (Fin (n + 2)) ℝ X)
    (χ : Fin (n + 2) → Fin (n + 2) → ℝ) (q : Fin (n + 2) → ℝ) (w : X) (x : X) : X :=
  ∑ j, b.coord j x • ∑ i, (-2 * χ i j * (q i - q j) * (b.coord i).linear w) • (b i - b j)

/-- The squares of the differences of the pressure along the edges. -/
noncomputable def edgeSum (χ : Fin (n + 2) → Fin (n + 2) → ℝ) (q : Fin (n + 2) → ℝ) : ℝ :=
  ∑ i, ∑ j, χ i j * (q i - q j) ^ 2

variable {b : AffineBasis (Fin (n + 2)) ℝ X} {χ : Fin (n + 2) → Fin (n + 2) → ℝ}
  {q : Fin (n + 2) → ℝ}

theorem contDiff_edgeBubbleField [FiniteDimensional ℝ X] {m : WithTop ℕ∞} :
    ContDiff ℝ m (edgeBubbleField b χ q) := by
  have h : ∀ i, ContDiff ℝ m (b.coord i) := fun i => contDiff_affineMap (b.coord i)
  exact (ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
    (contDiff_const.mul ((h i).mul (h j))).smul contDiff_const).neg

theorem hasLineDerivAt_edgeBubbleField (hχ : ∀ i j, χ i j = χ j i) (x w : X) :
    HasLineDerivAt ℝ (edgeBubbleField b χ q) (edgeBubbleDeriv b χ q w x) x w := by
  have h1 : ∀ i (t : ℝ), b.coord i (x + t • w) = b.coord i x + t * (b.coord i).linear w :=
    fun i t => by
      have h2 := coord_linear_sub b i (x + t • w) x
      rw [add_sub_cancel_left, map_smul, smul_eq_mul] at h2
      linarith
  have h2 : ∀ i, HasDerivAt (fun t : ℝ => b.coord i (x + t • w)) ((b.coord i).linear w) 0 :=
    fun i => by
      simp only [h1]
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ((b.coord i).linear w)).const_add (b.coord i x)
  have h3 : HasDerivAt (fun t : ℝ => edgeBubbleField b χ q (x + t • w))
      (-∑ i, ∑ j, (χ i j * (q i - q j) * ((b.coord i).linear w * b.coord j x +
        b.coord i x * (b.coord j).linear w)) • (b i - b j)) 0 := by
    refine (HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_).fun_neg
    have h4 := (((h2 i).fun_mul (h2 j)).const_mul (χ i j * (q i - q j))).smul_const (b i - b j)
    simpa using h4
  refine HasDerivAt.congr_deriv h3 ?_
  -- the two terms are equal by symmetry
  have h4 : ∑ i, ∑ j, (χ i j * (q i - q j) * (b.coord i x * (b.coord j).linear w)) • (b i - b j) =
      ∑ i, ∑ j, (χ i j * (q i - q j) * ((b.coord i).linear w * b.coord j x)) • (b i - b j) := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [hχ j i, ← neg_sub (b i), smul_neg, ← neg_smul]
    congr 1
    ring
  simp only [mul_add, add_smul, sum_add_distrib, h4]
  rw [edgeBubbleDeriv, sum_comm, ← sum_add_distrib, ← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [smul_sum, ← sum_add_distrib, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  module

variable [FiniteDimensional ℝ X]

/-- **The bubbles of the edges against the gradient of the pressure.** -/
theorem simplexAverage_edgeBubbleField (p : X →ᵃ[ℝ] ℝ) :
    simplexAverage b (fun x => p.linear (edgeBubbleField b χ (fun i => p (b i)) x)) =
      -(edgeSum χ (fun i => p (b i)) / ((n + 2) * (n + 3))) := by
  have h1 : ∀ x, p.linear (edgeBubbleField b χ (fun i => p (b i)) x) =
      ∑ i, ∑ j, (-(χ i j * (p (b i) - p (b j)) ^ 2)) • (b.coord i x * b.coord j x) := fun x => by
    have h2 : ∀ i j, p.linear (b i - b j) = p (b i) - p (b j) := fun i j =>
      p.linear_apply_vsub _ _
    simp only [edgeBubbleField, map_neg, map_sum, map_smul, h2, smul_eq_mul, ← sum_neg_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have h2 : ∀ i j, Continuous fun x =>
      (-(χ i j * (p (b i) - p (b j)) ^ 2)) • (b.coord i x * b.coord j x) := fun i j =>
    ((b.coord i).continuous_of_finiteDimensional.fun_mul
      (b.coord j).continuous_of_finiteDimensional).fun_const_smul _
  simp only [h1]
  rw [simplexAverage_sum univ fun i _ => (continuous_finsetSum _ fun j _ => h2 i j).continuousOn,
    edgeSum, sum_div, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [simplexAverage_sum univ fun j _ => (h2 i j).continuousOn, sum_div, ← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [simplexAverage_smul, simplexAverage_coord_mul_coord, smul_eq_mul]
  push_cast
  split_ifs with hij
  · simp [hij]
  · field_simp
    ring

/-- The energy of the bubbles of the edges. -/
theorem simplexAverage_edgeBubbleDeriv_sq_le (hχ : ∀ i j, 0 ≤ χ i j ∧ χ i j ≤ 1) {h : ℝ}
    (hh : ∀ i j, ‖b i - b j‖ ≤ h) (w : X) :
    simplexAverage b (fun x => ‖edgeBubbleDeriv b χ q w x‖ ^ 2) ≤
      4 * h ^ 2 / (n + 2) * (∑ i, (b.coord i).linear w ^ 2) * edgeSum χ q := by
  set z : Fin (n + 2) → X := fun j =>
    ∑ i, (-2 * χ i j * (q i - q j) * (b.coord i).linear w) • (b i - b j)
  have h0 : 0 ≤ h := (norm_nonneg _).trans (hh 0 0)
  have hz : ∀ j, ‖z j‖ ^ 2 ≤ 4 * h ^ 2 * (∑ i, (b.coord i).linear w ^ 2) *
      ∑ i, χ i j * (q i - q j) ^ 2 := fun j => by
    have h1 : ‖z j‖ ≤ 2 * h * ∑ i, |(b.coord i).linear w| * |χ i j * (q i - q j)| := by
      rw [mul_sum]
      refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
      rw [norm_smul, Real.norm_eq_abs, show -2 * χ i j * (q i - q j) * (b.coord i).linear w =
        -2 * ((b.coord i).linear w * (χ i j * (q i - q j))) by ring, abs_mul, abs_mul, abs_neg,
        abs_two]
      calc _ ≤ 2 * (|(b.coord i).linear w| * |χ i j * (q i - q j)|) * h := by gcongr; exact hh i j
        _ = _ := by ring
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
    rw [mul_pow, mul_pow, mul_assoc (4 * h ^ 2), show (2 : ℝ) ^ 2 = 4 by norm_num]
    refine mul_le_mul_of_nonneg_left ((sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_) (by positivity)
    simp only [sq_abs]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (sum_nonneg fun i _ => sq_nonneg _)
    rw [mul_pow]
    have h2 := hχ i j
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  have hc : ∀ j, Continuous (b.coord j) := fun j => (b.coord j).continuous_of_finiteDimensional
  have h1 : ∀ x ∈ convexHull ℝ (Set.range b), ‖edgeBubbleDeriv b χ q w x‖ ^ 2 ≤
      ∑ j, ‖z j‖ ^ 2 • b.coord j x := fun x hx => by
    have h2 : ∀ j, 0 ≤ b.coord j x := by
      rw [AffineBasis.convexHull_eq_nonneg_coord] at hx
      exact hx
    have h3 := (convexOn_univ_norm (E := X)).pow (fun _ _ => norm_nonneg _) 2 |>.map_sum_le
      (t := univ) (w := fun j => b.coord j x) (p := z) (fun j _ => h2 j)
      (b.sum_coord_apply_eq_one x) fun _ _ => Set.mem_univ _
    refine h3.trans_eq (sum_congr rfl fun j _ => ?_)
    simp only [Pi.pow_apply, smul_eq_mul, mul_comm]
  have h2 : ∀ j, simplexAverage b (fun x => b.coord j x) = 1 / (n + 2) := fun j => by
    have h3 := simplexAverage_affine b (b.coord j)
    rw [h3]
    simp only [b.coord_apply, sum_ite_eq, mem_univ, ite_true, smul_eq_mul, mul_one]
    push_cast
    ring
  refine (simplexAverage_mono ?_ ?_ h1).trans ?_
  · exact ((continuous_finsetSum _ fun j _ =>
      (hc j).fun_smul continuous_const).norm.fun_pow 2).continuousOn
  · exact (continuous_finsetSum _ fun j _ => (hc j).fun_const_smul _).continuousOn
  · rw [simplexAverage_sum univ fun j _ => ((hc j).fun_const_smul _).continuousOn]
    simp only [simplexAverage_smul, h2]
    simp only [smul_eq_mul, ← sum_mul]
    calc _ ≤ (∑ j, 4 * h ^ 2 * (∑ i, (b.coord i).linear w ^ 2) *
          ∑ i, χ i j * (q i - q j) ^ 2) * (1 / (n + 2 : ℝ)) := by
          gcongr with j
          exact hz j
      _ = _ := by
          rw [← mul_sum, sum_comm, edgeSum]
          ring

/-- The differences along the edges are controlled by the norm of the pressure. -/
theorem edgeSum_le (hχ : ∀ i j, 0 ≤ χ i j ∧ χ i j ≤ 1) (p : X →ᵃ[ℝ] ℝ) :
    edgeSum χ (fun i => p (b i)) ≤
      2 * (n + 2) ^ 2 * (n + 3) * simplexAverage b fun x => p x ^ 2 := by
  have h1 : simplexAverage b (fun x => p x ^ 2) =
      ((n + 2) * (n + 3) : ℝ)⁻¹ * ((∑ i, p (b i)) ^ 2 + ∑ i, p (b i) ^ 2) := by
    have h2 := simplexAverage_sum_mul_sq (P := fun i => b.coord i)
      (fun i => (b.coord i).continuous_of_finiteDimensional) (simplexAverage_coord_mul_coord b)
      fun i => p (b i)
    have h3 : ∀ x, p x = ∑ i, p (b i) * b.coord i x := fun x => by
      rw [affine_apply_eq_sum b p x]
      exact sum_congr rfl fun i _ => mul_comm _ _
    rw [show (fun x => p x ^ 2) = fun x => (∑ i, p (b i) * b.coord i x) ^ 2 from
      funext fun x => by rw [← h3], h2]
    push_cast
    ring_nf
  have h2 : ∑ i, ∑ j, (p (b i) - p (b j)) ^ 2 =
      2 * (n + 2) * ∑ i, p (b i) ^ 2 - 2 * (∑ i, p (b i)) ^ 2 := by
    have h3 : ∀ i, ∑ j, (p (b i) - p (b j)) ^ 2 = (n + 2) * p (b i) ^ 2 -
        p (b i) * (2 * ∑ j, p (b j)) + ∑ j, p (b j) ^ 2 := fun i => by
      have h4 : ∀ j, (p (b i) - p (b j)) ^ 2 =
          p (b i) ^ 2 - p (b i) * (2 * p (b j)) + p (b j) ^ 2 := fun j => by ring
      simp only [h4, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    simp only [h3, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have h3 : edgeSum χ (fun i => p (b i)) ≤ ∑ i, ∑ j, (p (b i) - p (b j)) ^ 2 :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_of_le_one_left (sq_nonneg _) (hχ i j).2
  rw [h1]
  refine h3.trans ?_
  rw [h2, show 2 * (n + 2 : ℝ) ^ 2 * (n + 3) * (((n + 2) * (n + 3) : ℝ)⁻¹ *
    ((∑ i, p (b i)) ^ 2 + ∑ i, p (b i) ^ 2)) =
      2 * (n + 2) * ((∑ i, p (b i)) ^ 2 + ∑ i, p (b i) ^ 2) by field_simp]
  nlinarith [sq_nonneg (∑ i, p (b i)), (Nat.cast_nonneg n : (0 : ℝ) ≤ n),
    mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) (sq_nonneg (∑ i, p (b i)))]

end Local

/-! ### The mesh -/

variable {n : ℕ} {𝒯 V κ : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V} {𝓑 : Set (Set V)}

/-- **Continuous fields with components of degree `k`**, zero on the faces in `𝓑`. -/
structure IsLagrangeFamily (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) (𝓑 : Set (Set V)) (k : ℕ)
    (v : 𝒯 → V → V) : Prop where
  mem : ∀ K (φ : V →ₗ[ℝ] ℝ), (fun x => φ (v K x)) ∈ polySimplex (b K) k
  trace_eq : ∀ K L i j, meshFace b K i = meshFace b L j →
    ∀ x ∈ convexHull ℝ (meshFace b K i), v K x = v L x
  trace_eq_zero : ∀ K i, meshFace b K i ∈ 𝓑 → ∀ x ∈ convexHull ℝ (meshFace b K i), v K x = 0

theorem IsLagrangeFamily.add_smul {k : ℕ} {v w : 𝒯 → V → V} (hv : IsLagrangeFamily b 𝓑 k v)
    (hw : IsLagrangeFamily b 𝓑 k w) (r s : ℝ) :
    IsLagrangeFamily b 𝓑 k fun K x => r • v K x + s • w K x where
  mem K φ := by
    have h := (polySimplex (b K) k).add_mem ((polySimplex (b K) k).smul_mem r (hv.mem K φ))
      ((polySimplex (b K) k).smul_mem s (hw.mem K φ))
    refine (congrArg (· ∈ polySimplex (b K) k) (funext fun x => ?_)).mpr h
    simp
  trace_eq K L i j h x hx := by rw [hv.trace_eq K L i j h x hx, hw.trace_eq K L i j h x hx]
  trace_eq_zero K i h x hx := by
    rw [hv.trace_eq_zero K i h x hx, hw.trace_eq_zero K i h x hx, smul_zero, smul_zero, add_zero]

/-- The quasi-interpolant, as a field of any positive degree. -/
theorem isLagrangeFamily_quasiInterp {k : ℕ} (hk : 1 ≤ k) (σ : V → 𝒯) (u : V → V) :
    IsLagrangeFamily b 𝓑 k fun K => quasiInterp b (⋃₀ 𝓑) σ u K where
  mem K φ := by
    refine polySimplex_mono hk ?_
    have h := sum_coord_mem_polySimplex (b := b K)
      fun i => φ (nodalAverage b (⋃₀ 𝓑) σ u (b K i))
    refine (congrArg (· ∈ polySimplex (b K) 1) (funext fun x => ?_)).mpr h
    simp only [quasiInterp, vertexAffine_apply, map_sum, map_smul, smul_eq_mul, mul_comm]
  trace_eq _ _ _ _ h _ hx := quasiInterp_eq_of_face_eq h hx
  trace_eq_zero _ _ h _ hx := quasiInterp_eq_zero_of_mem h hx

/-- The indicator of the edges that are not in a boundary face. -/
noncomputable def innerEdge (𝓑 : Set (Set V)) (x y : V) : ℝ :=
  open Classical in if ∃ F ∈ 𝓑, x ∈ F ∧ y ∈ F then 0 else 1

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] in
theorem innerEdge_mem (x y : V) : 0 ≤ innerEdge 𝓑 x y ∧ innerEdge 𝓑 x y ≤ 1 := by
  unfold innerEdge; split_ifs <;> simp

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] in
theorem innerEdge_comm (x y : V) : innerEdge 𝓑 x y = innerEdge 𝓑 y x := by
  have h : (∃ F ∈ 𝓑, x ∈ F ∧ y ∈ F) ↔ ∃ F ∈ 𝓑, y ∈ F ∧ x ∈ F := by simp only [and_comm]
  unfold innerEdge
  by_cases h1 : ∃ F ∈ 𝓑, x ∈ F ∧ y ∈ F
  · rw [ite_eq_left h1, ite_eq_left (h.1 h1)]
  · rw [ite_eq_right h1, ite_eq_right (h1 ∘ h.2)]

/-- **The field of the bubbles of the inner edges** for the pressure `q`. -/
noncomputable def edgeBubbleFamily (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) (𝓑 : Set (Set V))
    (q : 𝒯 → V →ᵃ[ℝ] ℝ) (K : 𝒯) : V → V :=
  edgeBubbleField (b K) (fun i j => innerEdge 𝓑 (b K i) (b K j)) fun i => q K (b K i)

/-- On a face only the bubbles of its edges are not zero. -/
theorem edgeBubbleFamily_eq_of_mem {q : 𝒯 → V →ᵃ[ℝ] ℝ} {K : 𝒯} {i : Fin (n + 2)} {x : V}
    (hx : x ∈ convexHull ℝ (meshFace b K i)) : edgeBubbleFamily b 𝓑 q K x =
      -∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
        (innerEdge 𝓑 (b K (i.succAbove k)) (b K (i.succAbove l)) *
          (q K (b K (i.succAbove k)) - q K (b K (i.succAbove l))) *
            ((b K).coord (i.succAbove k) x * (b K).coord (i.succAbove l) x)) •
              (b K (i.succAbove k) - b K (i.succAbove l)) := by
  have h0 := coord_eq_zero_of_mem_meshFace hx
  rw [edgeBubbleFamily, edgeBubbleField, Fin.sum_univ_succAbove _ i]
  simp only [h0, zero_mul, mul_zero, zero_smul, sum_const_zero, zero_add]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [Fin.sum_univ_succAbove _ i, h0]
  simp only [mul_zero, zero_smul, zero_add]

/-- **Conformity** of the field of the edges. -/
theorem isLagrangeFamily_edgeBubble {q : 𝒯 → V →ᵃ[ℝ] ℝ} (hq : IsContinuousFamily b q) :
    IsLagrangeFamily b 𝓑 2 (edgeBubbleFamily b 𝓑 q) where
  mem K φ := by
    have h1 : ∀ i, (fun x => (b K).coord i x) ∈ polySimplex (b K) 1 := fun i => by
      have h2 := sum_coord_mem_polySimplex (b := b K) (Pi.single i 1)
      refine (congrArg (· ∈ polySimplex (b K) 1) (funext fun x => ?_)).mpr h2
      rw [sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
      simp
    have h2 := (polySimplex (b K) 2).neg_mem (Submodule.sum_mem _ fun i (_ : i ∈ univ) =>
      Submodule.sum_mem _ fun j (_ : j ∈ univ) => Submodule.smul_mem _
        (innerEdge 𝓑 (b K i) (b K j) * (q K (b K i) - q K (b K j)) * φ (b K i - b K j))
          (mul_mem_polySimplex (h1 i) (h1 j)))
    refine (congrArg (· ∈ polySimplex (b K) 2) (funext fun x => ?_)).mpr h2
    simp only [edgeBubbleFamily, edgeBubbleField, map_neg, map_sum, map_smul, smul_eq_mul,
      Pi.neg_apply,
      Finset.sum_apply, Pi.smul_apply, Pi.mul_apply]
    congr 1
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  trace_eq K L i j h x hx := by
    obtain ⟨π, hπ⟩ := exists_perm_of_range_eq
      ((b K).ind.injective.comp Fin.succAbove_right_injective)
      ((b L).ind.injective.comp Fin.succAbove_right_injective) h
    have h1 : ∀ l, b L (j.succAbove (π l)) = b K (i.succAbove l) := fun l => congrFun hπ l
    have h2 : ∀ l, (b L).coord (j.succAbove (π l)) x = (b K).coord (i.succAbove l) x := fun l => by
      refine affine_eqOn_convexHull ?_ hx
      rintro _ ⟨m, rfl⟩
      rw [Function.comp_apply, (b K).coord_apply, ← h1, (b L).coord_apply]
      simp
    have h3 : ∀ l, q L (b K (i.succAbove l)) = q K (b K (i.succAbove l)) := fun l =>
      (hq K L i j h _ (subset_convexHull ℝ _ ⟨l, rfl⟩)).symm
    symm
    rw [edgeBubbleFamily_eq_of_mem hx, edgeBubbleFamily_eq_of_mem (h ▸ hx), ← Equiv.sum_comp π]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [← Equiv.sum_comp π]
    exact sum_congr rfl fun l _ => by rw [h1, h1, h2, h2, h3, h3]
  trace_eq_zero K i h x hx := by
    have h1 : ∀ k l : Fin (n + 1),
        innerEdge 𝓑 (b K (i.succAbove k)) (b K (i.succAbove l)) = 0 := fun k l =>
      ite_eq_left ⟨_, h, ⟨k, rfl⟩, ⟨l, rfl⟩⟩
    rw [edgeBubbleFamily_eq_of_mem hx]
    simp [h1]

variable [Fintype 𝒯] [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]

/-- **Integration by parts** against a continuous affine pressure. -/
theorem sum_mul_divergence_eq (hb : IsConformingMesh b 𝓑) {q : 𝒯 → V →ᵃ[ℝ] ℝ}
    (hq : IsContinuousFamily b q) {v : 𝒯 → V → V} {v' : 𝒯 → V → V →L[ℝ] V}
    (hv : ∀ K, ∀ x ∈ convexHull ℝ (Set.range (b K)),
      HasFDerivWithinAt (v K) (v' K x) (convexHull ℝ (Set.range (b K))) x)
    (hv' : ∀ K, ContinuousOn (v' K) (convexHull ℝ (Set.range (b K))))
    (htr : ∀ K L i j, meshFace b K i = meshFace b L j →
      ∀ x ∈ convexHull ℝ (meshFace b K i), v K x = v L x)
    (hbd : ∀ K i, meshFace b K i ∈ 𝓑 → ∀ x ∈ convexHull ℝ (meshFace b K i), v K x = 0) :
    ∑ K, μ.real (convexHull ℝ (Set.range (b K))) *
        simplexAverage (b K) (fun x => q K x * LinearMap.trace ℝ V (v' K x)) =
      -∑ K, μ.real (convexHull ℝ (Set.range (b K))) *
        simplexAverage (b K) fun x => (q K).linear (v K x) := by
  have hfin : ∀ K : 𝒯, FiniteDimensional ℝ V := fun K => (b K).finiteDimensional
  exact sum_integral_mul_divergence μ hb hv hv' (q := fun K => q K)
    (q' := fun K _ => have := hfin K; (q K).linear.toContinuousLinearMap)
    (fun K x _ => by
      have := hfin K
      have h2 : (q K : V → ℝ) = fun x => (q K).linear.toContinuousLinearMap x + q K 0 :=
        (q K).decomp
      rw [h2]
      exact ((ContinuousLinearMap.hasFDerivAt _).add_const _).hasFDerivWithinAt)
    (fun K => continuousOn_const)
    (fun K L i j h x hx => ⟨htr K L i j h x hx, hq K L i j h x hx⟩) hbd

variable [Fintype κ] {o : OrthonormalBasis κ ℝ V} {h : 𝒯 → ℝ} {N : ℕ} {ρ γ : ℝ}

omit [BorelSpace V] [μ.IsAddHaarMeasure] in
/-- **The energy of the field of the edges.** -/
theorem sum_edgeBubble_energy_le
    (hr : IsRegularMesh b o (fun K => μ.real (convexHull ℝ (Set.range (b K)))) h N ρ γ)
    (q : 𝒯 → V →ᵃ[ℝ] ℝ) :
    ∑ K, μ.real (convexHull ℝ (Set.range (b K))) * ∑ k, simplexAverage (b K) (fun x =>
        ‖lineDeriv ℝ (edgeBubbleFamily b 𝓑 q K) x (o k)‖ ^ 2) ≤
      4 * γ / (n + 2) * ∑ K, μ.real (convexHull ℝ (Set.range (b K))) *
        edgeSum (fun i j => innerEdge 𝓑 (b K i) (b K j)) fun i => q K (b K i) := by
  rw [mul_sum]
  refine sum_le_sum fun K _ => ?_
  have := (b K).finiteDimensional
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
  set D := edgeSum (fun i j => innerEdge 𝓑 (b K i) (b K j)) fun i => q K (b K i)
  have hD : 0 ≤ D := sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (innerEdge_mem _ _).1 (sq_nonneg _)
  have h1 : ∀ k x, lineDeriv ℝ (edgeBubbleFamily b 𝓑 q K) x (o k) = edgeBubbleDeriv (b K)
      (fun i j => innerEdge 𝓑 (b K i) (b K j)) (fun i => q K (b K i)) (o k) x := fun k x =>
    (hasLineDerivAt_edgeBubbleField (fun i j => innerEdge_comm _ _) x (o k)).lineDeriv
  simp only [h1]
  refine (sum_le_sum fun k _ => simplexAverage_edgeBubbleDeriv_sq_le
    (fun i j => innerEdge_mem _ _) (hr.edge_le K 0 K (mem_meshStar.2 ⟨0, rfl⟩)) (o k)).trans ?_
  rw [← sum_mul, ← mul_sum]
  refine mul_le_mul_of_nonneg_right ?_ hD
  calc _ = 4 / (n + 2) * ((∑ k, ∑ i, ((b K).coord i).linear (o k) ^ 2) * h K ^ 2) := by ring
    _ ≤ 4 / (n + 2) * γ := by gcongr; exact hr.height_le K
    _ = _ := by ring

omit [BorelSpace V] [μ.IsAddHaarMeasure] in
/-- **The error of the quasi-interpolation against the gradient of the pressure.** In every simplex
the edges from one of the vertices are not in the boundary faces. -/
theorem sq_sum_quasiInterp_error_le {u : V → V} {u' : 𝒯 → V → V →L[ℝ] V} {σ : V → 𝒯}
    (hr : IsRegularMesh b o (fun K => μ.real (convexHull ℝ (Set.range (b K)))) h N ρ γ)
    (hu : IsPiecewiseC1 b u u') (hm : IsNodal b (⋃₀ 𝓑) σ u)
    (hin : ∀ K, ∃ a, ∀ i ≠ a, ∀ F ∈ 𝓑, b K i ∈ F → b K a ∉ F) (q : 𝒯 → V →ᵃ[ℝ] ℝ) :
    (∑ K, μ.real (convexHull ℝ (Set.range (b K))) * simplexAverage (b K) fun x =>
        (q K).linear (u x - quasiInterp b (⋃₀ 𝓑) σ u K x)) ^ 2 ≤
      quasiInterpError n N ρ γ * (∑ K, μ.real (convexHull ℝ (Set.range (b K))) *
        simplexAverage (b K) fun x => ‖u' K x‖ ^ 2) *
      ((∑ K, μ.real (convexHull ℝ (Set.range (b K))) *
        edgeSum (fun i j => innerEdge 𝓑 (b K i) (b K j)) fun i => q K (b K i)) / 2) := by
  rcases isEmpty_or_nonempty 𝒯 with h𝒯 | ⟨⟨K₀⟩⟩
  · simp
  have := (b K₀).finiteDimensional
  have := FiniteDimensional.completeSpace ℝ V
  have hD : ∀ K, 0 ≤ edgeSum (fun i j => innerEdge 𝓑 (b K i) (b K j)) fun i => q K (b K i) :=
    fun K => sum_nonneg fun i _ => sum_nonneg fun j _ =>
      mul_nonneg (innerEdge_mem _ _).1 (sq_nonneg _)
  have hrc : ∀ K, ContinuousOn (fun x => u x - quasiInterp b (⋃₀ 𝓑) σ u K x)
      (convexHull ℝ (Set.range (b K))) := fun K =>
    ContinuousOn.sub (fun x hx => (hu.hasFDerivWithinAt K x hx).continuousWithinAt)
      (quasiInterp b (⋃₀ 𝓑) σ u K).continuous_of_finiteDimensional.continuousOn
  have hA : ∀ K, 0 ≤ simplexAverage (b K) fun x =>
      ‖u x - quasiInterp b (⋃₀ 𝓑) σ u K x‖ ^ 2 := fun K => by
    rw [← simplexAverage_const (b K) (0 : ℝ)]
    exact simplexAverage_mono continuousOn_const ((hrc K).norm.fun_pow 2) fun x _ => sq_nonneg _
  -- the gradient of the pressure is controlled by the differences along the inner edges
  have hG : ∀ K, ∑ k, (q K).linear (o k) ^ 2 ≤ (∑ k, ∑ i, ((b K).coord i).linear (o k) ^ 2) *
      (edgeSum (fun i j => innerEdge 𝓑 (b K i) (b K j)) (fun i => q K (b K i)) / 2) := fun K => by
    obtain ⟨a, ha⟩ := hin K
    have h1 := sum_norm_vertexAffine_linear_sq_le (b K) (fun i => q K (b K i)) (q K (b K a)) o
    rw [show vertexAffine (b K) (fun i => q K (b K i)) = q K from
      affine_ext (b K) fun i => vertexAffine_vertex (b K) _ i] at h1
    simp only [Real.norm_eq_abs, sq_abs] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_
      (sum_nonneg fun k _ => sum_nonneg fun i _ => sq_nonneg _))
    have h2 : ∀ i ≠ a, innerEdge 𝓑 (b K i) (b K a) = 1 := fun i hi =>
      ite_eq_right fun ⟨F, hF, h3, h4⟩ => ha i hi F hF h3 h4
    set c : Fin (n + 2) → Fin (n + 2) → ℝ := fun i j =>
      innerEdge 𝓑 (b K i) (b K j) * (q K (b K i) - q K (b K j)) ^ 2
    have h3 : ∀ i j, 0 ≤ c i j := fun i j => mul_nonneg (innerEdge_mem _ _).1 (sq_nonneg _)
    have h4 : ∀ i, c i a = (q K (b K i) - q K (b K a)) ^ 2 := fun i => by
      rcases eq_or_ne i a with rfl | hi
      · simp [c]
      · simp only [c, h2 i hi, one_mul]
    have h5 : ∀ i, c a i = (q K (b K i) - q K (b K a)) ^ 2 := fun i => by
      rw [← h4]
      simp only [c]
      rw [innerEdge_comm]
      ring
    have h6 : 2 * ∑ i, c i a ≤ ∑ i, ∑ j, c i j := by
      rw [two_mul, ← add_sum_erase univ (fun i => ∑ j, c i j) (mem_univ a)]
      refine add_le_add (le_of_eq (sum_congr rfl fun i _ => by rw [h4, h5])) ?_
      rw [← add_sum_erase univ (fun i => c i a) (mem_univ a), h4, sub_self,
        zero_pow two_ne_zero, zero_add]
      exact sum_le_sum fun i _ => single_le_sum (fun j _ => h3 i j) (mem_univ a)
    simp only [h4] at h6
    rw [le_div_iff₀ two_pos, mul_comm]
    exact h6
  have hE := sum_quasiInterp_error_sq_le hr hu hm
  refine (sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (f := fun K => μ.real (convexHull ℝ (Set.range (b K))) *
      ((∑ k, ∑ i, ((b K).coord i).linear (o k) ^ 2) * simplexAverage (b K) fun x =>
        ‖u x - quasiInterp b (⋃₀ 𝓑) σ u K x‖ ^ 2))
    (g := fun K => μ.real (convexHull ℝ (Set.range (b K))) *
      (edgeSum (fun i j => innerEdge 𝓑 (b K i) (b K j)) (fun i => q K (b K i)) / 2))
    (fun K _ => mul_nonneg measureReal_nonneg (mul_nonneg
      (sum_nonneg fun k _ => sum_nonneg fun i _ => sq_nonneg _) (hA K)))
    (fun K _ => mul_nonneg measureReal_nonneg (div_nonneg (hD K) zero_le_two))
    fun K _ => ?_).trans ?_
  · have h1 : ∀ y, (q K).linear y ^ 2 ≤ (∑ k, (q K).linear (o k) ^ 2) * ‖y‖ ^ 2 := fun y => by
      conv_lhs => rw [← o.sum_repr y, map_sum]
      simp only [map_smul, smul_eq_mul, mul_comm (o.repr y _)]
      refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq ?_
      simp only [o.repr_apply_apply, o.sum_sq_inner_right]
    have h2 : simplexAverage (b K) (fun x =>
        (q K).linear (u x - quasiInterp b (⋃₀ 𝓑) σ u K x)) ^ 2 ≤
        (∑ k, (q K).linear (o k) ^ 2) * simplexAverage (b K) fun x =>
          ‖u x - quasiInterp b (⋃₀ 𝓑) σ u K x‖ ^ 2 := by
      have h3 := (q K).linear.continuous_of_finiteDimensional.comp_continuousOn (hrc K)
      have h4 := norm_simplexAverage_sq_le h3
      simp only [Real.norm_eq_abs, sq_abs, Function.comp_apply] at h4
      refine h4.trans ?_
      rw [← smul_eq_mul, ← simplexAverage_smul]
      exact simplexAverage_mono (h3.pow 2) (((hrc K).norm.fun_pow 2).fun_const_smul _)
        fun x _ => h1 _
    rw [mul_pow, sq (μ.real _)]
    refine (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_right (hG K) (hA K)))
      (mul_nonneg measureReal_nonneg measureReal_nonneg)).trans_eq ?_
    ring
  · simp only [← mul_div_assoc, ← sum_div]
    gcongr
    exact sum_nonneg fun K _ => mul_nonneg measureReal_nonneg (hD K)

omit [Fintype 𝒯] [MeasurableSpace V] [BorelSpace V] in
/-- The energy of the sum of an affine function and of a field of class `C¹`. -/
theorem sum_lineDeriv_add_smul_sq_le {b : AffineBasis (Fin (n + 2)) ℝ V}
    (o : OrthonormalBasis κ ℝ V) (P : V →ᵃ[ℝ] V) {F : V → V} (hF : ContDiff ℝ 1 F) (r s : ℝ) :
    ∑ k, simplexAverage b (fun x => ‖lineDeriv ℝ (fun x => r • P x + s • F x) x (o k)‖ ^ 2) ≤
      2 * r ^ 2 * ∑ k, ‖P.linear (o k)‖ ^ 2 +
        2 * s ^ 2 * ∑ k, simplexAverage b fun x => ‖lineDeriv ℝ F x (o k)‖ ^ 2 := by
  have := b.finiteDimensional
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  have h2 : ∀ x, lineDeriv ℝ (fun x => r • P x + s • F x) x (o k) =
      r • P.linear (o k) + s • lineDeriv ℝ F x (o k) := fun x => by
    have h3 : HasLineDerivAt ℝ P (P.linear (o k)) x (o k) := by
      have h4 : (P : V → V) = fun x => P.linear.toContinuousLinearMap x + P 0 := P.decomp
      rw [h4]
      exact ((ContinuousLinearMap.hasFDerivAt _).add_const _).hasLineDerivAt (o k)
    have h4 : HasLineDerivAt ℝ F (lineDeriv ℝ F x (o k)) x (o k) :=
      (hF.differentiable one_ne_zero x).lineDifferentiableAt.hasLineDerivAt
    exact HasLineDerivAt.lineDeriv
      (HasDerivAt.add (HasDerivAt.const_smul r h3) (HasDerivAt.const_smul s h4))
  have h3 : Continuous fun x => lineDeriv ℝ F x (o k) := by
    have h4 : (fun x => lineDeriv ℝ F x (o k)) = fun x => fderiv ℝ F x (o k) :=
      funext fun x => (hF.differentiable one_ne_zero x).lineDeriv_eq_fderiv
    rw [h4]
    exact (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const
  simp only [h2]
  refine (simplexAverage_norm_add_sq_le (f := fun _ => r • P.linear (o k))
    continuousOn_const (h3.fun_const_smul s).continuousOn).trans_eq ?_
  have h4 := simplexAverage_smul b (s ^ 2) fun x => ‖lineDeriv ℝ F x (o k)‖ ^ 2
  simp only [smul_eq_mul] at h4
  simp only [simplexAverage_const, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h4 ⊢
  rw [h4]
  ring

/-- The constant of the inf-sup condition of the Taylor-Hood element, in dimension `d = n + 1`. -/
noncomputable def taylorHoodStability (n N : ℕ) (ρ γ β : ℝ) : ℝ :=
  4 * (2 * β ^ 2 * quasiInterpStability n N ρ γ +
    γ * ((n + 2) * (n + 3)) ^ 3 * quasiInterpError n N ρ γ ^ 2)

/-- **The discrete inf-sup condition** for the Taylor-Hood element. Let `q` be a pressure, and let
`u` vanish on the boundary faces `𝓑`, with `(q, div u) = ‖q‖²` and `β² |u|₁² ≤ ‖q‖²`. If in every
simplex the edges from one of the vertices are not in the boundary faces, there is a continuous
piecewise quadratic velocity `v`, zero on `𝓑`, with `(q, div v) = ‖q‖²` and `β⁴ |v|₁² ≤ C ‖q‖²`,
where `C` depends only on `β`, on the dimension and on the regularity of the mesh. -/
theorem taylorHood_inf_sup {u : V → V} {u' : 𝒯 → V → V →L[ℝ] V} (hb : IsConformingMesh b 𝓑)
    (hr : IsRegularMesh b o (fun K => μ.real (convexHull ℝ (Set.range (b K)))) h N ρ γ)
    (hu : IsPiecewiseC1 b u u')
    (hc : ∀ K i, ((faceGraph b).induce {L | b K i ∈ Set.range (b L)}).Preconnected)
    (h𝓑 : ∀ F ∈ 𝓑, ∃ K i, F = meshFace b K i) (hu0 : ∀ F ∈ 𝓑, ∀ x ∈ convexHull ℝ F, u x = 0)
    (hin : ∀ K, ∃ a, ∀ i ≠ a, ∀ F ∈ 𝓑, b K i ∈ F → b K a ∉ F)
    {q : 𝒯 → V →ᵃ[ℝ] ℝ} (hq : IsContinuousFamily b q) {β : ℝ} (hβ0 : 0 < β)
    (hdiv : ∑ K, μ.real (convexHull ℝ (Set.range (b K))) *
      simplexAverage (b K) (fun x => q K x * LinearMap.trace ℝ V (u' K x)) =
        ∑ K, μ.real (convexHull ℝ (Set.range (b K))) * simplexAverage (b K) fun x => q K x ^ 2)
    (hβ : β ^ 2 * ∑ K, μ.real (convexHull ℝ (Set.range (b K))) *
      simplexAverage (b K) (fun x => ‖u' K x‖ ^ 2) ≤
        ∑ K, μ.real (convexHull ℝ (Set.range (b K))) * simplexAverage (b K) fun x => q K x ^ 2) :
    ∃ v, IsLagrangeFamily b 𝓑 2 v ∧
      ∑ K, μ.real (convexHull ℝ (Set.range (b K))) * simplexAverage (b K) (fun x => q K x *
        LinearMap.trace ℝ V (fderiv ℝ (v K) x)) =
          ∑ K, μ.real (convexHull ℝ (Set.range (b K))) * simplexAverage (b K) (fun x => q K x ^ 2) ∧
      β ^ 4 * ∑ K, μ.real (convexHull ℝ (Set.range (b K))) * ∑ k, simplexAverage (b K)
        (fun x => ‖lineDeriv ℝ (v K) x (o k)‖ ^ 2) ≤ taylorHoodStability n N ρ γ β * ∑ K,
          μ.real (convexHull ℝ (Set.range (b K))) * simplexAverage (b K) fun x => q K x ^ 2 := by
  rcases isEmpty_or_nonempty 𝒯 with h𝒯 | h𝒯
  · exact ⟨fun _ _ => 0, ⟨fun K => h𝒯.elim K, fun K => h𝒯.elim K, fun K => h𝒯.elim K⟩,
      by simp, by simp⟩
  have := (b (Classical.arbitrary 𝒯)).finiteDimensional
  have := FiniteDimensional.completeSpace ℝ V
  obtain ⟨σ, hσ⟩ := exists_isNodal hc h𝓑 hu0
  set ω : 𝒯 → ℝ := fun K => μ.real (convexHull ℝ (Set.range (b K)))
  set P := quasiInterp b (⋃₀ 𝓑) σ u
  set F := edgeBubbleFamily b 𝓑 q
  set S : 𝒯 → ℝ := fun K =>
    edgeSum (fun i j => innerEdge 𝓑 (b K i) (b K j)) fun i => q K (b K i)
  set D := ∑ K, ω K * S K
  set U := ∑ K, ω K * simplexAverage (b K) fun x => ‖u' K x‖ ^ 2
  set Q := ∑ K, ω K * simplexAverage (b K) fun x => q K x ^ 2
  set C := quasiInterpError n N ρ γ
  set c₀ : ℝ := (n + 2) * (n + 3)
  have hc₀ : 0 < c₀ := by positivity
  have hω : ∀ K, 0 ≤ ω K := fun K => measureReal_nonneg
  have hγ := hr.shape_nonneg
  have hC : 0 ≤ C := by
    have h4 := hr.ratio_nonneg
    have h6 := poincareConstant_nonneg (n + 1)
    simp only [C, quasiInterpError]
    positivity
  have hCs : 0 ≤ quasiInterpStability n N ρ γ := by
    have h4 := hr.ratio_nonneg
    unfold quasiInterpStability
    positivity
  have hD : 0 ≤ D := sum_nonneg fun K _ => mul_nonneg (hω K) (sum_nonneg fun i _ =>
    sum_nonneg fun j _ => mul_nonneg (innerEdge_mem _ _).1 (sq_nonneg _))
  have hPc : ∀ K, Continuous (P K) := fun K => (P K).continuous_of_finiteDimensional
  have hFc : ∀ {m : WithTop ℕ∞} K, ContDiff ℝ m (F K) := fun K => contDiff_edgeBubbleField
  have hl : ∀ K, Continuous (q K).linear := fun K => (q K).linear.continuous_of_finiteDimensional
  have huc : ∀ K, ContinuousOn u (convexHull ℝ (Set.range (b K))) := fun K x hx =>
    (hu.hasFDerivWithinAt K x hx).continuousWithinAt
  -- the products with the gradient of the pressure
  set e := ∑ K, ω K * simplexAverage (b K) fun x => (q K).linear (u x - P K x)
  set t := c₀ * C / (4 * β ^ 2)
  have hP : -∑ K, ω K * simplexAverage (b K) (fun x => (q K).linear (P K x)) = Q + e := by
    have h1 := sum_mul_divergence_eq (μ := μ) hb hq (v := fun _ => u) hu.hasFDerivWithinAt
      hu.continuousOn (fun _ _ _ _ _ _ _ => rfl) fun K i h x hx => hu0 _ h x hx
    rw [hdiv] at h1
    have h2 : e = ∑ K, ω K * simplexAverage (b K) (fun x => (q K).linear (u x)) -
        ∑ K, ω K * simplexAverage (b K) fun x => (q K).linear (P K x) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun K _ => ?_
      rw [← mul_sub, ← simplexAverage_sub (f := fun x => (q K).linear (u x))
        (g := fun x => (q K).linear (P K x))
        ((hl K).comp_continuousOn (huc K)) ((hl K).comp (hPc K)).continuousOn]
      simp only [map_sub]
    linarith
  have hF : ∑ K, ω K * simplexAverage (b K) (fun x => (q K).linear (F K x)) = -(D / c₀) := by
    rw [sum_div, ← sum_neg_distrib]
    refine sum_congr rfl fun K _ => ?_
    have h1 := simplexAverage_edgeBubbleField (b := b K)
      (χ := fun i j => innerEdge 𝓑 (b K i) (b K j)) (q K)
    refine (congrArg (ω K * ·) h1).trans ?_
    ring
  have he : -((Q + C * D / (2 * β ^ 2)) / 2) ≤ e := by
    have h1 := sq_sum_quasiInterp_error_le hr hu hσ hin q
    have hQ : 0 ≤ Q := (mul_nonneg (sq_nonneg β) (sum_nonneg fun K _ => mul_nonneg (hω K)
      (simplexAverage_sq_nonneg hu K))).trans hβ
    have h2 : U ≤ Q / β ^ 2 := by rw [le_div_iff₀ (by positivity), mul_comm]; exact hβ
    have h3 : e ^ 2 ≤ ((Q + C * D / (2 * β ^ 2)) / 2) ^ 2 := by
      calc _ ≤ C * U * (D / 2) := h1
        _ ≤ C * (Q / β ^ 2) * (D / 2) := by gcongr
        _ = Q * (C * D / (2 * β ^ 2)) := by field_simp
        _ ≤ _ := by nlinarith [sq_nonneg (Q - C * D / (2 * β ^ 2))]
    exact (abs_le.1 (abs_le_of_sq_le_sq h3 (by positivity))).1
  set B := Q + e + t * (D / c₀)
  have hQ : 0 ≤ Q := (mul_nonneg (sq_nonneg β) (sum_nonneg fun K _ => mul_nonneg (hω K)
    (simplexAverage_sq_nonneg hu K))).trans hβ
  have hB : Q / 2 ≤ B := by
    have h1 : t * (D / c₀) = C * D / (2 * β ^ 2) / 2 := by
      simp only [t]
      field_simp
      ring
    simp only [B]
    rw [h1]
    linarith
  -- the velocity
  set r := Q / B
  have hrB : r * B = Q := by
    rcases hQ.eq_or_lt with h1 | h1
    · simp only [r]
      rw [← h1, zero_div, zero_mul]
    · exact div_mul_cancel₀ _ (by linarith : (0 : ℝ) < B).ne'
  have hr2 : r ^ 2 ≤ 4 := by
    rcases hQ.eq_or_lt with h1 | h1
    · simp only [r]
      rw [← h1, zero_div]
      norm_num
    · have h2 : r ≤ 2 := by
        rw [div_le_iff₀ (by linarith)]
        linarith
      have h3 : 0 ≤ r := div_nonneg hQ (by linarith)
      nlinarith
  have hv := (isLagrangeFamily_quasiInterp (b := b) (𝓑 := 𝓑) one_le_two σ u).add_smul
    (isLagrangeFamily_edgeBubble hq) r (r * t)
  have hvd : ∀ K, ContDiff ℝ 1 fun x => r • P K x + (r * t) • F K x := fun K =>
    ((contDiff_affineMap (P K)).const_smul r).add ((hFc K).const_smul (r * t))
  refine ⟨_, hv, ?_, ?_⟩
  · rw [sum_mul_divergence_eq hb hq
      (fun K x _ => ((hvd K).differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt)
      (fun K => ((hvd K).continuous_fderiv one_ne_zero).continuousOn) hv.trace_eq
      hv.trace_eq_zero]
    have h1 : ∀ K, simplexAverage (b K) (fun x => (q K).linear (r • P K x + (r * t) • F K x)) =
        r * simplexAverage (b K) (fun x => (q K).linear (P K x)) +
          r * t * simplexAverage (b K) fun x => (q K).linear (F K x) := fun K => by
      have h2 : ContinuousOn (fun x => (q K).linear (P K x)) (convexHull ℝ (Set.range (b K))) :=
        ((hl K).comp (hPc K)).continuousOn
      have h3 : ContinuousOn (fun x => (q K).linear (F K x)) (convexHull ℝ (Set.range (b K))) :=
        ((hl K).comp (hFc (m := 0) K).continuous).continuousOn
      simp only [map_add, map_smul]
      rw [simplexAverage_add (h2.fun_const_smul r) (h3.fun_const_smul (r * t)),
        simplexAverage_smul, simplexAverage_smul, smul_eq_mul, smul_eq_mul]
    simp only [h1, mul_add, sum_add_distrib, mul_left_comm (μ.real _) r,
      mul_left_comm (μ.real _) (r * t), ← mul_sum]
    change -(r * ∑ K, ω K * _ + r * t * ∑ K, ω K * _) = Q
    rw [hF, neg_add, ← mul_neg, hP]
    refine Eq.trans ?_ hrB
    simp only [B]
    ring
  · have hE := sum_edgeBubble_energy_le (𝓑 := 𝓑) hr q
    have hS := sum_quasiInterp_linear_sq_le hr hu hσ
    have hDQ : D ≤ 2 * (n + 2) ^ 2 * (n + 3) * Q := by
      rw [mul_sum]
      refine sum_le_sum fun K _ => ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (edgeSum_le (fun i j => innerEdge_mem _ _) (q K)) (hω K)
    have h1 := fun K => sum_lineDeriv_add_smul_sq_le (b := b K) o (P K) (hFc (m := 1) K) r (r * t)
    refine (mul_le_mul_of_nonneg_left (sum_le_sum fun K _ =>
      mul_le_mul_of_nonneg_left (h1 K) (hω K)) (by positivity)).trans ?_
    simp only [mul_add, mul_left_comm (ω _) (2 * r ^ 2), mul_left_comm (ω _) (2 * (r * t) ^ 2)]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    have h2 : β ^ 2 * U ≤ Q := hβ
    have h3 : β ^ 4 * t ^ 2 = c₀ ^ 2 * C ^ 2 / 16 := by
      simp only [t]
      field_simp
      ring
    calc _ ≤ β ^ 4 * (2 * r ^ 2 * (quasiInterpStability n N ρ γ * U)) +
          β ^ 4 * (2 * (r * t) ^ 2 * (4 * γ / (n + 2) * D)) := by
          rw [← mul_add]
          gcongr
      _ = r ^ 2 * (2 * β ^ 2 * quasiInterpStability n N ρ γ * (β ^ 2 * U) +
          (β ^ 4 * t ^ 2) * (8 * γ / (n + 2)) * D) := by ring
      _ ≤ 4 * (2 * β ^ 2 * quasiInterpStability n N ρ γ * Q +
          (c₀ ^ 2 * C ^ 2 / 16) * (8 * γ / (n + 2)) * (2 * (n + 2) ^ 2 * (n + 3) * Q)) := by
          have hU : 0 ≤ U := sum_nonneg fun K _ => mul_nonneg (hω K) (simplexAverage_sq_nonneg hu K)
          rw [h3]
          refine mul_le_mul hr2 ?_ (by positivity) (by norm_num)
          gcongr
      _ = _ := by
          simp only [taylorHoodStability, c₀, C]
          field_simp
          ring

end NumericalAnalysis
