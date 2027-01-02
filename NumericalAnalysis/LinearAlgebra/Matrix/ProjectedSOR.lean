/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.LinearAlgebra.Complementarity
public import NumericalAnalysis.LinearAlgebra.Matrix.SOR
public import NumericalAnalysis.Variational.ProjectedSplitting
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# Over-relaxation with projection

Minimization of `v · A v / 2 - b · v` with separate constraints `v i ∈ K i` on the components. Each
component is updated as in SOR and projected on its set.

## Main results

* `isProjectedSORStep_univ_iff`, `isProjectedSORStep_Ici_iff`: without constraints it is SOR, with
  an obstacle the projection is a maximum.
* `exists_projectedSORStep`: the step exists.
* `IsProjectedSORStep.energy_sub_le`: explicit factor for the distance of the energy from the
  minimum.
* `exists_projectedSOR_energy_le`: for a positive definite matrix and `0 < ω < 2` the factor is
  less than one and does not depend on the load and on the constraints.
* `exists_sor_energy_le`: the theorem of Ostrowski and Reich is the case without constraints.
* `existsUnique_isComplementary`: the obstacle problem has one solution.
-/

@[expose] public section

open Matrix Finset
open scoped InnerProductSpace

namespace NumericalAnalysis

section Form

variable {n : Type*} [Fintype n]

/-- The form `v · M u` on the Euclidean space. -/
noncomputable def matrixForm (M : Matrix n n ℝ) :
    EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n →L[ℝ] ℝ :=
  LinearMap.toContinuousBilinearMap (LinearMap.mk₂ ℝ (fun u v => v.ofLp ⬝ᵥ M *ᵥ u.ofLp)
    (by simp [mulVec_add]) (by simp [mulVec_smul]) (by simp) (by simp))

theorem matrixForm_apply (M : Matrix n n ℝ) (u v : EuclideanSpace ℝ n) :
    matrixForm M u v = v.ofLp ⬝ᵥ M *ᵥ u.ofLp := rfl

/-- The energy of a vector. -/
noncomputable def matrixEnergy (A : Matrix n n ℝ) (b v : n → ℝ) : ℝ := v ⬝ᵥ A *ᵥ v / 2 - b ⬝ᵥ v

private theorem energy_matrixForm (A : Matrix n n ℝ) (b : n → ℝ) (v : EuclideanSpace ℝ n) :
    energy (matrixForm A) (innerSL ℝ (WithLp.toLp 2 b)) v = matrixEnergy A b v.ofLp := by
  rw [energy, matrixForm_apply, innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct_comm _ b, matrixEnergy]

/-- The inequality for the components and the one of the abstract theory. -/
private theorem isVISolution_matrixForm_iff {A : Matrix n n ℝ} {b : n → ℝ}
    {K : Set (n → ℝ)} {s : EuclideanSpace ℝ n} :
    IsVISolution (fun v => matrixForm A v) (innerSL ℝ (WithLp.toLp 2 b)) {v | v.ofLp ∈ K} 0 s ↔
      s.ofLp ∈ K ∧ ∀ v ∈ K, 0 ≤ (A *ᵥ s.ofLp - b) ⬝ᵥ (v - s.ofLp) := by
  have h1 : ∀ v : EuclideanSpace ℝ n, (A *ᵥ s.ofLp - b) ⬝ᵥ (v.ofLp - s.ofLp) =
      matrixForm A s (v - s) - innerSL ℝ (WithLp.toLp 2 b) (v - s) := fun v => by
    rw [matrixForm_apply, innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, sub_dotProduct, dotProduct_comm (A *ᵥ s.ofLp), dotProduct_comm b]
    rfl
  refine ⟨fun h => ⟨h.mem, fun v hv => ?_⟩, fun h => ⟨h.1, fun v hv => ?_⟩⟩
  · have h2 := h.le (WithLp.toLp 2 v) hv
    have h3 := h1 (WithLp.toLp 2 v)
    simp only [Pi.zero_apply, add_zero] at h2 h3
    rw [h3]
    exact sub_nonneg.mpr h2
  · have h2 := h.2 v.ofLp hv
    rw [h1] at h2
    simpa using h2

/-- The form of a positive definite matrix is coercive. -/
private theorem exists_coercive_matrixForm {A : Matrix n n ℝ} (hA : A.PosDef) :
    ∃ m > 0, ∀ z, m * ‖z‖ ^ 2 ≤ matrixForm A z z := by
  classical
  have h1 : ∀ z, ⟪toEuclideanLin A z, z⟫_ℝ = matrixForm A z z := fun z => by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, matrixForm_apply]
    rfl
  obtain ⟨m, hm0, hm⟩ := exists_pos_mul_norm_sq_le (A := toEuclideanLin A) fun z hz => by
    have h2 := hA.dotProduct_mulVec_pos (x := z.ofLp) (by simpa using hz)
    rw [star_trivial] at h2
    rw [h1, matrixForm_apply]
    exact h2
  exact ⟨m, hm0, fun z => by rw [← h1]; exact hm z⟩

/-- **The obstacle problem has exactly one solution** for a positive definite matrix. -/
theorem existsUnique_isComplementary {A : Matrix n n ℝ} (hA : A.PosDef) (b ψ : n → ℝ) :
    ∃! u, IsComplementary A b ψ u := by
  obtain ⟨m, hm0, hm⟩ := exists_coercive_matrixForm hA
  have hcont : Continuous fun v : EuclideanSpace ℝ n => v.ofLp := PiLp.continuous_ofLp 2 _
  obtain ⟨u, ⟨hu, hle⟩, huniq⟩ := lions_stampacchia (matrixForm A) (innerSL ℝ (WithLp.toLp 2 b))
    hm0 hm (K := {v | v.ofLp ∈ Set.Ici ψ}) ⟨WithLp.toLp 2 ψ, le_refl ψ⟩
    (fun x hx y hy s t hs ht hst => convex_Ici ψ hx hy hs ht hst) (isClosed_Ici.preimage hcont)
  have key : ∀ v : EuclideanSpace ℝ n, IsComplementary A b ψ v.ofLp ↔ v.ofLp ∈ Set.Ici ψ ∧
      ∀ w : EuclideanSpace ℝ n, w.ofLp ∈ Set.Ici ψ →
        innerSL ℝ (WithLp.toLp 2 b) (w - v) ≤ matrixForm A v (w - v) := fun v => by
    rw [isComplementary_iff]
    refine (isVISolution_matrixForm_iff (K := Set.Ici ψ)).symm.trans
      ⟨fun h => ⟨h.mem, fun w hw => by simpa using h.le w hw⟩, fun h => ⟨h.1, fun w hw => ?_⟩⟩
    simpa using h.2 w hw
  exact ⟨u.ofLp, (key u).mpr ⟨hu, hle⟩, fun v hv =>
    congrArg WithLp.ofLp (huniq (WithLp.toLp 2 v) ((key (WithLp.toLp 2 v)).mp hv))⟩

end Form

variable {n : Type*} [LinearOrder n] [Fintype n] {A : Matrix n n ℝ} {b s x y : n → ℝ} {ω : ℝ}
  {K : n → Set ℝ}

/-- `y` follows from `x` by one step of over-relaxation with projection: `y i` is the projection on
`K i` of the value given by SOR, written as an inequality. -/
def IsProjectedSORStep (A : Matrix n n ℝ) (b : n → ℝ) (ω : ℝ) (K : n → Set ℝ) (x y : n → ℝ) :
    Prop :=
  ∀ i, y i ∈ K i ∧ ∀ t ∈ K i, 0 ≤ (A i i * (y i - x i) / ω +
    (∑ j, A i j * (if j < i then y j else x j) - b i)) * (t - y i)

/-- Without constraints the method is SOR. -/
theorem isProjectedSORStep_univ_iff (hω : ω ≠ 0) :
    IsProjectedSORStep A b ω (fun _ => Set.univ) x y ↔ IsSORStep A b ω x y := by
  refine forall_congr' fun i => ?_
  have h1 := add_sum_erase univ (fun j => A i j * (if j < i then y j else x j)) (mem_univ i)
  simp only [lt_irrefl, ite_false] at h1
  rw [← h1]
  set r := ∑ j ∈ univ.erase i, A i j * (if j < i then y j else x j)
  have h2 : A i i * y i = (1 - ω) * (A i i * x i) + ω * (b i - r) ↔
      A i i * (y i - x i) / ω + (A i i * x i + r - b i) = 0 := by
    rw [← mul_right_inj' hω (c := 0), mul_zero, mul_add, mul_div_cancel₀ _ hω, ← sub_eq_zero]
    ring_nf
  rw [h2]
  refine ⟨fun h => ?_, fun h => ⟨trivial, fun t _ => by rw [h, zero_mul]⟩⟩
  set c := A i i * (y i - x i) / ω + (A i i * x i + r - b i)
  have h3 := h.2 (y i - c) trivial
  nlinarith

/-- **With an obstacle** the projection is a maximum. -/
theorem isProjectedSORStep_Ici_iff (hω : 0 < ω) (hA : ∀ i, 0 < A i i) {ψ : n → ℝ} :
    IsProjectedSORStep A b ω (fun i => Set.Ici (ψ i)) x y ↔ ∀ i, y i = max (ψ i)
      (x i - ω / A i i * (∑ j, A i j * (if j < i then y j else x j) - b i)) := by
  refine forall_congr' fun i => ?_
  set r := ∑ j, A i j * (if j < i then y j else x j) - b i
  have hd := hA i
  have h1 : A i i * (y i - x i) / ω + r = A i i / ω * (y i - (x i - ω / A i i * r)) := by
    field_simp
    ring
  have h2 : 0 < A i i / ω := by positivity
  rw [h1]
  set z := x i - ω / A i i * r
  constructor
  · rintro ⟨h3, h4⟩
    rcases le_total (ψ i) z with h5 | h5
    · rw [max_eq_right h5]
      have h6 := h4 z h5
      have h7 : A i i / ω * (y i - z) ^ 2 ≤ 0 := by linarith
      have h8 := nonpos_of_mul_nonpos_right h7 h2
      exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h8 (sq_nonneg _)))
    · rw [max_eq_left h5]
      refine le_antisymm ?_ h3
      by_contra! h6
      have h7 := h4 (ψ i) le_rfl
      have h8 : 0 < A i i / ω * (y i - z) * (y i - ψ i) :=
        mul_pos (mul_pos h2 (by linarith)) (by linarith)
      linarith
  · intro h3
    rw [h3]
    refine ⟨le_max_left _ _, fun t ht => ?_⟩
    rcases le_total (ψ i) z with h5 | h5
    · simp [max_eq_right h5]
    · rw [max_eq_left h5]
      exact mul_nonneg (mul_nonneg h2.le (sub_nonneg.mpr h5)) (sub_nonneg.mpr ht)

/-- The step exists, if the sets are closed intervals. -/
theorem exists_projectedSORStep (hω : 0 < ω) (hA : ∀ i, 0 < A i i) (hK : ∀ i, (K i).Nonempty)
    (hconv : ∀ i, Convex ℝ (K i)) (hclosed : ∀ i, IsClosed (K i)) (b x : n → ℝ) :
    ∃ y, IsProjectedSORStep A b ω K x y := by
  have h1 : ∀ i r, ∃ t ∈ K i, ∀ q ∈ K i, 0 ≤ (A i i * (t - x i) / ω + r) * (q - t) := by
    intro i r
    obtain ⟨t, ht, h2⟩ := exists_norm_eq_iInf_of_complete_convex (hK i) (hclosed i).isComplete
      (hconv i) (x i - ω / A i i * r)
    refine ⟨t, ht, fun q hq => ?_⟩
    have h3 := (norm_eq_iInf_iff_real_inner_le_zero (hconv i) ht).mp h2 q hq
    have hd := hA i
    have h4 : (A i i * (t - x i) / ω + r) * (q - t) =
        A i i / ω * -⟪x i - ω / A i i * r - t, q - t⟫_ℝ := by
      rw [real_inner_eq_re_inner, RCLike.inner_apply]
      simp only [conj_trivial, RCLike.re_to_real]
      field_simp
      ring
    rw [h4]
    exact mul_nonneg (by positivity) (neg_nonneg.mpr h3)
  choose g hg hg' using h1
  let F : (i : n) → ((j : n) → j < i → ℝ) → ℝ := fun i v =>
    g i (∑ j, A i j * (if h : j < i then v j h else x j) - b i)
  let y : n → ℝ := (wellFounded_lt (α := n)).fix F
  have hy : ∀ i, y i = g i (∑ j, A i j * (if j < i then y j else x j) - b i) := fun i => by
    have h2 : y i = F i fun j _ => y j := WellFounded.fix_eq _ F i
    rw [h2]
    simp only [F, dite_eq_ite]
  exact ⟨y, fun i => by rw [hy i]; exact ⟨hg _ _, hg' _ _⟩⟩

/-- A step is an inequality for the matrix of SOR on the product of the constraints. -/
private theorem IsProjectedSORStep.isVISolution (h : IsProjectedSORStep A b ω K x y) :
    IsVISolution (fun v => matrixForm (sorSplitting A ω) v)
      (matrixForm (sorSplitting A ω) (WithLp.toLp 2 x) - matrixForm A (WithLp.toLp 2 x) +
        innerSL ℝ (WithLp.toLp 2 b)) {v | v.ofLp ∈ Set.univ.pi K} 0 (WithLp.toLp 2 y) := by
  refine ⟨fun i _ => (h i).1, fun v hv => ?_⟩
  have h1 : 0 ≤ ∑ i, (A i i * (y i - x i) / ω +
      (∑ j, A i j * (if j < i then y j else x j) - b i)) * (v.ofLp i - y i) :=
    sum_nonneg fun i _ => (h i).2 _ (hv i trivial)
  have h2 : ∑ i, (A i i * (y i - x i) / ω +
      (∑ j, A i j * (if j < i then y j else x j) - b i)) * (v.ofLp i - y i) =
      (v.ofLp - y) ⬝ᵥ (sorSplitting A ω *ᵥ (y - x) + A *ᵥ x - b) := by
    refine sum_congr rfl fun i _ => ?_
    have h3 : ∑ j, A i j * (if j < i then y j else x j) =
        (strictLower A *ᵥ (y - x)) i + (A *ᵥ x) i := by
      simp only [mulVec, dotProduct, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      simp only [strictLower, of_apply, Pi.sub_apply]
      split_ifs <;> ring
    rw [h3, sorSplitting, add_mulVec]
    simp only [Pi.sub_apply, Pi.add_apply, mulVec_diagonal]
    ring
  rw [h2, mulVec_sub] at h1
  simp only [Pi.zero_apply, add_zero, add_apply, sub_apply, matrixForm_apply, innerSL_apply_apply,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, WithLp.ofLp_sub]
  simp only [dotProduct_sub, dotProduct_add] at h1
  linarith

/-- **Contraction of the energy** in one step: `m` is the smallest eigenvalue of `A`, `d` the
smallest diagonal entry and `Γ` the norm of `A - P`, where `P = D / ω + L` is the matrix of SOR. -/
theorem IsProjectedSORStep.energy_sub_le (h : IsProjectedSORStep A b ω K x y) (hA : A.IsSymm)
    (hω0 : 0 < ω) (hω2 : ω < 2) {m d Γ : ℝ} (hm0 : 0 < m) (hm : ∀ z, m * z ⬝ᵥ z ≤ z ⬝ᵥ A *ᵥ z)
    (hd0 : 0 < d) (hd : ∀ i, d ≤ A i i)
    (hΓ : ∀ z : n → ℝ, ‖WithLp.toLp 2 ((A - sorSplitting A ω) *ᵥ z)‖ ≤ Γ * ‖WithLp.toLp 2 z‖)
    (hx : ∀ i, x i ∈ K i) (hs : ∀ i, s i ∈ K i)
    (hs' : ∀ v, (∀ i, v i ∈ K i) → 0 ≤ (A *ᵥ s - b) ⬝ᵥ (v - s)) :
    matrixEnergy A b y - matrixEnergy A b s ≤ Γ ^ 2 / (Γ ^ 2 + (2 / ω - 1) * d * m) *
      (matrixEnergy A b x - matrixEnergy A b s) := by
  have hω' : 0 < 2 / ω - 1 := by rw [sub_pos, one_lt_div hω0]; exact hω2
  have hnorm : ∀ z : EuclideanSpace ℝ n, ‖z‖ ^ 2 = z.ofLp ⬝ᵥ z.ofLp := fun z => by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact sum_congr rfl fun i _ => sq _
  have h1 := h.isVISolution.splitting_energy_sub_le (s := WithLp.toLp 2 s) (m := m)
    (δ := (2 / ω - 1) * d) (Γ := Γ)
    (isVISolution_matrixForm_iff.mpr ⟨fun i _ => hs i, fun v hv => hs' v fun i => hv i trivial⟩)
    (fun i _ => hx i)
    (fun v w => by
      rw [matrixForm_apply, matrixForm_apply, dotProduct_mulVec, ← mulVec_transpose, hA.eq,
        dotProduct_comm])
    hm0 (fun z => by rw [hnorm, matrixForm_apply]; exact hm _) (by positivity)
    (fun z => by
      have h2 := two_mul_dotProduct_sorSplitting hA (ω := ω) z.ofLp
      rw [matrixForm_apply, matrixForm_apply, h2, EuclideanSpace.real_norm_sq_eq, mul_assoc,
        mul_sum]
      gcongr with i
      exact hd i)
    (fun z w => by
      have h2 : matrixForm A z w - matrixForm (sorSplitting A ω) z w =
          ⟪WithLp.toLp 2 ((A - sorSplitting A ω) *ᵥ z.ofLp), w⟫_ℝ := by
        rw [matrixForm_apply, matrixForm_apply, EuclideanSpace.inner_eq_star_dotProduct,
          star_trivial, sub_mulVec, dotProduct_sub]
      rw [h2]
      refine (real_inner_le_norm _ _).trans ?_
      gcongr
      exact hΓ z.ofLp)
  simpa only [energy_matrixForm, Pi.zero_apply, add_zero] using h1

/-- **Convergence of over-relaxation with projection** for a symmetric positive definite matrix and
`0 < ω < 2`: the factor depends only on `A` and `ω`. -/
theorem exists_projectedSOR_energy_le (hA : A.PosDef) (h0 : 0 < ω) (h2 : ω < 2) :
    ∃ q < 1, 0 ≤ q ∧ ∀ (b s x y : n → ℝ) (K : n → Set ℝ), (∀ i, x i ∈ K i) → (∀ i, s i ∈ K i) →
      (∀ v, (∀ i, v i ∈ K i) → 0 ≤ (A *ᵥ s - b) ⬝ᵥ (v - s)) → IsProjectedSORStep A b ω K x y →
        matrixEnergy A b y - matrixEnergy A b s ≤
          q * (matrixEnergy A b x - matrixEnergy A b s) := by
  obtain ⟨m, hm0, hm⟩ := exists_coercive_matrixForm hA
  obtain ⟨d, hd0, hd⟩ : ∃ d > 0, ∀ i, d ≤ A i i := by
    rcases isEmpty_or_nonempty n with h | h
    · exact ⟨1, one_pos, fun i => h.elim i⟩
    · obtain ⟨i, hi⟩ := Finite.exists_min fun i => A i i
      exact ⟨A i i, hA.diag_pos, hi⟩
  let P := LinearMap.toContinuousLinearMap (toEuclideanLin (A - sorSplitting A ω))
  have hω' : 0 < 2 / ω - 1 := by rw [sub_pos, one_lt_div h0]; exact h2
  have h3 : 0 < (2 / ω - 1) * d * m := by positivity
  refine ⟨‖P‖ ^ 2 / (‖P‖ ^ 2 + (2 / ω - 1) * d * m), ?_, by positivity,
    fun b s x y K hx hs hs' h => h.energy_sub_le (by simpa using hA.isHermitian) h0 h2 hm0
      (fun z => ?_) hd0 hd (fun z => P.le_opNorm (WithLp.toLp 2 z)) hx hs hs'⟩
  · rw [div_lt_one (by positivity)]
    linarith
  · have h4 := hm (WithLp.toLp 2 z)
    rw [matrixForm_apply, EuclideanSpace.real_norm_sq_eq] at h4
    exact le_of_eq_of_le (congrArg _ (sum_congr rfl fun i _ => (sq (z i)).symm)) h4

/-- **Ostrowski-Reich**: for a symmetric positive definite matrix and `0 < ω < 2`, SOR reduces the
energy of the error by a factor `q < 1` that depends only on `A` and `ω`. -/
theorem exists_sor_energy_le (hA : A.PosDef) (h0 : 0 < ω) (h2 : ω < 2) :
    ∃ q < 1, 0 ≤ q ∧ ∀ b s x y, A *ᵥ s = b → IsSORStep A b ω x y →
      (y - s) ⬝ᵥ A *ᵥ (y - s) ≤ q * ((x - s) ⬝ᵥ A *ᵥ (x - s)) := by
  obtain ⟨q, hq1, hq0, hq⟩ := exists_projectedSOR_energy_le hA h0 h2
  refine ⟨q, hq1, hq0, fun b s x y hs h => ?_⟩
  have hsymm : A.IsSymm := by simpa using hA.isHermitian
  have h3 : ∀ v, matrixEnergy A b v - matrixEnergy A b s = (v - s) ⬝ᵥ A *ᵥ (v - s) / 2 := by
    intro v
    have h4 : s ⬝ᵥ A *ᵥ v = b ⬝ᵥ v := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hsymm.eq, hs]
    have h5 : b ⬝ᵥ s = s ⬝ᵥ b := dotProduct_comm _ _
    have h6 : b ⬝ᵥ v = v ⬝ᵥ b := dotProduct_comm _ _
    simp only [matrixEnergy, mulVec_sub, sub_dotProduct, dotProduct_sub, hs, h4, h5, h6]
    ring
  have h4 := hq b s x y (fun _ => Set.univ) (fun _ => trivial) (fun _ => trivial)
    (fun v _ => by simp [hs]) ((isProjectedSORStep_univ_iff h0.ne').mpr h)
  rw [h3, h3] at h4
  linarith

end NumericalAnalysis
