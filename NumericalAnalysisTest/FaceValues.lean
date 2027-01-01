/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FiniteElement.PechsteinSchoberl
public import NumericalAnalysisTest.NormalStressPairs
public import NumericalAnalysisTest.PointValues

/-!
# Normal components, jumps and work of a stress: values by hand

On the two intervals `(0, 1)` and `(1, 2)` the inner normals, the sides of the faces, the jumps and
the norms are numbers. On one and two simplices in any dimension: the sides of the faces, the
norms of the constants and of the identity.
-/

@[expose] public section

open Finset MeasureTheory
open scoped InnerProductSpace

namespace NumericalAnalysis.Test

attribute [-simp] AffineBasis.linear_eq_sumCoords

/-! ## Any dimension -/

section Simplices

variable {n : ℕ} {κ V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (c : AffineBasis (Fin (n + 2)) ℝ V)

theorem faceSides_oneMesh (i : Fin (n + 2)) : faceSides (oneMesh c) ((), i) = {((), i)} := by
  classical
  ext ⟨K, j⟩
  simp only [faceSides, mem_filter, mem_univ, true_and, mem_singleton, Prod.mk.injEq]
  exact ⟨fun h => face_injective c h, fun h => h ▸ rfl⟩

/-- The common face has two sides, each other face has one. -/
theorem faceSides_twoMesh (K : Bool) :
    faceSides (twoMesh c) (K, 0) = {(false, 0), (true, 0)} ∧
      ∀ i ≠ 0, faceSides (twoMesh c) (K, i) = {(K, i)} := by
  classical
  constructor
  · ext ⟨L, j⟩
    simp only [faceSides, mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Prod.mk.injEq]
    constructor
    · intro h
      have hj : j = 0 := by
        by_cases hL : L = K
        · subst hL
          exact eq_of_meshFace_eq c h
        · exact eq_zero_of_meshFace_eq c hL h
      cases L
      · exact .inl ⟨rfl, hj⟩
      · exact .inr ⟨rfl, hj⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact meshFace_zero c _ _
  · intro i hi
    ext ⟨L, j⟩
    simp only [faceSides, mem_filter, mem_univ, true_and, mem_singleton, Prod.mk.injEq]
    constructor
    · intro h
      by_cases hL : L = K
      · subst hL
        exact ⟨rfl, eq_of_meshFace_eq c h⟩
      · exact absurd (eq_zero_of_meshFace_eq c (Ne.symm hL) h.symm) hi
    · rintro ⟨rfl, rfl⟩
      rfl

variable [FiniteDimensional ℝ V]

theorem faceWeight_oneMesh (i : Fin (n + 2)) :
    faceWeight (oneMesh c) ((), i) = ‖affineGrad (c.coord i)‖ := by
  rw [faceWeight, faceSides_oneMesh, sum_singleton]
  rfl

/-- The jump of a constant displacement, for the inner normal of the only side. -/
theorem normalJump_oneMesh (v : V) (i : Fin (n + 2)) (x : V) :
    NumericalAnalysis.normalJump (oneMesh c) ∅ (fun _ _ => v) ((), i) x =
      ‖affineGrad (c.coord i)‖⁻¹ * ⟪affineGrad (c.coord i), v⟫_ℝ := by
  rw [NumericalAnalysis.normalJump, ite_eq_right (Set.notMem_empty _), faceSides_oneMesh,
    sum_singleton]
  rfl

/-- **The normal-normal component of the identity** is one. -/
theorem normalNormal_id {𝒯 : Type*} (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) (p : 𝒯 × Fin (n + 2))
    (x : V) : normalNormal b (fun _ _ => .id ℝ V) p x = 1 := by
  have h : faceGrad b p ≠ 0 := affineGrad_coord_ne_zero (b p.1) p.2
  rw [normalNormal, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq,
    inv_mul_cancel₀ (by simpa using h)]

/-! ### The discrete spaces -/

/-- The identity is a stress of the element, if no face is free. -/
theorem id_mem_normalStressSpace {𝒯 : Type*} (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) :
    (fun _ => AffineMap.const ℝ V (.id ℝ V)) ∈ normalStressSpace b ∅ :=
  ⟨fun _ _ => ContinuousLinearMap.adjoint_id, fun _ _ _ _ _ _ _ => rfl,
    fun _ _ h => absurd h (Set.notMem_empty _)⟩

/-- With a free face it is not. -/
theorem id_notMem_normalStressSpace : (fun _ => AffineMap.const ℝ V (.id ℝ V)) ∉
    normalStressSpace (oneMesh c) (oneBoundary c) := fun h => by
  have h1 := h.2.normal_eq_zero () 0 (mem_oneBoundary c () 0) _ (subset_convexHull ℝ _ ⟨0, rfl⟩)
  exact affineGrad_coord_ne_zero c 0 (inner_self_eq_zero.1 h1)

/-- **The translations** are displacements of the element, and their gradient is zero. -/
theorem const_mem_tangentialSpace {𝒯 : Type*} (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V) (v : V) :
    (fun _ => AffineMap.const ℝ V v) ∈ tangentialSpace b ∅ ∧
      affineGradient (fun _ : 𝒯 => AffineMap.const ℝ V v) = fun _ _ => 0 := by
  refine ⟨⟨fun K x _ => (hasFDerivAt_affineMap (AffineMap.const ℝ V v) x).hasFDerivWithinAt,
    fun _ => continuousOn_const, fun _ _ _ _ _ _ _ _ _ => rfl,
    fun _ _ h => absurd h (Set.notMem_empty _)⟩, ?_⟩
  ext K x w
  simp [affineGradient]

theorem affineGradient_id {𝒯 : Type*} (K : 𝒯) (x : V) :
    affineGradient (fun _ : 𝒯 => AffineMap.id ℝ V) K x = .id ℝ V := rfl

/-! ### The norms -/

variable [Fintype κ] [MeasurableSpace V] (μ : Measure V) (o : OrthonormalBasis κ ℝ V)

omit [FiniteDimensional ℝ V] in
/-- The norm of the constant function one on the faces. -/
theorem faceNorm_one : faceNorm μ (oneMesh c) (fun _ _ => 1) =
    √(μ.real (convexHull ℝ (Set.range c)) * ((n + 1) * (n + 2))) := by
  rw [faceNorm]
  congr 1
  simp only [one_pow, simplexAverage_const, mul_one, Fintype.sum_prod_type, Fintype.sum_unique,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- **The norm of the identity as a stress.** -/
theorem normalStressNorm_id : normalStressNorm μ (oneMesh c) o (fun _ _ => .id ℝ V) =
    √(μ.real (convexHull ℝ (Set.range c)) * (Fintype.card κ + (n + 1) * (n + 2))) := by
  have h1 : 0 ≤ μ.real (convexHull ℝ (Set.range c)) := measureReal_nonneg
  have h2 : faceNorm μ (oneMesh c) (normalNormal (oneMesh c) fun _ _ => .id ℝ V) =
      faceNorm μ (oneMesh c) fun _ _ => 1 :=
    congrArg _ (funext₂ fun p x => normalNormal_id (oneMesh c) p x)
  rw [normalStressNorm, h2, faceNorm_one, Real.sq_sqrt (by positivity), gradNorm,
    Real.sq_sqrt (by
      simp only [ContinuousLinearMap.id_apply, o.norm_eq_one, one_pow, simplexAverage_const]
      positivity)]
  simp only [ContinuousLinearMap.id_apply, o.norm_eq_one, one_pow, simplexAverage_const, sum_const,
    card_univ, nsmul_eq_mul, mul_one, Fintype.sum_unique]
  exact congrArg _ (mul_add _ _ _).symm

/-- **A translation has norm zero**, if the boundary is free. -/
theorem jumpNorm_translation (v : V) :
    jumpNorm μ (oneMesh c) o (oneBoundary c) (fun _ _ => v) (fun _ _ => 0) = 0 := by
  have h (p : Unit × Fin (n + 2)) (x : V) :
      NumericalAnalysis.normalJump (oneMesh c) (oneBoundary c) (fun _ _ => v) p x = 0 :=
    ite_eq_left (mem_oneBoundary c p.1 p.2)
  simp [jumpNorm, faceNorm, h, strainNorm, gradNorm, symPart, simplexAverage_const]

end Simplices

/-! ## The line -/

section Line

/-- The inner normals: `-1` and `1` on the first interval, `1` and `-1` on the second. -/
theorem faceGrad_line : faceGrad (twoMesh unitSeg) (false, 0) = -1 ∧
    faceGrad (twoMesh unitSeg) (false, 1) = 1 ∧ faceGrad (twoMesh unitSeg) (true, 0) = 1 ∧
      faceGrad (twoMesh unitSeg) (true, 1) = -1 := by
  have h (p : Bool × Fin 2) : faceGrad (twoMesh unitSeg) p =
      ((twoMesh unitSeg p.1).coord p.2).linear 1 := by
    rw [← inner_affineGrad ((twoMesh unitSeg p.1).coord p.2) 1]
    simp [faceGrad]
  have h0 : ((twoMesh unitSeg true).coord 0).linear 1 = 1 := by
    change ((mirror unitSeg).coord 0).linear 1 = 1
    rw [linear_coord_mirror_zero, linear_coord_unitSeg_zero, neg_neg]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h]
    exact linear_coord_unitSeg_zero 1
  · rw [h]
    exact linear_coord_unitSeg_one 1
  · rw [h]
    exact h0
  · have h1 := sum_coord_linear (twoMesh unitSeg true) (1 : ℝ)
    rw [Fin.sum_univ_two, h0] at h1
    rw [h]
    linarith

/-- The common face counts twice. -/
theorem faceWeight_line : faceWeight (twoMesh unitSeg) (false, 0) = 2 ∧
    faceWeight (twoMesh unitSeg) (false, 1) = 1 ∧
      faceWeight (twoMesh unitSeg) (true, 1) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [faceWeight, (faceSides_twoMesh unitSeg false).1, sum_pair (by simp), faceGrad_line.1,
      faceGrad_line.2.2.1]
    norm_num
  · rw [faceWeight, (faceSides_twoMesh unitSeg false).2 1 one_ne_zero, sum_singleton,
      faceGrad_line.2.1, norm_one]
  · rw [faceWeight, (faceSides_twoMesh unitSeg true).2 1 one_ne_zero, sum_singleton,
      faceGrad_line.2.2.2]
    norm_num

theorem normalTrace_line (v : Bool → ℝ → ℝ) (x : ℝ) :
    normalTrace (twoMesh unitSeg) v (false, 0) x = -v false x ∧
      normalTrace (twoMesh unitSeg) v (false, 1) x = v false x ∧
        normalTrace (twoMesh unitSeg) v (true, 0) x = v true x ∧
          normalTrace (twoMesh unitSeg) v (true, 1) x = -v true x := by
  simp only [normalTrace, faceGrad_line.1, faceGrad_line.2.1, faceGrad_line.2.2.1,
    faceGrad_line.2.2.2]
  simp

/-- **The jump** is the difference of the two values in the common point, and the value with the
sign of the inner normal at the ends. -/
theorem normalJump_line (v : Bool → ℝ → ℝ) (K : Bool) (x : ℝ) :
    NumericalAnalysis.normalJump (twoMesh unitSeg) ∅ v (K, 0) x = v true x - v false x ∧
      NumericalAnalysis.normalJump (twoMesh unitSeg) ∅ v (K, 1) x =
        if K then -v true x else v false x := by
  constructor
  · rw [NumericalAnalysis.normalJump, ite_eq_right (Set.notMem_empty _),
      (faceSides_twoMesh unitSeg K).1, sum_pair (by simp), (normalTrace_line v x).1,
      (normalTrace_line v x).2.2.1]
    ring
  · rw [NumericalAnalysis.normalJump, ite_eq_right (Set.notMem_empty _),
      (faceSides_twoMesh unitSeg K).2 1 one_ne_zero, sum_singleton]
    cases K
    · exact (normalTrace_line v x).2.1
    · exact (normalTrace_line v x).2.2.2

/-- The jump of a continuous function is zero inside. -/
theorem normalJump_continuous (u : ℝ → ℝ) (K : Bool) (x : ℝ) :
    NumericalAnalysis.normalJump (twoMesh unitSeg) (twoBoundary unitSeg) (fun _ => u) (K, 0) x =
      0 := by
  by_cases h : meshFace (twoMesh unitSeg) K 0 ∈ twoBoundary unitSeg
  · exact ite_eq_left h
  · rw [NumericalAnalysis.normalJump, ite_eq_right h, (faceSides_twoMesh unitSeg K).1,
      sum_pair (by simp), (normalTrace_line _ x).1, (normalTrace_line _ x).2.2.1]
    ring

/-- The average on a face is the value in the point. -/
theorem average_face_line (K : Bool) (i : Fin 2) (f : ℝ → ℝ) :
    simplexAverage (twoMesh unitSeg K ∘ i.succAbove) f =
      f (if i = 0 then 1 else if K then 2 else 0) := by
  have h (p : Fin 1 → ℝ) : simplexAverage p f = f (p 0) := by
    have h1 : Set.range p = {p 0} := by
      ext x
      simp [eq_comm]
    rw [simplexAverage_congr (g := fun _ => f (p 0)), simplexAverage_const]
    intro x hx
    rw [h1, convexHull_singleton, Set.mem_singleton_iff] at hx
    rw [hx]
  refine (h _).trans (congrArg f ?_)
  fin_cases i
  · exact (nodes_two K).2
  · exact (nodes_two K).1

/-- **The norm on the faces** is the one of the four values. -/
theorem faceNorm_line (f : Bool × Fin 2 → ℝ → ℝ) : faceNorm volume (twoMesh unitSeg) f =
    √(f (false, 0) 1 ^ 2 + f (false, 1) 0 ^ 2 + (f (true, 0) 1 ^ 2 + f (true, 1) 2 ^ 2)) := by
  have h (p : Bool × Fin 2) := average_face_line p.1 p.2 fun x => f p x ^ 2
  rw [faceNorm]
  congr 1
  simp only [volume_two]
  refine (sum_congr rfl fun p _ => congrArg (1 * ((((0 : ℕ) : ℝ) + 1) * ·)) (h p)).trans ?_
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_two, Fin.sum_univ_two]
  simp
  ring

/-- **The norm with jumps** of the function zero on the first interval and one on the second: the
jump in the middle, seen from both sides, and the value in `2`. -/
theorem jumpNorm_line {J : Type*} [Fintype J] (o : OrthonormalBasis J ℝ ℝ) :
    jumpNorm volume (twoMesh unitSeg) o ∅ (fun K _ => if K then 1 else 0) (fun _ _ => 0) = √3 := by
  have h0 : strainNorm volume (twoMesh unitSeg) o (fun _ _ => 0) = 0 := by
    simp [strainNorm, gradNorm, symPart, simplexAverage_const]
  rw [jumpNorm, h0, faceNorm_line, Real.sq_sqrt (by positivity)]
  simp only [(normalJump_line _ _ _).1, (normalJump_line _ _ _).2, faceGrad_line.1,
    faceGrad_line.2.1, faceGrad_line.2.2.1, faceGrad_line.2.2.2]
  norm_num

theorem normalNormal_line (s : ℝ → ℝ) (p : Bool × Fin 2) (x : ℝ) :
    normalNormal (twoMesh unitSeg) (fun _ x => toMap (s x)) p x = s x := by
  rcases p with ⟨K, i⟩
  cases K <;> fin_cases i
  · change (‖faceGrad (twoMesh unitSeg) (false, 0)‖ ^ 2)⁻¹ * _ = _
    simp [faceGrad_line.1]
  · simp [normalNormal, faceGrad_line.2.1]
  · simp [normalNormal, faceGrad_line.2.2.1]
  · simp [normalNormal, faceGrad_line.2.2.2]

/-- **The work on the line**: the integrals, and the values at the ends of the two intervals. -/
theorem normalWork_line {J : Type*} [Fintype J] (o : OrthonormalBasis J ℝ ℝ) (s v v₁ : ℝ → ℝ) :
    normalWork volume (twoMesh unitSeg) o (fun _ x => toMap (s x)) (fun _ => v)
      (fun _ x => toMap (v₁ x)) =
        simplexAverage (twoMesh unitSeg true) (fun x => s x * v₁ x) +
          simplexAverage (twoMesh unitSeg false) (fun x => s x * v₁ x) +
            (s 0 * v 0 - s 2 * v 2) := by
  have h1 (K : Bool) (i : Fin 2) (x : ℝ) :
      (‖affineGrad ((twoMesh unitSeg K).coord i)‖ ^ 2)⁻¹ *
        (⟪affineGrad ((twoMesh unitSeg K).coord i), toMap (s x)
          (affineGrad ((twoMesh unitSeg K).coord i))⟫_ℝ *
            ⟪affineGrad ((twoMesh unitSeg K).coord i), v x⟫_ℝ) =
        s x * (faceGrad (twoMesh unitSeg) (K, i) * v x) := by
    have h := normalNormal_line s (K, i) x
    rw [normalNormal] at h
    rw [← mul_assoc]
    refine (congrArg (· * _) h).trans ?_
    rw [RCLike.inner_apply, conj_trivial]
    exact congrArg _ (mul_comm _ _)
  have h2 (x : ℝ) : frob o (toMap (s x)) (toMap (v₁ x)) = s x * v₁ x := sum_toMap o _ _
  have h3 (K : Bool) (i : Fin 2) : simplexAverage (twoMesh unitSeg K ∘ i.succAbove) (fun x =>
      (‖affineGrad ((twoMesh unitSeg K).coord i)‖ ^ 2)⁻¹ *
        (⟪affineGrad ((twoMesh unitSeg K).coord i), toMap (s x)
          (affineGrad ((twoMesh unitSeg K).coord i))⟫_ℝ *
            ⟪affineGrad ((twoMesh unitSeg K).coord i), v x⟫_ℝ)) = _ :=
    (congrArg _ (funext (h1 K i))).trans (average_face_line K i _)
  have h4 (K : Bool) := (Fin.sum_univ_two fun i => simplexAverage (twoMesh unitSeg K ∘ i.succAbove)
    fun x => (‖affineGrad ((twoMesh unitSeg K).coord i)‖ ^ 2)⁻¹ *
      (⟪affineGrad ((twoMesh unitSeg K).coord i), toMap (s x)
        (affineGrad ((twoMesh unitSeg K).coord i))⟫_ℝ *
          ⟪affineGrad ((twoMesh unitSeg K).coord i), v x⟫_ℝ)).trans
            (congrArg₂ (· + ·) (h3 K 0) (h3 K 1))
  rw [normalWork, Fintype.sum_bool, volume_two, volume_two]
  simp only [h2]
  refine (congrArg₂ (· + ·)
    (congrArg (1 * (_ + (((0 : ℕ) : ℝ) + 1) * ·)) (h4 true))
    (congrArg (1 * (_ + (((0 : ℕ) : ℝ) + 1) * ·)) (h4 false))).trans ?_
  rw [faceGrad_line.1, faceGrad_line.2.1, faceGrad_line.2.2.1, faceGrad_line.2.2.2]
  simp
  ring

/-- **It is the integral of minus the divergence against the displacement**: `-2` for the stress `x`
and the displacement one. -/
theorem normalWork_number {J : Type*} [Fintype J] (o : OrthonormalBasis J ℝ ℝ) :
    normalWork volume (twoMesh unitSeg) o (fun _ x => toMap x) (fun _ _ => 1)
      (fun _ _ => toMap 0) = -2 := by
  rw [normalWork_line o (fun x => x) (fun _ => 1) fun _ => 0]
  simp [simplexAverage_const]

/-- The fields of the discrete spaces: the stress `x` and the displacement `x`. -/
noncomputable def stressX (_ : Bool) : ℝ →ᵃ[ℝ] ℝ →L[ℝ] ℝ :=
  ((ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).toLinearEquiv : ℝ →ₗ[ℝ] ℝ →L[ℝ] ℝ).toAffineMap

theorem stressX_apply (K : Bool) (x : ℝ) : stressX K x = toMap x := rfl

/-- **The work as a form**: `∫ x d/dx x - 2 · 2 = -2` for the displacement `x`. -/
theorem normalWorkForm_line {J : Type*} [Fintype J] (o : OrthonormalBasis J ℝ ℝ) :
    normalWorkForm volume (twoMesh unitSeg) o
      (displacementJet (twoMesh unitSeg) fun _ => AffineMap.id ℝ ℝ)
        (stressField (twoMesh unitSeg) stressX) = -2 := by
  refine (normalWorkForm_apply _ _).trans ?_
  have h : (fun (_ : Bool) (_ : ℝ) => ContinuousLinearMap.id ℝ ℝ) = fun _ _ => toMap 1 := by
    ext
    simp
  refine Eq.trans ?_ ((normalWork_line o (fun x => x) (fun x => x) fun _ => 1).trans ?_)
  · rw [← h]
    rfl
  · have h1 := average_line 0 1
    simp only [zero_add, one_mul] at h1
    simp only [mul_one]
    rw [h1.1, h1.2]
    norm_num

/-- For a translation by one it is `-2` again: the divergence of the stress is one. -/
theorem normalWorkForm_translation {J : Type*} [Fintype J] (o : OrthonormalBasis J ℝ ℝ) :
    normalWorkForm volume (twoMesh unitSeg) o
      (displacementJet (twoMesh unitSeg) fun _ => AffineMap.const ℝ ℝ 1)
        (stressField (twoMesh unitSeg) stressX) = -2 := by
  refine (normalWorkForm_apply _ _).trans (Eq.trans ?_ (normalWork_number o))
  have h : (fun (_ : Bool) (_ : ℝ) => toMap 0) =
      affineGradient fun _ : Bool => AffineMap.const ℝ ℝ (1 : ℝ) := by
    ext
    simp [affineGradient]
  rw [h]
  rfl

/-- The value of the fields. -/
theorem stressField_line (K : Bool) (x : ℝ) :
    (stressField (twoMesh unitSeg) stressX).1.val K x = toMap x ∧
      (stressField (twoMesh unitSeg) stressX).2.val K x = 0 ∧
        (displacementJet (twoMesh unitSeg) fun _ => AffineMap.id ℝ ℝ).1.val K x = x :=
  ⟨rfl, rfl, rfl⟩

/-- **On the line every field is tangential**: the faces are points. -/
theorem tangentialSpace_line : tangentialSpace (twoMesh unitSeg) ∅ = ⊤ := by
  refine eq_top_iff.2 fun v _ => ⟨fun K x _ => (hasFDerivAt_affineMap (v K) x).hasFDerivWithinAt,
    fun _ => continuousOn_const, fun K L i j _ x _ w hw => ?_,
    fun _ _ h => absurd h (Set.notMem_empty _)⟩
  have h1 : w = 0 := by
    have h2 : ((twoMesh unitSeg K).coord i).linear w =
        w * ((twoMesh unitSeg K).coord i).linear 1 := by
      conv_lhs => rw [← mul_one w, ← smul_eq_mul, map_smul, smul_eq_mul]
    have h3 := norm_coord_two K i
    rw [h2] at hw
    refine (mul_eq_zero.1 hw).resolve_right fun h4 => ?_
    have h5 : ((twoMesh unitSeg K).coord i).linear.toContinuousLinearMap = 0 := by
      ext
      simpa using h4
    rw [h5, norm_zero] at h3
    exact zero_ne_one h3
  rw [h1, inner_zero_right, inner_zero_right]

/-- The stress `x` is continuous, thus it is in the space of the stresses. -/
theorem stressX_mem : stressX ∈ normalStressSpace (twoMesh unitSeg) ∅ :=
  ⟨fun _ x => ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun y z => by
      simp [stressX_apply]
      ring).symm,
    fun _ _ _ _ _ _ _ => rfl, fun _ _ h => absurd h (Set.notMem_empty _)⟩

end Line

end NumericalAnalysis.Test
