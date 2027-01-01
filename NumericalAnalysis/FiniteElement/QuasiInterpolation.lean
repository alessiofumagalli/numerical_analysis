/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.MeasureTheory.Poincare
public import NumericalAnalysis.MeasureTheory.TraceInequality

/-!
# Quasi-interpolation on a simplicial mesh

The value at a node is the average of the function on a simplex that contains the node, and zero at
the nodes of the boundary. The averages on two simplices with a common node are compared through a
chain of simplices with common faces: this needs only the trace identity.

A mesh is a finite family of affine bases. Two simplices are neighbours if a face of the first and a
face of the second have the same vertices.

## Main results

* `norm_simplexAverage_sub_le_walk`: the averages along a chain of neighbours.
* `norm_nodalAverage_sub_le`: the nodal values against the average on a simplex.
* `IsRegularMesh`: the constants of a regular mesh.
* `sum_quasiInterp_linear_sq_le`, `sum_quasiInterp_error_sq_le`: **stability and error of the
  quasi-interpolation** on the mesh, with explicit constants.
-/

@[expose] public section

open Finset

namespace NumericalAnalysis

variable {n : ℕ} {X E 𝒯 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-! ### Meshes -/

/-- The function `u` is of class `C¹` on each simplex, with derivatives `u' K`. Since `u` has one
value at each point, it is continuous across the faces. -/
structure IsPiecewiseC1 (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ X) (u : X → E)
    (u' : 𝒯 → X → X →L[ℝ] E) : Prop where
  hasFDerivWithinAt : ∀ K, ∀ x ∈ convexHull ℝ (Set.range (b K)),
    HasFDerivWithinAt u (u' K x) (convexHull ℝ (Set.range (b K))) x
  continuousOn : ∀ K, ContinuousOn (u' K) (convexHull ℝ (Set.range (b K)))

/-- The face of the simplex `K` opposite to the vertex `i`, as a set of vertices. -/
def meshFace (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ X) (K : 𝒯) (i : Fin (n + 2)) : Set X :=
  Set.range (b K ∘ i.succAbove)

/-- Two simplices are neighbours if they have a common face. -/
def faceGraph (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ X) : SimpleGraph 𝒯 where
  Adj K L := K ≠ L ∧ ∃ i j : Fin (n + 2), meshFace b K i = meshFace b L j
  symm := ⟨fun _ _ ⟨h, i, j, hij⟩ => ⟨h.symm, j, i, hij.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

open scoped Classical in
/-- The simplices with a vertex in `a`. -/
noncomputable def meshStar [Fintype 𝒯] (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ X) (a : X) :
    Finset 𝒯 :=
  {K | a ∈ Set.range (b K)}

theorem mem_meshStar [Fintype 𝒯] {b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ X} {a : X} {K : 𝒯} :
    K ∈ meshStar b a ↔ a ∈ Set.range (b K) := by
  simp [meshStar]

theorem coord_eq_zero_of_mem_meshFace {b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ X} {K : 𝒯}
    {i : Fin (n + 2)} {x : X} (hx : x ∈ convexHull ℝ (meshFace b K i)) : (b K).coord i x = 0 :=
  coord_eq_zero_of_mem_face (b K) hx

/-- The derivative of an affine function that is zero in the vertices of a face is a multiple of the
one of the coordinate. -/
theorem linear_eq_of_eq_zero_on_face (b : AffineBasis (Fin (n + 2)) ℝ X) {i : Fin (n + 2)}
    {g : X →ᵃ[ℝ] E} (hg : ∀ a ≠ i, g (b a) = 0) (w : X) :
    g.linear w = (b.coord i).linear w • g (b i) := by
  have h1 : g = (LinearMap.toSpanSingleton ℝ E (g (b i))).toAffineMap.comp (b.coord i) :=
    affine_ext b fun a => by
      change g (b a) = b.coord i (b a) • g (b i)
      rcases eq_or_ne a i with rfl | h
      · rw [b.coord_apply_eq, one_smul]
      · rw [hg a h, b.coord_apply_ne h.symm, zero_smul]
  conv_lhs => rw [h1]
  rfl

/-- **The coordinates of two simplices with a common face** have proportional derivatives. -/
theorem coord_linear_eq_of_face_eq {b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ X} {K L : 𝒯}
    {i j : Fin (n + 2)} (h : meshFace b K i = meshFace b L j) (w : X) :
    ((b L).coord j).linear w = (b L).coord j (b K i) * ((b K).coord i).linear w := by
  rw [linear_eq_of_eq_zero_on_face (b K) (i := i) (fun a ha => ?_), smul_eq_mul, mul_comm]
  obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq ha
  exact coord_eq_zero_of_mem_meshFace (subset_convexHull ℝ _ (h ▸ ⟨l, rfl⟩))

/-! ### Averages on neighbours -/

variable [CompleteSpace E] {b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ X} {u : X → E}
  {u' : 𝒯 → X → X →L[ℝ] E}

/-- The averages at the ends of a chain of neighbours. -/
theorem norm_simplexAverage_sub_le_walk (hu : IsPiecewiseC1 b u u') {h : ℝ} {K L : 𝒯}
    (p : (faceGraph b).Walk K L) (hh : ∀ M ∈ p.support, ∀ i j, ‖b M i - b M j‖ ≤ h) :
    ‖simplexAverage (b K) u - simplexAverage (b L) u‖ ≤ h / (n + 1) *
      (2 * (p.support.map fun M => simplexAverage (b M) fun x => ‖u' M x‖).sum -
        simplexAverage (b K) (fun x => ‖u' K x‖) - simplexAverage (b L) fun x => ‖u' L x‖) := by
  induction p with
  | nil => simp; ring_nf; simp
  | @cons K M L hKM p ih =>
    obtain ⟨i, j, hij⟩ := hKM.2
    have h1 := norm_simplexAverage_face_sub_le (b K) i (hu.hasFDerivWithinAt K) (hu.continuousOn K)
      fun l => hh K (by simp) l i
    have h2 := norm_simplexAverage_face_sub_le (b M) j (hu.hasFDerivWithinAt M) (hu.continuousOn M)
      fun l => hh M (by simp) l j
    have h3 : simplexAverage (b K ∘ i.succAbove) u = simplexAverage (b M ∘ j.succAbove) u :=
      simplexAverage_eq_of_range_eq ((b K).ind.injective.comp Fin.succAbove_right_injective)
        ((b M).ind.injective.comp Fin.succAbove_right_injective) hij u
    have h4 := ih fun N hN => hh N (by simp [hN])
    have h5 : simplexAverage (b K) u - simplexAverage (b L) u =
        -(simplexAverage (b K ∘ i.succAbove) u - simplexAverage (b K) u) +
        (simplexAverage (b M ∘ j.succAbove) u - simplexAverage (b M) u) +
        (simplexAverage (b M) u - simplexAverage (b L) u) := by
      rw [h3]
      abel
    rw [h5, SimpleGraph.Walk.support_cons, List.map_cons, List.sum_cons]
    refine (norm_add₃_le).trans ?_
    rw [norm_neg]
    linarith

/-- **The averages on two simplices with a common node**, when the simplices around the node are
connected through their faces. -/
theorem norm_simplexAverage_sub_le_star [Fintype 𝒯] (hu : IsPiecewiseC1 b u u') {h : ℝ}
    (h0 : 0 ≤ h) {a : X} (hh : ∀ M ∈ meshStar b a, ∀ i j, ‖b M i - b M j‖ ≤ h)
    (hc : ((faceGraph b).induce {K | a ∈ Set.range (b K)}).Preconnected) {K L : 𝒯}
    (hK : a ∈ Set.range (b K)) (hL : a ∈ Set.range (b L)) :
    ‖simplexAverage (b K) u - simplexAverage (b L) u‖ ≤ h / (n + 1) *
      (2 * (∑ M ∈ meshStar b a, simplexAverage (b M) fun x => ‖u' M x‖) -
        simplexAverage (b K) (fun x => ‖u' K x‖) - simplexAverage (b L) fun x => ‖u' L x‖) := by
  classical
  obtain ⟨p, hp⟩ := (hc ⟨K, hK⟩ ⟨L, hL⟩).exists_isPath
  set f := (SimpleGraph.Embedding.induce {K | a ∈ Set.range (b K)} (G := faceGraph b)).toHom
  have hq : (p.map f).support.Nodup :=
    (SimpleGraph.Walk.IsPath.map Subtype.val_injective hp).support_nodup
  have hs : ∀ M ∈ (p.map f).support, M ∈ meshStar b a := fun M hM => by
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hM
    obtain ⟨N, _, rfl⟩ := hM
    exact mem_meshStar.2 N.property
  refine (norm_simplexAverage_sub_le_walk hu (p.map f) fun M hM => hh M (hs M hM)).trans ?_
  refine mul_le_mul_of_nonneg_left (sub_le_sub_right (sub_le_sub_right ?_ _) _) (by positivity)
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  rw [← List.sum_toFinset _ hq]
  refine sum_le_sum_of_subset_of_nonneg (fun M hM => hs M (List.mem_toFinset.1 hM))
    fun M _ _ => ?_
  rw [← simplexAverage_const (b M) (0 : ℝ)]
  exact simplexAverage_mono continuousOn_const (hu.continuousOn M).norm fun x _ => norm_nonneg _

/-! ### The nodal values -/

open scoped Classical in
/-- The value at a node: zero on `Γ`, elsewhere the average on a chosen simplex. -/
noncomputable def nodalAverage (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ X) (Γ : Set X) (σ : X → 𝒯)
    (u : X → E) (a : X) : E :=
  if a ∈ Γ then 0 else simplexAverage (b (σ a)) u

/-- **The quasi-interpolant**: a family of affine functions with the same values at the common
nodes. -/
noncomputable def quasiInterp (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ X) (Γ : Set X) (σ : X → 𝒯)
    (u : X → E) (K : 𝒯) : X →ᵃ[ℝ] E :=
  vertexAffine (b K) fun i => nodalAverage b Γ σ u (b K i)

omit [CompleteSpace E] in
theorem quasiInterp_vertex {b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ X} {Γ : Set X} {σ : X → 𝒯}
    {u : X → E} {K : 𝒯} {a : X} (ha : a ∈ Set.range (b K)) :
    quasiInterp b Γ σ u K a = nodalAverage b Γ σ u a := by
  obtain ⟨i, rfl⟩ := ha
  rw [quasiInterp, vertexAffine_vertex]

omit [CompleteSpace E] in
theorem quasiInterp_eq_of_face_eq {b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ X} {Γ : Set X}
    {σ : X → 𝒯} {u : X → E} {K L : 𝒯} {i j : Fin (n + 2)} (h : meshFace b K i = meshFace b L j)
    {x : X} (hx : x ∈ convexHull ℝ (meshFace b K i)) :
    quasiInterp b Γ σ u K x = quasiInterp b Γ σ u L x := by
  refine affine_eqOn_convexHull (fun a ha => ?_) hx
  rw [quasiInterp_vertex (Set.range_comp_subset_range _ _ ha),
    quasiInterp_vertex (Set.range_comp_subset_range _ _ (h ▸ ha : a ∈ meshFace b L j))]

omit [CompleteSpace E] in
/-- The quasi-interpolant is zero on the faces whose nodes are in `Γ`. -/
theorem quasiInterp_eq_zero_of_mem {b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ X} {𝓑 : Set (Set X)}
    {σ : X → 𝒯} {u : X → E} {K : 𝒯} {i : Fin (n + 2)} (h : meshFace b K i ∈ 𝓑) {x : X}
    (hx : x ∈ convexHull ℝ (meshFace b K i)) : quasiInterp b (⋃₀ 𝓑) σ u K x = 0 := by
  refine affine_eqOn_convexHull (g := 0) (fun a ha => ?_) hx
  rw [quasiInterp_vertex (Set.range_comp_subset_range _ _ ha), nodalAverage,
    ite_eq_left (Set.mem_sUnion.2 ⟨_, h, ha⟩)]
  rfl

/-- The hypotheses on the nodes: a node not in `Γ` is a vertex of its simplex, the simplices around
a node are connected through their faces, and a node in `Γ` is in a face where `u` has average
zero. -/
structure IsNodal (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ X) (Γ : Set X) (σ : X → 𝒯) (u : X → E) :
    Prop where
  mem : ∀ K i, b K i ∉ Γ → b K i ∈ Set.range (b (σ (b K i)))
  connected : ∀ K i, ((faceGraph b).induce {L | b K i ∈ Set.range (b L)}).Preconnected
  average_eq_zero : ∀ K i, b K i ∈ Γ → ∃ L j, b K i ∈ Set.range (b L) ∧
    simplexAverage (b L ∘ Fin.succAbove j) u = 0

/-- The hypotheses on the nodes hold for a function that is zero on a set `𝓑` of faces, when the
stars are connected and `Γ` is the set of the nodes of `𝓑`. -/
theorem exists_isNodal [Nonempty 𝒯]
    (hc : ∀ K i, ((faceGraph b).induce {L | b K i ∈ Set.range (b L)}).Preconnected)
    {𝓑 : Set (Set X)}
    (h𝓑 : ∀ F ∈ 𝓑, ∃ K, ∃ i : Fin (n + 2), F = Set.range (b K ∘ i.succAbove))
    (hu : ∀ F ∈ 𝓑, ∀ x ∈ convexHull ℝ F, u x = 0) :
    ∃ σ : X → 𝒯, IsNodal b (⋃₀ 𝓑) σ u := by
  classical
  have h : ∀ a : X, ∃ L : 𝒯, (∃ K i, b K i = a) → a ∈ Set.range (b L) := fun a => by
    by_cases ha : ∃ K i, b K i = a
    · obtain ⟨K, i, hi⟩ := ha
      exact ⟨K, fun _ => ⟨i, hi⟩⟩
    · exact ⟨Classical.arbitrary 𝒯, fun h' => (ha h').elim⟩
  choose σ hσ using h
  refine ⟨σ, fun K i _ => hσ _ ⟨K, i, rfl⟩, hc, fun K i hi => ?_⟩
  obtain ⟨F, hF, hiF⟩ := hi
  obtain ⟨L, j, rfl⟩ := h𝓑 F hF
  refine ⟨L, j, Set.range_comp_subset_range _ _ hiF, ?_⟩
  rw [simplexAverage_congr (g := fun _ => (0 : E)) (hu _ hF), simplexAverage_const]

/-- **The nodal values** against the average on a simplex. -/
theorem norm_nodalAverage_sub_le [Fintype 𝒯] (hu : IsPiecewiseC1 b u u') {Γ : Set X} {σ : X → 𝒯}
    (hm : IsNodal b Γ σ u) {h : ℝ} {K : 𝒯} {i : Fin (n + 2)}
    (hh : ∀ M ∈ meshStar b (b K i), ∀ j l, ‖b M j - b M l‖ ≤ h) :
    ‖nodalAverage b Γ σ u (b K i) - simplexAverage (b K) u‖ ≤
      2 * h / (n + 1) * ∑ M ∈ meshStar b (b K i), simplexAverage (b M) fun x => ‖u' M x‖ := by
  have hA : ∀ M, 0 ≤ simplexAverage (b M) fun x => ‖u' M x‖ := fun M => by
    rw [← simplexAverage_const (b M) (0 : ℝ)]
    exact simplexAverage_mono continuousOn_const (hu.continuousOn M).norm fun x _ => norm_nonneg _
  have hK : b K i ∈ Set.range (b K) := ⟨i, rfl⟩
  have h0 : 0 ≤ h := (norm_nonneg _).trans (hh K (mem_meshStar.2 hK) i i)
  have h1 : 0 ≤ h / (n + 1 : ℝ) := by positivity
  rw [nodalAverage, show 2 * h / (n + 1 : ℝ) = h / (n + 1) * 2 by ring, mul_assoc]
  split_ifs with hΓ
  · obtain ⟨L, j, hL, hz⟩ := hm.average_eq_zero K i hΓ
    have h2 := norm_simplexAverage_sub_le_star hu h0 hh (hm.connected K i) hK hL
    have h3 := norm_simplexAverage_face_sub_le (b L) j (hu.hasFDerivWithinAt L) (hu.continuousOn L)
      fun l => hh L (mem_meshStar.2 hL) l j
    rw [hz, zero_sub, norm_neg] at h3
    have h4 := norm_sub_le_norm_sub_add_norm_sub (simplexAverage (b K) u)
      (simplexAverage (b L) u) 0
    rw [sub_zero, sub_zero] at h4
    rw [zero_sub, norm_neg]
    refine h4.trans ((add_le_add h2 h3).trans ?_)
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith [hA K]) h1
  · refine (norm_simplexAverage_sub_le_star hu h0 hh (hm.connected K i) (hm.mem K i hΓ) hK).trans ?_
    exact mul_le_mul_of_nonneg_left (by linarith [hA K, hA (σ (b K i))]) h1

/-- The square of the difference: `N` bounds the number of simplices around the node. -/
theorem norm_nodalAverage_sub_sq_le [Fintype 𝒯] (hu : IsPiecewiseC1 b u u') {Γ : Set X}
    {σ : X → 𝒯} (hm : IsNodal b Γ σ u) {h : ℝ} {K : 𝒯} {i : Fin (n + 2)}
    (hh : ∀ M ∈ meshStar b (b K i), ∀ j l, ‖b M j - b M l‖ ≤ h) {N : ℕ}
    (hN : (meshStar b (b K i)).card ≤ N) :
    ‖nodalAverage b Γ σ u (b K i) - simplexAverage (b K) u‖ ^ 2 ≤ 4 * N * h ^ 2 / (n + 1) ^ 2 *
      ∑ M ∈ meshStar b (b K i), simplexAverage (b M) fun x => ‖u' M x‖ ^ 2 := by
  have h1 : ∀ M, simplexAverage (b M) (fun x => ‖u' M x‖) ^ 2 ≤
      simplexAverage (b M) fun x => ‖u' M x‖ ^ 2 := fun M => by
    have h2 := norm_simplexAverage_sq_le (hu.continuousOn M).norm
    simpa only [Real.norm_eq_abs, sq_abs, abs_norm] using h2
  have h2 : (∑ M ∈ meshStar b (b K i), simplexAverage (b M) fun x => ‖u' M x‖) ^ 2 ≤
      N * ∑ M ∈ meshStar b (b K i), simplexAverage (b M) fun x => ‖u' M x‖ ^ 2 := by
    refine sq_sum_le_card_mul_sum_sq.trans ?_
    have h3 : (0 : ℝ) ≤ ∑ M ∈ meshStar b (b K i), simplexAverage (b M) (fun x => ‖u' M x‖) ^ 2 :=
      sum_nonneg fun M _ => sq_nonneg _
    have h4 : ((meshStar b (b K i)).card : ℝ) ≤ N := by exact_mod_cast hN
    exact mul_le_mul h4 (sum_le_sum fun M _ => h1 M) h3 (Nat.cast_nonneg N)
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_nodalAverage_sub_le hu hm hh) 2).trans ?_
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans_eq ?_
  rw [div_pow]
  ring

/-! ### Estimates on a simplex -/

variable {H κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype κ]

omit [CompleteSpace E] in
/-- The energy of an affine function, for any constant `m`. -/
theorem sum_norm_vertexAffine_linear_sq_le (b : AffineBasis (Fin (n + 2)) ℝ X)
    (c : Fin (n + 2) → E) (m : E) (o : κ → X) :
    ∑ k, ‖(vertexAffine b c).linear (o k)‖ ^ 2 ≤
      (∑ k, ∑ i, (b.coord i).linear (o k) ^ 2) * ∑ i, ‖c i - m‖ ^ 2 := by
  rw [sum_mul]
  refine sum_le_sum fun k _ => ?_
  have h1 : (vertexAffine b c).linear (o k) = ∑ i, (b.coord i).linear (o k) • (c i - m) := by
    simp only [vertexAffine_linear, smul_sub, sum_sub_distrib, ← sum_smul, sum_coord_linear,
      zero_smul, sub_zero]
  have h2 : ‖∑ i, (b.coord i).linear (o k) • (c i - m)‖ ≤
      ∑ i, |(b.coord i).linear (o k)| * ‖c i - m‖ :=
    (norm_sum_le _ _).trans_eq (sum_congr rfl fun i _ => by rw [norm_smul, Real.norm_eq_abs])
  rw [h1]
  refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans ((sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq ?_)
  simp only [sq_abs]

/-- The error of an affine function with nodal values `c`. -/
theorem simplexAverage_norm_sub_vertexAffine_sq_le
    (b : AffineBasis (Fin (n + 2)) ℝ X) {u : X → H}
    (hu : ContinuousOn u (convexHull ℝ (Set.range b))) (c : Fin (n + 2) → H) :
    simplexAverage b (fun x => ‖u x - vertexAffine b c x‖ ^ 2) ≤
      2 * simplexAverage b (fun x => ‖u x - simplexAverage b u‖ ^ 2) +
        2 / (n + 2) * ∑ i, ‖c i - simplexAverage b u‖ ^ 2 := by
  have := b.finiteDimensional
  set m := simplexAverage b u
  set δ : Fin (n + 2) → ℝ := fun i => ‖c i - m‖ ^ 2
  have h1 : ∀ x, vertexAffine b δ x = ∑ i, b.coord i x * ‖c i - m‖ ^ 2 := fun x => by
    simp only [vertexAffine_apply, smul_eq_mul, δ]
  have h2 : ∀ x ∈ convexHull ℝ (Set.range b), ‖u x - vertexAffine b c x‖ ^ 2 ≤
      (2 : ℝ) • ‖u x - m‖ ^ 2 + (2 : ℝ) • vertexAffine b δ x := fun x hx => by
    have h0 : ∀ i, 0 ≤ b.coord i x := coord_nonneg_of_mem hx
    have h3 : vertexAffine b c x - m = ∑ i, b.coord i x • (c i - m) := by
      simp only [vertexAffine_apply, smul_sub, sum_sub_distrib, ← sum_smul,
        b.sum_coord_apply_eq_one, one_smul]
    have h4 : ‖vertexAffine b c x - m‖ ^ 2 ≤ vertexAffine b δ x := by
      have h5 := (convexOn_univ_norm (E := H)).pow (fun _ _ => norm_nonneg _) 2 |>.map_sum_le
        (t := univ) (w := fun i => b.coord i x) (p := fun i => c i - m) (fun i _ => h0 i)
        (b.sum_coord_apply_eq_one x) fun _ _ => Set.mem_univ _
      rw [h3, h1]
      simpa only [smul_eq_mul, Pi.pow_apply] using h5
    have h6 : ‖u x - vertexAffine b c x‖ ≤ ‖u x - m‖ + ‖vertexAffine b c x - m‖ := by
      rw [show u x - vertexAffine b c x = (u x - m) - (vertexAffine b c x - m) by abel]
      exact norm_sub_le _ _
    simp only [smul_eq_mul]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) h6 2,
      sq_nonneg (‖u x - m‖ - ‖vertexAffine b c x - m‖)]
  have h7 : ContinuousOn (fun x => (2 : ℝ) • ‖u x - m‖ ^ 2) (convexHull ℝ (Set.range b)) :=
    ((hu.sub continuousOn_const).norm.fun_pow 2).fun_const_smul 2
  have h8 : ContinuousOn (fun x => (2 : ℝ) • vertexAffine b δ x) (convexHull ℝ (Set.range b)) :=
    ((vertexAffine b δ).continuous_of_finiteDimensional.fun_const_smul 2).continuousOn
  have h9 := simplexAverage_affine b (vertexAffine b δ)
  refine (simplexAverage_mono ((hu.sub
    (vertexAffine b c).continuous_of_finiteDimensional.continuousOn).norm.pow 2) (h7.fun_add h8)
    h2).trans_eq ?_
  rw [simplexAverage_add h7 h8, simplexAverage_smul, simplexAverage_smul, h9]
  simp only [vertexAffine_vertex, smul_eq_mul, δ]
  push_cast
  ring

/-! ### Estimates on the mesh -/

/-- **Regularity of a mesh** with volumes `ω` and local sizes `h`, in the directions `o`: at most
`N` simplices around a node; `h K` bounds the edges of the simplices with a node in `K`, and `ρ` the
ratios of their volumes; `γ` bounds `h ^ 2` times the sum of the squares of the inverse heights. -/
structure IsRegularMesh [Fintype 𝒯] (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ X) (o : κ → X)
    (ω h : 𝒯 → ℝ) (N : ℕ) (ρ γ : ℝ) : Prop where
  volume_nonneg : ∀ K, 0 ≤ ω K
  card_le : ∀ K i, (meshStar b (b K i)).card ≤ N
  edge_le : ∀ K i, ∀ M ∈ meshStar b (b K i), ∀ j l, ‖b M j - b M l‖ ≤ h K
  volume_le : ∀ K i, ∀ M ∈ meshStar b (b K i), ω K ≤ ρ * ω M
  height_le : ∀ K, (∑ k, ∑ i, ((b K).coord i).linear (o k) ^ 2) * h K ^ 2 ≤ γ
  ratio_nonneg : 0 ≤ ρ
  shape_nonneg : 0 ≤ γ

/-- **Every finite mesh is regular**, for some values of the constants. -/
theorem exists_isRegularMesh [Fintype 𝒯] (b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ X) (o : κ → X)
    {ω : 𝒯 → ℝ} (hω : ∀ K, 0 < ω K) :
    ∃ h N ρ γ, IsRegularMesh b o ω h N ρ γ := by
  let h : ℝ := ∑ M, ∑ j, ∑ l, ‖b M j - b M l‖
  have hγ (K : 𝒯) : 0 ≤ (∑ k, ∑ i, ((b K).coord i).linear (o k) ^ 2) * h ^ 2 := by positivity
  refine ⟨fun _ => h, Fintype.card 𝒯, ∑ K, ∑ M, ω K / ω M,
    ∑ K, (∑ k, ∑ i, ((b K).coord i).linear (o k) ^ 2) * h ^ 2, fun K => (hω K).le,
    fun K i => card_le_univ _, fun K i M _ j l => ?_, fun K i M _ => ?_, fun K => ?_,
    sum_nonneg fun K _ => sum_nonneg fun M _ => (div_pos (hω K) (hω M)).le,
    sum_nonneg fun K _ => hγ K⟩
  · refine le_trans ?_ (single_le_sum (fun M _ => sum_nonneg fun j _ => sum_nonneg fun l _ =>
      norm_nonneg (b M j - b M l)) (mem_univ M))
    refine le_trans ?_ (single_le_sum (fun j _ => sum_nonneg fun l _ =>
      norm_nonneg (b M j - b M l)) (mem_univ j))
    exact single_le_sum (fun l _ => norm_nonneg (b M j - b M l)) (mem_univ l)
  · rw [← div_le_iff₀ (hω M)]
    refine le_trans ?_ (single_le_sum (fun K _ => sum_nonneg fun M _ =>
      (div_pos (hω K) (hω M)).le) (mem_univ K))
    exact single_le_sum (fun M _ => (div_pos (hω K) (hω M)).le) (mem_univ M)
  · exact single_le_sum (fun K _ => hγ K) (mem_univ K)

variable [Fintype 𝒯] {o : κ → X} {ω h : 𝒯 → ℝ} {N : ℕ} {ρ γ : ℝ}

/-- Each simplex is counted at most `(d + 1) N` times in the sum on the nodes. -/
theorem IsRegularMesh.sum_star_le (hr : IsRegularMesh b o ω h N ρ γ) {a : 𝒯 → ℝ}
    (ha : ∀ K, 0 ≤ a K) :
    ∑ K, ω K * ∑ i, ∑ M ∈ meshStar b (b K i), a M ≤ ρ * (N * (n + 2)) * ∑ K, ω K * a K := by
  classical
  have h1 : ∀ K, ω K * ∑ i, ∑ M ∈ meshStar b (b K i), a M ≤
      ρ * ∑ i, ∑ M ∈ meshStar b (b K i), ω M * a M := fun K => by
    simp only [mul_sum]
    refine sum_le_sum fun i _ => sum_le_sum fun M hM => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hr.volume_le K i M hM) (ha M)
  refine (sum_le_sum fun K _ => h1 K).trans ?_
  rw [← mul_sum, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hr.ratio_nonneg
  set f : 𝒯 → ℝ := fun M => ω M * a M
  have hf : ∀ M, 0 ≤ f M := fun M => mul_nonneg (hr.volume_nonneg M) (ha M)
  have h2 : ∀ K i, ∑ M ∈ meshStar b (b K i), f M ≤ ∑ M, ∑ j, if b M j = b K i then f M else 0 :=
    fun K i => by
      rw [meshStar, sum_filter]
      refine sum_le_sum fun M _ => ?_
      split_ifs with hM
      · obtain ⟨j, hj⟩ := hM
        refine le_trans (by rw [ite_eq_left hj])
          (single_le_sum (f := fun j => if b M j = b K i then f M else 0)
            (fun j _ => by split_ifs <;> simp [hf M]) (mem_univ j))
      · exact sum_nonneg fun j _ => by split_ifs <;> simp [hf M]
  have h3 : ∀ M j K, ∑ i, (if b M j = b K i then f M else 0) ≤
      if K ∈ meshStar b (b M j) then f M else 0 := fun M j K => by
    by_cases hK : K ∈ meshStar b (b M j)
    · obtain ⟨i, hi⟩ := mem_meshStar.1 hK
      rw [ite_eq_left hK, sum_eq_single i (fun l _ hl => ite_eq_right fun h' =>
        hl ((b K).ind.injective (hi.trans h').symm)) (by simp)]
      split_ifs <;> simp [hf M]
    · rw [ite_eq_right hK]
      exact (sum_eq_zero fun i _ => ite_eq_right fun h' => hK (mem_meshStar.2 ⟨i, h'.symm⟩)).le
  calc ∑ K, ∑ i, ∑ M ∈ meshStar b (b K i), f M
      ≤ ∑ K, ∑ i, ∑ M, ∑ j, if b M j = b K i then f M else 0 :=
        sum_le_sum fun K _ => sum_le_sum fun i _ => h2 K i
    _ = ∑ M, ∑ j, ∑ K, ∑ i, if b M j = b K i then f M else 0 := by
        simp only [sum_comm (s := (univ : Finset (Fin (n + 2)))) (t := (univ : Finset 𝒯))]
        rw [sum_comm]
        refine sum_congr rfl fun M _ => sum_congr rfl fun K _ => ?_
        rw [sum_comm]
    _ ≤ ∑ M, ∑ j, ∑ K, if K ∈ meshStar b (b M j) then f M else 0 :=
        sum_le_sum fun M _ => sum_le_sum fun j _ => sum_le_sum fun K _ => h3 M j K
    _ ≤ ∑ M, ∑ _j : Fin (n + 2), N * f M := by
        refine sum_le_sum fun M _ => sum_le_sum fun j _ => ?_
        rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hr.card_le M j) (hf M)
    _ = N * (n + 2) * ∑ M, f M := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sum]
        refine sum_congr rfl fun M _ => ?_
        push_cast
        ring

/-- The constant of the gradient of the quasi-interpolant, in dimension `d = n + 1`. -/
noncomputable def quasiInterpStability (n N : ℕ) (ρ γ : ℝ) : ℝ :=
  4 * γ * ρ * N ^ 2 * (n + 2) / (n + 1) ^ 2

/-- The constant of the error of the quasi-interpolant, in dimension `d = n + 1`. -/
noncomputable def quasiInterpError (n N : ℕ) (ρ γ : ℝ) : ℝ :=
  γ * (2 * poincareConstant (n + 1) + 8 * ρ * N ^ 2 / (n + 1) ^ 2)

omit [CompleteSpace E] [Fintype κ] [Fintype 𝒯] in
theorem simplexAverage_sq_nonneg (hu : IsPiecewiseC1 b u u') (K : 𝒯) :
    0 ≤ simplexAverage (b K) fun x => ‖u' K x‖ ^ 2 := by
  rw [← simplexAverage_const (b K) (0 : ℝ)]
  exact simplexAverage_mono continuousOn_const ((hu.continuousOn K).norm.pow 2)
    fun x _ => sq_nonneg _

/-- **Stability of the quasi-interpolation** in the energy norm. -/
theorem sum_quasiInterp_linear_sq_le (hr : IsRegularMesh b o ω h N ρ γ)
    (hu : IsPiecewiseC1 b u u') {Γ : Set X} {σ : X → 𝒯} (hm : IsNodal b Γ σ u) :
    ∑ K, ω K * ∑ k, ‖(quasiInterp b Γ σ u K).linear (o k)‖ ^ 2 ≤
      quasiInterpStability n N ρ γ *
        ∑ K, ω K * simplexAverage (b K) fun x => ‖u' K x‖ ^ 2 := by
  set a : 𝒯 → ℝ := fun K => simplexAverage (b K) fun x => ‖u' K x‖ ^ 2
  have ha : ∀ K, 0 ≤ a K := simplexAverage_sq_nonneg hu
  have h1 : ∀ K, ∑ k, ‖(quasiInterp b Γ σ u K).linear (o k)‖ ^ 2 ≤
      4 * N * γ / (n + 1) ^ 2 * ∑ i, ∑ M ∈ meshStar b (b K i), a M := fun K => by
    refine (sum_norm_vertexAffine_linear_sq_le (b K) _ (simplexAverage (b K) u) o).trans ?_
    refine (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => norm_nodalAverage_sub_sq_le hu hm
      (hr.edge_le K i) (hr.card_le K i)) (sum_nonneg fun k _ => sum_nonneg fun i _ =>
        sq_nonneg _)).trans ?_
    rw [← mul_sum, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun i _ => sum_nonneg fun M _ => ha M)
    rw [show ∀ s : ℝ, s * (4 * N * h K ^ 2 / (n + 1) ^ 2) = 4 * N / (n + 1) ^ 2 * (s * h K ^ 2) from
      fun s => by ring, show 4 * N * γ / (n + 1 : ℝ) ^ 2 = 4 * N / (n + 1) ^ 2 * γ by ring]
    exact mul_le_mul_of_nonneg_left (hr.height_le K) (by positivity)
  refine (sum_le_sum fun K _ => mul_le_mul_of_nonneg_left (h1 K) (hr.volume_nonneg K)).trans ?_
  simp only [mul_left_comm (ω _)]
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (hr.sum_star_le ha)
    (div_nonneg (mul_nonneg (by positivity) hr.shape_nonneg) (by positivity))).trans_eq ?_
  rw [quasiInterpStability]
  ring

/-- **Error of the quasi-interpolation**, weighted with the inverse squares of the heights. -/
theorem sum_quasiInterp_error_sq_le [CompleteSpace H] {u : X → H} {u' : 𝒯 → X → X →L[ℝ] H}
    (hr : IsRegularMesh b o ω h N ρ γ) (hu : IsPiecewiseC1 b u u') {Γ : Set X} {σ : X → 𝒯}
    (hm : IsNodal b Γ σ u) :
    ∑ K, ω K * ((∑ k, ∑ i, ((b K).coord i).linear (o k) ^ 2) *
      simplexAverage (b K) fun x => ‖u x - quasiInterp b Γ σ u K x‖ ^ 2) ≤
      quasiInterpError n N ρ γ * ∑ K, ω K * simplexAverage (b K) fun x => ‖u' K x‖ ^ 2 := by
  set a : 𝒯 → ℝ := fun K => simplexAverage (b K) fun x => ‖u' K x‖ ^ 2
  have ha : ∀ K, 0 ≤ a K := simplexAverage_sq_nonneg hu
  have hcP := poincareConstant_nonneg (n + 1)
  have h1 : ∀ K, (∑ k, ∑ i, ((b K).coord i).linear (o k) ^ 2) *
      simplexAverage (b K) (fun x => ‖u x - quasiInterp b Γ σ u K x‖ ^ 2) ≤
      2 * γ * poincareConstant (n + 1) * a K +
        8 * N * γ / ((n + 2) * (n + 1) ^ 2) * ∑ i, ∑ M ∈ meshStar b (b K i), a M := fun K => by
    have hS : 0 ≤ ∑ k, ∑ i, ((b K).coord i).linear (o k) ^ 2 :=
      sum_nonneg fun k _ => sum_nonneg fun i _ => sq_nonneg _
    set s := ∑ k, ∑ i, ((b K).coord i).linear (o k) ^ 2
    set A := ∑ i, ∑ M ∈ meshStar b (b K i), a M
    have hA : 0 ≤ A := sum_nonneg fun i _ => sum_nonneg fun M _ => ha M
    have h2 := simplexAverage_norm_sub_vertexAffine_sq_le (b K)
      (fun x hx => (hu.hasFDerivWithinAt K x hx).continuousWithinAt)
      fun i => nodalAverage b Γ σ u (b K i)
    have h3 := poincare_simplex (b K) (hu.hasFDerivWithinAt K) (hu.continuousOn K)
      (hr.edge_le K 0 K (mem_meshStar.2 ⟨0, rfl⟩))
    have h4 : ∑ i, ‖nodalAverage b Γ σ u (b K i) - simplexAverage (b K) u‖ ^ 2 ≤
        4 * N * h K ^ 2 / (n + 1) ^ 2 * A := by
      rw [mul_sum]
      exact sum_le_sum fun i _ => norm_nodalAverage_sub_sq_le hu hm (hr.edge_le K i)
        (hr.card_le K i)
    have h5 : simplexAverage (b K) (fun x => ‖u x - quasiInterp b Γ σ u K x‖ ^ 2) ≤
        h K ^ 2 * (2 * poincareConstant (n + 1) * a K +
          8 * N / ((n + 2) * (n + 1) ^ 2) * A) := by
      refine h2.trans ((add_le_add (mul_le_mul_of_nonneg_left h3 zero_le_two)
        (mul_le_mul_of_nonneg_left h4 (by positivity))).trans_eq ?_)
      field_simp
      ring
    refine (mul_le_mul_of_nonneg_left h5 hS).trans ?_
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_right (hr.height_le K) (add_nonneg (mul_nonneg (by positivity)
      (ha K)) (mul_nonneg (by positivity) hA))).trans_eq ?_
    ring
  refine (sum_le_sum fun K _ => mul_le_mul_of_nonneg_left (h1 K) (hr.volume_nonneg K)).trans ?_
  simp only [mul_add, mul_left_comm (ω _)]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  refine (add_le_add_right (mul_le_mul_of_nonneg_left (hr.sum_star_le ha)
    (div_nonneg (mul_nonneg (by positivity) hr.shape_nonneg) (by positivity))) _).trans_eq ?_
  rw [quasiInterpError]
  field_simp
  ring

/-! ### Traces of the error on the faces -/

section Traces

variable {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [CompleteSpace F]

/-- The operator norm is at most the norm of Hilbert and Schmidt. -/
theorem norm_sq_le_sum_norm_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (o : OrthonormalBasis κ ℝ V) (A : V →L[ℝ] E) : ‖A‖ ^ 2 ≤ ∑ k, ‖A (o k)‖ ^ 2 := by
  have h0 : 0 ≤ ∑ k, ‖A (o k)‖ ^ 2 := sum_nonneg fun k _ => sq_nonneg _
  have h1 : ‖A‖ ≤ √(∑ k, ‖A (o k)‖ ^ 2) := by
    refine A.opNorm_le_bound (Real.sqrt_nonneg _) fun x => ?_
    have h2 : ‖A x‖ ≤ ∑ k, ‖A (o k)‖ * ‖inner ℝ (o k) x‖ := by
      conv_lhs => rw [← o.sum_repr x, map_sum]
      refine (norm_sum_le _ _).trans_eq (sum_congr rfl fun k _ => ?_)
      rw [map_smul, norm_smul, o.repr_apply_apply, mul_comm]
    refine h2.trans ((Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans_eq ?_)
    rw [o.sum_sq_norm_inner_right, Real.sqrt_sq (norm_nonneg x)]
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (Real.sq_sqrt h0)

/-- The constant of the traces of the error of the quasi-interpolant, in dimension `d = n + 1`. -/
noncomputable def quasiInterpTrace (n N : ℕ) (ρ γ : ℝ) : ℝ :=
  (1 + 1 / (n + 1)) * quasiInterpError n N ρ γ +
    2 * γ / (n + 1) * (1 + quasiInterpStability n N ρ γ)

/-- **Traces of the error of the quasi-interpolation**: the sum on the mesh of the bounds of the
trace inequality, weighted with the inverse squares of the heights. -/
theorem sum_quasiInterp_trace_le {b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V}
    {o : OrthonormalBasis κ ℝ V} {u : V → F} {u' : 𝒯 → V → V →L[ℝ] F}
    (hr : IsRegularMesh b o ω h N ρ γ) (hu : IsPiecewiseC1 b u u') {Γ : Set V} {σ : V → 𝒯}
    (hm : IsNodal b Γ σ u)
    {G : 𝒯 → V →L[ℝ] F} (hG : ∀ K w, G K w = (quasiInterp b Γ σ u K).linear w) :
    ∑ K, ω K * ((∑ k, ∑ i, ((b K).coord i).linear (o k) ^ 2) *
      ((1 + 1 / (n + 1)) * simplexAverage (b K) (fun x => ‖u x - quasiInterp b Γ σ u K x‖ ^ 2) +
        h K ^ 2 / (n + 1) * simplexAverage (b K) fun x => ‖u' K x - G K‖ ^ 2)) ≤
      quasiInterpTrace n N ρ γ * ∑ K, ω K * simplexAverage (b K) fun x => ‖u' K x‖ ^ 2 := by
  set S : 𝒯 → ℝ := fun K => ∑ k, ∑ i, ((b K).coord i).linear (o k) ^ 2
  set a : 𝒯 → ℝ := fun K => simplexAverage (b K) fun x => ‖u' K x‖ ^ 2
  set t : 𝒯 → ℝ := fun K => ∑ k, ‖(quasiInterp b Γ σ u K).linear (o k)‖ ^ 2
  set r : 𝒯 → ℝ := fun K => simplexAverage (b K) fun x => ‖u x - quasiInterp b Γ σ u K x‖ ^ 2
  have h1 : ∀ K, simplexAverage (b K) (fun x => ‖u' K x - G K‖ ^ 2) ≤
      2 * a K + 2 * t K := fun K => by
    have h3 : ContinuousOn (fun x => (2 : ℝ) • ‖u' K x‖ ^ 2) (convexHull ℝ (Set.range (b K))) :=
      ((hu.continuousOn K).norm.fun_pow 2).fun_const_smul 2
    have h4 : ∀ x ∈ convexHull ℝ (Set.range (b K)),
        ‖u' K x - G K‖ ^ 2 ≤ (2 : ℝ) • ‖u' K x‖ ^ 2 + 2 * t K := fun x _ => by
      have h6 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (u' K x) (G K)) 2
      have h7 : ‖G K‖ ^ 2 ≤ t K := (norm_sq_le_sum_norm_sq o (G K)).trans_eq
        (sum_congr rfl fun k _ => by rw [hG])
      simp only [smul_eq_mul]
      nlinarith [sq_nonneg (‖u' K x‖ - ‖G K‖)]
    refine (simplexAverage_mono (((hu.continuousOn K).sub continuousOn_const).norm.pow 2)
      (h3.fun_add continuousOn_const) h4).trans_eq ?_
    rw [simplexAverage_add h3 continuousOn_const, simplexAverage_smul, simplexAverage_const,
      smul_eq_mul]
  have h2 : ∀ K, S K * ((1 + 1 / (n + 1)) * r K + h K ^ 2 / (n + 1) *
      simplexAverage (b K) fun x => ‖u' K x - G K‖ ^ 2) ≤
        (1 + 1 / (n + 1)) * (S K * r K) + 2 * γ / (n + 1) * (a K + t K) := fun K => by
    have h3 : S K * h K ^ 2 * simplexAverage (b K) (fun x => ‖u' K x - G K‖ ^ 2) ≤
        γ * (2 * a K + 2 * t K) := mul_le_mul (hr.height_le K) (h1 K) (by
      rw [← simplexAverage_const (b K) (0 : ℝ)]
      exact simplexAverage_mono continuousOn_const
        (((hu.continuousOn K).sub continuousOn_const).norm.pow 2) fun x _ => sq_nonneg _)
      hr.shape_nonneg
    have h4 := div_le_div_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ n + 1)
    refine le_of_eq_of_le ?_ ((add_le_add_right h4 ((1 + 1 / (n + 1)) * (S K * r K))).trans_eq ?_)
      <;> ring
  refine (sum_le_sum fun K _ => mul_le_mul_of_nonneg_left (h2 K) (hr.volume_nonneg K)).trans ?_
  have h3 : ∑ K, ω K * ((1 + 1 / (n + 1)) * (S K * r K) + 2 * γ / (n + 1) * (a K + t K)) =
      (1 + 1 / (n + 1)) * ∑ K, ω K * (S K * r K) +
        2 * γ / (n + 1) * (∑ K, ω K * a K + ∑ K, ω K * t K) := by
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun K _ => by ring
  have h4 := sum_quasiInterp_linear_sq_le hr hu hm
  have h5 := sum_quasiInterp_error_sq_le hr hu hm
  have hγ := hr.shape_nonneg
  rw [h3]
  have h6 : (1 + 1 / (n + 1)) * ∑ K, ω K * (S K * r K) +
      2 * γ / (n + 1) * (∑ K, ω K * a K + ∑ K, ω K * t K) ≤
        (1 + 1 / (n + 1)) * (quasiInterpError n N ρ γ * ∑ K, ω K * a K) +
          2 * γ / (n + 1) * (∑ K, ω K * a K + quasiInterpStability n N ρ γ * ∑ K, ω K * a K) := by
    gcongr
  refine h6.trans_eq ?_
  rw [quasiInterpTrace]
  ring

end Traces

end NumericalAnalysis
