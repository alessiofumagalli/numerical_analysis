/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Analysis.Taylor
public import NumericalAnalysis.LinearAlgebra.FormNorm
public import NumericalAnalysis.LinearAlgebra.MimeticInnerProduct

/-!
# Mimetic finite differences for the diffusion equation in mixed form

The mesh has a finite set `C` of polyhedral cells, in any dimension, and a finite set `Φ` of faces.
`φ P` are the faces of the cell `P`, `face P f` is the face of the mesh and `σ P f = ±1` tells if
its normal points outwards. The unknowns are one flux per face and one pressure per cell.

## Main results

* `existsUnique_mimetic`: well-posedness, if the discrete divergence is surjective.
* `mimetic_flux_error`, `mimetic_pressure_error`: the error with respect to the interpolated
  solution is bounded by two consistency terms, that compare the solution with an affine function
  in each cell.
* `mimetic_rate`: first order convergence, with explicit constants.
* `abs_flux_consistency_le`, `abs_trace_consistency_le`: the two terms for a smooth solution.
-/

@[expose] public section

namespace NumericalAnalysis

open Finset MeasureTheory
open scoped RealInnerProductSpace

variable {C Φ X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] {φ : C → Type*}

/-- The outward fluxes on the faces of the cells. -/
noncomputable def localFlux (face : ∀ P, φ P → Φ) (σ : ∀ P, φ P → ℝ) :
    (Φ → ℝ) →ₗ[ℝ] ∀ P, EuclideanSpace ℝ (φ P) :=
  LinearMap.pi fun P => (WithLp.linearEquiv 2 ℝ (φ P → ℝ)).symm.toLinearMap ∘ₗ
    LinearMap.pi fun f => σ P f • LinearMap.proj (face P f)

/-- The total outward flux of the cells: the discrete divergence times the volume. -/
def cellFlux [∀ P, Fintype (φ P)] (face : ∀ P, φ P → Φ) (σ : ∀ P, φ P → ℝ) (A : Φ → ℝ) :
    (Φ → ℝ) →ₗ[ℝ] C → ℝ :=
  LinearMap.pi fun P => ∑ f, (A (face P f) * σ P f) • LinearMap.proj (face P f)

/-- The form that sums the local inner products, on discontinuous fluxes. -/
noncomputable def brokenForm [Fintype C]
    (B : ∀ P, LinearMap.BilinForm ℝ (EuclideanSpace ℝ (φ P))) :
    LinearMap.BilinForm ℝ (∀ P, EuclideanSpace ℝ (φ P)) :=
  ∑ P, (B P).compl₁₂ (LinearMap.proj P) (LinearMap.proj P)

variable {face : ∀ P, φ P → Φ} {σ : ∀ P, φ P → ℝ} {A : Φ → ℝ}
  {B : ∀ P, LinearMap.BilinForm ℝ (EuclideanSpace ℝ (φ P))}

theorem localFlux_apply (G : Φ → ℝ) (P : C) (f : φ P) :
    localFlux face σ G P f = σ P f * G (face P f) := rfl

theorem cellFlux_apply [∀ P, Fintype (φ P)] (G : Φ → ℝ) (P : C) :
    cellFlux face σ A G P = ∑ f, A (face P f) * localFlux face σ G P f := by
  simp [cellFlux, localFlux_apply, LinearMap.sum_apply, mul_assoc]

variable [Fintype C]

theorem brokenForm_apply (x y : ∀ P, EuclideanSpace ℝ (φ P)) :
    brokenForm B x y = ∑ P, B P (x P) (y P) := by
  simp [brokenForm, LinearMap.sum_apply]

variable [∀ P, Fintype (φ P)]

/-- The mimetic scheme for `F = -K ∇p`, `div F = b`. The datum `b P` is the integral of the source,
and `g` contains the mean values of the pressure on the boundary faces. -/
def IsMimeticSolution (B : ∀ P, LinearMap.BilinForm ℝ (EuclideanSpace ℝ (φ P)))
    (face : ∀ P, φ P → Φ) (σ : ∀ P, φ P → ℝ) (A : Φ → ℝ) (g : Φ → ℝ) (b : C → ℝ) (F : Φ → ℝ)
    (p : C → ℝ) : Prop :=
  (∀ G, brokenForm B (localFlux face σ F) (localFlux face σ G) - ∑ P, cellFlux face σ A G P * p P =
    -∑ P, cellFlux face σ A (g * G) P) ∧ cellFlux face σ A F = b

/-- Only the values on the boundary matter: on an interior face the two signs cancel. -/
theorem sum_cellFlux_mul_eq [Finite Φ] [DecidableEq Φ] {g l : Φ → ℝ}
    (h : ∀ e, ∑ P, ∑ f with face P f = e, σ P f ≠ 0 → g e = l e) (G : Φ → ℝ) :
    ∑ P, cellFlux face σ A (g * G) P = ∑ P, cellFlux face σ A (l * G) P := by
  cases nonempty_fintype Φ
  have key : ∀ g : Φ → ℝ, ∑ P, cellFlux face σ A (g * G) P =
      ∑ e, (∑ P, ∑ f with face P f = e, σ P f) * (A e * (g e * G e)) := fun g => by
    simp only [cellFlux_apply, localFlux_apply, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun P _ => ?_
    rw [← sum_fiberwise univ (face P)]
    refine sum_congr rfl fun e _ => sum_congr rfl fun f hf => ?_
    rw [(mem_filter.1 hf).2, Pi.mul_apply]
    ring
  rw [key, key]
  refine sum_congr rfl fun e _ => ?_
  by_cases he : ∑ P, ∑ f with face P f = e, σ P f = 0
  · rw [he, zero_mul, zero_mul]
  · rw [h e he]

/-- **Well-posedness** of the mimetic scheme, for definite local products and a surjective
divergence. -/
theorem existsUnique_mimetic [Finite Φ] (hpos : ∀ P x, 0 ≤ B P x x)
    (hdef : ∀ P x, B P x x = 0 → x = 0) (hσ : ∀ e, ∃ P f, face P f = e ∧ σ P f ≠ 0)
    (hdiv : Function.Surjective (cellFlux face σ A)) (g : Φ → ℝ) (b : C → ℝ) :
    ∃! Fp : (Φ → ℝ) × (C → ℝ), IsMimeticSolution B face σ A g b Fp.1 Fp.2 := by
  cases nonempty_fintype Φ
  let D := cellFlux face σ A
  let pair : (C → ℝ) →ₗ[ℝ] Module.Dual ℝ (Φ → ℝ) :=
    ∑ P, (LinearMap.proj P).smulRight (LinearMap.proj P ∘ₗ D)
  have hpair : ∀ p G, pair p G = ∑ P, D G P * p P := fun p G => by
    simp [pair, LinearMap.sum_apply, mul_comm]
  -- the matrix of the scheme, a linear map between spaces of the same dimension
  let a : LinearMap.BilinForm ℝ (Φ → ℝ) :=
    (brokenForm B).compl₁₂ (localFlux face σ) (localFlux face σ)
  let M : (Φ → ℝ) × (C → ℝ) →ₗ[ℝ] Module.Dual ℝ (Φ → ℝ) × (C → ℝ) :=
    (a ∘ₗ LinearMap.fst ℝ _ _ - pair ∘ₗ LinearMap.snd ℝ _ _).prod (D ∘ₗ LinearMap.fst ℝ _ _)
  have hM : ∀ Fp G, (M Fp).1 G = brokenForm B (localFlux face σ Fp.1) (localFlux face σ G)
      - ∑ P, D G P * Fp.2 P := fun Fp G => by rw [← hpair]; rfl
  have hinj : Function.Injective M := by
    refine (injective_iff_map_eq_zero M).2 fun ⟨F, p⟩ h => ?_
    have h1 : ∀ G, brokenForm B (localFlux face σ F) (localFlux face σ G)
        - ∑ P, D G P * p P = 0 := fun G => by rw [← hM (F, p), h]; rfl
    have h2 : D F = 0 := (Prod.ext_iff.1 h).2
    have h3 := h1 F
    simp only [h2, Pi.zero_apply, zero_mul, sum_const_zero, sub_zero, brokenForm_apply] at h3
    have h4 : localFlux face σ F = 0 := funext fun P =>
      hdef P _ ((sum_eq_zero_iff_of_nonneg fun P _ => hpos P _).1 h3 P (mem_univ P))
    have hF : F = 0 := funext fun e => by
      obtain ⟨P, f, rfl, hs⟩ := hσ e
      have h5 : σ P f * F (face P f) = 0 := by rw [← localFlux_apply, h4]; rfl
      exact (mul_eq_zero.1 h5).resolve_left hs
    obtain ⟨G, hG⟩ := hdiv p
    have h6 := h1 G
    rw [h4, LinearMap.BilinForm.zero_left, zero_sub, neg_eq_zero, show D G = p from hG] at h6
    have hp : p = 0 := funext fun P => mul_self_eq_zero.1
      ((sum_eq_zero_iff_of_nonneg fun P _ => mul_self_nonneg (p P)).1 h6 P (mem_univ P))
    rw [hF, hp, Prod.mk_zero_zero]
  have hdim : Module.finrank ℝ ((Φ → ℝ) × (C → ℝ)) =
      Module.finrank ℝ (Module.Dual ℝ (Φ → ℝ) × (C → ℝ)) := by
    rw [Module.finrank_prod, Module.finrank_prod, Subspace.dual_finrank_eq]
  let l : Module.Dual ℝ (Φ → ℝ) := -∑ P, LinearMap.proj P ∘ₗ D ∘ₗ LinearMap.mulLeft ℝ g
  have hl : ∀ G, l G = -∑ P, D (g * G) P := fun G => by simp [l, LinearMap.sum_apply]
  have hiff : ∀ Fp, IsMimeticSolution B face σ A g b Fp.1 Fp.2 ↔ M Fp = (l, b) := fun Fp => by
    rw [Prod.ext_iff, LinearMap.ext_iff]
    refine and_congr (forall_congr' fun G => ?_) Iff.rfl
    rw [hM, hl]
  obtain ⟨Fp, hFp⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hinj (l, b)
  exact ⟨Fp, (hiff Fp).2 hFp, fun y hy => hinj (((hiff y).1 hy).trans hFp.symm)⟩

/-- **Diagonal products give two-point fluxes.** On an interior face, between the cells `P` and `Q`
with weights `w P`, `w Q`, this is `(w P + w Q) F = A (p P - p Q)`. -/
theorem diagonal_flux_eq [DecidableEq Φ] {w : ∀ P, φ P → ℝ} {g : Φ → ℝ} {b : C → ℝ}
    {F : Φ → ℝ} {p : C → ℝ} (hB : ∀ P x x', B P x x' = ∑ f, w P f * x f * x' f)
    (h : IsMimeticSolution B face σ A g b F p) (e : Φ) :
    (∑ P, ∑ f with face P f = e, w P f * σ P f ^ 2) * F e =
      A e * ∑ P, ∑ f with face P f = e, σ P f * (p P - g e) := by
  have h1 := h.1 (Pi.single e 1)
  have h2 : ∀ P (f : φ P), localFlux face σ (Pi.single e 1) P f =
      if face P f = e then σ P f else 0 := fun P f => by
    rw [localFlux_apply, Pi.single_apply, mul_ite, mul_one, mul_zero]
  have h3 : ∀ P, cellFlux face σ A (Pi.single e 1) P =
      A e * ∑ f with face P f = e, σ P f := fun P => by
    simp only [cellFlux_apply, h2, sum_filter, mul_sum]
    refine sum_congr rfl fun f _ => ?_
    split_ifs with hf <;> simp [hf]
  have h4 : g * Pi.single e 1 = g e • (Pi.single e 1 : Φ → ℝ) := by
    ext i
    rcases eq_or_ne i e with rfl | hi <;> simp [*]
  have h5 : brokenForm B (localFlux face σ F) (localFlux face σ (Pi.single e 1)) =
      (∑ P, ∑ f with face P f = e, w P f * σ P f ^ 2) * F e := by
    simp only [brokenForm_apply, hB, h2, sum_mul, sum_filter]
    refine sum_congr rfl fun P _ => sum_congr rfl fun f _ => ?_
    split_ifs with hf
    · rw [localFlux_apply, hf]; ring
    · simp
  rw [h4, map_smul, h5] at h1
  simp only [Pi.smul_apply, smul_eq_mul, h3] at h1
  rw [sub_eq_iff_eq_add.1 h1, ← sum_neg_distrib, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun P _ => ?_
  rw [← sum_mul]
  ring

/-! ### Error estimates -/

/-- The energy norm of a flux. -/
noncomputable def fluxNorm (B : ∀ P, LinearMap.BilinForm ℝ (EuclideanSpace ℝ (φ P)))
    (face : ∀ P, φ P → Φ) (σ : ∀ P, φ P → ℝ) (G : Φ → ℝ) : ℝ :=
  formNorm (brokenForm B) (localFlux face σ G)

variable {K : C → X ≃ₗ[ℝ] X} {n r : ∀ P, φ P → X} {v : C → ℝ} {s : ℝ} {FI l : Φ → ℝ}
  {pI : C → ℝ} {y : C → X}

/-- The error of the flux on the faces, for the affine approximation with gradient `y P`. -/
noncomputable def fluxDefect (face : ∀ P, φ P → Φ) (σ : ∀ P, φ P → ℝ) (K : C → X ≃ₗ[ℝ] X)
    (n : ∀ P, φ P → X) (y : C → X) (FI : Φ → ℝ) (P : C) : EuclideanSpace ℝ (φ P) :=
  localFlux face σ FI P + cellNormal (K P) (n P) (y P)

/-- The error of the mean values on the faces, for the same approximation. -/
noncomputable def traceDefect (face : ∀ P, φ P → Φ) (r : ∀ P, φ P → X) (y : C → X) (l : Φ → ℝ)
    (pI : C → ℝ) (P : C) (f : φ P) : ℝ :=
  l (face P f) - pI P - ⟪y P, r P f⟫

/-- **The consistency error** on a flux `G` is bounded by the two defects: `d` bounds the energy of
that of the flux and `e` the weighted norm of that of the traces. -/
theorem abs_mimetic_residual_le {d e : ℝ} (hs : 0 < s) (hv : ∀ P, 0 < v P)
    (hsymm : ∀ P x x', B P x x' = B P x' x) (hlow : ∀ P x, s * v P * ‖x‖ ^ 2 ≤ B P x x)
    (hcons : ∀ P y x, B P (cellNormal (K P) (n P) y) x =
      ⟪y, cellMoment (fun f => A (face P f)) (r P) x⟫)
    (hd : formNorm (brokenForm B) (fluxDefect face σ K n y FI) ≤ d) (he0 : 0 ≤ e)
    (he : ∑ P, ∑ f, (A (face P f) * traceDefect face r y l pI P f) ^ 2 / (s * v P) ≤ e ^ 2)
    (G : Φ → ℝ) :
    |brokenForm B (localFlux face σ FI) (localFlux face σ G) - ∑ P, cellFlux face σ A G P * pI P
      + ∑ P, cellFlux face σ A (l * G) P| ≤ (d + e) * fluxNorm B face σ G := by
  have hpos : ∀ P x, 0 ≤ B P x x := fun P x =>
    (mul_nonneg (mul_pos hs (hv P)).le (sq_nonneg _)).trans (hlow P x)
  have hBpos : ∀ x, 0 ≤ brokenForm B x x := fun x => by
    rw [brokenForm_apply]
    exact sum_nonneg fun P _ => hpos P _
  have hBsymm : (brokenForm B).IsSymm := ⟨fun x x' => by
    rw [brokenForm_apply, brokenForm_apply]
    exact sum_congr rfl fun P _ => hsymm P _ _⟩
  set x := localFlux face σ G with hx
  -- the residual in terms of the defects
  have key : brokenForm B (localFlux face σ FI) x - ∑ P, cellFlux face σ A G P * pI P
      + ∑ P, cellFlux face σ A (l * G) P = brokenForm B (fluxDefect face σ K n y FI) x
        + ∑ P, ∑ f, A (face P f) * traceDefect face r y l pI P f * x P f := by
    simp only [brokenForm_apply, fluxDefect]
    rw [← sum_sub_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun P _ => ?_
    rw [LinearMap.BilinForm.add_left, hcons, cellMoment_apply, inner_sum, cellFlux_apply,
      cellFlux_apply, sum_mul, sub_add_eq_add_sub, add_sub_assoc, add_assoc, ← sum_sub_distrib,
      ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun f _ => ?_
    rw [real_inner_smul_right, traceDefect, localFlux_apply (l * G), Pi.mul_apply, ← hx,
      show σ P f * (l (face P f) * G (face P f)) = l (face P f) * x P f by
        rw [hx, localFlux_apply]; ring]
    ring
  -- Cauchy-Schwarz for the two terms
  have h1 : |brokenForm B (fluxDefect face σ K n y FI) x| ≤ d * fluxNorm B face σ G :=
    (abs_le_formNorm_mul hBsymm hBpos _ _).trans
      (mul_le_mul_of_nonneg_right hd (formNorm_nonneg _))
  have h2 : |∑ P, ∑ f, A (face P f) * traceDefect face r y l pI P f * x P f| ≤
      e * fluxNorm B face σ G := by
    refine abs_le_of_sq_le_sq ?_ (mul_nonneg he0 (formNorm_nonneg _))
    have h3 : ∑ P, ∑ f, s * v P * x P f ^ 2 ≤ fluxNorm B face σ G ^ 2 := by
      rw [fluxNorm, formNorm_sq (hBpos _), brokenForm_apply]
      refine sum_le_sum fun P _ => (le_of_eq ?_).trans (hlow P _)
      rw [← mul_sum, EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
      rfl
    have h4 := sum_mul_sq_le_sq_mul_sq (univ.sigma fun P : C => (univ : Finset (φ P)))
      (fun t => A (face t.1 t.2) * traceDefect face r y l pI t.1 t.2 / √(s * v t.1))
      (fun t => √(s * v t.1) * x t.1 t.2)
    simp only [sum_sigma, div_pow, mul_pow, Real.sq_sqrt (mul_pos hs (hv _)).le] at h4
    have h5 : ∑ P, ∑ f, A (face P f) * traceDefect face r y l pI P f * x P f =
        ∑ P, ∑ f, A (face P f) * traceDefect face r y l pI P f / √(s * v P) *
          (√(s * v P) * x P f) := by
      refine sum_congr rfl fun P _ => sum_congr rfl fun f _ => ?_
      have := (Real.sqrt_pos.2 (mul_pos hs (hv P))).ne'
      field_simp
    rw [h5, mul_pow]
    simp only [mul_pow] at he
    refine h4.trans (mul_le_mul he h3 ?_ (sq_nonneg _))
    exact sum_nonneg fun P _ => sum_nonneg fun f _ =>
      mul_nonneg (mul_pos hs (hv P)).le (sq_nonneg _)
  rw [key, add_mul]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- **Error of the flux**: `FI` is an interpolant of the exact flux with the exact divergence. -/
theorem mimetic_flux_error {R : ℝ} {F : Φ → ℝ} {p b : C → ℝ} (hR0 : 0 ≤ R)
    (hpos : ∀ P x, 0 ≤ B P x x)
    (hR : ∀ G, |brokenForm B (localFlux face σ FI) (localFlux face σ G)
      - ∑ P, cellFlux face σ A G P * pI P + ∑ P, cellFlux face σ A (l * G) P| ≤
        R * fluxNorm B face σ G)
    (h : IsMimeticSolution B face σ A l b F p) (hFI : cellFlux face σ A FI = b) :
    fluxNorm B face σ (F - FI) ≤ R := by
  have hBpos : 0 ≤ brokenForm B (localFlux face σ (F - FI)) (localFlux face σ (F - FI)) := by
    rw [brokenForm_apply]
    exact sum_nonneg fun P _ => hpos P _
  have h1 := h.1 (F - FI)
  have h2 := (abs_le.1 (hR (F - FI))).1
  have h3 : cellFlux face σ A (F - FI) = 0 := by rw [map_sub, h.2, hFI, sub_self]
  simp only [h3, Pi.zero_apply, zero_mul, sum_const_zero, sub_zero] at h1 h2
  have h4 : 1 * fluxNorm B face σ (F - FI) ^ 2 ≤ R * fluxNorm B face σ (F - FI) := by
    rw [one_mul, fluxNorm, formNorm_sq hBpos]
    nth_rewrite 1 [map_sub (localFlux face σ)]
    rw [LinearMap.BilinForm.sub_left]
    rw [fluxNorm] at h2
    linarith
  rw [← one_mul (fluxNorm B face σ (F - FI))]
  exact mul_le_of_mul_sq_le (formNorm_nonneg _) hR0 h4

/-- **Error of the pressure**, if every cell function is the divergence of a flux with energy norm
bounded by `1 / β`. -/
theorem mimetic_pressure_error {R β : ℝ} {F : Φ → ℝ} {p b : C → ℝ} (hR0 : 0 ≤ R) (hβ0 : 0 ≤ β)
    (hv : ∀ P, 0 < v P) (hpos : ∀ P x, 0 ≤ B P x x) (hsymm : ∀ P x x', B P x x' = B P x' x)
    (hR : ∀ G, |brokenForm B (localFlux face σ FI) (localFlux face σ G)
      - ∑ P, cellFlux face σ A G P * pI P + ∑ P, cellFlux face σ A (l * G) P| ≤
        R * fluxNorm B face σ G)
    (hβ : ∀ q : C → ℝ, ∃ G, (∀ P, cellFlux face σ A G P = v P * q P) ∧
      β * fluxNorm B face σ G ≤ √(∑ P, v P * q P ^ 2))
    (h : IsMimeticSolution B face σ A l b F p) (hFI : cellFlux face σ A FI = b) :
    β * √(∑ P, v P * (p P - pI P) ^ 2) ≤ 2 * R := by
  obtain ⟨G, hG, hGn⟩ := hβ fun P => p P - pI P
  set q := √(∑ P, v P * (p P - pI P) ^ 2) with hq
  have hBpos : ∀ x, 0 ≤ brokenForm B x x := fun x => by
    rw [brokenForm_apply]
    exact sum_nonneg fun P _ => hpos P _
  have hBsymm : (brokenForm B).IsSymm := ⟨fun x x' => by
    rw [brokenForm_apply, brokenForm_apply]
    exact sum_congr rfl fun P _ => hsymm P _ _⟩
  have h1 : q ^ 2 = ∑ P, cellFlux face σ A G P * p P - ∑ P, cellFlux face σ A G P * pI P := by
    rw [hq, Real.sq_sqrt (sum_nonneg fun P _ => mul_nonneg (hv P).le (sq_nonneg _)),
      ← sum_sub_distrib]
    exact sum_congr rfl fun P _ => by rw [hG]; ring
  have h2 := h.1 G
  have h3 := (abs_le.1 (hR G)).2
  have h4 : brokenForm B (localFlux face σ F) (localFlux face σ G)
      - brokenForm B (localFlux face σ FI) (localFlux face σ G) ≤ R * fluxNorm B face σ G := by
    rw [← LinearMap.BilinForm.sub_left, ← map_sub]
    refine (le_abs_self _).trans ((abs_le_formNorm_mul hBsymm hBpos _ _).trans ?_)
    exact mul_le_mul_of_nonneg_right (mimetic_flux_error hR0 hpos hR h hFI) (formNorm_nonneg _)
  refine mul_le_of_mul_sq_le (Real.sqrt_nonneg _) (by positivity) ?_
  calc β * q ^ 2 ≤ β * (2 * R * fluxNorm B face σ G) := by gcongr; linarith
    _ = 2 * R * (β * fluxNorm B face σ G) := by ring
    _ ≤ 2 * R * q := by gcongr

/-- **First order convergence**: `h` is the size of the mesh, `m` the number of faces of a cell, `ω`
the volume of the domain, `ρ` the shape of the cells, `s` and `s'` the stability constants of the
local products, `d` and `e` the constants of the two defects. Together with the two theorems above
this bounds the errors of flux and pressure. -/
theorem mimetic_rate {d e h m ρ s' ω : ℝ} (hs : 0 < s) (hs' : 0 ≤ s') (hv : ∀ P, 0 < v P)
    (hA : ∀ e, 0 ≤ A e) (hh : 0 ≤ h) (hd : 0 ≤ d) (he : 0 ≤ e) (hρ : 0 ≤ ρ)
    (hm : ∀ P, (Fintype.card (φ P) : ℝ) ≤ m) (hω : ∑ P, v P = ω)
    (hsymm : ∀ P x x', B P x x' = B P x' x) (hlow : ∀ P x, s * v P * ‖x‖ ^ 2 ≤ B P x x)
    (hup : ∀ P x, B P x x ≤ s' * v P * ‖x‖ ^ 2)
    (hcons : ∀ P y x, B P (cellNormal (K P) (n P) y) x =
      ⟪y, cellMoment (fun f => A (face P f)) (r P) x⟫)
    (hshape : ∀ P f, A (face P f) * h ≤ ρ * v P)
    (hflux : ∀ P f, |fluxDefect face σ K n y FI P f| ≤ d * h)
    (htrace : ∀ P f, |traceDefect face r y l pI P f| ≤ e * h ^ 2) (G : Φ → ℝ) :
    |brokenForm B (localFlux face σ FI) (localFlux face σ G) - ∑ P, cellFlux face σ A G P * pI P
      + ∑ P, cellFlux face σ A (l * G) P| ≤
        √(m * ω) * (√s' * d + ρ * e / √s) * h * fluxNorm B face σ G := by
  have hω0 : 0 ≤ ω := hω ▸ sum_nonneg fun P _ => (hv P).le
  rcases isEmpty_or_nonempty C with hC | ⟨⟨P₀⟩⟩
  · simp only [univ_eq_empty, sum_empty, brokenForm_apply, sub_zero, add_zero, abs_zero]
    have := formNorm_nonneg (B := brokenForm B) (localFlux face σ G)
    rw [fluxNorm]
    positivity
  have hm0 : 0 ≤ m := (Nat.cast_nonneg _).trans (hm P₀)
  have h1 : formNorm (brokenForm B) (fluxDefect face σ K n y FI) ≤ √(m * ω) * √s' * d * h := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [brokenForm_apply, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
      Real.sq_sqrt hs', ← hω]
    calc ∑ P, B P (fluxDefect face σ K n y FI P) (fluxDefect face σ K n y FI P)
        ≤ ∑ P, s' * v P * (m * (d * h) ^ 2) := by
          refine sum_le_sum fun P _ => (hup P _).trans ?_
          have := (hv P).le
          gcongr
          rw [EuclideanSpace.norm_sq_eq]
          calc ∑ f, ‖fluxDefect face σ K n y FI P f‖ ^ 2 ≤ ∑ _f : φ P, (d * h) ^ 2 := by
                gcongr with f
                exact hflux P f
            _ = Fintype.card (φ P) * (d * h) ^ 2 := by simp
            _ ≤ _ := by gcongr; exact hm P
      _ = m * (∑ P, v P) * s' * d ^ 2 * h ^ 2 := by
          rw [← sum_mul, ← mul_sum]
          ring
  have h2 : ∑ P, ∑ f, (A (face P f) * traceDefect face r y l pI P f) ^ 2 / (s * v P) ≤
      (√(m * ω) * (ρ * e / √s) * h) ^ 2 := by
    rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hs.le, ← hω]
    calc ∑ P, ∑ f, (A (face P f) * traceDefect face r y l pI P f) ^ 2 / (s * v P)
        ≤ ∑ P, m * ((ρ * v P * (e * h)) ^ 2 / (s * v P)) := by
          refine sum_le_sum fun P _ => ?_
          have hsv := mul_pos hs (hv P)
          calc ∑ f, (A (face P f) * traceDefect face r y l pI P f) ^ 2 / (s * v P)
              ≤ ∑ _f : φ P, (ρ * v P * (e * h)) ^ 2 / (s * v P) := by
                refine sum_le_sum fun f _ => ?_
                gcongr ?_ / _
                refine sq_le_sq' ?_ ?_ <;> [skip; skip]
                all_goals
                  have h3 : |A (face P f) * traceDefect face r y l pI P f| ≤ ρ * v P * (e * h) := by
                    rw [abs_mul, abs_of_nonneg (hA _)]
                    calc A (face P f) * |traceDefect face r y l pI P f|
                        ≤ A (face P f) * (e * h ^ 2) :=
                          mul_le_mul_of_nonneg_left (htrace P f) (hA _)
                      _ = A (face P f) * h * (e * h) := by ring
                      _ ≤ _ := mul_le_mul_of_nonneg_right (hshape P f) (by positivity)
                  have h4 := abs_le.1 h3
                  linarith [h4.1, h4.2]
            _ = Fintype.card (φ P) * ((ρ * v P * (e * h)) ^ 2 / (s * v P)) := by simp
            _ ≤ _ := by gcongr; exact hm P
      _ = m * (∑ P, v P) * ((ρ * e) ^ 2 / s) * h ^ 2 := by
          rw [mul_sum, sum_mul, sum_mul]
          refine sum_congr rfl fun P _ => ?_
          have := (hv P).ne'
          field_simp
  refine (abs_mimetic_residual_le hs hv hsymm hlow hcons h1 (by positivity) h2 G).trans
    (le_of_eq ?_)
  ring

/-! ### The defects of a smooth solution -/

section Smooth

variable [CompleteSpace X] [MeasurableSpace X] {T : Set X} {u : X → ℝ} {g : X → X} {x₀ : X}
  {L h : ℝ}

omit [MeasurableSpace X] in
/-- Taylor's formula on a set that is star-shaped with respect to `x₀`. -/
theorem abs_sub_sub_inner_le (hT : StarConvex ℝ x₀ T)
    (hu : ∀ x ∈ T, HasGradientAt u (g x) x) (hL : ∀ x ∈ T, ‖g x - g x₀‖ ≤ L * ‖x - x₀‖) {x : X}
    (hx : x ∈ T) : |u x - u x₀ - ⟪g x₀, x - x₀⟫| ≤ L / 2 * ‖x - x₀‖ ^ 2 := by
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, x₀ + t • (x - x₀) ∈ T := fun t ht =>
    hT.add_smul_sub_mem hx ht.1 ht.2
  have h1 := norm_sub_sub_smul_deriv_le (g := fun t : ℝ => u (x₀ + t • (x - x₀)))
    (g' := fun t => ⟪g (x₀ + t • (x - x₀)), x - x₀⟫) (L := L * ‖x - x₀‖ ^ 2) zero_le_one
    (fun t ht => ?_) (fun t ht => ?_)
  · simpa [div_mul_eq_mul_div] using h1
  · have h2 : HasDerivAt (fun t : ℝ => x₀ + t • (x - x₀)) (x - x₀) t := by
      simpa using ((hasDerivAt_id t).smul_const (x - x₀)).const_add x₀
    exact (hu _ (hmem t ht)).hasFDerivAt.comp_hasDerivAt t h2
  · rw [zero_smul, add_zero, ← inner_sub_left]
    refine (norm_inner_le_norm _ _).trans ?_
    calc ‖g (x₀ + t • (x - x₀)) - g x₀‖ * ‖x - x₀‖
        ≤ L * ‖x₀ + t • (x - x₀) - x₀‖ * ‖x - x₀‖ := by gcongr; exact hL _ (hmem t ht)
      _ = _ := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
          ring

/-- **The defect of the traces**: `ν` is the uniform probability on the cell, with mean `x₀`, and
`μ` the one on a face, with mean `x₁`. -/
theorem abs_trace_consistency_le {μ ν : Measure X} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {x₁ : X} (hT : StarConvex ℝ x₀ T)
    (hu : ∀ x ∈ T, HasGradientAt u (g x) x) (hL : ∀ x ∈ T, ‖g x - g x₀‖ ≤ L * ‖x - x₀‖)
    (hL0 : 0 ≤ L) (hh : ∀ x ∈ T, ‖x - x₀‖ ≤ h) (hμ : ∀ᵐ x ∂μ, x ∈ T) (hν : ∀ᵐ x ∂ν, x ∈ T)
    (hμi : Integrable (fun x => x) μ) (hνi : Integrable (fun x => x) ν) (huμ : Integrable u μ)
    (huν : Integrable u ν) (hμ1 : ∫ x, x ∂μ = x₁) (hν1 : ∫ x, x ∂ν = x₀) :
    |∫ x, u x ∂μ - ∫ x, u x ∂ν - ⟪g x₀, x₁ - x₀⟫| ≤ L * h ^ 2 := by
  have key : ∀ (m : Measure X) [IsProbabilityMeasure m] (z : X), (∀ᵐ x ∂m, x ∈ T) →
      Integrable (fun x => x) m → Integrable u m → ∫ x, x ∂m = z →
        |∫ x, u x ∂m - u x₀ - ⟪g x₀, z - x₀⟫| ≤ L / 2 * h ^ 2 := by
    intro m _ z hm hi hui hz
    have hin : Integrable (fun x => ⟪g x₀, x - x₀⟫) m :=
      (hi.sub (integrable_const x₀)).const_inner (g x₀)
    have h0 : ∫ x, (x - x₀) ∂m = z - x₀ := by
      rw [integral_sub hi (integrable_const x₀), hz]
      simp
    have hin' : ∫ x, ⟪g x₀, x - x₀⟫ ∂m = ⟪g x₀, z - x₀⟫ := by
      rw [← h0]
      exact integral_inner (hi.sub (integrable_const x₀)) (g x₀)
    have h1 : ∫ x, u x ∂m - u x₀ - ⟪g x₀, z - x₀⟫ =
        ∫ x, (u x - u x₀ - ⟪g x₀, x - x₀⟫) ∂m := by
      rw [integral_sub (f := fun x => u x - u x₀) (hui.sub (integrable_const _)) hin,
        integral_sub hui (integrable_const _), hin']
      simp
    rw [h1]
    have h2 := norm_integral_le_of_norm_le_const (μ := m) (C := L / 2 * h ^ 2)
      (f := fun x => u x - u x₀ - ⟪g x₀, x - x₀⟫) <| by
        filter_upwards [hm] with x hx
        refine (abs_sub_sub_inner_le hT hu hL hx).trans ?_
        gcongr
        exact hh x hx
    simpa using h2
  have h1 := key μ x₁ hμ hμi huμ hμ1
  have h2 := key ν x₀ hν hνi huν hν1
  rw [sub_self, inner_zero_right, sub_zero] at h2
  have h3 := abs_le.1 h1
  have h4 := abs_le.1 h2
  exact abs_le.2 ⟨by linarith [h3.1, h4.2], by linarith [h3.2, h4.1]⟩

omit [CompleteSpace X] in
/-- **The defect of the flux** `q = K ∇u` on a face with unit normal `n` and uniform probability
`μ`. -/
theorem abs_flux_consistency_le {μ : Measure X} [IsProbabilityMeasure μ]
    {q : X → X} {M : ℝ} {n : X} (hn : ‖n‖ ≤ 1) (hM : ∀ x ∈ T, ‖q x - q x₀‖ ≤ M * ‖x - x₀‖)
    (hM0 : 0 ≤ M) (hh : ∀ x ∈ T, ‖x - x₀‖ ≤ h) (hμ : ∀ᵐ x ∂μ, x ∈ T) (hq : Integrable q μ) :
    |-(∫ x, ⟪n, q x⟫ ∂μ) + ⟪n, q x₀⟫| ≤ M * h := by
  have h1 : -(∫ x, ⟪n, q x⟫ ∂μ) + ⟪n, q x₀⟫ = -∫ x, ⟪n, q x - q x₀⟫ ∂μ := by
    simp only [inner_sub_right]
    rw [integral_sub (hq.const_inner n) (integrable_const _)]
    simp only [integral_const, probReal_univ, one_smul]
    ring
  rw [h1, abs_neg]
  have h2 := norm_integral_le_of_norm_le_const (μ := μ) (C := M * h)
    (f := fun x => ⟪n, q x - q x₀⟫) <| by
      filter_upwards [hμ] with x hx
      refine (norm_inner_le_norm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hn).trans ?_)
      refine (hM x hx).trans ?_
      gcongr
      exact hh x hx
  simpa using h2

end Smooth

end NumericalAnalysis
