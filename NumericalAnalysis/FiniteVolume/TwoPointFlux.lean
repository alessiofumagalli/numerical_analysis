/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import Mathlib

/-!
# Two-point flux approximation

Finite volumes for `-div (a ∇u) = f` in any dimension with Dirichlet conditions, on a mesh with a
finite set `V` of cells and a finite set `B` of boundary faces; `cell b` is the cell of the face
`b`. `τ K L` is the transmissibility of the face between `K` and `L`, zero if they are not
neighbours, and `τb b` the one of a boundary face.

## Main results

* `sum_tpfa_mul`: discrete integration by parts.
* `nonneg_of_tpfa_nonneg`: maximum principle, if every cell is connected to the boundary.
* `existsUnique_tpfa`: well-posedness.
* `tpfaEnergy_le`, `tpfaEnergy_le_of_consistent`: the energy of the error is at most `R² ∑ m d`,
  where `R` bounds the consistency error of the fluxes and `∑ m d` is `d |Ω|` on an admissible mesh.
-/

@[expose] public section

open Finset

namespace NumericalAnalysis

variable {V B : Type*} [Fintype V] [Fintype B] [DecidableEq V]

/-- Balance of the outward fluxes of the cell `K`, with zero boundary values. -/
def tpfa (τ : V → V → ℝ) (τb : B → ℝ) (cell : B → V) (u : V → ℝ) (K : V) : ℝ :=
  ∑ L, τ K L * (u K - u L) + ∑ b with cell b = K, τb b * u K

/-- The square of the discrete energy norm. -/
noncomputable def tpfaEnergy (τ : V → V → ℝ) (τb : B → ℝ) (cell : B → V) (u : V → ℝ) : ℝ :=
  (∑ K, ∑ L, τ K L * (u K - u L) ^ 2) / 2 + ∑ b, τb b * u (cell b) ^ 2

variable {τ : V → V → ℝ} {τb : B → ℝ} {cell : B → V}

/-- Summation by parts of a family of antisymmetric fluxes `q` on the faces. -/
theorem sum_mul_flux {q : V → V → ℝ} (hq : ∀ K L, q K L = -q L K) (qb : B → ℝ) (v : V → ℝ) :
    ∑ K, (∑ L, q K L + ∑ b with cell b = K, qb b) * v K =
      (∑ K, ∑ L, q K L * (v K - v L)) / 2 + ∑ b, qb b * v (cell b) := by
  have h1 : ∑ K, ∑ L, q K L * v L = -∑ K, ∑ L, q K L * v K := by
    rw [sum_comm]
    simp only [← sum_neg_distrib]
    exact sum_congr rfl fun K _ => sum_congr rfl fun L _ => by rw [hq L K]; ring
  have h2 : ∑ K, (∑ b with cell b = K, qb b) * v K = ∑ b, qb b * v (cell b) := by
    rw [← sum_fiberwise univ cell]
    refine sum_congr rfl fun K _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun b hb => by rw [(mem_filter.mp hb).2]
  simp only [add_mul, sum_add_distrib]
  rw [h2]
  simp only [sum_mul, mul_sub, sum_sub_distrib, h1]
  ring

/-- **Discrete integration by parts.** -/
theorem sum_tpfa_mul (hτ : ∀ K L, τ K L = τ L K) (u v : V → ℝ) :
    ∑ K, tpfa τ τb cell u K * v K =
      (∑ K, ∑ L, τ K L * (u K - u L) * (v K - v L)) / 2 +
        ∑ b, τb b * u (cell b) * v (cell b) := by
  rw [← sum_mul_flux (q := fun K L => τ K L * (u K - u L)) (fun K L => by rw [hτ K L]; ring)
    (fun b => τb b * u (cell b)) v]
  refine sum_congr rfl fun K _ => ?_
  rw [tpfa]
  congr 2
  exact sum_congr rfl fun b hb => by rw [(mem_filter.mp hb).2]

/-- The energy is the quadratic form of the scheme. -/
theorem sum_tpfa_mul_self (hτ : ∀ K L, τ K L = τ L K) (u : V → ℝ) :
    ∑ K, tpfa τ τb cell u K * u K = tpfaEnergy τ τb cell u := by
  rw [sum_tpfa_mul hτ, tpfaEnergy]
  congr 2
  · exact sum_congr rfl fun K _ => sum_congr rfl fun L _ => by ring
  · exact funext fun b => by ring

/-- **Maximum principle**: a nonnegative source gives a nonnegative solution, if from every cell a
path of faces with positive transmissibility leads to the boundary. -/
theorem nonneg_of_tpfa_nonneg (h0 : ∀ K L, 0 ≤ τ K L) (hb0 : ∀ b, 0 ≤ τb b)
    (hconn : ∀ K, ∃ b, 0 < τb b ∧ Relation.ReflTransGen (fun K L => 0 < τ K L) K (cell b))
    {u : V → ℝ} (hu : ∀ K, 0 ≤ tpfa τ τb cell u K) (K : V) : 0 ≤ u K := by
  have : Nonempty V := ⟨K⟩
  obtain ⟨P, hP⟩ := Finite.exists_min u
  refine le_trans ?_ (hP K)
  by_contra! hneg
  -- in a cell with the minimum all the fluxes vanish
  have key : ∀ Q, u Q = u P → (∀ L, 0 < τ Q L → u L = u P) ∧ ∀ b, cell b = Q → ¬ 0 < τb b := by
    intro Q hQ
    have h1 : ∀ L, τ Q L * (u Q - u L) ≤ 0 := fun L =>
      mul_nonpos_of_nonneg_of_nonpos (h0 Q L) (by rw [hQ]; linarith [hP L])
    have h2 : ∀ b, τb b * u Q ≤ 0 := fun b =>
      mul_nonpos_of_nonneg_of_nonpos (hb0 b) (by rw [hQ]; exact hneg.le)
    have h3 := hu Q
    rw [tpfa] at h3
    have h4 := sum_nonpos fun L (_ : L ∈ univ) => h1 L
    have h5 := sum_nonpos fun b (_ : b ∈ univ.filter fun b => cell b = Q) => h2 b
    have h6 := (sum_eq_zero_iff_of_nonpos fun L _ => h1 L).mp (by linarith)
    have h7 := (sum_eq_zero_iff_of_nonpos fun b _ => h2 b).mp (by linarith)
    refine ⟨fun L hL => ?_, fun b hb hpos => ?_⟩
    · have := (mul_eq_zero.mp (h6 L (mem_univ _))).resolve_left hL.ne'
      linarith
    · have := (mul_eq_zero.mp (h7 b (by simp [hb]))).resolve_left hpos.ne'
      linarith
  obtain ⟨b, hb, hpath⟩ := hconn P
  have hend : ∀ Q, Relation.ReflTransGen (fun K L => 0 < τ K L) P Q → u Q = u P := fun Q h => by
    induction h with
    | refl => rfl
    | tail _ h ih => exact (key _ ih).1 _ h
  exact (key _ (hend _ hpath)).2 b rfl hb

/-- **Existence and uniqueness** of the discrete solution. -/
theorem existsUnique_tpfa (h0 : ∀ K L, 0 ≤ τ K L) (hb0 : ∀ b, 0 ≤ τb b)
    (hconn : ∀ K, ∃ b, 0 < τb b ∧ Relation.ReflTransGen (fun K L => 0 < τ K L) K (cell b))
    (F : V → ℝ) : ∃! u : V → ℝ, ∀ K, tpfa τ τb cell u K = F K := by
  let A : (V → ℝ) →ₗ[ℝ] (V → ℝ) :=
    { toFun := tpfa τ τb cell
      map_add' u v := by
        ext K
        simp only [tpfa, Pi.add_apply, mul_add, sum_add_distrib, add_sub_add_comm]
        ring
      map_smul' c u := by
        ext K
        simp only [tpfa, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, mul_sum]
        congr 1 <;> exact sum_congr rfl fun _ _ => by ring }
  have hinj : Function.Injective A := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    have h1 := nonneg_of_tpfa_nonneg h0 hb0 hconn (u := u) fun K => (congrFun hu K).ge
    have h2 := nonneg_of_tpfa_nonneg h0 hb0 hconn (u := -u) fun K =>
      (congrFun ((map_neg A u).trans (by rw [hu, neg_zero])) K).ge
    ext K
    exact le_antisymm (neg_nonneg.mp (h2 K)) (h1 K)
  obtain ⟨u, hu⟩ := LinearMap.injective_iff_surjective.mp hinj F
  exact ⟨u, congrFun hu, fun v hv => hinj ((funext hv).trans hu.symm)⟩

/-- **Error estimate.** The error `e` satisfies the scheme with fluxes `τ K L * ρ K L` on the right:
`ρ` is the consistency error, measured as a difference of values. -/
theorem tpfaEnergy_le (hτ : ∀ K L, τ K L = τ L K) (h0 : ∀ K L, 0 ≤ τ K L) (hb0 : ∀ b, 0 ≤ τb b)
    {ρ : V → V → ℝ} (hρ : ∀ K L, ρ K L = -ρ L K) {ρb : B → ℝ} {e : V → ℝ}
    (he : ∀ K, tpfa τ τb cell e K = ∑ L, τ K L * ρ K L + ∑ b with cell b = K, τb b * ρb b) :
    tpfaEnergy τ τb cell e ≤ (∑ K, ∑ L, τ K L * ρ K L ^ 2) / 2 + ∑ b, τb b * ρb b ^ 2 := by
  have h1 : tpfaEnergy τ τb cell e =
      (∑ K, ∑ L, τ K L * ρ K L * (e K - e L)) / 2 + ∑ b, τb b * ρb b * e (cell b) := by
    rw [← sum_tpfa_mul_self hτ, ← sum_mul_flux (fun K L => by rw [hτ K L, hρ K L]; ring)]
    exact sum_congr rfl fun K _ => by rw [he]
  have h2 : ∑ K, ∑ L, τ K L * ρ K L * (e K - e L) ≤
      (∑ K, ∑ L, τ K L * ρ K L ^ 2 + ∑ K, ∑ L, τ K L * (e K - e L) ^ 2) / 2 := by
    simp only [← sum_add_distrib, sum_div]
    refine sum_le_sum fun K _ => sum_le_sum fun L _ => ?_
    nlinarith [mul_nonneg (h0 K L) (sq_nonneg (ρ K L - (e K - e L)))]
  have h3 : ∑ b, τb b * ρb b * e (cell b) ≤
      (∑ b, τb b * ρb b ^ 2 + ∑ b, τb b * e (cell b) ^ 2) / 2 := by
    rw [← sum_add_distrib, sum_div]
    refine sum_le_sum fun b _ => ?_
    nlinarith [mul_nonneg (hb0 b) (sq_nonneg (ρb b - e (cell b)))]
  have h4 : tpfaEnergy τ τb cell e =
      (∑ K, ∑ L, τ K L * (e K - e L) ^ 2) / 2 + ∑ b, τb b * e (cell b) ^ 2 := rfl
  linarith

/-- **Convergence of order one** in the energy norm. `u` are the values of the exact solution at the
centres and `U` the discrete solution. The exact fluxes `q` satisfy the balance in each cell; `m` is
the measure of a face, `d` the distance of the centres on its two sides, `τ = m / d`, and the
consistency error of the fluxes is at most `R` per unit of measure. `g` is the boundary datum. -/
theorem tpfaEnergy_le_of_consistent {m d q : V → V → ℝ} {mb db qb g : B → ℝ} {u U F : V → ℝ} {R : ℝ}
    (hm : ∀ K L, 0 ≤ m K L) (hmb : ∀ b, 0 ≤ mb b) (hms : ∀ K L, m K L = m L K)
    (hd : ∀ K L, 0 < d K L) (hdb : ∀ b, 0 < db b) (hds : ∀ K L, d K L = d L K)
    (hq : ∀ K L, q K L = -q L K)
    (hbal : ∀ K, ∑ L, q K L + ∑ b with cell b = K, qb b = F K)
    (hR : ∀ K L, |m K L / d K L * (u K - u L) - q K L| ≤ R * m K L)
    (hRb : ∀ b, |mb b / db b * (u (cell b) - g b) - qb b| ≤ R * mb b)
    (hU : ∀ K, ∑ L, m K L / d K L * (U K - U L) +
      ∑ b with cell b = K, mb b / db b * (U K - g b) = F K) :
    tpfaEnergy (fun K L => m K L / d K L) (fun b => mb b / db b) cell (fun K => u K - U K) ≤
      R ^ 2 * ((∑ K, ∑ L, m K L * d K L) / 2 + ∑ b, mb b * db b) := by
  -- the consistency error of a face, zero if its measure is zero
  let ρ : V → V → ℝ := fun K L => d K L / m K L * (m K L / d K L * (u K - u L) - q K L)
  let ρb : B → ℝ := fun b => db b / mb b * (mb b / db b * (u (cell b) - g b) - qb b)
  have hsq : ∀ {μ δ r : ℝ}, 0 ≤ μ → 0 < δ → |r| ≤ R * μ →
      μ / δ * (δ / μ * r) = r ∧ μ / δ * (δ / μ * r) ^ 2 ≤ R ^ 2 * (μ * δ) := by
    intro μ δ r hμ hδ hr
    rcases hμ.eq_or_lt with rfl | hμ
    · rw [mul_zero] at hr
      simp [abs_nonpos_iff.mp hr]
    · have h1 : r ^ 2 ≤ (R * μ) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hr 2
      refine ⟨by field_simp, ?_⟩
      calc _ = δ / μ * r ^ 2 := by field_simp
        _ ≤ δ / μ * (R * μ) ^ 2 := by gcongr
        _ = _ := by field_simp
  have h1 := tpfaEnergy_le (cell := cell) (τ := fun K L => m K L / d K L)
    (τb := fun b => mb b / db b) (e := fun K => u K - U K) (ρ := ρ) (ρb := ρb)
    (fun K L => by rw [hms K L, hds K L]) (fun K L => div_nonneg (hm K L) (hd K L).le)
    (fun b => div_nonneg (hmb b) (hdb b).le)
    (fun K L => by simp only [ρ]; rw [hms K L, hds K L, hq K L]; ring) (fun K => by
      simp only [ρ, ρb, fun L => (hsq (hm K L) (hd K L) (hR K L)).1,
        fun b => (hsq (hmb b) (hdb b) (hRb b)).1, tpfa]
      have h2 := (hU K).trans (hbal K).symm
      have h3 : ∑ b with cell b = K, mb b / db b * (u (cell b) - g b) =
          ∑ b with cell b = K, mb b / db b * (u K - g b) :=
        sum_congr rfl fun b hb => by rw [(mem_filter.mp hb).2]
      simp only [sum_sub_distrib, h3]
      simp only [mul_sub, sum_sub_distrib] at h2 ⊢
      linarith)
  refine h1.trans ?_
  have h4 : ∑ K, ∑ L, m K L / d K L * ρ K L ^ 2 ≤ R ^ 2 * ∑ K, ∑ L, m K L * d K L := by
    simp only [mul_sum]
    exact sum_le_sum fun K _ => sum_le_sum fun L _ => (hsq (hm K L) (hd K L) (hR K L)).2
  have h5 : ∑ b, mb b / db b * ρb b ^ 2 ≤ R ^ 2 * ∑ b, mb b * db b := by
    rw [mul_sum]
    exact sum_le_sum fun b _ => (hsq (hmb b) (hdb b) (hRb b)).2
  linarith

end NumericalAnalysis
