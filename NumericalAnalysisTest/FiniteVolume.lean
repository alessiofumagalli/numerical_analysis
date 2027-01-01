/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.FiniteVolume.Monotone
public import NumericalAnalysis.FiniteVolume.TwoPointFlux

/-!
# Finite volumes with numbers

Diffusion on two and three cells, transport on a ring of cells.
-/

@[expose] public section

open Finset

namespace NumericalAnalysis.Test

/-! ### Two-point fluxes -/

/-- Transmissibilities of the interval `(0, 1)` with two equal cells. -/
def twoCells : Fin 2 → Fin 2 → ℝ := ![![0, 2], ![2, 0]]

/-- Transmissibilities of a row of three cells. -/
def threeCells : Fin 3 → Fin 3 → ℝ := ![![0, 1, 0], ![1, 0, 1], ![0, 1, 0]]

theorem tpfa_twoCells (u : Fin 2 → ℝ) :
    tpfa twoCells (fun _ : Fin 2 => 4) id u 0 = 6 * u 0 - 2 * u 1 ∧
    tpfa twoCells (fun _ : Fin 2 => 4) id u 1 = 6 * u 1 - 2 * u 0 := by
  constructor <;> simp [tpfa, twoCells, filter_eq', Fin.sum_univ_two] <;> ring

theorem tpfa_threeCells (u : Fin 3 → ℝ) :
    tpfa threeCells (fun _ : Unit => 1) (fun _ => 0) u = ![2 * u 0 - u 1, 2 * u 1 - u 0 - u 2,
      u 2 - u 1] := by
  ext K
  fin_cases K <;> simp [tpfa, threeCells, Fin.sum_univ_three] <;> ring

/-- The energy is the product of the scheme with the solution, here with numbers. -/
theorem tpfaEnergy_twoCells (u : Fin 2 → ℝ) : tpfaEnergy twoCells (fun _ : Fin 2 => 4) id u =
    2 * (u 0 - u 1) ^ 2 + 4 * u 0 ^ 2 + 4 * u 1 ^ 2 := by
  simp [tpfaEnergy, twoCells, Fin.sum_univ_two]
  ring

theorem tpfaEnergy_threeCells : tpfaEnergy threeCells (fun _ : Unit => 1) (fun _ => 0)
    ![3, 5, 6] = 3 * 1 + 5 * 1 + 6 * 1 := by
  rw [← sum_tpfa_mul_self (fun K L => by fin_cases K <;> fin_cases L <;> rfl), tpfa_threeCells,
    Fin.sum_univ_three]
  norm_num

/-- **Two cells, with a constant source**: the only solution is `1 / 8` in both cells. -/
theorem tpfa_twoCells_iff (u : Fin 2 → ℝ) :
    (∀ K, tpfa twoCells (fun _ : Fin 2 => 4) id u K = 1 / 2) ↔ u = fun _ => 1 / 8 := by
  have h8 : ∀ K, tpfa twoCells (fun _ : Fin 2 => 4) id (fun _ => 1 / 8) K = 1 / 2 := fun K => by
    fin_cases K
    · exact (tpfa_twoCells _).1.trans (by norm_num)
    · exact (tpfa_twoCells _).2.trans (by norm_num)
  refine ⟨fun h => ?_, fun h => h ▸ h8⟩
  refine (existsUnique_tpfa (fun K L => ?_) (fun _ => by norm_num)
    (fun K => ⟨K, by norm_num, .refl⟩) fun _ => 1 / 2).unique h h8
  fin_cases K <;> fin_cases L <;> norm_num [twoCells]

/-- **Three cells, with the boundary only on the first one**: the source goes out from there. -/
theorem tpfa_threeCells_unique {u : Fin 3 → ℝ}
    (h : ∀ K, tpfa threeCells (fun _ : Unit => 1) (fun _ => 0) u K = 1) : u = ![3, 5, 6] := by
  have h10 : 0 < threeCells 1 0 := by norm_num [threeCells]
  have h21 : 0 < threeCells 2 1 := by norm_num [threeCells]
  refine (existsUnique_tpfa (fun K L => ?_) (fun _ => zero_le_one) (fun K => ⟨(), one_pos, ?_⟩)
    fun _ => 1).unique h fun K => ?_
  · fin_cases K <;> fin_cases L <;> norm_num [threeCells]
  · fin_cases K
    exacts [.refl, .single h10,
      (Relation.ReflTransGen.single (r := fun K L => 0 < threeCells K L) h21).tail h10]
  · rw [tpfa_threeCells]
    fin_cases K <;> norm_num

/-- **Without a boundary the solution is not unique**: every constant has zero fluxes. -/
theorem tpfa_no_boundary (c : ℝ) (K : Fin 3) :
    tpfa threeCells (fun _ : Empty => 1) (fun b => b.elim) (fun _ => c) K = 0 := by
  simp [tpfa]

/-- **The error for a parabola on two cells**: the solution of `-u'' = 1` has the value `3 / 32` at
the two centres and the scheme gives `1 / 8`; the error of the fluxes is `1 / 8`, and the energy of
the error is `1 / 128`, half of its bound. -/
theorem tpfa_parabola : tpfaEnergy (fun K L => twoCells K L / 2 / (1 / 2))
      (fun _ : Fin 2 => (1 : ℝ) / (1 / 4)) id (fun _ => 3 / 32 - 1 / 8) ≤ 1 / 64 ∧
    tpfaEnergy twoCells (fun _ : Fin 2 => 4) id (fun _ => 3 / 32 - 1 / 8) = 1 / 128 := by
  constructor
  · refine (tpfaEnergy_le_of_consistent (m := fun K L => twoCells K L / 2) (d := fun _ _ => 1 / 2)
      (q := fun _ _ => 0) (mb := fun _ => 1) (db := fun _ => 1 / 4) (qb := fun _ => 1 / 2)
      (g := fun _ => 0) (u := fun _ => 3 / 32) (U := fun _ => 1 / 8) (F := fun _ => 1 / 2)
      (R := 1 / 8) (cell := id) (fun K L => ?_) (fun _ => zero_le_one) (fun K L => ?_)
      (fun _ _ => by norm_num) (fun _ => by norm_num) (fun _ _ => rfl) (fun _ _ => by norm_num)
      (fun K => ?_) (fun K L => ?_) (fun _ => by norm_num [abs_le]) fun K => ?_).trans_eq ?_
    · fin_cases K <;> fin_cases L <;> norm_num [twoCells]
    · fin_cases K <;> fin_cases L <;> norm_num [twoCells]
    · fin_cases K <;> norm_num [filter_eq']
    · fin_cases K <;> fin_cases L <;> norm_num [twoCells]
    · fin_cases K <;> norm_num [filter_eq']
    · norm_num [Fin.sum_univ_two, twoCells]
  · rw [tpfaEnergy_twoCells]
    norm_num

/-- **The scheme is exact for a line**, on two cells of different size `1 / 4` and `3 / 4`: every
solution has the exact values `1 / 8` and `5 / 8`. -/
theorem tpfa_line {U : Fin 2 → ℝ} (h0 : 2 * (U 0 - U 1) + 8 * U 0 = 0)
    (h1 : 2 * (U 1 - U 0) + 8 / 3 * (U 1 - 1) = 0) : U 0 = 1 / 8 ∧ U 1 = 5 / 8 := by
  have h := tpfaEnergy_le_of_consistent (m := ![![0, 1], ![1, 0]]) (d := fun _ _ => 1 / 2)
      (q := ![![0, -1], ![1, 0]]) (mb := fun _ => 1) (db := ![1 / 8, 3 / 8]) (qb := ![1, -1])
      (g := ![0, 1]) (u := ![1 / 8, 5 / 8]) (U := U) (F := fun _ => 0)
      (R := 0) (cell := id) (fun K L => ?_) (fun _ => zero_le_one) (fun K L => ?_)
      (fun _ _ => by norm_num) (fun b => ?_) (fun _ _ => rfl) (fun K L => ?_)
      (fun K => ?_) (fun K L => ?_) (fun b => ?_) fun K => ?_
  · norm_num [tpfaEnergy, Fin.sum_univ_two] at h
    constructor <;> nlinarith [sq_nonneg (1 / 8 - U 0 - (5 / 8 - U 1)), sq_nonneg (1 / 8 - U 0),
      sq_nonneg (5 / 8 - U 1)]
  · fin_cases K <;> fin_cases L <;> norm_num
  · fin_cases K <;> fin_cases L <;> norm_num
  · fin_cases b <;> norm_num
  · fin_cases K <;> fin_cases L <;> norm_num
  · fin_cases K <;> norm_num [filter_eq']
  · fin_cases K <;> fin_cases L <;> norm_num
  · fin_cases b <;> norm_num
  · fin_cases K <;> norm_num [filter_eq'] <;> linarith

/-! ### Monotone fluxes on a ring -/

/-- A flow with intensity one around a ring of three cells. -/
def ring3 (K L : Fin 3) : ℝ := if L = K + 1 then 1 else 0

theorem ring3_nonneg (K L : Fin 3) : 0 ≤ ring3 K L := by
  unfold ring3
  split_ifs <;> simp

theorem sum_ring3 (K : Fin 3) (f : Fin 3 → ℝ) : ∑ L, ring3 K L * f L = f (K + 1) := by
  simp [ring3]

theorem sum_ring3' (K : Fin 3) (f : Fin 3 → ℝ) : ∑ L, ring3 L K * f L = f (K - 1) := by
  simp [ring3, ← sub_eq_iff_eq_add]

theorem ring3_div (K : Fin 3) : ∑ L, (ring3 K L - ring3 L K) = 0 := by
  have h1 := sum_ring3 K 1
  have h2 := sum_ring3' K 1
  simp only [Pi.one_apply, mul_one] at h1 h2
  rw [sum_sub_distrib, h1, h2, sub_self]

/-- The upwind flux. -/
theorem upwindFlux : IsMonotoneFlux (fun K L a b => ring3 K L * a - ring3 L K * b)
    fun K L => ring3 K L * 1 + ring3 L K * 0 :=
  isMonotoneFlux_of_flow (f := fun a _ => a) ring3_nonneg ring3_div (fun _ => monotone_id)
    (fun _ => antitone_const) (fun _ _ _ _ => by simp) fun _ _ _ _ => by simp

/-- The flux of the heat equation is monotone too. -/
theorem heatFlux : IsMonotoneFlux
    (fun K L a b => ring3 K L * (a - b) - ring3 L K * (b - a))
    fun K L => ring3 K L * 1 + ring3 L K * 1 :=
  isMonotoneFlux_of_flow (f := fun a b => a - b) ring3_nonneg ring3_div
    (fun _ _ _ h => sub_le_sub_right h _) (fun _ _ _ h => sub_le_sub_left h _)
    (fun _ _ _ _ => by simp) fun _ _ _ _ => by simp

/-- **A flow with the wrong sign is not monotone**: the downwind flux. -/
theorem not_monotone_downwind (Λ : Fin 3 → Fin 3 → ℝ) :
    ¬ IsMonotoneFlux (fun K L a b => ring3 K L * b - ring3 L K * a) Λ := fun h => by
  have h1 := h.anti 0 1 0 zero_le_one
  norm_num [ring3] at h1

/-- One step of the upwind scheme. -/
theorem fvStep_upwind (k : ℝ) (u : Fin 3 → ℝ) (K : Fin 3) :
    fvStep (fun _ => 1) k (fun K L a b => ring3 K L * a - ring3 L K * b) u K =
      u K - k * (u K - u (K - 1)) := by
  rw [fvStep, div_one, sum_sub_distrib, sum_ring3 K fun _ => u K, sum_ring3']

theorem ring3_cfl {k : ℝ} (hk : k ≤ 1) (K : Fin 3) :
    k * ∑ L, (ring3 K L * 1 + ring3 L K * 0) ≤ 1 := by
  fin_cases K <;> simpa [ring3, Fin.sum_univ_three] using hk

theorem ring3_cfl_heat {k : ℝ} (hk : k ≤ 1 / 2) (K : Fin 3) :
    k * ∑ L, (ring3 K L * 1 + ring3 L K * 1) ≤ 1 := by
  fin_cases K <;> norm_num [ring3, Fin.sum_univ_three] <;> linarith

/-- **The values remain between the bounds of the datum** for the upwind scheme and for the heat
equation, up to the limits of the time step. -/
theorem fvStep_bounds {u : Fin 3 → ℝ} (hu : ∀ K, u K ∈ Set.Icc 0 1) (K : Fin 3) :
    u K - (u K - u (K - 1)) ∈ Set.Icc (0 : ℝ) 1 := by
  have h := upwindFlux.fvStep_mem_Icc (fun _ => one_pos) zero_le_one (ring3_cfl le_rfl) hu K
  rwa [fvStep_upwind, one_mul] at h

theorem fvStep_heat_bounds {u : Fin 3 → ℝ} (hu : ∀ K, u K ∈ Set.Icc (-1) 2) (K : Fin 3) :
    fvStep (fun _ => 1) (1 / 2) (fun K L a b => ring3 K L * (a - b) - ring3 L K * (b - a)) u K ∈
      Set.Icc (-1) 2 :=
  heatFlux.fvStep_mem_Icc (fun _ => one_pos) (by norm_num) (ring3_cfl_heat le_rfl) hu K

/-- **Above the limit the bounds are lost**: with `k = 2` the values are `-1`, `2`, `0`. -/
theorem fvStep_unstable : fvStep (fun _ => 1) 2
    (fun K L a b => ring3 K L * a - ring3 L K * b) ![1, 0, 0] = ![-1, 2, 0] := by
  ext K
  rw [fvStep_upwind]
  fin_cases K <;> norm_num [Fin.sub_def]

/-- **The distance of two solutions does not grow**, and here it does not decrease. -/
theorem fvStep_contraction {k : ℝ} (h0 : 0 ≤ k) (h1 : k ≤ 1) :
    (∑ K, 1 * |fvStep (fun _ => 1) k (fun K L a b => ring3 K L * a - ring3 L K * b) ![1, 0, 0] K -
      fvStep (fun _ => 1) k (fun K L a b => ring3 K L * a - ring3 L K * b) 0 K| ≤
        ∑ K, 1 * |(![1, 0, 0] : Fin 3 → ℝ) K - (0 : Fin 3 → ℝ) K|) ∧
    ∑ K, 1 * |fvStep (fun _ => 1) k (fun K L a b => ring3 K L * a - ring3 L K * b) ![1, 0, 0] K -
      fvStep (fun _ => 1) k (fun K L a b => ring3 K L * a - ring3 L K * b) 0 K| = 1 := by
  refine ⟨upwindFlux.sum_mul_abs_fvStep_sub_le (fun _ => one_pos) h0 (ring3_cfl h1) _ _, ?_⟩
  simp only [fvStep_upwind, Fin.sum_univ_three, Fin.sub_def]
  norm_num
  rw [abs_of_nonneg (by linarith), abs_of_nonneg h0]
  ring

theorem fvStep_heat_contraction (u v : Fin 3 → ℝ) :
    ∑ K, 1 * |fvStep (fun _ => 1) (1 / 2)
      (fun K L a b => ring3 K L * (a - b) - ring3 L K * (b - a)) u K - fvStep (fun _ => 1) (1 / 2)
      (fun K L a b => ring3 K L * (a - b) - ring3 L K * (b - a)) v K| ≤ ∑ K, 1 * |u K - v K| :=
  heatFlux.sum_mul_abs_fvStep_sub_le (fun _ => one_pos) (by norm_num) (ring3_cfl_heat le_rfl) u v

/-- **The entropy inequality of Kruzkov on the ring**: the entropy `|u - s|` is transported too. -/
theorem fvStep_entropy {k : ℝ} (h0 : 0 ≤ k) (h1 : k ≤ 1) (u : Fin 3 → ℝ) (s : ℝ) (K : Fin 3) :
    |u K - k * (u K - u (K - 1)) - s| ≤ |u K - s| - k * (|u K - s| - |u (K - 1) - s|) := by
  have h := upwindFlux.abs_fvStep_sub_le (fun _ => one_pos) h0 (ring3_cfl h1) u s K
  rw [fvStep_upwind, div_one] at h
  refine h.trans_eq ?_
  have hs (a b : ℝ) : max a b - min a b = |a - b| := (max_sub_min_eq_abs' a b)
  rw [← hs, ← hs (u (K - 1))]
  simp only [sum_sub_distrib]
  rw [sum_ring3 K fun _ => max (u K) s, sum_ring3 K fun _ => min (u K) s,
    sum_ring3' K fun L => max (u L) s, sum_ring3' K fun L => min (u L) s]
  ring

/-- The same inequality for the heat equation, at the jump: both sides are `1 / 2`. -/
theorem fvStep_heat_entropy : |fvStep (fun _ => 1) (1 / 2)
      (fun K L a b => ring3 K L * (a - b) - ring3 L K * (b - a)) ![1, 0, 0] 0 - 1 / 2| ≤ 1 / 2 := by
  refine (heatFlux.abs_fvStep_sub_le (fun _ => one_pos) (by norm_num) (ring3_cfl_heat le_rfl)
    ![1, 0, 0] (1 / 2) 0).trans ?_
  norm_num [ring3, Fin.sum_univ_three, abs_of_pos]

/-! ### Total variation -/

/-- **The total variation does not grow** for the upwind scheme. -/
theorem upwind_variation {k : ℝ} (h0 : 0 ≤ k) (h1 : k ≤ 1) (u : Fin 3 → ℝ) :
    let S : (Fin 3 → ℝ) → Fin 3 → ℝ := fun u K => u K - k * (u K - u (K - 1))
    ∑ j, |S u (j + 1) - S u j| ≤ ∑ j, |u (j + 1) - u j| := by
  intro S
  refine sum_abs_shift_sub_le (fun u v => ?_) (fun u j => ?_) u
  · simpa [fvStep_upwind] using
      upwindFlux.sum_mul_abs_fvStep_sub_le (fun _ => one_pos) h0 (ring3_cfl h1) u v
  · simp [S]

/-- A mean of two neighbours does not increase the total variation, on every ring. -/
theorem mean_variation {N : ℕ} [NeZero N] (u : ZMod N → ℝ) :
    ∑ j, |(u (j + 1 + 1) + u (j + 1)) / 2 - (u (j + 1) + u j) / 2| ≤ ∑ j, |u (j + 1) - u j| := by
  refine sum_abs_shift_sub_le (S := fun u j => (u (j + 1) + u j) / 2) (fun u v => ?_)
    (fun _ _ => rfl) u
  have h : ∑ j, |u (j + 1) - v (j + 1)| = ∑ j, |u j - v j| :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) fun j => |u j - v j|
  calc ∑ j, |(u (j + 1) + u j) / 2 - (v (j + 1) + v j) / 2|
      ≤ ∑ j, (|u (j + 1) - v (j + 1)| / 2 + |u j - v j| / 2) := sum_le_sum fun j _ => by
        rw [show (u (j + 1) + u j) / 2 - (v (j + 1) + v j) / 2 =
          (u (j + 1) - v (j + 1)) / 2 + (u j - v j) / 2 by ring]
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_div, abs_div, abs_two]
    _ = ∑ j, |u j - v j| := by
        rw [sum_add_distrib, ← sum_div, ← sum_div, h]
        ring

/-- **Harten's criterion** for a scheme with a part of upwind and a part of downwind. -/
theorem harten_ring {N : ℕ} [NeZero N] (u : ZMod N → ℝ) :
    let v : ZMod N → ℝ := fun j => u j - 1 / 2 * (u j - u (j - 1)) + 1 / 4 * (u (j + 1) - u j)
    ∑ j, |v (j + 1) - v j| ≤ ∑ j, |u (j + 1) - u j| :=
  harten (C := fun _ => 1 / 2) (D := fun _ => 1 / 4) (fun _ => by norm_num)
    (fun _ => by norm_num) fun _ => by norm_num

/-- The coefficients can depend on the point: with the limit values the variation of a peak is
the same. -/
theorem harten_peak : let v : Fin 3 → ℝ := fun j => (![1, 0, 0] : Fin 3 → ℝ) j -
      (![1 / 2, 1, 0] : Fin 3 → ℝ) j *
        ((![1, 0, 0] : Fin 3 → ℝ) j - (![1, 0, 0] : Fin 3 → ℝ) (j - 1)) +
      (![0, 1, 1 / 2] : Fin 3 → ℝ) j *
        ((![1, 0, 0] : Fin 3 → ℝ) (j + 1) - (![1, 0, 0] : Fin 3 → ℝ) j)
    ∑ j, |v (j + 1) - v j| ≤ 2 ∧ v = ![1 / 2, 1, 1 / 2] := by
  intro v
  refine ⟨(harten (fun j => ?_) (fun j => ?_) fun j => ?_).trans_eq ?_, ?_⟩
  · fin_cases j <;> norm_num
  · fin_cases j <;> norm_num
  · fin_cases j <;> norm_num [Fin.add_def]
  · norm_num [Fin.sum_univ_three, Fin.add_def]
  · ext j
    fin_cases j <;> norm_num [v, Fin.add_def, Fin.sub_def]

/-- **Without the condition on the coefficients the variation grows**: from `2` to `6`. -/
theorem harten_sharp : let u : Fin 3 → ℝ := ![1, 0, 0]
    let v : Fin 3 → ℝ := fun j => u j - 2 * (u j - u (j - 1)) + 0 * (u (j + 1) - u j)
    ∑ j, |u (j + 1) - u j| = 2 ∧ ∑ j, |v (j + 1) - v j| = 6 := by
  intro u v
  have hv : v = ![-1, 2, 0] := by
    ext j
    fin_cases j <;> norm_num [u, v, Fin.sub_def]
  rw [hv]
  norm_num [u, Fin.sum_univ_three, Fin.add_def]

end NumericalAnalysis.Test
