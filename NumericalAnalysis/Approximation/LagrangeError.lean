/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import Mathlib

/-!
# Lagrange interpolation error
-/

@[expose] public section

open Set Polynomial Finset

namespace NumericalAnalysis

/-- Generalized Rolle: `n + 1` zeros of `g` give a zero of its `n`-th derivative among them. -/
theorem exists_iteratedDeriv_eq_zero (n : ℕ) {g : ℝ → ℝ} (hg : ContDiff ℝ n g)
    {z : Fin (n + 1) → ℝ} (hz : StrictMono z) (h0 : ∀ i, g (z i) = 0) :
    ∃ ξ ∈ Set.Icc (z 0) (z (Fin.last n)), iteratedDeriv n g ξ = 0 := by
  induction n generalizing g with
  | zero => exact ⟨z 0, by simp, by simpa using h0 0⟩
  | succ n ih =>
    have hstep : ∀ i : Fin (n + 1), ∃ c ∈ Set.Ioo (z i.castSucc) (z i.succ), deriv g c = 0 :=
      fun i => exists_deriv_eq_zero (hz i.castSucc_lt_succ) hg.continuous.continuousOn
        ((h0 _).trans (h0 _).symm)
    choose w hw hw0 using hstep
    have hwm : StrictMono w := fun i j hij => calc
      w i < z i.succ := (hw i).2
      _ ≤ z j.castSucc := hz.monotone (Fin.succ_le_castSucc_iff.mpr hij)
      _ < w j := (hw j).1
    obtain ⟨ξ, hξ, hξ0⟩ := ih (g := deriv g)
      ((contDiff_succ_iff_deriv.mp (by exact_mod_cast hg)).2.2)
      hwm hw0
    refine ⟨ξ, ⟨?_, ?_⟩, by rwa [iteratedDeriv_succ']⟩
    · exact ((hw 0).1.le).trans hξ.1
    · exact hξ.2.trans (hw (Fin.last n)).2.le

/-- The iterated derivative of a polynomial function is the one of the polynomial. -/
theorem iteratedDeriv_eval (n : ℕ) (q : ℝ[X]) :
    iteratedDeriv n (fun t => q.eval t) = fun t => (derivative^[n] q).eval t := by
  induction n generalizing q with
  | zero => simp
  | succ n ih =>
    have h : deriv (fun t => q.eval t) = fun t => (derivative q).eval t := by
      ext t
      exact Polynomial.deriv q
    rw [iteratedDeriv_succ', h, ih, Function.iterate_succ_apply]

/-- Error of the polynomial that interpolates `f` at the nodes `s`, in the form of Lagrange. -/
theorem exists_sub_interpolate_eq (s : Finset ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ #s f) {a b x : ℝ}
    (hs : ∀ y ∈ s, y ∈ Set.Icc a b) (hx : x ∈ Set.Icc a b) :
    ∃ ξ ∈ Set.Icc a b, f x - (Lagrange.interpolate s id f).eval x
      = iteratedDeriv #s f ξ / (#s).factorial * ∏ y ∈ s, (x - y) := by
  set p := Lagrange.interpolate s id f
  set ω := Lagrange.nodal s id
  have hinj : Set.InjOn (id : ℝ → ℝ) s := Function.injective_id.injOn
  have hω : ∀ t, ω.eval t = ∏ y ∈ s, (t - y) := fun t => Lagrange.eval_nodal
  by_cases hxs : x ∈ s
  · refine ⟨x, hx, ?_⟩
    have h1 : p.eval x = f x := Lagrange.eval_interpolate_at_node f hinj hxs
    rw [h1, sub_self, prod_eq_zero hxs (sub_self x), mul_zero]
  have hωx : ω.eval x ≠ 0 := by
    rw [hω]
    exact prod_ne_zero_iff.mpr fun y hy => sub_ne_zero.mpr fun h => hxs (h ▸ hy)
  -- `g` vanishes at the nodes and at `x`
  let K := (f x - p.eval x) / ω.eval x
  let q : ℝ[X] := p + C K * ω
  let g : ℝ → ℝ := fun t => f t - q.eval t
  have hcard : #(insert x s) = #s + 1 := card_insert_of_notMem hxs
  let z := (insert x s).orderEmbOfFin hcard
  have hzmem : ∀ i, z i ∈ insert x s := fun i => orderEmbOfFin_mem _ hcard i
  have hg0 : ∀ i, g (z i) = 0 := by
    intro i
    simp only [g, q, eval_add, eval_mul, eval_C]
    rcases mem_insert.mp (hzmem i) with h | h
    · rw [h, div_mul_cancel₀ _ hωx]
      ring
    · have h1 : p.eval (z i) = f (z i) := Lagrange.eval_interpolate_at_node f hinj h
      rw [h1, hω, prod_eq_zero h (sub_self _)]
      ring
  have hq : ContDiff ℝ #s fun t => q.eval t := by
    simpa using Polynomial.contDiff_aeval (𝕜 := ℝ) q #s
  obtain ⟨ξ, hξ, hξ0⟩ := exists_iteratedDeriv_eq_zero #s (hf.sub hq) z.strictMono hg0
  have hzI : ∀ i, z i ∈ Set.Icc a b := fun i => by
    rcases mem_insert.mp (hzmem i) with h | h
    · rwa [h]
    · exact hs _ h
  refine ⟨ξ, ⟨(hzI 0).1.trans hξ.1, hξ.2.trans (hzI _).2⟩, ?_⟩
  -- the derivative of order `#s` of `q` is the constant `K * (#s)!`
  have hqd : iteratedDeriv #s (fun t => q.eval t) ξ = K * (#s).factorial := by
    rw [iteratedDeriv_eval]
    have hp0 : derivative^[#s] p = 0 := by
      by_cases h : p = 0
      · rw [h, iterate_derivative_zero]
      · exact iterate_derivative_eq_zero
          ((natDegree_lt_iff_degree_lt h).mpr (Lagrange.degree_interpolate_lt f hinj))
    have hωd : derivative^[#s] ω = C ((#s).factorial : ℝ) := by
      have h1 : ω.natDegree = #s := Lagrange.natDegree_nodal
      have h2 : ω.coeff #s = 1 := by
        rw [← h1]
        exact Lagrange.nodal_monic
      ext m
      rw [coeff_iterate_derivative, coeff_C]
      split_ifs with hm
      · rw [hm, zero_add, h2, Nat.descFactorial_self, nsmul_eq_mul, mul_one]
      · rw [coeff_eq_zero_of_natDegree_lt (by omega), smul_zero]
    simp only [q, iterate_map_add, iterate_derivative_C_mul, hp0, hωd]
    simp
  have h3 : iteratedDeriv #s f ξ - K * (#s).factorial = 0 := by
    rw [← hqd, ← iteratedDeriv_fun_sub hf.contDiffAt hq.contDiffAt]
    exact hξ0
  have hfac : ((#s).factorial : ℝ) ≠ 0 := by positivity
  rw [sub_eq_zero.mp h3, ← hω, mul_div_cancel_right₀ _ hfac, div_mul_cancel₀ _ hωx]

/-- Interpolation error bound, constant `M / (#s)!` times the nodal polynomial. -/
theorem abs_sub_interpolate_le (s : Finset ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ #s f) {a b x M : ℝ}
    (hs : ∀ y ∈ s, y ∈ Set.Icc a b) (hx : x ∈ Set.Icc a b)
    (hM : ∀ t ∈ Set.Icc a b, |iteratedDeriv #s f t| ≤ M) :
    |f x - (Lagrange.interpolate s id f).eval x|
      ≤ M / (#s).factorial * ∏ y ∈ s, |x - y| := by
  obtain ⟨ξ, hξ, h⟩ := exists_sub_interpolate_eq s hf hs hx
  rw [h, abs_mul, abs_div, abs_prod, Nat.abs_cast]
  gcongr
  exact hM ξ hξ

end NumericalAnalysis
