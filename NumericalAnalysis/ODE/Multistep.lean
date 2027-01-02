/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Analysis.Taylor
public import NumericalAnalysis.ODE.ZeroStability

/-!
# Linear multistep methods

For `y' = f t y` in a normed space,
`∑ i ≤ k, α i u (n + i) = h ∑ i ≤ k, β i f (t (n + i)) (u (n + i))`. The coefficients are those of
two polynomials `p` (monic, of degree `k`) and `q`, and the method can be implicit.

## Main results

* `isZeroStable_map_iff`: zero-stability is the same as the existence of one constant `S`, with
  which a solution of the homogeneous equation is bounded by its starting values.
* `IsZeroStableWith.norm_sub_le`: stability for a Lipschitz continuous `f`, with constants given by
  `S`, by the Lipschitz constant and by the coefficients.
* `HasMultistepOrder.norm_sub_le`: local error, from the algebraic conditions of order.
* `IsZeroStableWith.convergence`: the global error has the same order.

The theorem of Dahlquist, which has also the necessity of the hypotheses, is in `Dahlquist`.
-/

@[expose] public section

open Finset Polynomial Set

namespace NumericalAnalysis

/-! ### The constant of zero-stability -/

/-- `S` is a constant of zero-stability: a solution of the homogeneous difference equation is at
most `S` times its starting values. -/
def IsZeroStableWith (p : ℝ[X]) (S : ℝ) : Prop :=
  ∀ u : ℕ → ℝ, (∀ n, ∑ i ∈ range (p.natDegree + 1), p.coeff i * u (n + i) = 0) →
    ∀ M, (∀ j < p.natDegree, |u j| ≤ M) → ∀ n, |u n| ≤ S * M

variable {p q : ℝ[X]} {S : ℝ}

/-- The starting values determine the solution, also of a finite number of equations. -/
theorem eq_of_homogeneous (hp : p.Monic) {a b : ℕ → ℝ} {N : ℕ}
    (ha : ∀ n < N, ∑ i ∈ range (p.natDegree + 1), p.coeff i * a (n + i) = 0)
    (hb : ∀ n < N, ∑ i ∈ range (p.natDegree + 1), p.coeff i * b (n + i) = 0)
    (h0 : ∀ j < p.natDegree, a j = b j) : ∀ n < N + p.natDegree, a n = b n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases lt_or_ge n p.natDegree with h | h
    · exact h0 n h
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
      have h1 := ha m (by omega)
      have h2 := hb m (by omega)
      rw [sum_range_succ, hp.coeff_natDegree, one_mul] at h1 h2
      have h3 : ∀ i ∈ range p.natDegree, p.coeff i * a (m + i) = p.coeff i * b (m + i) :=
        fun i hi => by rw [ih (m + i) (by grind) (by grind)]
      rw [sum_congr rfl h3] at h1
      linarith

/-- The homogeneous equation has a solution for all the starting values. -/
theorem exists_homogeneous (hp : p.Monic) (a : ℕ → ℝ) : ∃ u : ℕ → ℝ,
    (∀ n, ∑ i ∈ range (p.natDegree + 1), p.coeff i * u (n + i) = 0) ∧
      ∀ j < p.natDegree, u j = a j := by
  let R : LinearRecurrence ℝ := ⟨p.natDegree, fun i => -p.coeff i⟩
  refine ⟨R.mkSol fun i => a i, fun n => ?_, fun j hj => R.mkSol_eq_init (fun i => a i) ⟨j, hj⟩⟩
  rw [sum_range_succ, hp.coeff_natDegree, one_mul, R.is_sol_mkSol (fun i => a i) n,
    ← Fin.sum_univ_eq_sum_range (fun i => p.coeff i * R.mkSol (fun i => a i) (n + i)),
    ← sum_add_distrib]
  exact sum_eq_zero fun i _ => by simp [R]

theorem IsZeroStableWith.one_le (h : IsZeroStableWith p S) (hp : p.Monic) (hk : p.natDegree ≠ 0) :
    1 ≤ S := by
  obtain ⟨u, hu, h0⟩ := exists_homogeneous hp fun _ => 1
  have h1 := h u hu 1 (fun j hj => by rw [h0 j hj, abs_one]) 0
  rwa [h0 0 (Nat.pos_of_ne_zero hk), abs_one, mul_one] at h1

/-- If every solution is bounded, one constant is enough for all of them. -/
theorem exists_isZeroStableWith_iff (hp : p.Monic) : (∃ S, IsZeroStableWith p S) ↔
    ∀ u : ℕ → ℝ, (∀ n, ∑ i ∈ range (p.natDegree + 1), p.coeff i * u (n + i) = 0) →
      ∃ C, ∀ n, |u n| ≤ C := by
  constructor
  · rintro ⟨S, hS⟩ u hu
    exact ⟨_, hS u hu (∑ i ∈ range p.natDegree, |u i|) fun j hj =>
      single_le_sum (f := fun i => |u i|) (fun _ _ => abs_nonneg _) (mem_range.mpr hj)⟩
  · intro h
    -- solutions with one starting value equal to one
    choose b hb hb0 using fun j : ℕ => exists_homogeneous hp fun i => if i = j then 1 else 0
    choose C hC using fun j => h (b j) (hb j)
    refine ⟨∑ j ∈ range p.natDegree, C j, fun u hu M hM n => ?_⟩
    have h2 : u n = ∑ j ∈ range p.natDegree, u j * b j n := by
      refine eq_of_homogeneous hp (N := n + 1)
        (b := fun n => ∑ j ∈ range p.natDegree, u j * b j n) (fun m _ => hu m) (fun m _ => ?_)
        (fun i hi => ?_) n
        (by omega)
      · simp only [mul_sum]
        rw [sum_comm]
        refine sum_eq_zero fun j _ => ?_
        rw [← mul_zero (u j), ← hb j m, mul_sum]
        exact sum_congr rfl fun i _ => by ring
      · rw [sum_eq_single i (fun j _ hj => by rw [hb0 j i hi, ite_eq_right hj.symm, mul_zero])
          (fun h => absurd (mem_range.mpr hi) h), hb0 i i hi, ite_eq_left rfl, mul_one]
    rw [h2, sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
    rw [abs_mul, mul_comm]
    exact mul_le_mul (hC j n) (hM j (mem_range.mp hj)) (abs_nonneg _)
      ((abs_nonneg _).trans (hC j 0))
/-- The constant exists if and only if the method is zero-stable. -/
theorem isZeroStable_map_iff (hp : p.Monic) :
    IsZeroStable (p.map (algebraMap ℝ ℂ)) ↔ ∃ S, IsZeroStableWith p S := by
  have hdeg : (p.map (algebraMap ℝ ℂ)).natDegree = p.natDegree := natDegree_map _
  constructor
  · intro h
    refine (exists_isZeroStableWith_iff hp).mpr fun u hu => ?_
    obtain ⟨C, hC⟩ := h (fun n => u n) fun n => by
      rw [hdeg]
      simpa using congrArg (algebraMap ℝ ℂ) (hu n)
    exact ⟨C, fun n => by simpa using hC n⟩
  · rintro ⟨S, hS⟩ u hu
    rw [hdeg] at hu
    have hre : ∀ n, ∑ i ∈ range (p.natDegree + 1), p.coeff i * (u (n + i)).re = 0 := fun n => by
      simpa using congrArg Complex.re (hu n)
    have him : ∀ n, ∑ i ∈ range (p.natDegree + 1), p.coeff i * (u (n + i)).im = 0 := fun n => by
      simpa using congrArg Complex.im (hu n)
    have hM : ∀ j < p.natDegree, ‖u j‖ ≤ ∑ i ∈ range p.natDegree, ‖u i‖ := fun j hj =>
      single_le_sum (f := fun i => ‖u i‖) (fun _ _ => norm_nonneg _) (mem_range.mpr hj)
    exact ⟨_, fun n => (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add
      (hS _ hre _ (fun j hj => (Complex.abs_re_le_norm _).trans (hM j hj)) n)
      (hS _ him _ (fun j hj => (Complex.abs_im_le_norm _).trans (hM j hj)) n))⟩

/-! ### Stability -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Zero-stability with a right-hand side**, in a normed space: every term of the right-hand side
counts once, with the constant of the homogeneous equation. -/
theorem IsZeroStableWith.norm_le (h : IsZeroStableWith p S) (hp : p.Monic) (hk : p.natDegree ≠ 0)
    {e d : ℕ → E} {M : ℝ} {N : ℕ}
    (he : ∀ n < N, ∑ i ∈ range (p.natDegree + 1), p.coeff i • e (n + i) = d n)
    (h0 : ∀ j < p.natDegree, ‖e j‖ ≤ M) :
    ∀ n < p.natDegree + N, ‖e n‖ ≤ S * (M + ∑ m ∈ range N, ‖d m‖) := by
  set k := p.natDegree with hkdef
  -- `g`: the solution which starts with `0, …, 0, 1`; `G m`: the response to the step `m`
  obtain ⟨g, hg, hg0⟩ := exists_homogeneous hp fun j => if j = k - 1 then 1 else 0
  have hg1 : ∀ n, |g n| ≤ S := fun n => by
    have h1 := h g hg 1 (fun j hj => by rw [hg0 j hj]; split_ifs <;> simp) n
    rwa [mul_one] at h1
  let G : ℕ → ℕ → ℝ := fun m n => if m < n then g (n - 1 - m) else 0
  have hG0 : ∀ m, ∀ j < k, G m j = 0 := fun m j hj => by
    simp only [G]
    split_ifs with h1
    · rw [hg0 _ (by omega), ite_eq_right (by omega)]
    · rfl
  have hG : ∀ m n, ∑ i ∈ range (k + 1), p.coeff i * G m (n + i) = if n = m then 1 else 0 := by
    intro m n
    rcases lt_trichotomy m n with h1 | rfl | h1
    · rw [ite_eq_right h1.ne', ← hg (n - 1 - m)]
      refine sum_congr rfl fun i _ => ?_
      simp only [G]
      rw [ite_eq_left (by omega), show n + i - 1 - m = n - 1 - m + i by omega]
    · rw [ite_eq_left rfl, sum_range_succ, hp.coeff_natDegree, one_mul, sum_eq_zero fun i hi => ?_]
      · simp only [G]
        rw [ite_eq_left (by omega), show m + k - 1 - m = k - 1 by omega, hg0 _ (by omega),
          ite_eq_left rfl, zero_add]
      · have h2 := mem_range.mp hi
        simp only [G]
        split_ifs with h3
        · rw [hg0 _ (by omega), ite_eq_right (by omega), mul_zero]
        · rw [mul_zero]
    · rw [ite_eq_right h1.ne]
      refine sum_eq_zero fun i hi => ?_
      have h2 := mem_range.mp hi
      simp only [G]
      split_ifs with h3
      · rw [hg0 _ (by omega), ite_eq_right (by omega), mul_zero]
      · rw [mul_zero]
  -- without the responses the equation is homogeneous
  let w : ℕ → E := fun n => e n - ∑ m ∈ range N, G m n • d m
  have hw : ∀ n < N, ∑ i ∈ range (k + 1), p.coeff i • w (n + i) = 0 := fun n hn => by
    have h1 : ∑ i ∈ range (k + 1), p.coeff i • ∑ m ∈ range N, G m (n + i) • d m = d n := by
      simp only [smul_sum, smul_smul]
      rw [sum_comm]
      simp only [← sum_smul, hG, ite_smul, one_smul, zero_smul]
      rw [sum_ite_eq, ite_eq_left (mem_range.mpr hn)]
    simp only [w, smul_sub, sum_sub_distrib, he n hn, h1, sub_self]
  have hw0 : ∀ j < k, ‖w j‖ ≤ M := fun j hj => by
    simpa [w, hG0 _ j hj] using h0 j hj
  have hwn : ∀ n < k + N, ‖w n‖ ≤ S * M := fun n hn => by
    obtain ⟨φ, hφ, hφn⟩ := exists_dual_vector'' ℝ (w n)
    obtain ⟨v, hv, hv0⟩ := exists_homogeneous hp fun j => φ (w j)
    have h1 : φ (w n) = v n := eq_of_homogeneous hp (N := N) (a := fun j => φ (w j))
      (fun m hm => by simpa using congrArg φ (hw m hm)) (fun m _ => hv m)
      (fun j hj => (hv0 j hj).symm) n (by omega)
    have h2 := h v hv M (fun j hj => by
      rw [hv0 j hj]
      exact ((φ.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hφ)).trans (hw0 j hj)) n
    have h3 : ‖w n‖ = v n := by rw [← h1, hφn]; rfl
    rw [h3]
    exact (le_abs_self _).trans h2
  intro n hn
  have hS : 0 ≤ S := (abs_nonneg _).trans (hg1 0)
  have h1 : e n = w n + ∑ m ∈ range N, G m n • d m := by simp [w]
  rw [h1, mul_add, mul_sum]
  refine (norm_add_le _ _).trans (add_le_add (hwn n hn) ((norm_sum_le _ _).trans ?_))
  refine sum_le_sum fun m _ => ?_
  rw [norm_smul]
  gcongr
  simp only [G]
  split_ifs
  · exact hg1 _
  · simpa using hS

/-- The defect of `u` in the step `n` of the method with polynomials `p` and `q`, step size `h`:
`∑ i, p i u (n + i) - h ∑ i, q i f (n + i) (u (n + i))`, where `f n` is the right-hand side at the
time `n`. The method is the equation with the defect zero. -/
noncomputable def multistepDefect (p q : ℝ[X]) (h : ℝ) (f : ℕ → E → E) (u : ℕ → E) (n : ℕ) : E :=
  ∑ i ∈ range (p.natDegree + 1), p.coeff i • u (n + i) -
    h • ∑ i ∈ range (p.natDegree + 1), q.coeff i • f (n + i) (u (n + i))

/-- **Stability of a multistep method**, explicit or implicit: `e₀` bounds the differences of the
starting values, `h ε` the defects, and `κ` is one for an explicit method. -/
theorem IsZeroStableWith.norm_sub_le (hS : IsZeroStableWith p S) (hp : p.Monic)
    (hk : p.natDegree ≠ 0) {f : ℕ → E → E} {u v : ℕ → E} {h Λ ε e₀ κ : ℝ} {N : ℕ} (hh : 0 ≤ h)
    (hΛ : 0 ≤ Λ) (hε : 0 ≤ ε) (hf : ∀ n v w, ‖f n v - f n w‖ ≤ Λ * ‖v - w‖)
    (hκ : κ = 1 - h * Λ * S * |q.coeff p.natDegree|) (hκ0 : 0 < κ)
    (hu : ∀ n < N, multistepDefect p q h f u n = 0)
    (hv : ∀ n < N, ‖multistepDefect p q h f v n‖ ≤ h * ε)
    (h0 : ∀ j < p.natDegree, ‖v j - u j‖ ≤ e₀) {s : ℕ} (hs : s ≤ N) :
    ∀ n < p.natDegree + s, ‖v n - u n‖ ≤ S * (e₀ + s * h * ε / κ) *
      Real.exp (s * h * (Λ * S * (∑ i ∈ range (p.natDegree + 1), |q.coeff i|) / κ)) := by
  set k := p.natDegree with hkdef
  set B := ∑ i ∈ range (k + 1), |q.coeff i| with hB
  have hS1 : 1 ≤ S := hS.one_le hp hk
  have hS0 : 0 ≤ S := zero_le_one.trans hS1
  have he0 : 0 ≤ e₀ := (norm_nonneg _).trans (h0 0 (Nat.pos_of_ne_zero hk))
  have hB0 : 0 ≤ B := sum_nonneg fun _ _ => abs_nonneg _
  -- the right-hand side of the equation for the error
  let d : ℕ → E := fun n => ∑ i ∈ range (k + 1), p.coeff i • (v (n + i) - u (n + i))
  have hd : ∀ n < N, ∀ D D' : ℝ, (∀ j < k + n, ‖v j - u j‖ ≤ D) → ‖v (n + k) - u (n + k)‖ ≤ D' →
      ‖d n‖ ≤ h * Λ * ((B - |q.coeff k|) * D + |q.coeff k| * D') + h * ε := by
    intro n hn D D' hD hD'
    have h1 : d n = h • ∑ i ∈ range (k + 1), q.coeff i • (f (n + i) (v (n + i)) -
        f (n + i) (u (n + i))) + multistepDefect p q h f v n := by
      have h2 := hu n hn
      simp only [multistepDefect, ← hkdef] at h2 ⊢
      simp only [d, smul_sub, sum_sub_distrib]
      rw [sub_eq_zero.mp h2]
      abel
    have h3 : ∑ i ∈ range (k + 1), ‖q.coeff i • (f (n + i) (v (n + i)) - f (n + i) (u (n + i)))‖ ≤
        Λ * ((B - |q.coeff k|) * D + |q.coeff k| * D') := by
      rw [hB, sum_range_succ, sum_range_succ, add_sub_cancel_right, mul_add, sum_mul, mul_sum]
      refine add_le_add (sum_le_sum fun i hi => ?_) ?_
      · rw [norm_smul, Real.norm_eq_abs, mul_left_comm]
        gcongr
        exact (hf _ _ _).trans (by gcongr; exact hD _ (by have := mem_range.mp hi; omega))
      · rw [norm_smul, Real.norm_eq_abs, mul_left_comm]
        gcongr
        exact (hf _ _ _).trans (by gcongr)
    rw [h1]
    refine (norm_add_le _ _).trans (add_le_add ?_ (hv n hn))
    rw [norm_smul, Real.norm_of_nonneg hh, mul_assoc]
    gcongr
    exact (norm_sum_le _ _).trans h3
  -- a majorant of the errors, with a recursion of one step
  let D : ℕ → ℝ := fun s => S * (e₀ + ∑ m ∈ range s, ‖d m‖)
  have hDe : ∀ s ≤ N, ∀ n < k + s, ‖v n - u n‖ ≤ D s := fun s hs =>
    hS.norm_le hp hk (N := s) (fun n _ => rfl) h0
  have hstep : ∀ s < N, D (s + 1) ≤ (1 + h * (Λ * S * B / κ)) * D s + S * (h * ε / κ) := by
    intro s hs
    have h1 : D (s + 1) = D s + S * ‖d s‖ := by
      simp only [D, sum_range_succ]
      ring
    have h2 := mul_le_mul_of_nonneg_left
      (hd s hs (D s) (D (s + 1)) (hDe s hs.le) (hDe (s + 1) hs (s + k) (by omega))) hS0
    have h3 : κ * D (s + 1) ≤ (κ + h * (Λ * S * B)) * D s + S * (h * ε) := by
      rw [hκ]
      linarith
    have h4 : κ * ((1 + h * (Λ * S * B / κ)) * D s + S * (h * ε / κ)) =
        (κ + h * (Λ * S * B)) * D s + S * (h * ε) := by
      field_simp
    exact le_of_mul_le_mul_left (h3.trans_eq h4.symm) hκ0
  set b := Λ * S * B / κ with hb
  have hb0 : 0 ≤ b := by positivity
  have hmain : ∀ s ≤ N, D s ≤ S * (e₀ + s * h * ε / κ) * Real.exp (s * h * b) := by
    intro s
    induction s with
    | zero => intro _; simp [D]
    | succ s ih =>
      intro hs
      have hexp : 1 + h * b ≤ Real.exp (h * b) := by linarith [Real.add_one_le_exp (h * b)]
      have hone : 1 ≤ Real.exp ((s + 1 : ℕ) * h * b) := Real.one_le_exp (by positivity)
      have hsplit : Real.exp ((s + 1 : ℕ) * h * b) = Real.exp (h * b) * Real.exp (s * h * b) := by
        rw [← Real.exp_add]
        congr 1
        push_cast
        ring
      calc D (s + 1) ≤ (1 + h * b) * D s + S * (h * ε / κ) := hstep s hs
        _ ≤ Real.exp (h * b) * (S * (e₀ + s * h * ε / κ) * Real.exp (s * h * b)) +
            S * (h * ε / κ) * Real.exp ((s + 1 : ℕ) * h * b) := by
          refine add_le_add ?_ (le_mul_of_one_le_right (by positivity) hone)
          exact (mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity)).trans
            (mul_le_mul_of_nonneg_right hexp (by positivity))
        _ = _ := by
          rw [hsplit]
          push_cast
          ring
  exact fun n hn => (hDe s hs n hn).trans (hmain s hs)

/-! ### Order -/

/-- The conditions for the order `r`: the method is exact for polynomials of degree at most `r`. -/
def HasMultistepOrder (p q : ℝ[X]) (r : ℕ) : Prop :=
  ∀ m ≤ r, ∑ i ∈ range (p.natDegree + 1), p.coeff i * (i : ℝ) ^ m =
    m * ∑ i ∈ range (p.natDegree + 1), q.coeff i * (i : ℝ) ^ (m - 1)

/-- Order one is consistency. -/
theorem hasMultistepOrder_one_iff (hq : q.natDegree ≤ p.natDegree) :
    HasMultistepOrder p q 1 ↔ p.eval 1 = 0 ∧ p.derivative.eval 1 = q.eval 1 := by
  have h1 : p.derivative.eval 1 = ∑ i ∈ range (p.natDegree + 1), p.coeff i * (i : ℝ) := by
    rw [derivative_eval, sum_over_range _ (by simp)]
    simp
  have h2 : q.eval 1 = ∑ i ∈ range (p.natDegree + 1), q.coeff i * 1 ^ i := by
    conv_lhs => rw [q.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hq)]
    simp [eval_finsetSum]
  rw [h1, h2, eval_eq_sum_range]
  constructor
  · intro h
    exact ⟨by simpa using h 0 zero_le_one, by simpa using h 1 le_rfl⟩
  · rintro ⟨h0, h1⟩ m hm
    interval_cases m
    · simpa using h0
    · simpa using h1

/-- **Local error of a consistent method**: `η` bounds the variation of the derivative in the
interval of the step. -/
theorem HasMultistepOrder.norm_sub_le_of_modulus (hpq : HasMultistepOrder p q 1) {y y' : ℝ → E}
    {t h η : ℝ} (hh : 0 ≤ h)
    (hy : ∀ s ∈ Icc t (t + p.natDegree * h),
      HasDerivWithinAt y (y' s) (Icc t (t + p.natDegree * h)) s)
    (hη : ∀ s ∈ Icc t (t + p.natDegree * h), ‖y' s - y' t‖ ≤ η) :
    ‖∑ i ∈ range (p.natDegree + 1), p.coeff i • y (t + i * h) -
      h • ∑ i ∈ range (p.natDegree + 1), q.coeff i • y' (t + i * h)‖ ≤
        h * η * ∑ i ∈ range (p.natDegree + 1), (|p.coeff i| * i + |q.coeff i|) := by
  have hmem : ∀ i ∈ range (p.natDegree + 1), t + i * h ∈ Icc t (t + p.natDegree * h) :=
    fun i hi => by
      have h1 : (i : ℝ) ≤ p.natDegree := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hi)
      exact ⟨le_add_of_nonneg_right (by positivity), by gcongr⟩
  have ht : t ∈ Icc t (t + p.natDegree * h) := by simpa using hmem 0 (by simp)
  have h0 := hpq 0 zero_le_one
  have h1 := hpq 1 le_rfl
  simp only [pow_zero, mul_one, pow_one, Nat.cast_zero, zero_mul, Nat.cast_one, one_mul,
    Nat.sub_self] at h0 h1
  -- mean value inequality for `y s - s y' t`
  have h2 : ∀ i ∈ range (p.natDegree + 1), ‖y (t + i * h) - y t - (i * h) • y' t‖ ≤ η * (i * h) :=
    fun i hi => by
      have h3 := (convex_Icc t (t + p.natDegree * h)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun s => y s - s • y' t) (fun s hs => ((hy s hs).sub
          ((hasDerivAt_id s).smul_const (y' t)).hasDerivWithinAt).congr_deriv
            (by rw [one_smul])) hη ht (hmem i hi)
      rw [add_sub_cancel_left, Real.norm_of_nonneg (by positivity)] at h3
      convert h3 using 2
      module
  have h3 : ∑ i ∈ range (p.natDegree + 1), p.coeff i • y (t + i * h) -
      h • ∑ i ∈ range (p.natDegree + 1), q.coeff i • y' (t + i * h) =
        ∑ i ∈ range (p.natDegree + 1), (p.coeff i • (y (t + i * h) - y t - (i * h) • y' t) -
          (h * q.coeff i) • (y' (t + i * h) - y' t)) := by
    simp only [smul_sub, smul_smul, sum_sub_distrib, ← sum_smul, h0, zero_smul, sub_zero, smul_sum]
    have h4 : ∑ i ∈ range (p.natDegree + 1), p.coeff i * (i * h) =
        ∑ i ∈ range (p.natDegree + 1), h * q.coeff i := by
      rw [← mul_sum, ← h1, mul_sum]
      exact sum_congr rfl fun i _ => by ring
    rw [h4]
    abel
  rw [h3, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => (_root_.norm_sub_le _ _).trans ?_)
  rw [norm_smul, norm_smul, norm_mul, Real.norm_of_nonneg hh, Real.norm_eq_abs, Real.norm_eq_abs]
  calc _ ≤ |p.coeff i| * (η * (i * h)) + h * |q.coeff i| * η := by
        gcongr
        exacts [h2 i hi, hη _ (hmem i hi)]
    _ = _ := by ring

/-- **Local error of a method of order `r + 1`**: `g j` is the derivative of order `j` of the
solution, and the one of order `r + 1` is Lipschitz continuous with constant `M`. -/
theorem HasMultistepOrder.norm_sub_le {r : ℕ} (hpq : HasMultistepOrder p q (r + 1))
    {g : ℕ → ℝ → E} {t h M : ℝ} (hh : 0 ≤ h)
    (hg : ∀ j ≤ r, ∀ s ∈ Icc t (t + p.natDegree * h),
      HasDerivWithinAt (g j) (g (j + 1) s) (Icc t (t + p.natDegree * h)) s)
    (hM : ∀ s ∈ Icc t (t + p.natDegree * h), ‖g (r + 1) s - g (r + 1) t‖ ≤ M * (s - t)) :
    ‖∑ i ∈ range (p.natDegree + 1), p.coeff i • g 0 (t + i * h) -
      h • ∑ i ∈ range (p.natDegree + 1), q.coeff i • g 1 (t + i * h)‖ ≤
        M * h ^ (r + 2) * ∑ i ∈ range (p.natDegree + 1),
          (|p.coeff i| * i ^ (r + 2) / (r + 2).factorial +
            |q.coeff i| * i ^ (r + 1) / (r + 1).factorial) := by
  have hmem : ∀ i ∈ range (p.natDegree + 1), t + i * h ∈ Icc t (t + p.natDegree * h) :=
    fun i hi => by
      have h1 : (i : ℝ) ≤ p.natDegree := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hi)
      exact ⟨le_add_of_nonneg_right (by positivity), by gcongr⟩
  let T : ℕ → E := fun i => ∑ j ∈ range (r + 2), ((i * h) ^ j / j.factorial) • g j t
  let T' : ℕ → E := fun i => ∑ j ∈ range (r + 1), ((i * h) ^ j / j.factorial) • g (j + 1) t
  have h1 : ∀ i ∈ range (p.natDegree + 1),
      ‖g 0 (t + i * h) - T i‖ ≤ M * (i * h) ^ (r + 2) / (r + 2).factorial := fun i hi => by
    simpa using norm_sub_taylorSum_le (fun j hj => hg j (by omega)) hM _ (hmem i hi)
  have h2 : ∀ i ∈ range (p.natDegree + 1),
      ‖g 1 (t + i * h) - T' i‖ ≤ M * (i * h) ^ (r + 1) / (r + 1).factorial := fun i hi => by
    simpa using norm_sub_taylorSum_le (g := fun j => g (j + 1))
      (fun j hj => hg (j + 1) (by omega)) hM _ (hmem i hi)
  -- the polynomials of Taylor cancel
  have h3 : ∑ i ∈ range (p.natDegree + 1), p.coeff i • T i =
      h • ∑ i ∈ range (p.natDegree + 1), q.coeff i • T' i := by
    simp only [T, T', smul_sum, smul_smul]
    rw [sum_comm, sum_comm (s := range (p.natDegree + 1)), sum_range_succ']
    simp only [← sum_smul]
    have h4 : ∀ j ≤ r + 1, ∑ i ∈ range (p.natDegree + 1), p.coeff i * ((i * h) ^ j / j.factorial) =
        h ^ j / j.factorial * (j * ∑ i ∈ range (p.natDegree + 1), q.coeff i * (i : ℝ) ^ (j - 1)) :=
      fun j hj => by
        rw [← hpq j hj, mul_sum]
        exact sum_congr rfl fun i _ => by rw [mul_pow]; ring
    rw [h4 0 (by omega), Nat.cast_zero, zero_mul, mul_zero, zero_smul, add_zero]
    refine sum_congr rfl fun j hj => ?_
    rw [h4 (j + 1) (by have := mem_range.mp hj; omega), Nat.add_sub_cancel, mul_sum, mul_sum]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [Nat.factorial_succ, mul_pow]
    push_cast
    field_simp
    ring
  have h5 : ∑ i ∈ range (p.natDegree + 1), p.coeff i • g 0 (t + i * h) -
      h • ∑ i ∈ range (p.natDegree + 1), q.coeff i • g 1 (t + i * h) =
        ∑ i ∈ range (p.natDegree + 1), (p.coeff i • (g 0 (t + i * h) - T i) -
          (h * q.coeff i) • (g 1 (t + i * h) - T' i)) := by
    simp only [smul_sub, sum_sub_distrib, h3, smul_sum, smul_smul]
    abel
  rw [h5, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => (_root_.norm_sub_le _ _).trans ?_)
  rw [norm_smul, norm_smul, norm_mul, Real.norm_of_nonneg hh, Real.norm_eq_abs, Real.norm_eq_abs]
  calc _ ≤ |p.coeff i| * (M * (i * h) ^ (r + 2) / (r + 2).factorial) +
        h * |q.coeff i| * (M * (i * h) ^ (r + 1) / (r + 1).factorial) := by
        gcongr
        exacts [h1 i hi, h2 i hi]
    _ = _ := by ring

/-- **Convergence of a zero-stable method of order `r + 1`**, explicit or implicit, for `y' = f t y`
on an interval of `N` steps. The error is the one of the starting values plus `O(h ^ (r + 1))`. -/
theorem IsZeroStableWith.convergence (hS : IsZeroStableWith p S) (hp : p.Monic)
    (hk : p.natDegree ≠ 0) {r : ℕ} (hpq : HasMultistepOrder p q (r + 1)) {f : ℝ → E → E}
    {g : ℕ → ℝ → E} {u : ℕ → E} {t₀ h Λ M e₀ κ : ℝ} {N : ℕ} (hh : 0 ≤ h) (hΛ : 0 ≤ Λ) (hM0 : 0 ≤ M)
    (hf : ∀ t v w, ‖f t v - f t w‖ ≤ Λ * ‖v - w‖)
    (hκ : κ = 1 - h * Λ * S * |q.coeff p.natDegree|) (hκ0 : 0 < κ)
    (hgf : ∀ s ∈ Icc t₀ (t₀ + (N + p.natDegree : ℕ) * h), g 1 s = f s (g 0 s))
    (hg : ∀ j ≤ r, ∀ s ∈ Icc t₀ (t₀ + (N + p.natDegree : ℕ) * h),
      HasDerivWithinAt (g j) (g (j + 1) s) (Icc t₀ (t₀ + (N + p.natDegree : ℕ) * h)) s)
    (hM : ∀ s ∈ Icc t₀ (t₀ + (N + p.natDegree : ℕ) * h),
      ∀ s' ∈ Icc t₀ (t₀ + (N + p.natDegree : ℕ) * h), ‖g (r + 1) s - g (r + 1) s'‖ ≤ M * |s - s'|)
    (hu : ∀ n < N, multistepDefect p q h (fun n => f (t₀ + n * h)) u n = 0)
    (h0 : ∀ j < p.natDegree, ‖g 0 (t₀ + j * h) - u j‖ ≤ e₀) :
    ∀ n < p.natDegree + N, ‖g 0 (t₀ + n * h) - u n‖ ≤
      S * (e₀ + N * h * (M * h ^ (r + 1) * ∑ i ∈ range (p.natDegree + 1),
        (|p.coeff i| * i ^ (r + 2) / (r + 2).factorial +
          |q.coeff i| * i ^ (r + 1) / (r + 1).factorial)) / κ) *
        Real.exp (N * h * (Λ * S * (∑ i ∈ range (p.natDegree + 1), |q.coeff i|) / κ)) := by
  refine hS.norm_sub_le hp hk (v := fun n => g 0 (t₀ + n * h)) hh hΛ ?_ (fun n => hf _) hκ hκ0 hu
    (fun n hn => ?_) h0 le_rfl
  · exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => by positivity)
  · have hsub : Icc (t₀ + n * h) (t₀ + n * h + p.natDegree * h) ⊆
        Icc t₀ (t₀ + (N + p.natDegree : ℕ) * h) := by
      refine Icc_subset_Icc (le_add_of_nonneg_right (by positivity)) ?_
      have h1 : (n : ℝ) ≤ N := by exact_mod_cast hn.le
      push_cast
      rw [add_assoc, ← add_mul]
      gcongr
    have hl : t₀ + n * h ∈ Icc (t₀ + n * h) (t₀ + n * h + p.natDegree * h) :=
      ⟨le_rfl, le_add_of_nonneg_right (by positivity)⟩
    have h1 := hpq.norm_sub_le hh (fun j hj s hs => (hg j hj s (hsub hs)).mono hsub)
      fun s hs => by
        simpa [abs_of_nonneg (sub_nonneg.mpr hs.1)] using hM s (hsub hs) _ (hsub hl)
    have h2 : multistepDefect p q h (fun n => f (t₀ + n * h)) (fun n => g 0 (t₀ + n * h)) n =
        ∑ i ∈ range (p.natDegree + 1), p.coeff i • g 0 (t₀ + n * h + i * h) -
          h • ∑ i ∈ range (p.natDegree + 1), q.coeff i • g 1 (t₀ + n * h + i * h) := by
      rw [multistepDefect]
      have h3 : ∀ i : ℕ, t₀ + (n + i : ℕ) * h = t₀ + n * h + i * h := fun i => by push_cast; ring
      congr 1
      · exact sum_congr rfl fun i _ => by rw [h3]
      · congr 1
        refine sum_congr rfl fun i hi => ?_
        have h4 : (i : ℝ) ≤ p.natDegree := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hi)
        rw [h3, hgf _ (hsub ⟨le_add_of_nonneg_right (by positivity), by gcongr⟩)]
    rw [h2]
    exact h1.trans_eq (by ring)

end NumericalAnalysis
