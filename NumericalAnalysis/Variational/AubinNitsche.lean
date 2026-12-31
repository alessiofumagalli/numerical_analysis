/-
Copyright (c) 2026 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis.Variational.Cea

/-!
# The Aubin-Nitsche duality argument
-/

@[expose] public section

open scoped InnerProductSpace

namespace NumericalAnalysis

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H]

/-- **Aubin-Nitsche**: `j : V → H` is the embedding in the space of the weaker norm. If the solution
`z` of the dual problem with datum `j (u - uh)` is approximated in `Vh` with error at most
`ε ‖j (u - uh)‖`, the error in the weaker norm gains a factor `‖a‖ ε`. -/
theorem aubin_nitsche (a : V →L[ℝ] V →L[ℝ] ℝ) (j : V →L[ℝ] H) (Vh : Submodule ℝ V)
    {u uh z zh : V} {ε : ℝ} (hε0 : 0 ≤ ε) (horth : ∀ v ∈ Vh, a (u - uh) v = 0)
    (hz : ∀ v, a v z = ⟪j (u - uh), j v⟫_ℝ)
    (hzh : zh ∈ Vh) (hε : ‖z - zh‖ ≤ ε * ‖j (u - uh)‖) :
    ‖j (u - uh)‖ ≤ ‖a‖ * ε * ‖u - uh‖ := by
  set e := u - uh
  rcases (norm_nonneg (j e)).eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  refine le_of_mul_le_mul_right ?_ h0
  have h1 : ‖j e‖ * ‖j e‖ = a e (z - zh) := by
    rw [(a e).map_sub, horth zh hzh, sub_zero, hz e, real_inner_self_eq_norm_mul_norm]
  calc _ = a e (z - zh) := h1
    _ ≤ ‖a‖ * ‖e‖ * ‖z - zh‖ := (Real.le_norm_self _).trans (a.le_opNorm₂ _ _)
    _ ≤ ‖a‖ * ‖e‖ * (ε * ‖j e‖) := by gcongr
    _ = _ := by ring

end NumericalAnalysis
