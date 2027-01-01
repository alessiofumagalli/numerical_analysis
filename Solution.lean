/-
Copyright (c) 2027 Alessio Fumagalli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessio Fumagalli
-/
module

public import NumericalAnalysis

/-!
# The proofs of the statements of `Challenge.lean`

Every theorem is one of the library, which has also the definitions of `Challenge.lean`.
-/

public section

open MeasureTheory Finset Polynomial Matrix
open scoped InnerProductSpace ComplexOrder Nat

namespace NumericalAnalysis

/-! ### Linear algebra -/

/-- **Perturbation of an isomorphism**: if `‖A⁻¹‖ ‖E‖ < 1` then `A + E` is invertible, with
`‖(A + E)⁻¹‖ ≤ ‖A⁻¹‖ / (1 - ‖A⁻¹‖ ‖E‖)`. -/
theorem perturbed_inverse
    {𝕜 V W : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    [NormedAddCommGroup W] [NormedSpace 𝕜 W] [CompleteSpace V] (A : V ≃L[𝕜] W) (E : V →L[𝕜] W)
    (h : ‖(A.symm : W →L[𝕜] V)‖ * ‖E‖ < 1) :
    ∃ B : V ≃L[𝕜] W, (B : V →L[𝕜] W) = A + E ∧ ‖(B.symm : W →L[𝕜] V)‖ ≤
      ‖(A.symm : W →L[𝕜] V)‖ / (1 - ‖(A.symm : W →L[𝕜] V)‖ * ‖E‖) :=
  exists_equiv_add_norm_symm_le A E h

/-- **The theorem of Bauer and Fike**: `A = X diag(d) X⁻¹`, and `μ` is an eigenvalue of `A + E`.
Then `|d i - μ| ≤ cond(X) ‖E‖` for some `i`, with the maximum norm on `𝕜ⁿ`. -/
theorem bauer_fike_theorem
    {𝕜 V ι : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V] [Fintype ι]
    (A E : V →L[𝕜] V) (X : (ι → 𝕜) ≃L[𝕜] V) (d : ι → 𝕜) (hA : ∀ w, A (X w) = X (d * w)) {μ : 𝕜}
    {v : V} (hv : v ≠ 0) (h : (A + E) v = μ • v) : ∃ i, ‖d i - μ‖ ≤ cond X * ‖E‖ :=
  bauer_fike A E X d hA hv h

/-- **The factorization of Cholesky** of a positive definite matrix exists and is unique. -/
theorem cholesky
    {n 𝕜 : Type*} [LinearOrder n] [Fintype n] [RCLike 𝕜] {A : Matrix n n 𝕜} (hA : A.PosDef) :
    ∃! H, IsCholesky A H :=
  existsUnique_isCholesky hA

/-! ### The conjugate gradient method -/

/-- **Convergence of the conjugate gradient method**: `A` is symmetric with spectrum in `[m, M]`,
and `c = (√M - √m) / (√M + √m)`. After `n` steps the norm `√(A e, e)` of the error is multiplied
at most by `2 cⁿ / (1 + c²ⁿ)`; here the two sides are squared. -/
theorem conjugate_gradient
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {A : H →ₗ[ℝ] H} (hA : A.IsSymmetric) {m M : ℝ} (hm : 0 < m) (hmM : m ≤ M)
    (h1 : ∀ x, m * ‖x‖ ^ 2 ≤ ⟪A x, x⟫_ℝ) (h2 : ∀ x, ⟪A x, x⟫_ℝ ≤ M * ‖x‖ ^ 2) {b x : H}
    (hx : A x = b) (x₀ : H) (n : ℕ) :
    ⟪A (x - (CG.iter A b x₀ n).x), x - (CG.iter A b x₀ n).x⟫_ℝ ≤
      (2 * ((√M - √m) / (√M + √m)) ^ n / (1 + ((√M - √m) / (√M + √m)) ^ (2 * n))) ^ 2 *
        ⟪A (x - x₀), x - x₀⟫_ℝ :=
  CG.energy_error_le hA hm hmM h1 h2 hx x₀ n

/-! ### Nonlinear equations, approximation and quadrature -/

/-- **One step of Newton's method**: `F x = 0`, and `F'` is Lipschitz with constant `L` in a
ball. With `C = ‖F'(x)⁻¹‖` and `C L ‖y - x‖ < 1`, the new error is at most
`C L / (2 (1 - C L ‖y - x‖)) ‖y - x‖²`. -/
theorem newton
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace V] {F : V → W} {F' : V → V →L[ℝ] W} {x y : V} {R L : ℝ} (A : V ≃L[ℝ] W)
    (hA : (A : V →L[ℝ] W) = F' x) (hx : F x = 0)
    (hF : ∀ z ∈ Metric.ball x R, HasFDerivAt F (F' z) z)
    (hL : ∀ z ∈ Metric.ball x R, ∀ w ∈ Metric.ball x R, ‖F' z - F' w‖ ≤ L * ‖z - w‖)
    (hy : y ∈ Metric.ball x R) (h : ‖(A.symm : W →L[ℝ] V)‖ * L * ‖y - x‖ < 1) :
    ∃ B : V ≃L[ℝ] W, (B : V →L[ℝ] W) = F' y ∧ ‖y - B.symm (F y) - x‖ ≤
      ‖(A.symm : W →L[ℝ] V)‖ * L / (2 * (1 - ‖(A.symm : W →L[ℝ] V)‖ * L * ‖y - x‖)) *
        ‖y - x‖ ^ 2 :=
  newton_step A hA hx hF hL hy h

/-- **The error of Lagrange's interpolation** with the nodes `s`: at most
`max |f⁽ⁿ⁾| / n! ∏ |x - y|`, where `n` is the number of the nodes. -/
theorem lagrange_interpolation
    (s : Finset ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ s.card f) {a b x M : ℝ}
    (hs : ∀ y ∈ s, y ∈ Set.Icc a b) (hx : x ∈ Set.Icc a b)
    (hM : ∀ t ∈ Set.Icc a b, |iteratedDeriv s.card f t| ≤ M) :
    |f x - (Lagrange.interpolate s id f).eval x| ≤
      M / (s.card.factorial : ℝ) * ∏ y ∈ s, |x - y| :=
  abs_sub_interpolate_le s hf hs hx hM

/-- **The composite rule of Simpson** on `N` intervals of length `h`: the error is at most
`M / 2880 (N h) h⁴`, where `M` is a Lipschitz constant of the third derivative. -/
theorem composite_simpson
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f f₁ f₂ f₃ : ℝ → E}
    {a h M : ℝ} {N : ℕ} (hh : 0 ≤ h) (h1 : ∀ t ∈ Set.Icc a (a + N * h), HasDerivAt f (f₁ t) t)
    (h2 : ∀ t ∈ Set.Icc a (a + N * h), HasDerivAt f₁ (f₂ t) t)
    (h3 : ∀ t ∈ Set.Icc a (a + N * h), HasDerivAt f₂ (f₃ t) t)
    (hM : ∀ s ∈ Set.Icc a (a + N * h), ∀ t ∈ Set.Icc a (a + N * h),
      ‖f₃ t - f₃ s‖ ≤ M * |t - s|) :
    ‖(∫ t in a..a + N * h, f t) - ∑ k ∈ Finset.range N, (h / 6) • (f (a + k * h) +
      (4 : ℝ) • f (a + (k + 1 / 2) * h) + f (a + (k + 1 : ℕ) * h))‖ ≤
      M / 2880 * (N * h) * h ^ 4 :=
  norm_integral_sub_composite_simpson_le hh h1 h2 h3 hM

/-- **Gauss quadrature**: for a positive functional `L` on the polynomials, for instance the
integral with a positive weight, there are `n` nodes and `n` positive weights that are exact up
to the degree `2 n - 1`. -/
theorem gauss_quadrature
    {L : ℝ[X] →ₗ[ℝ] ℝ} (hL : ∀ p : ℝ[X], p ≠ 0 → 0 < L (p * p)) (n : ℕ) :
    ∃ x w : Fin n → ℝ, Function.Injective x ∧ (∀ i, 0 < w i) ∧
      QuadExact L Finset.univ x w (2 * n) :=
  exists_gauss_quadrature hL n

/-! ### Stability, consistency and convergence -/

/-- **Equivalence theorem**: if `T n d → S d` on a dense set, then `T n b → S b` for every `b` if
and only if the norms `‖T n‖` are bounded. -/
theorem lax_equivalence_theorem
    {𝕜 V W : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    [NormedAddCommGroup W] [NormedSpace 𝕜 W] [CompleteSpace W] (T : ℕ → W →L[𝕜] V) (S : W →L[𝕜] V)
    {D : Set W} (hD : Dense D)
    (h : ∀ d ∈ D, Filter.Tendsto (fun n => T n d) Filter.atTop (nhds (S d))) :
    (∀ b, Filter.Tendsto (fun n => T n b) Filter.atTop (nhds (S b))) ↔ ∃ C, ∀ n, ‖T n‖ ≤ C :=
  lax_equivalence T S hD h

/-- **Convergence of the one-step methods**: `u` is the discrete solution, `y` the exact one at
the nodes, `δ` the local truncation error and `Λ` the Lipschitz constant of the increment
function. -/
theorem one_step_methods
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Φ : ℕ → E → E} {u y δ : ℕ → E}
    {h Λ ε : ℝ} (hh : 0 ≤ h) (hΛ : 0 ≤ Λ) (hε : 0 ≤ ε) {N : ℕ}
    (hΦ : ∀ n < N, ‖Φ n (y n) - Φ n (u n)‖ ≤ Λ * ‖y n - u n‖)
    (hu : ∀ n < N, u (n + 1) = u n + h • Φ n (u n))
    (hy : ∀ n < N, y (n + 1) = y n + h • Φ n (y n) + h • δ n) (hδ : ∀ n < N, ‖δ n‖ ≤ ε) :
    ∀ n ≤ N, ‖y n - u n‖ ≤ (‖y 0 - u 0‖ + n * h * ε) * Real.exp (n * h * Λ) :=
  oneStep_norm_sub_le hh hΛ hε hΦ hu hy hδ

/-- **Zero-stability and root condition** of Dahlquist are equivalent. -/
theorem root_condition
    {p : ℂ[X]} (hp : p ≠ 0) : IsZeroStable p ↔ RootCondition p :=
  isZeroStable_iff_rootCondition hp

/-- **Finite differences for `-Δ u = f`** in any dimension, with `2 d + 1` points and steps
`h i`. The nodes of `Ω` are between `0` and `N` in the direction `i₀`; out of `Ω` the discrete
solution `U` is equal to `u`. `M i` is a Lipschitz constant of the third derivative in the
direction `i`. -/
theorem poisson_finite_differences
    {ι : Type*} [Fintype ι] [DecidableEq ι] {h M : ι → ℝ} {i₀ : ι} (hh : ∀ i, 0 < h i)
    (hM : ∀ i, 0 ≤ M i) {N : ℕ} {Ω : Finset (ι → ℤ)} (hΩ : ∀ j ∈ Ω, 0 < j i₀ ∧ j i₀ < N)
    {u f : (ι → ℝ) → ℝ} {u₁ u₂ u₃ : ι → (ι → ℝ) → ℝ} {x : (ι → ℤ) → ι → ℝ}
    (hx : ∀ j i, x j i = j i * h i)
    (hu : ∀ j ∈ Ω, ∀ i, ∀ t ∈ Set.Icc (-h i) (h i),
      HasDerivAt (fun t => u (x j + Pi.single i t)) (u₁ i (x j + Pi.single i t)) t ∧
      HasDerivAt (fun t => u₁ i (x j + Pi.single i t)) (u₂ i (x j + Pi.single i t)) t ∧
      HasDerivAt (fun t => u₂ i (x j + Pi.single i t)) (u₃ i (x j + Pi.single i t)) t)
    (hL : ∀ j ∈ Ω, ∀ i, ∀ s ∈ Set.Icc (-h i) (h i), ∀ t ∈ Set.Icc (-h i) (h i),
      |u₃ i (x j + Pi.single i t) - u₃ i (x j + Pi.single i s)| ≤ M i * |t - s|)
    (hf : ∀ j ∈ Ω, -∑ i, u₂ i (x j) = f (x j)) {U : (ι → ℤ) → ℝ}
    (hU : ∀ j ∈ Ω, -∑ i, (U (j + Pi.single i 1) - 2 * U j + U (j - Pi.single i 1)) / h i ^ 2 =
      f (x j))
    (hU' : ∀ j ∉ Ω, U j = u (x j)) (j : ι → ℤ) :
    |u (x j) - U j| ≤ (N * h i₀) ^ 2 / 96 * ∑ i, M i * h i ^ 2 :=
  abs_poisson_grid_sub_le hh hM hΩ hx hu hL hf hU hU' j

/-! ### Variational problems -/

/-- **The theorem of Lax and Milgram**. -/
theorem lax_milgram_theorem
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (a : V →L[ℝ] V →L[ℝ] ℝ) (f : V →L[ℝ] ℝ) {α : ℝ} (hα : 0 < α) (ha : ∀ v, α * ‖v‖ ^ 2 ≤ a v v) :
    ∃ u, (∀ v, a u v = f v) ∧ ‖u‖ ≤ ‖f‖ / α ∧ ∀ w, (∀ v, a w v = f v) → w = u :=
  lax_milgram a f hα ha

/-- **The lemma of Céa**. -/
theorem cea_lemma
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (a : V →L[ℝ] V →L[ℝ] ℝ) (f : V →L[ℝ] ℝ)
    (Vh : Submodule ℝ V) {u uh : V} {α : ℝ} (hα : 0 < α) (ha : ∀ v, α * ‖v‖ ^ 2 ≤ a v v)
    (hu : ∀ v, a u v = f v) (huh : uh ∈ Vh) (hh : ∀ v ∈ Vh, a uh v = f v) :
    ∀ vh ∈ Vh, ‖u - uh‖ ≤ ‖a‖ / α * ‖u - vh‖ :=
  cea a f Vh hα ha hu huh hh

/-- **The duality argument of Aubin and Nitsche**: `j` is the embedding of `V` in `H`, `z` the
solution of the dual problem with the error as datum, and `zh` a discrete function. -/
theorem aubin_nitsche_duality
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (a : V →L[ℝ] V →L[ℝ] ℝ) (j : V →L[ℝ] H) (Vh : Submodule ℝ V)
    {u uh z zh : V} {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ v ∈ Vh, a (u - uh) v = 0)
    (hz : ∀ v, a v z = ⟪j (u - uh), j v⟫_ℝ) (hzh : zh ∈ Vh)
    (hd : ‖z - zh‖ ≤ ε * ‖j (u - uh)‖) : ‖j (u - uh)‖ ≤ ‖a‖ * ε * ‖u - uh‖ :=
  aubin_nitsche a j Vh hε h hz hzh hd

/-- **The theorem of Babuška (Nečas)**: the two conditions are necessary and sufficient. -/
theorem babuska_theorem
    {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [CompleteSpace V] [CompleteSpace W] (a : V →L[ℝ] W →L[ℝ] ℝ) {β : ℝ}
    (hβ : 0 < β) :
    (∀ f : W →L[ℝ] ℝ, ∃ u, (∀ w, a u w = f w) ∧ ‖u‖ ≤ ‖f‖ / β ∧
      ∀ v, (∀ w, a v w = f w) → v = u) ↔
    (∀ v, β * ‖v‖ ≤ ‖a v‖) ∧ ∀ w, (∀ v, a v w = 0) → w = 0 :=
  babuska_iff a hβ

/-- **The theorem of Brezzi**: the conditions on the kernel and the inf-sup condition are
necessary and sufficient for a saddle point problem to be well posed. -/
theorem brezzi_theorem
    {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q] (a : V →L[ℝ] V →L[ℝ] ℝ)
    (b : V →L[ℝ] Q →L[ℝ] ℝ) :
    (∀ (f : V →L[ℝ] ℝ) (g : Q →L[ℝ] ℝ), ∃! x : V × Q, IsSaddlePoint a b f g x.1 x.2) ↔
    (∃ α > 0, ∀ v ∈ b.ker, α * ‖v‖ ≤ ‖(a v).comp b.ker.subtypeL‖) ∧
      (∀ w ∈ b.ker, (∀ v ∈ b.ker, a v w = 0) → w = 0) ∧ ∃ β > 0, ∀ q, β * ‖q‖ ≤ ‖b.flip q‖ :=
  brezzi_iff a b

/-- **The error of a mixed method** with the discrete inf-sup condition. -/
theorem mixed_methods
    {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] (a : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] Q →L[ℝ] ℝ) (Vh : Submodule ℝ V)
    (Qh : Submodule ℝ Q) [CompleteSpace Vh] [CompleteSpace Qh] {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (ha : ∀ v ∈ Vh, (∀ q ∈ Qh, b v q = 0) → α * ‖v‖ ^ 2 ≤ a v v)
    (hb : ∀ q ∈ Qh, β * ‖q‖ ≤ ‖(b.flip q) ∘L Vh.subtypeL‖) {u uh : V} {p ph : Q} (huh : uh ∈ Vh)
    (hph : ph ∈ Qh) (h1 : ∀ v ∈ Vh, a (u - uh) v + b v (p - ph) = 0)
    (h2 : ∀ q ∈ Qh, b (u - uh) q = 0) {vh : V} (hvh : vh ∈ Vh) {qh : Q} (hqh : qh ∈ Qh) :
    ‖u - uh‖ ≤ (1 + ‖a‖ / α) * (1 + ‖b‖ / β) * ‖u - vh‖ + ‖b‖ / α * ‖p - qh‖ ∧
      ‖p - ph‖ ≤ (1 + ‖b‖ / β) * ‖p - qh‖ + ‖a‖ / β * ‖u - uh‖ :=
  mixed_galerkin_error a b Vh Qh hα hβ ha hb huh hph h1 h2 hvh hqh

/-- **The second lemma of Strang**, for a method with functions that are not in the continuous
space. -/
theorem strang_second_lemma
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {Vh : Submodule ℝ W} {γ : ℝ}
    {lh : Vh →L[ℝ] ℝ} {uh : Vh} {u : W} {ah : W →ₗ[ℝ] Vh →L[ℝ] ℝ} (hγ : 0 < γ)
    (h : ∀ v : Vh, γ * ‖v‖ ≤ ‖ah v‖) (huh : ah uh = lh) (vh : Vh) {δ : ℝ} (hδ : ‖ah (u - vh)‖ ≤ δ) :
    ‖u - uh‖ ≤ ‖u - vh‖ + (δ + ‖lh - ah u‖) / γ :=
  strang_second hγ h huh vh hδ

/-- **The steady Navier-Stokes equations with small data**: `c` is the form of the convection, on
the velocities with zero divergence. The solution exists and is unique. -/
theorem navier_stokes_small_data
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {a : V →L[ℝ] V →L[ℝ] ℝ} {c : V →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ} {f : V →L[ℝ] ℝ} {α : ℝ} (hα : 0 < α)
    (ha : ∀ v, α * ‖v‖ ^ 2 ≤ a v v) (hc : ∀ w v, c w v v = 0) (h : ‖c‖ * ‖f‖ / α ^ 2 < 1) :
    ∃! u, ∀ v, a u v + c u u v = f v :=
  navierStokes_exists hα ha hc h

/-! ### Functions on a mesh of simplices -/

/-- **Korn's inequality** with the constant `√2`, for a displacement that is continuous, of class
`C²` on each simplex and zero on the whole boundary, in any dimension. -/
theorem korn_inequality
    {n : ℕ} {𝒯 κ V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [Fintype κ] {o : OrthonormalBasis κ ℝ V} [Fintype 𝒯] [MeasurableSpace V] {μ : Measure V}
    [BorelSpace V] [μ.IsAddHaarMeasure] {b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V} {𝓑 : Set (Set V)}
    {v : 𝒯 → V → V} (hb : IsConformingMesh b 𝓑) (hv : IsVelocity b 𝓑 v)
    (hv2 : ∀ K, ContDiff ℝ 2 (v K)) :
    gradNorm μ b o (fun K => fderiv ℝ (v K)) ≤ √2 * strainNorm μ b o fun K => fderiv ℝ (v K) :=
  korn hb hv hv2

/-- **The error of conforming elements for linear elasticity**: `v` is the discrete solution and
`w` any discrete displacement. The constant `√(1 + d l / (2 G))` is not bounded in `l`: this is
locking. -/
theorem elasticity_error
    {n : ℕ} {𝒯 κ V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [Fintype κ] {o : OrthonormalBasis κ ℝ V} [Fintype 𝒯] [MeasurableSpace V] {μ : Measure V}
    [BorelSpace V] [μ.IsAddHaarMeasure] {b : 𝒯 → AffineBasis (Fin (n + 2)) ℝ V} {G l : ℝ}
    {𝓓 𝓝 : Set (Set V)} {f : 𝒯 → V → V} {u : V → V} {u' : 𝒯 → V → V →L[ℝ] V}
    {s : κ → 𝒯 → V → V} {s' : κ → 𝒯 → V → V →L[ℝ] V} {𝓥 : Submodule ℝ (𝒯 → V → V)}
    {v w : 𝒯 → V → V} (hG : 0 < G) (hl : 0 ≤ l) (hu : IsElasticSolution b 𝓓 𝓝 o G l f u u' s s')
    (hb : IsConformingMesh b (𝓓 ∪ 𝓝)) (h𝓥 : ∀ v ∈ 𝓥, IsVelocity b 𝓓 v)
    (hv : IsElasticFEM μ b o G l f 𝓥 v) (hw : w ∈ 𝓥) :
    strainNorm μ b o (fun K x => u' K x - fderiv ℝ (v K) x) ≤
      √(1 + Fintype.card κ * l / (2 * G)) *
        strainNorm μ b o fun K x => u' K x - fderiv ℝ (w K) x :=
  elastic_fem_error hG hl hu hb h𝓥 hv hw

end NumericalAnalysis
