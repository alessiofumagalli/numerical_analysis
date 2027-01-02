# numerical_analysis

Foundations of numerical analysis in Lean 4, on top of mathlib, with a LaTeX counterpart.

- Every constant that can be explicit is explicit, and is tracked in the statement.
- Statements are given in normed spaces when possible; matrices are a special case.
- No `sorry`, no axioms beyond `propext`, `Classical.choice` and `Quot.sound`.

| Folder | Content |
| --- | --- |
| `NumericalAnalysis/Analysis` | general inequalities, symmetry of the derivatives and Taylor's formula in several variables, convex combinations of values, Richardson extrapolation |
| `NumericalAnalysis/Analysis/InnerProductSpace` | conjugate gradient, GMRES, inexact products and variable preconditioners (GMRES, flexible CG) |
| `NumericalAnalysis/Analysis/Matrix` | Cholesky, growth of the entries in the elimination, QR, least squares, QR iteration with shifts (explicit rates of convergence) |
| `NumericalAnalysis/LinearAlgebra` | Neumann series, conditioning, diagonal dominance, iterative and descent methods, subspace correction (Schwarz, two grids), complementarity problems, backward error, approximate preconditioners, power method, eigenvalue perturbation, mimetic inner products, strain, stress and compliance |
| `NumericalAnalysis/LinearAlgebra/Matrix` | LU, partial pivoting, SOR, also with projection, perturbations by components, scaling by the diagonal |
| `NumericalAnalysis/MeasureTheory` | integrals on simplices, divergence theorem, trace inequality and Poincaré's inequality on convex sets with explicit constants, Stokes' theorem for differential forms |
| `NumericalAnalysis/FloatingPoint` | formats and rounding to nearest, accumulation of rounding errors, error-free transformations (Sterbenz, Dekker, TwoSum in any base), sums in any order and with mixed precision, compensated sums (Kahan, Ogita-Rump-Oishi), solution of linear systems, method of Cholesky (backward error, breakdown, matrices rounded to low precision), iterative refinement in mixed precision, residual gap of CG and similar methods, random rounding errors (mean, variance, exponential tails) and stochastic rounding |
| `NumericalAnalysis/Nonlinear` | bisection, fixed point iterations, Newton (also with errors: several precisions, inexact Newton methods), secant, L-scheme (Richards' equation), fixed-stress splitting (Biot's equations) |
| `NumericalAnalysis/ODE` | one-step methods, Euler, theta method, Heun, explicit Runge-Kutta, Adams-Bashforth, linear multistep methods (zero-stability, order, Dahlquist's theorem), leapfrog scheme for Maxwell's equations |
| `NumericalAnalysis/Approximation` | projections, Lebesgue constant, interpolation with nodes of any multiplicity (Newton's form, divided differences, errors; Lagrange and Hermite as cases), piecewise linear interpolation, splines (space of any degree; cubic splines: minimal energy, existence, sharp error estimates), B-splines (Marsden's identity, basis, divided differences, derivatives), Schoenberg's operator |
| `NumericalAnalysis/Quadrature` | midpoint, trapezoidal, Simpson, composite, interpolatory, symmetric and Gauss rules (also with weights), with explicit constants |
| `NumericalAnalysis/FiniteDifference` | Poisson problem, heat equation (theta method) and transport equation (upwind, Lax-Friedrichs, Lax-Wendroff), in any dimension; exponential fitting for advection and diffusion in 1D (Scharfetter-Gummel); mimetic finite differences on polyhedral meshes |
| `NumericalAnalysis/FiniteElement` | linear elements: 1D problem, interpolation on simplices of any dimension; Lagrange elements of any degree, cubic Hermite element, Crouzeix-Raviart element, bubbles, MINI and Bernardi-Raugel elements on simplices of any dimension; quasi-interpolation on simplicial meshes, divergence theorem and integration by parts on a mesh, discrete inf-sup condition of the Bernardi-Raugel, MINI and Taylor-Hood elements for the Stokes problem; split of a mesh with the barycentres, right inverse of the divergence on it and the Scott-Vogelius pair (velocities with divergence exactly zero); Crouzeix-Raviart method for the Poisson problem (error estimate robust in the coefficient) and its equivalence with the mixed method RT0; SUPG, GLS and Douglas-Wang stabilization of advection-diffusion-reaction with linear elements; error estimates for the Stokes problem (stable pairs, and continuous linear elements with the Brezzi-Pitkäranta stabilization); linear elasticity (Korn's inequality, error of conforming elements, locking, displacement-pressure form robust for nearly incompressible materials); mixed elements for elasticity with weakly imposed symmetry, in any dimension: Arnold-Falk-Winther, and elements from stable pairs for the Stokes problem (Taylor-Hood, MINI), with error estimates robust for nearly incompressible materials; symmetric stresses on the split of a mesh (Johnson-Křížek-Mercier element, in any dimension), with the same kind of estimates; symmetric matrices with given normal-normal components (elements of Hellan-Herrmann-Johnson and Pechstein-Schöberl, in any dimension) and the principle of virtual work for displacements with only tangential continuity; the Pechstein-Schöberl element (TDNNS) on a mesh, in any dimension: inf-sup condition with the jumps, existence, uniqueness and first order error with explicit constants; RT0 on simplices and boxes, BDM1 on simplices (any dimension) and quadrilaterals; Nédélec's edge elements of both kinds on simplices (any dimension); Regge elements of lowest order on simplices (any dimension); Whitney forms (lowest order finite element exterior calculus) with interpolation error in every degree |
| `NumericalAnalysis/FiniteVolume` | on general meshes: monotone schemes for conservation laws, two-point flux for diffusion |
| `NumericalAnalysis/Stability` | well-posedness, consistency, stability, convergence |
| `NumericalAnalysis/Variational` | Lax-Milgram, Céa, Aubin-Nitsche, Strang, interior penalty discontinuous Galerkin, virtual elements (abstract), stabilization with the residual (SUPG, GLS, Douglas-Wang), stabilized mixed methods, grad-div, Babuška, Xu-Zikatanov, Fortin's criterion and its converse, saddle point problems (Brezzi's conditions, minimization, perturbation and penalty, mixed Galerkin error, stabilization, Uzawa), Oseen and Navier-Stokes for small data, linear elasticity in the displacements and in the stresses (Hellinger-Reissner), Hilbert complexes and the mixed Hodge Laplacian, the curl-curl problem and Maxwell's eigenvalues, fully discrete parabolic problems |
| `blueprint` | LaTeX statements and proofs, each linked to its Lean declaration |

## Build

```
lake exe cache get
./check.sh            # build, axioms, LaTeX against Lean, linters
scripts/recheck.sh    # every proof again with independent kernels (needs bubblewrap)
./blueprint/build.sh  # the PDF, in blueprint/numerical_analysis.pdf
```

## What is checked

The levels are those of [Validating a Lean proof](https://lean-lang.org/doc/reference/latest/ValidatingProofs/).
The jobs marked with a star run every night, the other ones also at every push.

| Question | Check |
| --- | --- |
| Is every theorem proved? | `lake build --wfail`: no `sorry`, no warning |
| From which axioms? | `scripts/audit.lean`: only `propext`, `Classical.choice`, `Quot.sound` |
| Is the kernel of Lean right? | `scripts/recheck.sh`*: every declaration, with all that it uses in mathlib, is checked again by `lake check --paranoid` with six kernels: the official one, its paranoid version, `lean4lean`, `nanoda`, `con-leche`, `con-ron`. A false theorem, added without the kernel, has to be rejected. The library uses Lean 4.37.1 because `nanoda` and `lean4lean` are [suspended in Lean 4.38](https://github.com/leanprover/lean4/pull/16903) |
| Does every proof prove its statement? | `scripts/statements.sh`*: `lake comparator` compares every theorem with the same sources compiled without the proofs |
| Do the main theorems say what they should? | [`Challenge.lean`](Challenge.lean) has only statements and definitions and imports only mathlib: it is the file to read. `lake comparator --paranoid`* checks that [`Solution.lean`](Solution.lean) proves exactly those statements |
| Can the hypotheses be satisfied? Do the definitions mean what they should? | `NumericalAnalysisTest` (`lake test`): numbers computed by hand, meshes and exact solutions that satisfy the hypotheses, examples where a hypothesis does not hold and the conclusion is false |
| Is everything tested? | `scripts/coverage.lean`, at every push: each definition and each theorem needs two tests, or the check fails. There are no exceptions |
| Are the constants the right ones? | `scripts/numerics.py`, at every push: bounds on random simplices, polynomials, matrices and on a mesh, computed again without Lean. Where a constant is optimal the two sides are equal |
| Does the LaTeX say what Lean proves? | `blueprint/check.py`: the same declarations, and every result used by a proof is cited |
| Does a theorem repeat another one? | `scripts/redundant.lean`: no theorem follows in one step from another one of the library, unless its proof says so |
| Is the code clean? | `lake lint` and the linters of mathlib |
| Does it still work with today's mathlib? | a separate job* |

No tool can tell whether a statement means what its author had in mind: this needs a reader. For
the theorems that are not in `Challenge.lean` the statement is the one in the library.

## Licence

Apache 2.0. Textbooks are cited as references; the text and the proofs here are written
independently of them.
