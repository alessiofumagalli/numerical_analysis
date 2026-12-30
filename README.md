# numerical_analysis

Foundations of numerical analysis in Lean 4, on top of mathlib, with a LaTeX counterpart.

- Every constant that can be explicit is explicit, and is tracked in the statement.
- Statements are given in normed spaces when possible; matrices are a special case.
- No `sorry`, no axioms beyond `propext`, `Classical.choice` and `Quot.sound`.

| Folder | Content |
| --- | --- |
| `NumericalAnalysis/Analysis` | general inequalities |
| `NumericalAnalysis/LinearAlgebra` | Neumann series, conditioning, diagonal dominance, iterative and descent methods, eigenvalue perturbation |
| `NumericalAnalysis/Nonlinear` | Newton's method |
| `NumericalAnalysis/ODE` | one-step methods, forward Euler |
| `NumericalAnalysis/Approximation` | projections, Lebesgue constant, Lagrange interpolation error |
| `NumericalAnalysis/Quadrature` | midpoint, trapezoidal and composite rules |
| `NumericalAnalysis/Stability` | well-posedness, consistency, stability, convergence |
| `NumericalAnalysis/Variational` | Lax-Milgram, Céa, Fortin's criterion, Brezzi, mixed Galerkin error |
| `blueprint` | LaTeX statements and proofs, each linked to its Lean declaration |

## Build

```
lake exe cache get
lake build --wfail
lake env lean NumericalAnalysis/Audit.lean   # axioms of every theorem
blueprint/check.py                          # LaTeX and Lean agree, citations included
cd blueprint/src && latexmk -pdf print.tex
```

A nightly job repeats these checks with the pinned mathlib and, separately, with the latest one.

## Licence

Apache 2.0. Textbooks are cited as references; the text and the proofs here are written
independently of them.
