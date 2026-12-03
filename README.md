# Erdős Problem 982 for points near a circle (Lean 4)

[Erdős Problem 982](https://www.erdosproblems.com/982) asks whether every convex polygon with n
vertices has a vertex with at least ⌊n/2⌋ distinct distances to the other vertices. The problem is
open.

This repository proves a special case in Lean 4 with Mathlib. It extends the concyclic variant
recorded in [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/982.lean).

**Theorem** (`Erdos982.erdos_982.variants.near_circle`). Let n points of the plane lie in the
annulus R(1 − ε) ≤ |p − c| ≤ R(1 + ε) with 0 ≤ ε < 1 and R > 0, and be pairwise at least s apart.
If 8ε(1 + ε)R² < s²(1 − ε), then every point has at least ⌊n/2⌋ distinct distances to the other
points. Convexity is not used. For ε = 0 this is the concyclic case.

## Files

| File | Contents |
|---|---|
| `Challenge.lean` | The statement, with `sorry`. Imports Mathlib only. |
| `Solution.lean` | The same statement, proved. |
| `Erdos982/Counting.lean` | Counting lemmas; `distSet` and its link to the set in the statement. |
| `Erdos982/Ledger.lean` | The identity (n − 1) + s₁ = 2K + L at each point; no three equidistant gives n − 1 ≤ 2K. |
| `Erdos982/Stability.lean` | The geometric step on the unit circle: under the hypothesis no point has three others at one distance. |
| `Erdos982/NearCircle.lean` | Transfer to a general circle in the Euclidean plane. |
| `AxiomAudit.lean` | Prints the axioms of the main results. |
| `comparator.json`, `formalization.yaml` | Configuration and metadata for the Palomar registry. |

## Build

```
lake exe cache get
lake build
```

Lean `v4.36.0-rc1`, Mathlib `v4.36.0-rc1`. The compared theorem depends only on `propext`,
`Classical.choice` and `Quot.sound`.

## Context

The result is part of a longer status report on Erdős Problem 982:
[Paulee314/erdos982](https://github.com/Paulee314/erdos982), folder `partial-results-2026-12`
(doi:10.5281/zenodo.24770953). The report does not solve the problem.

## Credits and AI use

The Lean code and the informal argument were produced by Anthropic's Claude models at the author's
direction; see `formalization.yaml` for details. Statement of the problem and of the concyclic
variant: google-deepmind/formal-conjectures (Apache-2.0).

## Licence

Apache-2.0.
