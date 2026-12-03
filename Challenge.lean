/-
Copyright 2025 The Formal Conjectures Authors.
Copyright 2026 Paul Lee.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Adaptation notice: the conclusion of `near_circle` is the conclusion of
Adaptation notice: the conclusion of the statement below is the conclusion of
`Erdos982.erdos_982.variants.concyclic` in google-deepmind/formal-conjectures,
`FormalConjectures/ErdosProblems/982.lean` (commit `a1d76ef`); the hypotheses are new.
-/
module

public import Mathlib

/-!
# Erdős Problem 982 for points near a circle

Erdős Problem 982 (<https://www.erdosproblems.com/982>) asks whether every convex polygon with `n`
vertices has a vertex with at least `⌊n / 2⌋` different distances to the other vertices. The
problem is open.

`erdos_982.variants.near_circle` states that the conclusion holds at every point, without
convexity, when the points are close enough to a circle relative to their separation: they lie in
the annulus `R (1 - ε) ≤ dist (p j) c ≤ R (1 + ε)`, are pairwise at least `s` apart, and
`8 ε (1 + ε) R² < s² (1 - ε)`. For `ε = 0` this is the concyclic variant recorded in
formal-conjectures.
-/

@[expose] public section

namespace Erdos982

/--
Erdős Problem 982 for points near a circle. Let $n$ points of the plane lie in the annulus
$R(1-\varepsilon) \le |p_j - c| \le R(1+\varepsilon)$ and be pairwise at least $s$ apart, with
$8\varepsilon(1+\varepsilon)R^2 < s^2(1-\varepsilon)$. Then every point has at least
$\lfloor\frac{n}{2}\rfloor$ different distances to the other points.
This does not require convexity. For $\varepsilon = 0$ it is the concyclic case.
-/
theorem erdos_982.variants.near_circle {n : ℕ} (p : Fin n → EuclideanSpace ℝ (Fin 2))
    (c : EuclideanSpace ℝ (Fin 2)) (R ε s : ℝ) (hR : 0 < R) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hs0 : 0 ≤ s) (hs : 8 * ε * (1 + ε) * R ^ 2 < s ^ 2 * (1 - ε))
    (hann : ∀ j, R * (1 - ε) ≤ dist (p j) c ∧ dist (p j) c ≤ R * (1 + ε))
    (hsep : ∀ j k, j ≠ k → s ≤ dist (p j) (p k)) (i : Fin n) :
    { d : ℝ | ∃ j : Fin n, j ≠ i ∧ d = dist (p i) (p j) }.ncard ≥ n / 2 := by
  sorry

end Erdos982
