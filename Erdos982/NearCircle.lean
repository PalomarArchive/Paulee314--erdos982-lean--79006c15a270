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
`Erdos982.erdos_982.variants.concyclic` in google-deepmind/formal-conjectures,
`FormalConjectures/ErdosProblems/982.lean` (commit `a1d76ef`). Everything else in this file is new.
-/
module

public import Erdos982.Stability

/-!
# Erdős Problem 982 for points near a circle

`near_circle`: let `p : Fin n → ℝ²` lie in the annulus `R (1 - ε) ≤ dist (p j) c ≤ R (1 + ε)` with
pairwise distances at least `s`, where `8 ε (1 + ε) R² < s² (1 - ε)`. Then every point has at least
`⌊n / 2⌋` distinct distances to the other points. Convexity is not used. For `ε = 0` this is the
concyclic case.

The proof moves the points to `ℂ` by `v ↦ (v - c) / R` and applies `Erdos982.no_three_equidistant`
from `Erdos982/Stability.lean`: no point has three others at one distance, so the counting identity
`two_mul_card_distSet_ge` gives `n - 1 ≤ 2 K`.
-/

@[expose] public section

open Finset

namespace Erdos982

/-- The point `(v - c) / R` of the plane, as a complex number. -/
noncomputable def toC (c : EuclideanSpace ℝ (Fin 2)) (R : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ⟨(v 0 - c 0) / R, (v 1 - c 1) / R⟩

theorem dist_toC (c : EuclideanSpace ℝ (Fin 2)) {R : ℝ} (hR : 0 < R)
    (u v : EuclideanSpace ℝ (Fin 2)) : dist (toC c R u) (toC c R v) = dist u v / R := by
  have h1 : dist (toC c R u) (toC c R v) = √(((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2) / R ^ 2) := by
    rw [Complex.dist_eq_re_im]
    congr 1
    dsimp only [toC]
    rw [div_sub_div_same, div_sub_div_same, div_pow, div_pow, ← add_div]
    congr 1
    ring
  have h2 : dist u v = √((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2) := by
    rw [EuclideanSpace.dist_eq]
    congr 1
    simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]
  rw [h1, h2, Real.sqrt_div (by positivity), Real.sqrt_sq hR.le]

theorem norm_toC (c : EuclideanSpace ℝ (Fin 2)) {R : ℝ} (hR : 0 < R)
    (v : EuclideanSpace ℝ (Fin 2)) : ‖toC c R v‖ = dist v c / R := by
  have h0 : toC c R c = 0 := by
    apply Complex.ext <;> simp [toC]
  rw [← dist_toC c hR v c, h0, dist_zero_right]

/-- **Erdős Problem 982 near a circle.** Points in the annulus `R (1 - ε) ≤ dist (p j) c ≤ R (1 + ε)`,
pairwise at least `s` apart, with `8 ε (1 + ε) R² < s² (1 - ε)`: every point has at least `⌊n / 2⌋`
distinct distances to the other points. -/
theorem near_circle {n : ℕ} (p : Fin n → EuclideanSpace ℝ (Fin 2))
    (c : EuclideanSpace ℝ (Fin 2)) (R ε s : ℝ) (hR : 0 < R) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hs0 : 0 ≤ s) (hs : 8 * ε * (1 + ε) * R ^ 2 < s ^ 2 * (1 - ε))
    (hann : ∀ j, R * (1 - ε) ≤ dist (p j) c ∧ dist (p j) c ≤ R * (1 + ε))
    (hsep : ∀ j k, j ≠ k → s ≤ dist (p j) (p k)) (i : Fin n) :
    { d : ℝ | ∃ j : Fin n, j ≠ i ∧ d = dist (p i) (p j) }.ncard ≥ n / 2 := by
  rw [ncard_eq_card_distSet]
  have hs' : 8 * ε * (1 + ε) < (s / R) ^ 2 * (1 - ε) := by
    rw [div_pow, div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
    exact hs
  have hfann : ∀ j, 1 - ε ≤ ‖toC c R (p j)‖ ∧ ‖toC c R (p j)‖ ≤ 1 + ε := by
    intro j
    rw [norm_toC c hR]
    refine ⟨(le_div_iff₀ hR).2 ?_, (div_le_iff₀ hR).2 ?_⟩
    · linarith [(hann j).1]
    · linarith [(hann j).2]
  have hfsep : ∀ j k, j ≠ k → s / R ≤ dist (toC c R (p j)) (toC c R (p k)) := by
    intro j k hjk
    rw [dist_toC c hR]
    exact div_le_div_of_nonneg_right (hsep j k hjk) hR.le
  have key : n - 1 ≤ 2 * #(distSet p i) := by
    apply two_mul_card_distSet_ge
    intro r
    by_contra hcon
    push Not at hcon
    obtain ⟨j, k, l, hj, hk, hl, hjk, hjl, hkl⟩ := Finset.two_lt_card_iff.1 hcon
    rw [Finset.mem_filter] at hj hk hl
    refine no_three_equidistant hε0 hε1 (div_nonneg hs0 hR.le) hs' (hfann i) (hfann j) (hfann k)
      (hfann l) (hfsep j k hjk) (hfsep j l hjl) (hfsep k l hkl) ⟨?_, ?_⟩
    · rw [dist_toC c hR, dist_toC c hR, hj.2, hk.2]
    · rw [dist_toC c hR, dist_toC c hR, hk.2, hl.2]
  omega

end Erdos982
