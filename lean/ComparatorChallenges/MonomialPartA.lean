/-
Challenge: Theorem app-thm:monomial, part (A): K(θ) = D - S at a generic parameter.
Solution: ConservationLaws.layered.monomial_partA (ConservationLaws/MonomialCount.lean).
-/
import ComparatorChallenges.Defs.Network
import Mathlib.Analysis.Analytic.Basic

namespace ConservationLaws

open scoped Classical

open Module Set

namespace layered

variable {h : ℕ}

/-- **Theorem `app-thm:monomial`, part (A)** (first statement of Theorem `thm:monomial` for
`d_{h-1} ≥ 2`, `d_h = 1`). Let `σ(z) = z^r` with an integer `r ≥ 2`, and let
`d = (d_0, …, d_{h-1}, 1)` with `h ≥ 2` and `d_0, …, d_{h-1} ≥ 2`, without biases. Then there is
a real-analytic function `g` on the parameter space, not identically zero, such that
`K(θ) + S = D` for every `θ` with `g(θ) ≠ 0`. Moreover `K(θ) + S ≤ D` at every `θ`. -/
theorem monomial_partA {r : ℕ} (hr : 2 ≤ r) (hh : 2 ≤ h) (d : Fin (h + 1) → ℕ)
    (hlast : d (Fin.last h) = 1) (hd : ∀ ℓ : Fin (h + 1), ℓ.val < h → 2 ≤ d ℓ) :
    ∃ g : (layered d False).Param → ℝ, AnalyticOnNhd ℝ g univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 →
        ((layered d False).family (fun z => z ^ r) ∅).lieRank θ
          + Fintype.card (layered d False).Hidden = finrank ℝ (layered d False).Param := sorry

end layered

end ConservationLaws
