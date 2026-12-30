/-
Challenge: Theorem app-m-thm:ext (ii) (Theorem thm:complete for σ = c (z - z_0)^r, r ≥ 2).
Solution: ConservationLaws.layered.monomial_bias (ConservationLaws/BiasCount.lean).
-/
import ComparatorChallenges.Defs.Network
import Mathlib.Analysis.Analytic.Basic

namespace ConservationLaws

open scoped Classical ContDiff

open Module Set

namespace layered

variable {h : ℕ}

/-- **Theorem `app-m-thm:ext` (ii)** (the case of monomials of degree at least two of Theorem
`thm:complete`). Let `σ(z) = c (z - z_0)^r` with `c ≠ 0` and an integer `r ≥ 2`, and let
`d = (d_0, …, d_h)` be any architecture with biases (`h ≥ 1` layers of weights, positive
widths). Then there is a real-analytic function `g` on the parameter space, not identically
zero, such that `K(θ) + S = D` for every `θ` with `g(θ) ≠ 0`. -/
theorem monomial_bias {cc : ℝ} (hcc : cc ≠ 0) (z₀ : ℝ) {r : ℕ} (hr : 2 ≤ r) (hh : 1 ≤ h)
    (d : Fin (h + 1) → ℕ) (hd : ∀ ℓ, 0 < d ℓ) :
    ∃ g : (layered d True).Param → ℝ, AnalyticOnNhd ℝ g univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 →
        ((layered d True).family (fun z => cc * (z - z₀) ^ r) ∅).lieRank θ
          + Fintype.card (layered d True).Hidden = finrank ℝ (layered d True).Param := sorry

end layered

end ConservationLaws
