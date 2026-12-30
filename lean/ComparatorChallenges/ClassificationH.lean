/-
Challenge: Proposition prop:classH / app-prop:classH (classification of property (H)).
Solutions: ConservationLaws.propertyH_iff_powerAbout_or_exp, ConservationLaws.analytic_propertyH_iff
(ConservationLaws/ClassH.lean).
-/
import ComparatorChallenges.Defs.PropertyH
import Mathlib.Analysis.Analytic.Basic

namespace ConservationLaws

open Set Filter Topology

/-- **Proposition `prop:classH` / `app-prop:classH`, first statement.** Let `σ` be continuous,
`C¹` outside of the finite set `K` of kinks, and not identically zero. Then `σ` has property
(H) if and only if it is a power about a point, `c₊ (z - z₀)^r` for `z ≥ z₀` and
`c₋ (z₀ - z)^r` for `z ≤ z₀` with `r > 0` and `(c₊, c₋) ≠ (0, 0)`, or an exponential
`c e^{γ z}` with `c, γ ≠ 0`. -/
theorem propertyH_iff_powerAbout_or_exp {σ : ℝ → ℝ} {K : Set ℝ} (hσ : IsActivation σ K)
    (h0 : σ ≠ 0) :
    (∃ p q r : ℝ, PropertyHOff K σ p q r) ↔
      (∃ z₀ r cp cm : ℝ, 0 < r ∧ (cp ≠ 0 ∨ cm ≠ 0) ∧ σ = powerAbout cp cm z₀ r) ∨
      (∃ c γ : ℝ, c ≠ 0 ∧ γ ≠ 0 ∧ σ = fun z => c * Real.exp (γ * z)) := sorry

/-- **Proposition `prop:classH` / `app-prop:classH`, third statement.** A real-analytic
function `σ ≠ 0` has property (H) if and only if `σ(z) = c (z - z₀)^n` with an integer
`n ≥ 1`, or `σ(z) = c e^{γ z}` (with `c ≠ 0`, and `γ ≠ 0` in the second case). -/
theorem analytic_propertyH_iff {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ) (h0 : σ ≠ 0) :
    (∃ p q r : ℝ, PropertyH σ p q r) ↔
      (∃ (c z₀ : ℝ) (n : ℕ), c ≠ 0 ∧ n ≠ 0 ∧ σ = fun z => c * (z - z₀) ^ n) ∨
      (∃ c γ : ℝ, c ≠ 0 ∧ γ ≠ 0 ∧ σ = fun z => c * Real.exp (γ * z)) := sorry

end ConservationLaws
