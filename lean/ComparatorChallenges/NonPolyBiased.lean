/-
Challenge: Theorem app-thm:nonpoly with biases, by the argument of the paper: σ real analytic on
ℝ, not a polynomial (IsPoly, copied below), and without property (H), respectively not of the
form c e^{γ z}; every C¹ conservation law of a layered network with biases, h ≥ 2, on a
connected open set is constant.
Solutions: ConservationLaws.NonPoly.noLaw_withBiases_nonPoly_unified,
noLaw_withBiases_nonPoly_notExp (ConservationLaws/NonPoly/BiasedR.lean).
-/
import ComparatorChallenges.Defs.Network
import ComparatorChallenges.Defs.PropertyH
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.SpecialFunctions.Exp

namespace ConservationLaws

open scoped Classical Topology

open Module

namespace AnalyticStatement

/-- `σ` is a polynomial function. -/
def IsPoly (σ : ℝ → ℝ) : Prop := ∃ P : Polynomial ℝ, σ = fun z => P.eval z

end AnalyticStatement

end ConservationLaws

namespace ConservationLaws

namespace NonPoly

open scoped RealInnerProductSpace Gradient Topology ContDiff Classical

open Set Module Filter Polynomial Metric AnalyticStatement

variable {h : ℕ} {d : Fin (h + 1) → ℕ} {wb : Prop}

/-- **Theorem `app-thm:nonpoly` with biases, in the form about `C¹` laws.** Let `σ` be real
analytic on `ℝ`, not a polynomial and without property (H) (in particular not of the form
`c e^{γ z}`). Then every `C¹` conservation law of a layered network with biases of depth at least
two on a connected open set is constant. -/
theorem noLaw_withBiases_nonPoly_unified {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hH : ¬ ∃ p q r : ℝ, PropertyH σ p q r) (hP : ¬ IsPoly σ)
    (d : Fin (h + 1) → ℕ) (hh : 2 ≤ h) (hd : ∀ ℓ, 0 < d ℓ) {U : Set (layered d True).Param}
    (hU : IsOpen U) (hconn : IsPreconnected U) {H : (layered d True).Param → ℝ}
    (hH1 : ContDiffOn ℝ 1 H U)
    (horth : ∀ θ ∈ U, ∀ x o, ⟪∇ H θ, ((layered d True).family σ ∅).field θ x o⟫ = 0)
    {θ θ' : (layered d True).Param} (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' := sorry

/-- **Theorem `app-thm:nonpoly` with biases**, with the hypothesis of the paper: `σ` real analytic
on `ℝ`, not a polynomial and not of the form `c e^{γ z}`. -/
theorem noLaw_withBiases_nonPoly_notExp {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hP : ¬ IsPoly σ) (hE : ¬ ∃ c γ : ℝ, σ = fun z => c * Real.exp (γ * z))
    (d : Fin (h + 1) → ℕ) (hh : 2 ≤ h) (hd : ∀ ℓ, 0 < d ℓ) {U : Set (layered d True).Param}
    (hU : IsOpen U) (hconn : IsPreconnected U) {H : (layered d True).Param → ℝ}
    (hH1 : ContDiffOn ℝ 1 H U)
    (horth : ∀ θ ∈ U, ∀ x o, ⟪∇ H θ, ((layered d True).family σ ∅).field θ x o⟫ = 0)
    {θ θ' : (layered d True).Param} (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' := sorry

end NonPoly

end ConservationLaws
