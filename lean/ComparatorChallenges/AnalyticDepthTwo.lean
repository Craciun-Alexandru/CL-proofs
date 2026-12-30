/-
Challenge: Theorem thm:analytic / app-thm:analytic / an-main for networks with ONE HIDDEN LAYER
(architectures (d_0, d_1, d_2)), for every real-analytic activation with exactly the hypotheses of
the statements withBiases / withoutBiases of the library: full Lie rank at some parameter, full
Lie rank on a dense open set of parameters, and no nonconstant C¹ conservation law on a connected
open set of parameters, with and without biases.
Solutions: ConservationLaws.AnalyticStatement.withBiases_two, withoutBiases_two,
generic_withBiases_two, generic_withoutBiases_two, noLaw_withBiases_two, noLaw_withoutBiases_two
(ConservationLaws/AnalyticDepthTwo.lean).
-/
import ComparatorChallenges.Defs.Network
import ComparatorChallenges.Defs.PropertyH
import Mathlib.Analysis.Analytic.Basic

namespace ConservationLaws

open scoped RealInnerProductSpace Gradient Classical

open Set Module

namespace AnalyticStatement

/-- **Theorem `an-main` with biases, one hidden layer** (`thm:analytic`): for every real-analytic
nonconstant `σ` without property (H), every architecture `(d_0, d_1, d_2)` with biases has full
Lie rank at some parameter. -/
theorem withBiases_two {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hc : ¬ ∃ c : ℝ, σ = fun _ => c) (hH : ¬ ∃ p q r : ℝ, PropertyH σ p q r)
    (d : Fin (2 + 1) → ℕ) (hd : ∀ ℓ, 0 < d ℓ) :
    ∃ θ : (layered d True).Param,
      ((layered d True).family σ ∅).lieRank θ = finrank ℝ (layered d True).Param := sorry

/-- **Theorem `an-main` without biases, one hidden layer** (`thm:analytic`): for every
real-analytic `σ` which is not affine and does not have property (H₀), every architecture
`(d_0, d_1, d_2)` without biases has full Lie rank at some parameter. -/
theorem withoutBiases_two {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hc : ¬ ∃ a b : ℝ, σ = fun z => a * z + b) (hH : ¬ ∃ p r : ℝ, PropertyH σ p 0 r)
    (d : Fin (2 + 1) → ℕ) (hd : ∀ ℓ, 0 < d ℓ) :
    ∃ θ : (layered d False).Param,
      ((layered d False).family σ ∅).lieRank θ = finrank ℝ (layered d False).Param := sorry

/-- **Theorem `an-main` with biases, one hidden layer, generic form**: full Lie rank on a
dense open set of parameters. -/
theorem generic_withBiases_two {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hc : ¬ ∃ c : ℝ, σ = fun _ => c) (hH : ¬ ∃ p q r : ℝ, PropertyH σ p q r)
    (d : Fin (2 + 1) → ℕ) (hd : ∀ ℓ, 0 < d ℓ) :
    IsOpen {θ | ((layered d True).family σ ∅).lieRank θ = finrank ℝ (layered d True).Param} ∧
      Dense {θ | ((layered d True).family σ ∅).lieRank θ = finrank ℝ (layered d True).Param} := sorry

/-- **Theorem `an-main` without biases, one hidden layer, generic form**: full Lie rank on a
dense open set of parameters. -/
theorem generic_withoutBiases_two {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hc : ¬ ∃ a b : ℝ, σ = fun z => a * z + b) (hH : ¬ ∃ p r : ℝ, PropertyH σ p 0 r)
    (d : Fin (2 + 1) → ℕ) (hd : ∀ ℓ, 0 < d ℓ) :
    IsOpen {θ | ((layered d False).family σ ∅).lieRank θ = finrank ℝ (layered d False).Param} ∧
      Dense {θ | ((layered d False).family σ ∅).lieRank θ = finrank ℝ (layered d False).Param} := sorry

/-- **Theorem `thm:analytic` with biases, one hidden layer, in the form about `C¹` laws**:
every `C¹` function on a connected open set of parameters whose gradient is orthogonal to all
fields `∇_θ f^o_θ(x)` is constant. -/
theorem noLaw_withBiases_two {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hc : ¬ ∃ c : ℝ, σ = fun _ => c) (hH : ¬ ∃ p q r : ℝ, PropertyH σ p q r)
    (d : Fin (2 + 1) → ℕ) (hd : ∀ ℓ, 0 < d ℓ) {U : Set (layered d True).Param}
    (hU : IsOpen U) (hconn : IsPreconnected U) {H : (layered d True).Param → ℝ}
    (hH1 : ContDiffOn ℝ 1 H U)
    (horth : ∀ θ ∈ U, ∀ x o, ⟪∇ H θ, ((layered d True).family σ ∅).field θ x o⟫ = 0)
    {θ θ' : (layered d True).Param} (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' := sorry

/-- **Theorem `thm:analytic` without biases, one hidden layer, in the form about `C¹` laws**:
every `C¹` function on a connected open set of parameters whose gradient is orthogonal to all
fields `∇_θ f^o_θ(x)` is constant. -/
theorem noLaw_withoutBiases_two {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hc : ¬ ∃ a b : ℝ, σ = fun z => a * z + b) (hH : ¬ ∃ p r : ℝ, PropertyH σ p 0 r)
    (d : Fin (2 + 1) → ℕ) (hd : ∀ ℓ, 0 < d ℓ) {U : Set (layered d False).Param}
    (hU : IsOpen U) (hconn : IsPreconnected U) {H : (layered d False).Param → ℝ}
    (hH1 : ContDiffOn ℝ 1 H U)
    (horth : ∀ θ ∈ U, ∀ x o, ⟪∇ H θ, ((layered d False).family σ ∅).field θ x o⟫ = 0)
    {θ θ' : (layered d False).Param} (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' := sorry

end AnalyticStatement

end ConservationLaws
