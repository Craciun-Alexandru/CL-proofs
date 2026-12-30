/-
Challenge: Theorem thm:analytic / app-thm:analytic / an-main IN FULL: every real-analytic
activation, every architecture (d_0, …, d_h) with h ≥ 2. With biases: σ not constant and without
property (H). Without biases: σ not affine and without property (H₀). In each case: full Lie rank
at some parameter, full Lie rank on a dense open set of parameters, and no nonconstant C¹
conservation law on a connected open set of parameters.
Solutions: ConservationLaws.AnalyticStatement.withBiases_main, withoutBiases_main,
generic_withBiases_main, generic_withoutBiases_main, noLaw_withBiases_main,
noLaw_withoutBiases_main (ConservationLaws/AnalyticMain.lean).
-/
import ComparatorChallenges.Defs.Network
import ComparatorChallenges.Defs.PropertyH
import Mathlib.Analysis.Analytic.Basic

namespace ConservationLaws

open scoped RealInnerProductSpace Gradient Classical

open Set Module

namespace AnalyticStatement

variable {h : ℕ}

/-- **Theorem `an-main` with biases** (`thm:analytic`, `app-thm:analytic`): a real-analytic
nonconstant `σ` without property (H) has full Lie rank at some parameter of every layered
architecture `(d_0, …, d_h)` with biases, `h ≥ 2`. -/
theorem withBiases_main {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hc : ¬ ∃ c : ℝ, σ = fun _ => c) (hH : ¬ ∃ p q r : ℝ, PropertyH σ p q r)
    (d : Fin (h + 1) → ℕ) (hh : 2 ≤ h) (hd : ∀ ℓ, 0 < d ℓ) :
    ∃ θ : (layered d True).Param,
      ((layered d True).family σ ∅).lieRank θ = finrank ℝ (layered d True).Param := sorry

/-- **Theorem `an-main` with biases, generic form**: the parameters of full Lie rank form a
dense open set. -/
theorem generic_withBiases_main {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hc : ¬ ∃ c : ℝ, σ = fun _ => c) (hH : ¬ ∃ p q r : ℝ, PropertyH σ p q r)
    (d : Fin (h + 1) → ℕ) (hh : 2 ≤ h) (hd : ∀ ℓ, 0 < d ℓ) :
    IsOpen {θ | ((layered d True).family σ ∅).lieRank θ = finrank ℝ (layered d True).Param} ∧
      Dense {θ | ((layered d True).family σ ∅).lieRank θ = finrank ℝ (layered d True).Param} := sorry

/-- **Theorem `thm:analytic` with biases, in the form about `C¹` laws**: every `C¹` function on
a connected open set of parameters whose gradient is orthogonal to all fields
`∇_θ f^o_θ(x)` is constant. -/
theorem noLaw_withBiases_main {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hc : ¬ ∃ c : ℝ, σ = fun _ => c) (hH : ¬ ∃ p q r : ℝ, PropertyH σ p q r)
    (d : Fin (h + 1) → ℕ) (hh : 2 ≤ h) (hd : ∀ ℓ, 0 < d ℓ) {U : Set (layered d True).Param}
    (hU : IsOpen U) (hconn : IsPreconnected U) {H : (layered d True).Param → ℝ}
    (hH1 : ContDiffOn ℝ 1 H U)
    (horth : ∀ θ ∈ U, ∀ x o, ⟪∇ H θ, ((layered d True).family σ ∅).field θ x o⟫ = 0)
    {θ θ' : (layered d True).Param} (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' := sorry

/-- **Theorem `an-main` without biases** (`thm:analytic`, `app-thm:analytic`): a real-analytic `σ` which is not
affine and has no property (H₀) has full Lie rank at some parameter of every layered
architecture without biases, `h ≥ 2`. -/
theorem withoutBiases_main {σ : ℝ → ℝ}
    (hσ : AnalyticOnNhd ℝ σ univ) (hc : ¬ ∃ a b : ℝ, σ = fun z => a * z + b)
    (hH : ¬ ∃ p r : ℝ, PropertyH σ p 0 r) (d : Fin (h + 1) → ℕ) (hh : 2 ≤ h)
    (hd : ∀ ℓ, 0 < d ℓ) :
    ∃ θ : (layered d False).Param,
      ((layered d False).family σ ∅).lieRank θ = finrank ℝ (layered d False).Param := sorry

/-- **Theorem `an-main` without biases, generic form**: the parameters of full Lie rank form a
dense open set. -/
theorem generic_withoutBiases_main {σ : ℝ → ℝ}
    (hσ : AnalyticOnNhd ℝ σ univ) (hc : ¬ ∃ a b : ℝ, σ = fun z => a * z + b)
    (hH : ¬ ∃ p r : ℝ, PropertyH σ p 0 r) (d : Fin (h + 1) → ℕ) (hh : 2 ≤ h)
    (hd : ∀ ℓ, 0 < d ℓ) :
    IsOpen {θ | ((layered d False).family σ ∅).lieRank θ = finrank ℝ (layered d False).Param} ∧
      Dense {θ | ((layered d False).family σ ∅).lieRank θ = finrank ℝ (layered d False).Param} := sorry

/-- **Theorem `thm:analytic` without biases, in the form about `C¹` laws.** -/
theorem noLaw_withoutBiases_main {σ : ℝ → ℝ}
    (hσ : AnalyticOnNhd ℝ σ univ) (hc : ¬ ∃ a b : ℝ, σ = fun z => a * z + b)
    (hH : ¬ ∃ p r : ℝ, PropertyH σ p 0 r) (d : Fin (h + 1) → ℕ) (hh : 2 ≤ h)
    (hd : ∀ ℓ, 0 < d ℓ) {U : Set (layered d False).Param}
    (hU : IsOpen U) (hconn : IsPreconnected U) {H : (layered d False).Param → ℝ}
    (hH1 : ContDiffOn ℝ 1 H U)
    (horth : ∀ θ ∈ U, ∀ x o, ⟪∇ H θ, ((layered d False).family σ ∅).field θ x o⟫ = 0)
    {θ θ' : (layered d False).Param} (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' := sorry

end AnalyticStatement

end ConservationLaws
