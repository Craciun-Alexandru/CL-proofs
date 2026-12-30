/-
Challenge: Theorem app-thm:analytic in the form about C¹ laws, assembled from the proofs of the
paper in Appendices C and E: every real-analytic activation, every architecture (d_0, …, d_h)
with h ≥ 2. With biases: σ not constant and without property (H). Without biases: σ not affine
and without property (H₀). In each case: no nonconstant C¹ conservation law on a connected open
set, full Lie rank at some parameter, and full Lie rank on a dense open set of parameters. The
statements are those of the challenge AnalyticMain.
Solutions: ConservationLaws.AnalyticStatement.noLaw_withBiases_unified,
noLaw_withoutBiases_unified, withBiases_unified, generic_withBiases_unified,
withoutBiases_unified, generic_withoutBiases_unified
(ConservationLaws/Unified/Analytic.lean).
-/
import ComparatorChallenges.Defs.Network
import ComparatorChallenges.Defs.PropertyH
import Mathlib.Analysis.Analytic.Basic

namespace ConservationLaws

open scoped RealInnerProductSpace Gradient Classical

open Set Module _root_.Polynomial

namespace AnalyticStatement

variable {h : ℕ}

/-- **Theorem `app-thm:analytic` with biases, in the form about `C¹` laws.** -/
theorem noLaw_withBiases_unified {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hc : ¬ ∃ c : ℝ, σ = fun _ => c) (hH : ¬ ∃ p q r : ℝ, PropertyH σ p q r)
    (d : Fin (h + 1) → ℕ) (hh : 2 ≤ h) (hd : ∀ ℓ, 0 < d ℓ) {U : Set (layered d True).Param}
    (hU : IsOpen U) (hconn : IsPreconnected U) {H : (layered d True).Param → ℝ}
    (hH1 : ContDiffOn ℝ 1 H U)
    (horth : ∀ θ ∈ U, ∀ x o, ⟪∇ H θ, ((layered d True).family σ ∅).field θ x o⟫ = 0)
    {θ θ' : (layered d True).Param} (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' := sorry

/-- **Theorem `app-thm:analytic` without biases, in the form about `C¹` laws.** -/
theorem noLaw_withoutBiases_unified {σ : ℝ → ℝ}
    (hσ : AnalyticOnNhd ℝ σ univ) (hc : ¬ ∃ a b : ℝ, σ = fun z => a * z + b)
    (hH : ¬ ∃ p r : ℝ, PropertyH σ p 0 r) (d : Fin (h + 1) → ℕ) (hh : 2 ≤ h)
    (hd : ∀ ℓ, 0 < d ℓ) {U : Set (layered d False).Param}
    (hU : IsOpen U) (hconn : IsPreconnected U) {H : (layered d False).Param → ℝ}
    (hH1 : ContDiffOn ℝ 1 H U)
    (horth : ∀ θ ∈ U, ∀ x o, ⟪∇ H θ, ((layered d False).family σ ∅).field θ x o⟫ = 0)
    {θ θ' : (layered d False).Param} (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' := sorry

/-- **Theorem `app-thm:analytic` with biases, rank form**: full Lie rank at some parameter. From
`noLaw_withBiases_unified` and the theorem of Frobenius ("Rank conventions"). The statement of
`withBiases_main`. -/
theorem withBiases_unified {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hc : ¬ ∃ c : ℝ, σ = fun _ => c) (hH : ¬ ∃ p q r : ℝ, PropertyH σ p q r)
    (d : Fin (h + 1) → ℕ) (hh : 2 ≤ h) (hd : ∀ ℓ, 0 < d ℓ) :
    ∃ θ : (layered d True).Param,
      ((layered d True).family σ ∅).lieRank θ = finrank ℝ (layered d True).Param := sorry

/-- **Theorem `app-thm:analytic` with biases, generic form**: the parameters of full Lie rank
form a dense open set. The statement of `generic_withBiases_main`. -/
theorem generic_withBiases_unified {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hc : ¬ ∃ c : ℝ, σ = fun _ => c) (hH : ¬ ∃ p q r : ℝ, PropertyH σ p q r)
    (d : Fin (h + 1) → ℕ) (hh : 2 ≤ h) (hd : ∀ ℓ, 0 < d ℓ) :
    IsOpen {θ | ((layered d True).family σ ∅).lieRank θ = finrank ℝ (layered d True).Param} ∧
      Dense {θ | ((layered d True).family σ ∅).lieRank θ = finrank ℝ (layered d True).Param} := sorry

/-- **Theorem `app-thm:analytic` without biases, rank form**: full Lie rank at some parameter.
The statement of `withoutBiases_main`. -/
theorem withoutBiases_unified {σ : ℝ → ℝ}
    (hσ : AnalyticOnNhd ℝ σ univ) (hc : ¬ ∃ a b : ℝ, σ = fun z => a * z + b)
    (hH : ¬ ∃ p r : ℝ, PropertyH σ p 0 r) (d : Fin (h + 1) → ℕ) (hh : 2 ≤ h)
    (hd : ∀ ℓ, 0 < d ℓ) :
    ∃ θ : (layered d False).Param,
      ((layered d False).family σ ∅).lieRank θ = finrank ℝ (layered d False).Param := sorry

/-- **Theorem `app-thm:analytic` without biases, generic form.** The statement of
`generic_withoutBiases_main`. -/
theorem generic_withoutBiases_unified {σ : ℝ → ℝ}
    (hσ : AnalyticOnNhd ℝ σ univ) (hc : ¬ ∃ a b : ℝ, σ = fun z => a * z + b)
    (hH : ¬ ∃ p r : ℝ, PropertyH σ p 0 r) (d : Fin (h + 1) → ℕ) (hh : 2 ≤ h)
    (hd : ∀ ℓ, 0 < d ℓ) :
    IsOpen {θ | ((layered d False).family σ ∅).lieRank θ = finrank ℝ (layered d False).Param} ∧
      Dense {θ | ((layered d False).family σ ∅).lieRank θ = finrank ℝ (layered d False).Param} := sorry

end AnalyticStatement

end ConservationLaws
