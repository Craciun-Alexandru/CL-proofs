/-
Challenge: Theorem thm:analytic / app-thm:analytic / an-main for real-analytic activations which
are NOT polynomial functions (IsPoly, copied below): full Lie rank at some parameter of every
architecture with h ≥ 2, with and without biases, and no nonconstant C¹ conservation law.
The hypotheses are those of the statements withBiases / withoutBiases of the library plus ¬ IsPoly σ.
Solutions: ConservationLaws.AnalyticStatement.withBiases_nonPoly, withoutBiases_nonPoly,
noLaw_withBiases_nonPoly, noLaw_withoutBiases_nonPoly (ConservationLaws/AnalyticNonPoly.lean).
-/
import ComparatorChallenges.Defs.Network
import ComparatorChallenges.Defs.PropertyH
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs

namespace ConservationLaws

open scoped Classical Topology

open Module

namespace AnalyticStatement

/-- `σ` is a polynomial function. -/
def IsPoly (σ : ℝ → ℝ) : Prop := ∃ P : Polynomial ℝ, σ = fun z => P.eval z

end AnalyticStatement

end ConservationLaws

namespace ConservationLaws

open scoped RealInnerProductSpace Gradient Classical

open Set Module

namespace AnalyticStatement

variable {h : ℕ}

/-- **Theorem `an-main` with biases for nonpolynomial activations**: the hypotheses of
`withBiases` and `¬ IsPoly σ`; full Lie rank at some parameter of every architecture
`(d_0, …, d_h)`, `h ≥ 2`. -/
theorem withBiases_nonPoly {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (_hc : ¬ ∃ c : ℝ, σ = fun _ => c) (hH : ¬ ∃ p q r : ℝ, PropertyH σ p q r)
    (hP : ¬ IsPoly σ) (d : Fin (h + 1) → ℕ) (hh : 2 ≤ h) (hd : ∀ ℓ, 0 < d ℓ) :
    ∃ θ : (layered d True).Param,
      ((layered d True).family σ ∅).lieRank θ = finrank ℝ (layered d True).Param := sorry

/-- **Theorem `an-main` without biases for nonpolynomial activations**: the hypotheses of
`withoutBiases` and `¬ IsPoly σ` (only analyticity and `¬ IsPoly σ` are used). -/
theorem withoutBiases_nonPoly {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (_hc : ¬ ∃ a b : ℝ, σ = fun z => a * z + b) (_hH : ¬ ∃ p r : ℝ, PropertyH σ p 0 r)
    (hP : ¬ IsPoly σ) (d : Fin (h + 1) → ℕ) (hh : 2 ≤ h) (hd : ∀ ℓ, 0 < d ℓ) :
    ∃ θ : (layered d False).Param,
      ((layered d False).family σ ∅).lieRank θ = finrank ℝ (layered d False).Param := sorry

/-- **Theorem `thm:analytic` with biases, nonpolynomial `σ`, in the form about `C¹` laws**:
every `C¹` function on a connected open set of parameters whose gradient is orthogonal to all
fields `∇_θ f^o_θ(x)` is constant. -/
theorem noLaw_withBiases_nonPoly {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hH : ¬ ∃ p q r : ℝ, PropertyH σ p q r) (hP : ¬ IsPoly σ)
    (d : Fin (h + 1) → ℕ) (hh : 2 ≤ h) (hd : ∀ ℓ, 0 < d ℓ) {U : Set (layered d True).Param}
    (hU : IsOpen U) (hconn : IsPreconnected U) {H : (layered d True).Param → ℝ}
    (hH1 : ContDiffOn ℝ 1 H U)
    (horth : ∀ θ ∈ U, ∀ x o, ⟪∇ H θ, ((layered d True).family σ ∅).field θ x o⟫ = 0)
    {θ θ' : (layered d True).Param} (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' := sorry

/-- **Theorem `thm:analytic` without biases, nonpolynomial `σ`, in the form about `C¹`
laws.** -/
theorem noLaw_withoutBiases_nonPoly {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hP : ¬ IsPoly σ) (d : Fin (h + 1) → ℕ) (hh : 2 ≤ h) (hd : ∀ ℓ, 0 < d ℓ)
    {U : Set (layered d False).Param} (hU : IsOpen U) (hconn : IsPreconnected U)
    {H : (layered d False).Param → ℝ} (hH1 : ContDiffOn ℝ 1 H U)
    (horth : ∀ θ ∈ U, ∀ x o, ⟪∇ H θ, ((layered d False).family σ ∅).field θ x o⟫ = 0)
    {θ θ' : (layered d False).Param} (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' := sorry

end AnalyticStatement

end ConservationLaws
