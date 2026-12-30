/-
**Theorem `an-main` (= `thm:analytic`, `app-thm:analytic`) for networks with one hidden layer,
without hypotheses** (Appendix `sec:appendix-analytic`).

For every real-analytic activation `σ` with the hypotheses of `AnalyticStatement.withBiases`
(resp. `withoutBiases`) and every architecture `(d_0, d_1, d_2)` with positive entries:
* full Lie rank at some parameter (`withBiases_two`, `withoutBiases_two`);
* full Lie rank on a dense open set of parameters (`generic_withBiases_two`,
  `generic_withoutBiases_two`);
* every `C¹` conservation law on a connected open set of parameters is constant
  (`noLaw_withBiases_two`, `noLaw_withoutBiases_two`).

Case split: if `σ` is a polynomial, `polyBiased_two_all` / `polyUnbiased_two_all`
(`Poly/DepthTwoMain.lean`: P1, P2 and Theorems A2-2, B2-2, C-2); otherwise
`withBiases_nonPoly` / `withoutBiases_nonPoly` at `h = 2` (`AnalyticNonPoly.lean`).
-/
import ConservationLaws.AnalyticNonPoly
import ConservationLaws.Poly.DepthTwoMain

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
      ((layered d True).family σ ∅).lieRank θ = finrank ℝ (layered d True).Param := by
  by_cases hP : IsPoly σ
  · obtain ⟨P, rfl⟩ := hP
    exact polyBiased_two_all P hc hH d hd
  · exact withBiases_nonPoly hσ hc hH hP d le_rfl hd

/-- **Theorem `an-main` without biases, one hidden layer** (`thm:analytic`): for every
real-analytic `σ` which is not affine and does not have property (H₀), every architecture
`(d_0, d_1, d_2)` without biases has full Lie rank at some parameter. -/
theorem withoutBiases_two {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hc : ¬ ∃ a b : ℝ, σ = fun z => a * z + b) (hH : ¬ ∃ p r : ℝ, PropertyH σ p 0 r)
    (d : Fin (2 + 1) → ℕ) (hd : ∀ ℓ, 0 < d ℓ) :
    ∃ θ : (layered d False).Param,
      ((layered d False).family σ ∅).lieRank θ = finrank ℝ (layered d False).Param := by
  by_cases hP : IsPoly σ
  · obtain ⟨P, rfl⟩ := hP
    exact polyUnbiased_two_all P hc hH d hd
  · exact withoutBiases_nonPoly hσ hc hH hP d le_rfl hd

/-- **Theorem `an-main` with biases, one hidden layer, generic form**: full Lie rank on a
dense open set of parameters. -/
theorem generic_withBiases_two {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hc : ¬ ∃ c : ℝ, σ = fun _ => c) (hH : ¬ ∃ p q r : ℝ, PropertyH σ p q r)
    (d : Fin (2 + 1) → ℕ) (hd : ∀ ℓ, 0 < d ℓ) :
    IsOpen {θ | ((layered d True).family σ ∅).lieRank θ = finrank ℝ (layered d True).Param} ∧
      Dense {θ | ((layered d True).family σ ∅).lieRank θ = finrank ℝ (layered d True).Param} :=
  have ⟨_, h0⟩ := withBiases_two hσ hc hH d hd
  generic_of_fullRank hσ True d h0

/-- **Theorem `an-main` without biases, one hidden layer, generic form**: full Lie rank on a
dense open set of parameters. -/
theorem generic_withoutBiases_two {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hc : ¬ ∃ a b : ℝ, σ = fun z => a * z + b) (hH : ¬ ∃ p r : ℝ, PropertyH σ p 0 r)
    (d : Fin (2 + 1) → ℕ) (hd : ∀ ℓ, 0 < d ℓ) :
    IsOpen {θ | ((layered d False).family σ ∅).lieRank θ = finrank ℝ (layered d False).Param} ∧
      Dense {θ | ((layered d False).family σ ∅).lieRank θ = finrank ℝ (layered d False).Param} :=
  have ⟨_, h0⟩ := withoutBiases_two hσ hc hH d hd
  generic_of_fullRank hσ False d h0

/-- **Theorem `thm:analytic` with biases, one hidden layer, in the form about `C¹` laws**:
every `C¹` function on a connected open set of parameters whose gradient is orthogonal to all
fields `∇_θ f^o_θ(x)` is constant. -/
theorem noLaw_withBiases_two {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hc : ¬ ∃ c : ℝ, σ = fun _ => c) (hH : ¬ ∃ p q r : ℝ, PropertyH σ p q r)
    (d : Fin (2 + 1) → ℕ) (hd : ∀ ℓ, 0 < d ℓ) {U : Set (layered d True).Param}
    (hU : IsOpen U) (hconn : IsPreconnected U) {H : (layered d True).Param → ℝ}
    (hH1 : ContDiffOn ℝ 1 H U)
    (horth : ∀ θ ∈ U, ∀ x o, ⟪∇ H θ, ((layered d True).family σ ∅).field θ x o⟫ = 0)
    {θ θ' : (layered d True).Param} (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' :=
  have ⟨_, h0⟩ := withBiases_two hσ hc hH d hd
  Graph.eq_of_lieRank_eq_finrank_one _ hσ h0 hU hconn hH1 horth hθ hθ'

/-- **Theorem `thm:analytic` without biases, one hidden layer, in the form about `C¹` laws**:
every `C¹` function on a connected open set of parameters whose gradient is orthogonal to all
fields `∇_θ f^o_θ(x)` is constant. -/
theorem noLaw_withoutBiases_two {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hc : ¬ ∃ a b : ℝ, σ = fun z => a * z + b) (hH : ¬ ∃ p r : ℝ, PropertyH σ p 0 r)
    (d : Fin (2 + 1) → ℕ) (hd : ∀ ℓ, 0 < d ℓ) {U : Set (layered d False).Param}
    (hU : IsOpen U) (hconn : IsPreconnected U) {H : (layered d False).Param → ℝ}
    (hH1 : ContDiffOn ℝ 1 H U)
    (horth : ∀ θ ∈ U, ∀ x o, ⟪∇ H θ, ((layered d False).family σ ∅).field θ x o⟫ = 0)
    {θ θ' : (layered d False).Param} (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' :=
  have ⟨_, h0⟩ := withoutBiases_two hσ hc hH d hd
  Graph.eq_of_lieRank_eq_finrank_one _ hσ h0 hU hconn hH1 horth hθ hθ'

end AnalyticStatement

end ConservationLaws
