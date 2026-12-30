/-
Challenge: Proposition prop:wide, Proposition prop:onepower and equation eq:radical, in the
paper's form. prop:wide: for σ(z) = z² + z and the network (1, m, 1) without biases, every law
on a preconnected set is constant. prop:onepower: for σ(z) = z^r, r ≥ 2, and the network
(d_0, m, 1) without biases, d_0 ≥ 2, m ≥ 1, the balances Λ_v for (1, 0, r) are laws on the whole
parameter space, and off the zero set of a real-analytic function which is not identically zero
they are independent and complete (CompleteNear). eq:radical: for σ(z) = z/√(1 + z²) and the
network (1, 1, 1, 1) without biases, every law on a preconnected set is constant.
Solutions: ConservationLaws.Appendix.WideNet.wide_noLaw (ConservationLaws/Appendix/Wide.lean),
ConservationLaws.Appendix.OnePowerNet.onePower_complete (ConservationLaws/Appendix/OnePower.lean),
ConservationLaws.Appendix.Radical.radical_noLaw (ConservationLaws/Appendix/Radical.lean).
-/
import ComparatorChallenges.Defs.Balance
import ComparatorChallenges.Defs.MainText
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace ConservationLaws.Appendix.WideNet

open Set

open scoped Classical

/-- **Proposition `prop:wide`.** Let `σ(z) = z² + z` and consider the network with scalar input
and output and one hidden layer of arbitrary width `m`, without biases. Every conservation law on
a connected open set is constant. -/
theorem wide_noLaw (m : ℕ) (U : Set (layered ![1, m, 1] False).Param)
    (H : (layered ![1, m, 1] False).Param → ℝ) (hconn : IsPreconnected U)
    (hL : ((layered ![1, m, 1] False).family (fun z => z ^ 2 + z) ∅).IsLaw U H) :
    ∀ θ ∈ U, ∀ θ' ∈ U, H θ = H θ' := sorry

end ConservationLaws.Appendix.WideNet

namespace ConservationLaws.Appendix.OnePowerNet

open Set

open scoped Classical Gradient

/-- **Proposition `prop:onepower`.** Let `σ(z) = z^r` with an integer `r ≥ 2`, and consider the
network with one hidden layer of width `m ≥ 1`, input dimension `d_0 ≥ 2`, and scalar output,
without biases. The `m` balances `Λ_v = ½‖w_v‖² - r/2 a_v²` (`(p, q, r) = (1, 0, r)`) are
conservation laws on the whole parameter space, and there is a real-analytic `g ≢ 0` such that at
every `θ₀` with `g(θ₀) ≠ 0` they are independent and complete near `θ₀`. -/
theorem onePower_complete {r : ℕ} (hr : 2 ≤ r) {d₀ m : ℕ} (hd₀ : 2 ≤ d₀) (hm : 0 < m) :
    (∀ v : (layered ![d₀, m, 1] False).Hidden,
      ((layered ![d₀, m, 1] False).family (fun z => z ^ r) ∅).IsLaw univ
        (Graph.Lambda 1 0 r v.1)) ∧
    ∃ g : (layered ![d₀, m, 1] False).Param → ℝ, AnalyticOnNhd ℝ g univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ₀, g θ₀ ≠ 0 →
        LinearIndependent ℝ
          (fun v : (layered ![d₀, m, 1] False).Hidden => ∇ (Graph.Lambda 1 0 r v.1) θ₀) ∧
        MainText.CompleteNear ((layered ![d₀, m, 1] False).family (fun z => z ^ r) ∅)
          (fun v : (layered ![d₀, m, 1] False).Hidden => Graph.Lambda 1 0 r v.1) θ₀ := sorry

end ConservationLaws.Appendix.OnePowerNet

namespace ConservationLaws.Appendix.Radical

open Set

open scoped Classical

/-- **The radical network** (equation `eq:radical`, Figure 1 (b)). For the network with widths
`(1, 1, 1, 1)`, no biases, and `σ(z) = z/√(1 + z²)`, every conservation law on a connected open
set is constant. -/
theorem radical_noLaw (U : Set (layered ![1, 1, 1, 1] False).Param)
    (H : (layered ![1, 1, 1, 1] False).Param → ℝ) (hconn : IsPreconnected U)
    (hL : ((layered ![1, 1, 1, 1] False).family (fun z => z / Real.sqrt (1 + z ^ 2)) ∅).IsLaw
      U H) :
    ∀ θ ∈ U, ∀ θ' ∈ U, H θ = H θ' := sorry

end ConservationLaws.Appendix.Radical
