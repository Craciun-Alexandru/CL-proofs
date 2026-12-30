/-
Challenge: Example dag-ex:three (2) for every r ≥ 2: σ(z) = z^r, the graph exTwo (in
Defs/DagExTwo.lean) without biases. D = 12, S = 5, K ≤ 7 at every parameter, K = 7 at the
parameter θm (copied below) and off the zero set of a real-analytic function which is not
identically zero, and every law is locally a C¹ function of the balances near the generic
parameters without zero coordinate (BalanceComplete, in Defs/BalanceComplete.lean).
Solution: ConservationLaws.Appendix.DagExTwoGeneral.lieRank_eq
(ConservationLaws/Appendix/DagExTwoGeneral.lean).
-/
import ComparatorChallenges.Defs.Balance
import ComparatorChallenges.Defs.ParamOf
import ComparatorChallenges.Defs.DagExTwo
import ComparatorChallenges.Defs.BalanceComplete
import Mathlib.Analysis.Analytic.Basic

namespace ConservationLaws

namespace Appendix

namespace DagExTwoGeneral

open scoped Classical Topology ContDiff Gradient RealInnerProductSpace

open Module

/-- The weights of the parameter `θ₂'`. -/
def wt (a b : Fin 8) : ℝ :=
  if (a, b) ∈ ([(1, 2), (0, 3), (3, 4), (2, 5), (4, 6)] : List (Fin 8 × Fin 8)) then 0 else 1

/-- The parameter `θ₂'`. -/
noncomputable def θm : exTwo.Param := Graph.paramOf wt (fun _ => 0)

variable (r : ℕ) (x : exTwo.Input → ℝ)

/-- **Example `dag-ex:three` (2) for every integer `r ≥ 2`.** For `σ(z) = z^r`: `D = 12`,
`S = 5`, `K(θ) ≤ 7` at every parameter, `K = 7 = D - S` at the parameter `θ₂'` and at every
parameter outside the zero set of a real-analytic function `g ≢ 0`; and near a generic
parameter every conservation law is a function of the balances. -/
theorem lieRank_eq (hr : 2 ≤ r) :
    Fintype.card exTwo.Edge = 12 ∧ Fintype.card exTwo.Hidden = 5 ∧
    (∀ θ, (exTwo.family (fun z => z ^ r) ∅).lieRank θ ≤ 7) ∧
    (exTwo.family (fun z => z ^ r) ∅).lieRank θm = 7 ∧
    (∃ g : exTwo.Param → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ₀, g θ₀ ≠ 0 → (exTwo.family (fun z => z ^ r) ∅).lieRank θ₀ = 7) ∧
    exTwo.BalanceComplete (fun z => z ^ r) 1 0 r := sorry

end DagExTwoGeneral

end Appendix

end ConservationLaws
