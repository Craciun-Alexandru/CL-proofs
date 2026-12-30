/-
Challenge: Example dag-ex:three (1) for every r ≥ 2: σ(z) = z^r, the graph exampleOne (in
Defs/DagExOne.lean) without biases. D = 11, S = 5, K ≤ 5 at every parameter, K = 5 at the
parameter θm (copied below) and off the zero set of a real-analytic function which is not
identically zero, and near such parameters 6 smooth laws with independent gradients.
Solution: ConservationLaws.Appendix.DagExOneGeneral.lieRank_eq
(ConservationLaws/Appendix/DagExOneGeneral.lean).
-/
import ComparatorChallenges.Defs.Balance
import ComparatorChallenges.Defs.ParamOf
import ComparatorChallenges.Defs.DagExOne
import Mathlib.Analysis.Analytic.Basic

namespace ConservationLaws

namespace Appendix

namespace DagExOneGeneral

open scoped Classical Topology ContDiff Gradient RealInnerProductSpace

open Module

/-- The weights of the parameter `θ₁'`. -/
def wt (a b : Fin 8) : ℝ :=
  if (a, b) ∈ ([(1, 2), (0, 3), (2, 6)] : List (Fin 8 × Fin 8)) then 0 else 1

/-- The parameter `θ₁'`. -/
noncomputable def θm : exampleOne.Param := Graph.paramOf wt (fun _ => 0)

variable (r : ℕ) (x : exampleOne.Input → ℝ)

local notation "U" v => exampleOne.pre (fun z : ℝ => z ^ r) θm x v

/-- **Example `dag-ex:three` (1) for every integer `r ≥ 2`.** For `σ(z) = z^r`: `D = 11`,
`S = 5`, `K(θ) ≤ 5 < D - S` at every parameter; `K = 5` at the parameter `θ₁'` and at every
parameter outside the zero set of a real-analytic function `g ≢ 0`; and near every such
parameter there are `D - K = 6` independent conservation laws, one more than the `S = 5`
balances: every neighbourhood contains an open neighbourhood `U` carrying `6` smooth laws with
linearly independent gradients at every point of `U`. -/
theorem lieRank_eq (hr : 2 ≤ r) :
    Fintype.card exampleOne.Edge = 11 ∧ Fintype.card exampleOne.Hidden = 5 ∧
    (∀ θ, (exampleOne.family (fun z => z ^ r) ∅).lieRank θ ≤ 5) ∧
    (exampleOne.family (fun z => z ^ r) ∅).lieRank θm = 5 ∧
    ∃ g : exampleOne.Param → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ₀, g θ₀ ≠ 0 → (exampleOne.family (fun z => z ^ r) ∅).lieRank θ₀ = 5 ∧
        ∀ s ∈ 𝓝 θ₀, ∃ O ⊆ s, IsOpen O ∧ θ₀ ∈ O ∧ ∃ H : Fin 6 → exampleOne.Param → ℝ,
          (∀ j, ContDiffOn ℝ ∞ (H j) O) ∧
          (∀ j, (exampleOne.family (fun z => z ^ r) ∅).IsLaw O (H j)) ∧
          ∀ θ ∈ O, LinearIndependent ℝ fun j => ∇ (H j) θ := sorry

end DagExOneGeneral

end Appendix

end ConservationLaws
