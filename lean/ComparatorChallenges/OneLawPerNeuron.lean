/-
Challenge: Proposition thm:H / Theorem app-thm:H (ii), (iii), Proposition dag-prop:H:
one conservation law per hidden neuron, and their independence.
Solutions: ConservationLaws.Graph.isLaw_Lambda, ConservationLaws.Graph.linearIndependent_gradient_Lambda
(ConservationLaws/NeuronLawDAG.lean).
-/
import ComparatorChallenges.Defs.Balance

namespace ConservationLaws

open scoped RealInnerProductSpace Gradient Topology Classical

open Finset

namespace Graph

variable {V : Type*} [Fintype V] {G : Graph V}

/-- **One law per hidden neuron** (Proposition `thm:H` / Theorem `app-thm:H` (ii), Proposition
`dag-prop:H`). Let `σ` have property (H) with `(p, q, r)`, and let `v` be a hidden
neuron which is biased, or let `q = 0`. Then `Λ_v` is a conservation law on the whole
parameter space. -/
theorem isLaw_Lambda {σ : ℝ → ℝ} {p q r : ℝ} (hσ : PropertyH σ p q r) {K : Set ℝ}
    (hK : ∀ z, z ∉ K → DifferentiableAt ℝ σ z) {v : V} (hv : G.IsHidden v)
    (hbias : G.biased v ∨ q = 0) :
    (G.family σ K).IsLaw Set.univ (Lambda p q r v) := sorry

/-- **The `S` laws `Λ_v` are independent** at the parameters of `linearIndependent_zeta`
(Proposition `thm:H`, Proposition `dag-prop:H`). -/
theorem linearIndependent_gradient_Lambda (p q r : ℝ) (θ : G.Param)
    (hnd : ∀ v, G.IsHidden v →
      (∃ a, G.adj a v ∧ p * weight θ a v ≠ 0) ∨ (G.biased v ∧ p * bias θ v + q ≠ 0)) :
    LinearIndependent ℝ fun v : G.Hidden => ∇ (Lambda p q r v.1) θ := sorry

end Graph

end ConservationLaws
