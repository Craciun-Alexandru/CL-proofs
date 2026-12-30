/-
Proposition `prop:wide` (Appendix, proof details of Step 3): for `σ(z) = z² + z` and the network
`(1, m, 1)` without biases, every conservation law on a connected open set is constant.

The route of the paper: the Lie algebra has full rank `K = D` at one parameter
(`Wide.exists_lieRank_eq_finrank`), hence at a dense set of parameters, and a `C¹` function
orthogonal to all training gradients is orthogonal to the whole Lie algebra
(`Graph.eq_of_lieRank_eq_finrank_one`).
-/
import ConservationLaws.Wide.Network
import ConservationLaws.NoLawC1

namespace ConservationLaws.Appendix.WideNet

open Set
open scoped Classical

/-- **Proposition `prop:wide`.** Let `σ(z) = z² + z` and consider the network with scalar input
and output and one hidden layer of arbitrary width `m`, without biases. Every conservation law on
a connected open set is constant. -/
theorem wide_noLaw (m : ℕ) (U : Set (layered ![1, m, 1] False).Param)
    (H : (layered ![1, m, 1] False).Param → ℝ) (hconn : IsPreconnected U)
    (hL : ((layered ![1, m, 1] False).family (fun z => z ^ 2 + z) ∅).IsLaw U H) :
    ∀ θ ∈ U, ∀ θ' ∈ U, H θ = H θ' := by
  intro θ hθ θ' hθ'
  obtain ⟨θ₀, h0⟩ := Wide.exists_lieRank_eq_finrank m
  have hσ : AnalyticOnNhd ℝ (fun z : ℝ => z ^ 2 + z) univ := fun z _ =>
    (analyticAt_id.pow 2).add analyticAt_id
  refine Graph.eq_of_lieRank_eq_finrank_one _ hσ h0 hL.isOpen hconn hL.contDiffOn
    (fun θ₁ hθ₁ x o => hL.orth θ₁ hθ₁ x ?_ o) hθ hθ'
  exact fun _ _ => notMem_empty _

end ConservationLaws.Appendix.WideNet
