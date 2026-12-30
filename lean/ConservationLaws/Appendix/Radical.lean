/-
The radical network of equation `eq:radical` (Appendix, Step 1 with Lie brackets; Figure 1 (b)):
the network `(1, 1, 1, 1)` without biases with `σ(z) = z/√(1 + z²)` computes
`f_θ(x) = A x / √(1 + B x²)`, `A = u v w`, `B = u²(1 + v²)`. At `θ_* = (1, 1, 1)` the vectors
`X = ∇A`, `Y = ∇B` and `[X, Y]` span `ℝ³` (`ChainExample.lieRank_θ1`), so every conservation law
of class `C¹` on a connected open set is constant (`Graph.eq_of_lieRank_eq_finrank_one`).
-/
import ConservationLaws.ChainExample
import ConservationLaws.NoLawC1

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
    ∀ θ ∈ U, ∀ θ' ∈ U, H θ = H θ' := fun _ hθ _ hθ' =>
  Graph.eq_of_lieRank_eq_finrank_one _ ChainExample.analytic_sig ChainExample.lieRank_θ1
    hL.isOpen hconn hL.contDiffOn (fun θ₁ hθ₁ x o => hL.orth θ₁ hθ₁ x (fun _ _ => notMem_empty _) o)
    hθ hθ'

end ConservationLaws.Appendix.Radical
