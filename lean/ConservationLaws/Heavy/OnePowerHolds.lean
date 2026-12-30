/-
**The class `a z^n + c` without biases** (`AnalyticStatement.onePower`, paper Section
`an-onepower`), without hypothesis.

`Heavy.AssembleC.onePower_of_pieces` reduced `onePower` to the two propagation steps of §6.6 and
to the mixed pattern MIX of the blueprint `polynomial-heavy`. The propagation steps are
`Heavy.Width.propagationHyp11_holds`, `propagationHyp12_holds`; MIX is `Heavy.Mix.mixStmt`.
-/
import ConservationLaws.Heavy.AssembleC
import ConservationLaws.Heavy.PropagateHolds
import ConservationLaws.Heavy.MixGen

namespace ConservationLaws

/-- **Section `an-onepower`**: full rank for `σ = a z^n + c`, `ac ≠ 0`, `n ≥ 2`, without biases,
for scalar input and output and every depth. -/
theorem onePower_holds : AnalyticStatement.onePower :=
  Heavy.AssembleC.onePower_of_pieces Heavy.Width.propagationHyp11_holds
    Heavy.Width.propagationHyp12_holds
    (fun _ _ _ ha hc hn => Heavy.Mix.mixStmt ha hc hn)

end ConservationLaws
