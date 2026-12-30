/-
Consequences of the theorem of Frobenius (`Family.frobeniusHyp`, `Frobenius.lean`) for the
analytic theorem: the class statement `polyExpBiased` holds, and Theorem `an-main` with biases
follows from the class statement for polynomial activations alone.
-/
import ConservationLaws.Frobenius
import ConservationLaws.PolyExp.Law
import ConservationLaws.Algebraic.Class

namespace ConservationLaws

namespace AnalyticStatement

/-- **Section `an-retained`, a polynomial plus an exponential with biases** (in the form about
the Lie rank): `polyExpBiased` holds. -/
theorem polyExpBiased_holds : polyExpBiased :=
  polyExpBiased_of_frobenius fun σ _ => frobeniusLayered True σ

/-- **Theorem `an-main` with biases**, given the class statement for polynomial activations
(no other hypothesis). -/
theorem withBiases_of_polyBiased (h1 : polyBiased) : withBiases :=
  withBiases_of_poly (fun σ _ => frobeniusLayered True σ) h1

end AnalyticStatement

end ConservationLaws
