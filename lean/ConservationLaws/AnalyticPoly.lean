/-
Theorem `an-main` for polynomial activations: what is proved and what remains.

One named statement remains, for depth at least three:
* `onePower`: `σ = a z^n + c`, `ac ≠ 0`, `n ≥ 2`, without biases (Section `an-onepower`).

The statement `polyShiftedPowerBiased` (`σ = a (z - z₀)^n + c`, with biases, Section `an-bias`)
is proved in `Heavy/NoClosedLift.lean` (`polyShiftedPowerBiased_holds`, `withBiases_holds`).

The statement `polyTwoPowers` (two distinct positive powers, without biases; Section `an-quad`,
bias-free half) is proved here without hypotheses: the case `σ'(0) ≠ 0` is
`polyNondegUnbiased_holds`, the case `σ'(0) = 0` is `PolyB2.polyTwoPowersFlat_holds`.
-/
import ConservationLaws.Poly.B2.Final
import ConservationLaws.Poly.SWitness
import ConservationLaws.Paths.NetMobius

namespace ConservationLaws

namespace AnalyticStatement

/-- **Section `an-quad`, bias-free half**: a real polynomial with two distinct positive powers
has full Lie rank at some parameter of every scalar architecture without biases. -/
theorem polyTwoPowers_holds : polyTwoPowers :=
  polyTwoPowers_of_flat'' PolyB2.polyTwoPowersFlat_holds

/-- **Theorem `an-main` without biases**, from the single remaining statement `onePower`
(`σ = a z^n + c`, depth at least three). -/
theorem withoutBiases_of_onePower (h1 : onePower) : withoutBiases :=
  withoutBiases_of_poly polyTwoPowers_holds h1

end AnalyticStatement

end ConservationLaws
