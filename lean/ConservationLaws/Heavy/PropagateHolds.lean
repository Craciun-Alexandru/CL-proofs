/-
The two propagation hypotheses of the width induction hold.

`PropagationHyp11` and `PropagationHyp12` (`Heavy/WidthInduction.lean`) were the named forms of
the steps of §6.6 of the blueprint `polynomial-heavy` (paper `an-onepower`, "Adding a
neuron", equations (P)). They are proved in `Heavy/PropagateStep11.lean` and
`Heavy/PropagateStep12.lean`; this file only puts the two results in the quantified form.
-/
import ConservationLaws.Heavy.WidthInduction
import ConservationLaws.Heavy.PropagateStep11
import ConservationLaws.Heavy.PropagateStep12

namespace ConservationLaws
namespace Heavy
namespace Width

open Model

/-- **§6.6, propagation of (11)** (paper `an-onepower`, "Adding a neuron"), for all models and
all constant fields. -/
theorem propagationHyp11_holds : PropagationHyp11 :=
  fun N k _ _ hn hc hd => ColModel.propagationStep11_holds (k := k) (N := N) hc hd hn

/-- **§6.6, propagation of (12)** (paper `an-onepower`, "Adding a neuron", `n = 2`), for all
models and all constant fields. -/
theorem propagationHyp12_holds : PropagationHyp12 :=
  fun N k _ _ hn hc hd => ColModel.propagationStep12_holds (k := k) (N := N) hc hd hn

end Width
end Heavy
end ConservationLaws
