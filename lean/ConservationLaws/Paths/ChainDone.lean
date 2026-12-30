import ConservationLaws.Paths.NetPaths
import ConservationLaws.Paths.GeneralChain
import ConservationLaws.Algebraic.NormalForm

/-!
# The path case of the radicals, given the descent to paths

The chain lemma of Section `an-rad` ("Each scalar chain for this `M` has full generic Lie
rank") is proved in all cases (`Paths.fullRank_chain_mobius`). Hence the named statement
`AnalyticStatement.chainMobius` holds, and the paper's path case `algRadMobiusUnbiased` needs
only the descent to paths `pathDescentMobius`.
-/

namespace ConservationLaws

namespace AnalyticStatement

/-- **The chain lemma in the general case `b c ≠ 0`** (Section `an-rad`, lemma "Each scalar
chain for this `M` has full generic Lie rank"), in the form of the named statement
`chainMobius`. -/
theorem chainMobius_holds : chainMobius := by
  intro σ hσ _ m a b c d hm _ _ hdet hbc hS h dd hd1 hh
  exact Paths.fullRank_chain_mobius hσ (by omega) hdet (Or.inl (left_ne_zero_of_mul hbc)) hS
    hd1 hh

/-- **The paper's path case from the descent to paths alone** (Section `an-rad`, paragraph
"Paths"). -/
theorem algRadMobiusUnbiased_of_pathDescent (hD : pathDescentMobius) : algRadMobiusUnbiased :=
  algRadMobiusUnbiased_of_descent chainMobius_holds hD

/-- **Theorem `an-main` without biases** from the two polynomial hypotheses and the descent to
paths. -/
theorem withoutBiases_of_pathDescent (h1 : polyTwoPowers) (h2 : onePower)
    (hD : pathDescentMobius) : withoutBiases :=
  withoutBiases_of_mobius' h1 h2 (algRadMobiusUnbiased_of_pathDescent hD)

end AnalyticStatement

end ConservationLaws
