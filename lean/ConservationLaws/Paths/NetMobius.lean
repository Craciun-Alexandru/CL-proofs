/-
**The path case for the Möbius normal form, without hypotheses** (Section `an-rad`,
paragraph "Paths"; blueprint `paths`, Part C, item C2).

The moving-pole step for `c ≠ 0` follows from the genericity of one mixed monomial
(`Paths.monoLocal_of_mobius`, `Paths.noPoleLocal_of_mono`); for `c = 0` it was proved in
`Paths.noPoleStep_of_c_eq_zero`. Hence `pathDescentMobius`, `algRadMobiusUnbiased`, and the
statement `withoutBiases` from the two polynomial statements `polyTwoPowers` and `onePower`.
-/
import ConservationLaws.Paths.NetMonoGen
import ConservationLaws.Paths.NetMix
import ConservationLaws.Algebraic.NormalForm

namespace ConservationLaws

namespace Paths

variable {σ : ℝ → ℝ} {m : ℕ} {a b c δ : ℝ}

/-- **The moving-pole step for `c ≠ 0`.** -/
theorem noPoleStep_of_mobius (hM : MobiusNormal σ m a b c δ) (hc : c ≠ 0)
    (hσ : AnalyticOnNhd ℝ σ Set.univ) (hσc : ∃ z₁ z₂, σ z₁ ≠ σ z₂) (hind : Dilation.Indep2 σ)
    (hm : 2 ≤ m) : NoPoleStep σ m b c :=
  fun _ _ _ hd _ _ => noPoleLocal_of_mono hσ hσc hm hd (monoLocal_of_mobius hM hc hσ hind)

end Paths

namespace AnalyticStatement

/-- **The moving-pole step** for the activations of `algRadMobiusUnbiased`. -/
theorem noPoleStepMobius_holds : noPoleStepMobius := by
  intro σ hσ hnr m a b c d hm _ hd hdet _ hE
  have hN := Paths.MobiusNormal.of_eq (by omega) hdet hE
  have hσc := nonconst_of_not_isRat hnr
  by_cases hc : c = 0
  · subst hc
    exact Paths.noPoleStep_of_c_eq_zero hσ hσc hm
  · exact Paths.noPoleStep_of_mobius hN hc hσ hσc (Alg.indep2_of_not_isRat hσ hnr) hm

/-- **The descent to paths** for the activations of `algRadMobiusUnbiased`. -/
theorem pathDescentMobius_holds : pathDescentMobius :=
  pathDescentMobius_of_noPoleStep noPoleStepMobius_holds

/-- **The paper's path case** (`algRadMobiusUnbiased`), without hypotheses. -/
theorem algRadMobiusUnbiased_holds : algRadMobiusUnbiased :=
  algRadMobiusUnbiased_of_pathDescent pathDescentMobius_holds

/-- **The theorem without biases from the two polynomial statements.** -/
theorem withoutBiases_of_poly (h1 : polyTwoPowers) (h2 : onePower) : withoutBiases :=
  withoutBiases_of_mobius' h1 h2 algRadMobiusUnbiased_holds

end AnalyticStatement

end ConservationLaws
