/-
**P1** of the blueprint `polynomial`: a real polynomial activation of degree `≥ 2` which is
not a shifted power `a (z - z₀)^n + c` has full Lie rank at some parameter of every scalar
architecture with biases (`fullRankScalar_biased`). Induction on the depth: Step N4
(`PolyStep.exists_fullRank_step`) with the witness of Step N5 (`PolyWitness.exists_witness`);
the tail of depth one is handled by `PolyBase.lieRank_one_layer`, deeper tails by the induction
hypothesis and the reduction to scalar input and output (`layered.exists_fullRank_of_scalar`).
-/
import ConservationLaws.Poly.Assemble
import ConservationLaws.Poly.Witness
import ConservationLaws.Poly.Base
import ConservationLaws.AnalyticCases
import ConservationLaws.ScalarReduction

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace ConservationLaws

namespace PolyMain

open PolySplit PolyNet PolyRead Module Polynomial AnalyticStatement
open scoped Classical

/-- **P1: polynomial activations with biases, not shifted powers, have full rank** (paper:
Sections `an-fast` and `an-bias`, the polynomial case of the main theorem `an-main` with
biases). Let `P` be a real polynomial of degree `n ≥ 2` such that `P ≠ a (X - z₀)^n + c` for
all `z₀` (with `a` the leading coefficient and `c = P(z₀)`, i.e. `P` is not a shifted power).
Then every scalar layered architecture `(1, d_1, …, d_{h-1}, 1)`, `h ≥ 2`, with biases reaches
full Lie rank at some parameter. -/
theorem fullRankScalar_biased (P : ℝ[X]) (hn2 : 2 ≤ P.natDegree)
    (hnot : ∀ z₀, P ≠ C P.leadingCoeff * (X - C z₀) ^ P.natDegree + C (P.eval z₀)) :
    FullRankScalar True (fun z => P.eval z) := by
  intro H
  induction H using Nat.strong_induction_on with
  | _ H ih =>
  intro d hH hd hd0 hdl
  obtain ⟨h, rfl⟩ : ∃ h, H = h + 1 := ⟨H - 1, by omega⟩
  have hh : 0 < h := by omega
  have htail : ∃ ϑ : (layered (dt d) True).Param,
      ((layered (dt d) True).family (σP P) ∅).lieRank ϑ
        = finrank ℝ (layered (dt d) True).Param := by
    by_cases h1 : h = 1
    · subst h1
      exact ⟨0, PolyBase.lieRank_one_layer (dt_pos hd) _ (Polynomial.differentiable P) 0⟩
    · obtain ⟨θ', hθ'⟩ := ih h (by omega) (layered.sc (dt d)) (by omega)
        (layered.sc_pos (dt_pos hd)) (layered.sc_zero _) (layered.sc_last _)
      exact layered.exists_fullRank_of_scalar (dt d) (dt_pos hd) hh True (analyticOnNhd_poly P)
        θ' hθ'
  exact PolyStep.exists_fullRank_step hd hd0 hh P hdl hn2 (fun z₀ _ => hnot z₀)
    (PolyWitness.exists_witness hd hd0 hh P trivial hn2) htail

end PolyMain

end ConservationLaws
