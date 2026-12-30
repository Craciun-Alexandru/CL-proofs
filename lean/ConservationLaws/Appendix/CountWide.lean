/-
The architecture `(2, 6, 7, 1)` with `σ(z) = z^3`: most directions come from brackets.
Paper: sections/appendix/proof-details.tex: "For the architecture `(2, 6, 7, 1)` with `r = 3`,
there are `D = 61` weights and `S = 13` hidden neurons, yet the output is a binary form of degree
`9` with only `10` coefficients. At least `38` of the required `48` directions must therefore arise
from iterated brackets."

* `CountWide.wide_count`: `D = 61`, `S = 13`; at every `θ` the output is a homogeneous polynomial
  of degree `9` in the two inputs and the evaluation gradients `∇_θ f_θ(x)` span at most `10`
  dimensions, so `dim N(θ) ≥ 51`; and there is a real-analytic `g ≢ 0` such that at every `θ`
  with `g(θ) ≠ 0` the rank is `K(θ) = D - S = 48` and exceeds the dimension of the span of the
  evaluation gradients by at least `38`.
-/
import ConservationLaws.Appendix.CountHomogeneous
import ConservationLaws.MonomialCount
import ConservationLaws.BottleneckLayered

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Appendix

namespace CountWide

open scoped Classical
open Module Finset

/-- The architecture `(2, 6, 7, 1)`. -/
def dW : Fin 4 → ℕ := ![2, 6, 7, 1]

theorem dW_pos : ∀ ℓ, 0 < dW ℓ := by decide

local notation "𝓦" => layered dW False

theorem finrank_param : finrank ℝ (𝓦).Param = 61 := by
  rw [layered.finrank_param]
  simp [Fin.sum_univ_succ, dW]

theorem card_hidden : Fintype.card (𝓦).Hidden = 13 := by
  rw [layered.card_hidden dW_pos]
  simp [Fin.sum_univ_succ, dW]

/-- **The architecture `(2, 6, 7, 1)` with `σ(z) = z^3`.** `D = 61` and `S = 13`. At every
parameter the output is a homogeneous polynomial of degree `9` in the two inputs, the evaluation
gradients span at most `10` dimensions, and `dim N(θ) ≥ 51`. Near a generic parameter (outside
the zero set of a real-analytic `g ≢ 0`) the rank is `K(θ) = D - S = 48`, of which at least `38`
directions are not in the span of the evaluation gradients. -/
theorem wide_count :
    finrank ℝ (𝓦).Param = 61 ∧ Fintype.card (𝓦).Hidden = 13 ∧
    (∀ θ : (𝓦).Param,
      (∀ o : (𝓦).Output, ∃ P : MvPolynomial (𝓦).Input ℝ, P.IsHomogeneous 9 ∧
          ∀ x, ((𝓦).family (fun z => z ^ 3) ∅).f θ x o = MvPolynomial.eval x P) ∧
      finrank ℝ (Submodule.span ℝ (((𝓦).family (fun z => z ^ 3) ∅).fields θ)) ≤ 10 ∧
      51 ≤ finrank ℝ (((𝓦).family (fun z => z ^ 3) ∅).kernel θ)) ∧
    ∃ g : (𝓦).Param → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 → ((𝓦).family (fun z => z ^ 3) ∅).lieRank θ = 48 ∧
        finrank ℝ (Submodule.span ℝ (((𝓦).family (fun z => z ^ 3) ∅).fields θ)) + 38
          ≤ ((𝓦).family (fun z => z ^ 3) ∅).lieRank θ := by
  have hspan : ∀ θ : (𝓦).Param,
      finrank ℝ (Submodule.span ℝ (((𝓦).family (fun z => z ^ 3) ∅).fields θ)) ≤ 10 := by
    intro θ
    have := (CountPoly.layered_homogeneous dW_pos (by norm_num) 3 θ).2.1
    simpa [dW] using this
  refine ⟨finrank_param, card_hidden, fun θ => ⟨fun o => ?_, hspan θ, ?_⟩, ?_⟩
  · simpa using (CountPoly.layered_homogeneous dW_pos (by norm_num) 3 θ).1 o
  · rw [Family.kernel_eq_orthogonal]
    have h1 := (Submodule.span ℝ (((𝓦).family (fun z => z ^ 3) ∅).fields θ)).finrank_add_finrank_orthogonal
    have h2 := hspan θ
    rw [finrank_param] at h1
    omega
  · obtain ⟨g, hg, hg0, hK⟩ := layered.monomial_partA (h := 3) (r := 3) (by norm_num)
      (by norm_num) dW (by decide) (by decide)
    refine ⟨g, hg, hg0, fun θ hθ => ?_⟩
    have h1 := hK θ hθ
    rw [card_hidden, finrank_param] at h1
    have h2 := hspan θ
    omega

end CountWide

end Appendix

end ConservationLaws
