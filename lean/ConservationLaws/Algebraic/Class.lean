/-
The class `R σ' = σ - q` of Section `an-dilation` of Appendix `sec:appendix-analytic`
(sections/appendix/c2-analytic.tex) with biases, for an algebraic `σ` (Section `an-minimal`):
the class statement `AnalyticStatement.algRemBiased` is proved.

* `R` not affine: `Algebraic/Net.lean`, `Algebraic/Data.lean` (no assumption on the
  transcendence of `σ`).
* `R` affine: an algebraic `σ` is rational (`Algebraic/Affine.lean`), so that the case is empty.
-/
import ConservationLaws.Algebraic.Data
import ConservationLaws.Algebraic.Affine

namespace ConservationLaws

namespace AnalyticStatement

open Polynomial ConservationLaws.Dilation

/-- **The class `R σ' = σ - q` with biases** (Sections `an-dilation`, `an-minimal`): every
real-analytic `σ` which is not rational and satisfies `P₂ σ' + P₁ σ + P₀ = 0` with `P₁ ≠ 0` has full
Lie rank with biases (scalar input and output, any widths), if `σ` is algebraic over the
polynomials or `R = -P₂/P₁` is not affine. -/
theorem fullRankScalar_of_ratRel_alg {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ)
    (hnr : ¬ IsRat σ) {P : Fin 3 → ℝ[X]} (hP1 : P 1 ≠ 0) (hrel : Rel3 σ P)
    (h : ¬ Transc σ ∨ ¬ AffineR P) : FullRankScalar True σ := by
  have hglob := rel3_global hσ hrel
  by_cases haff : AffineR P
  · rcases h with halg | hna
    · obtain ⟨a, b, hab⟩ := haff
      exact absurd (Alg.isRat_of_affine_alg hσ hP1 (a := a) (b := b) (P0 := P 0) (fun z => by
        have := hglob z
        rw [hab] at this
        simp only [eval_mul, eval_add, eval_C, eval_X] at this
        linarith) halg) hnr
    · exact absurd haff hna
  · exact fullRankScalar_of_rel_not_affine hσ hnr hglob hP1 fun a b hab => haff ⟨a, b, hab⟩

/-- **The class statement `algRemBiased` holds** (Section `an-minimal` with biases). The
assumptions "not a polynomial plus an exponential" and "not (H)" of the statement are not
used. -/
theorem algRemBiased_holds : algRemBiased := by
  rintro σ hσ hnr - - ⟨P, hP1, hrel⟩ halg
  exact fullRankScalar_of_ratRel_alg hσ hnr hP1 hrel (Or.inl halg)

/-- **Theorem `an-main` with biases**, given the class statements for polynomial activations
and for a polynomial plus an exponential. -/
theorem withBiases_of_poly_polyExp (h1 : polyBiased) (h3 : polyExpBiased) : withBiases :=
  withBiases_of_three h1 h3 algRemBiased_holds

/-- **Theorem `an-main` with biases**, given the class statement for polynomial activations
and the theorem of Frobenius for the activations `p + a e^{μ z}`. -/
theorem withBiases_of_poly (hfrob : ∀ σ : ℝ → ℝ, IsPolyExp σ → FrobeniusLayered True σ)
    (h1 : polyBiased) : withBiases :=
  withBiases_of_two hfrob h1 algRemBiased_holds

end AnalyticStatement

end ConservationLaws
