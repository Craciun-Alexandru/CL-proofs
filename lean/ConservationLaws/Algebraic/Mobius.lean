/-
Section `an-rad` of Appendix `sec:appendix-analytic` (sections/appendix/c2-analytic.tex): the
split of `algRadPathUnbiased` into the paper's path case `σ^m = M(z^m)` ("Paths") and class E
(`fullRankScalar_of_caseE`), along the normal form of "Allowing moving coefficients"
(Lemma A1 of the blueprint `paths`).
-/
import ConservationLaws.Algebraic.CaseE

namespace ConservationLaws

namespace AnalyticStatement

open Polynomial

/-- **The paper's path case** ("Paths": "Now `σ^m = M(z^m)`"): a real-analytic `σ` which is
not rational, with `m ≥ 2` least such that `σ^m` is rational, and
`σ^m = M(z^m)` for a real Möbius map `M(t) = (at + b)/(ct + d)`, `ad - bc ≠ 0`, written as
`(c z^m + d) σ(z)^m = a z^m + b`, with `d ≠ 0` (`σ` is finite at `0`) and `M` not a dilation
(`(b, c) ≠ (0, 0)`), has full Lie rank without biases. Here the tangent kernel is not zero;
the paper's proof is the lemma on scalar chains and the last paragraph of "Paths".
Statement only. -/
def algRadMobiusUnbiased : Prop :=
  ∀ σ : ℝ → ℝ, AnalyticOnNhd ℝ σ Set.univ → ¬ IsRat σ →
    ∀ (m : ℕ) (a b c d : ℝ), 2 ≤ m → (∀ k : ℕ, 1 ≤ k → k < m → ¬ IsRat (fun z => σ z ^ k)) →
      d ≠ 0 → a * d - b * c ≠ 0 → (b ≠ 0 ∨ c ≠ 0) →
      (∀ z, (c * z ^ m + d) * σ z ^ m = a * z ^ m + b) → FullRankScalar False σ

/-- **The normal form** (Lemma A1 of the blueprint `paths`; in the paper the derivation
of `S = M(z^p)` in "Allowing moving coefficients", which there is reached only when the
descent fails): an activation satisfying the hypotheses of `algRadPathUnbiased` is either of
the Möbius form of `algRadMobiusUnbiased`, or in class E (`Alg.CaseE`). A purely algebraic
statement about the rational function `σ^m` (residues of `z S'/S = m z/R`). Proved in
`Algebraic/NormalForm.lean` (`algRadNormalForm_holds`). -/
def algRadNormalForm : Prop :=
  ∀ σ : ℝ → ℝ, AnalyticOnNhd ℝ σ Set.univ → ¬ IsRat σ →
    (∃ N : ℕ, 2 ≤ N ∧ IsRat (fun z => σ z ^ N)) →
    ∀ P1 P2 : ℝ[X], P1 ≠ 0 → (∀ z, P2.eval z * deriv σ z + P1.eval z * σ z = 0) →
      (∃ (e : ℕ) (N : ℝ[X]), X ^ e * P2 = N * P1 ∧
        ∀ j : ℕ, N.coeff j ≠ 0 → j ≠ e + 1 → ∃ A B : ℝ[X], A ≠ 0 ∧ B ≠ 0 ∧
          (∀ z, B.eval z * σ z ^ ((j : ℤ) - e - 1).natAbs = A.eval z) ∧
          ((e + 1 < j ∧ ∃ (e' : ℕ) (M : ℝ[X]), X ^ e' * (N * A) = M * B)
            ∨ (j < e ∧ ∃ (e' : ℕ) (M : ℝ[X]), X ^ e' * (N * B) = M * A))) →
      (∀ a : ℝ, P2 ≠ C a * X * P1) → ¬ Alg.CaseA0 σ P1 P2 →
      (∃ (m : ℕ) (a b c d : ℝ), 2 ≤ m ∧
          (∀ k : ℕ, 1 ≤ k → k < m → ¬ IsRat (fun z => σ z ^ k)) ∧
          d ≠ 0 ∧ a * d - b * c ≠ 0 ∧ (b ≠ 0 ∨ c ≠ 0) ∧
          ∀ z, (c * z ^ m + d) * σ z ^ m = a * z ^ m + b)
        ∨ Alg.CaseE σ P1 P2

/-- **`algRadPathUnbiased` from the paper's path case and the normal form**: class E is
proved (`fullRankScalar_of_caseE`, zero tangent kernel). -/
theorem algRadPathUnbiased_of_mobius (hM : algRadMobiusUnbiased) (hN : algRadNormalForm) :
    algRadPathUnbiased := by
  intro σ hσ hnr hpow P1 P2 hP1 hrel hex hna hc
  rcases hN σ hσ hnr hpow P1 P2 hP1 hrel hex hna hc with
    ⟨m, a, b, c, d, hm, hmin, hd, hdet, hbc, hS⟩ | hE
  · exact hM σ hσ hnr m a b c d hm hmin hd hdet hbc hS
  · exact fullRankScalar_of_caseE hσ hnr hrel hP1 hE

/-- **Theorem `an-main` without biases**, given the two class statements for polynomial
activations, the paper's path case and the normal form of Section `an-rad`. -/
theorem withoutBiases_of_mobius (h1 : polyTwoPowers) (h2 : onePower)
    (hM : algRadMobiusUnbiased) (hN : algRadNormalForm) : withoutBiases :=
  withoutBiases_of_radPath h1 h2 (algRadPathUnbiased_of_mobius hM hN)

end AnalyticStatement

end ConservationLaws
