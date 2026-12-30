/-
Section `an-rad` of Appendix `sec:appendix-analytic` (sections/appendix/c2-analytic.tex), the
normal form of "Allowing moving coefficients" (Lemma A1 of the blueprint `paths`), proved:
`algRadNormalForm` holds, so `algRadPathUnbiased` and Theorem `an-main` without biases need only
the paper's path case `algRadMobiusUnbiased`.

Proof (with `m` least such that `σ^m` is rational, `σ^m = A/B` in lowest terms, and
`R = -N/X^e`, so that `N · W(B, A) = -m X^e A B`): the top exponent of `R` is `1` iff
`deg A ≠ deg B`, the lowest exponent is `1` iff `A(0) = 0`, all exponents are `≡ 1 mod m`, and
the hypotheses on the exponents give `B^q ∣ N`, `A^q ∣ N` for the extreme exponents
`1 ± q m`. Then
* `deg A ≠ deg B`, `A(0) = 0`: `R ∝ z`, excluded (`NFCtx.case_one`);
* `deg A = deg B`, `A(0) ≠ 0`: `A B ∼ N₀`, `W(B, A) ∝ X^{m-1}`, so `A, B ∈ span(1, X^m)`
  (`NFCtx.case_two`);
* `deg A = deg B`, `A(0) = 0`: `σ^m = a z^m/(c z^m + d)` (`NFCtx.case_three`);
* `deg A ≠ deg B`, `A(0) ≠ 0`, `A` not constant: `σ^m = (a z^m + b)/d` (`NFCtx.case_four_a`);
* `A` constant: `σ^m = 1/(c z^m + d)`, or class E (`NFCtx.case_four_b`).

The hypothesis `¬ Alg.CaseA0 σ P₁ P₂` of `algRadNormalForm` is not used: the activations of
"The case `a = 0`" with `κ s ≥ 2` (for example `(1 + z⁴)^{-1/2}`) are also in class E, for the
exponent `m s` (`σ^{ms} = 1/(c z^{ms} + d)^s`), see `normalForm_strong`.
-/
import ConservationLaws.Algebraic.NormalFormFive
import ConservationLaws.Algebraic.Mobius

namespace ConservationLaws

namespace AnalyticStatement

open Polynomial

/-- **The normal form, without the hypothesis `¬ Alg.CaseA0`** (Lemma A1 of
blueprint `paths`, Section `an-rad`, "Allowing moving coefficients"): an activation
satisfying the hypotheses of `algRadPathUnbiased` except possibly `¬ Alg.CaseA0` is of the
Möbius form `(c z^m + d) σ^m = a z^m + b` of `algRadMobiusUnbiased`, or in class E. -/
theorem normalForm_strong {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) (hnr : ¬ IsRat σ)
    (hpow : ∃ N : ℕ, 2 ≤ N ∧ IsRat (fun z => σ z ^ N)) {P1 P2 : ℝ[X]} (hP1 : P1 ≠ 0)
    (hrel : ∀ z, P2.eval z * deriv σ z + P1.eval z * σ z = 0)
    (hex : ∃ (e : ℕ) (N : ℝ[X]), X ^ e * P2 = N * P1 ∧
        ∀ j : ℕ, N.coeff j ≠ 0 → j ≠ e + 1 → ∃ A B : ℝ[X], A ≠ 0 ∧ B ≠ 0 ∧
          (∀ z, B.eval z * σ z ^ ((j : ℤ) - e - 1).natAbs = A.eval z) ∧
          ((e + 1 < j ∧ ∃ (e' : ℕ) (M : ℝ[X]), X ^ e' * (N * A) = M * B)
            ∨ (j < e ∧ ∃ (e' : ℕ) (M : ℝ[X]), X ^ e' * (N * B) = M * A)))
    (hna : ∀ a : ℝ, P2 ≠ C a * X * P1) :
    (∃ (m : ℕ) (a b c d : ℝ), 2 ≤ m ∧
        (∀ k : ℕ, 1 ≤ k → k < m → ¬ IsRat (fun z => σ z ^ k)) ∧
        d ≠ 0 ∧ a * d - b * c ≠ 0 ∧ (b ≠ 0 ∨ c ≠ 0) ∧
        ∀ z, (c * z ^ m + d) * σ z ^ m = a * z ^ m + b)
      ∨ Alg.CaseE σ P1 P2 := by
  obtain ⟨c⟩ := Alg.exists_nfCtx hσ hnr hpow hP1 hrel hex hna
  by_cases hd : c.A.natDegree = c.B.natDegree
  · by_cases hA0 : c.A.eval 0 = 0
    · exact Or.inl (c.case_three hd hA0)
    · exact Or.inl (c.case_two hd hA0)
  · by_cases hA0 : c.A.eval 0 = 0
    · exact (c.case_one hd hA0).elim
    · by_cases hAc : c.A.natDegree = 0
      · exact c.case_four_b hd hA0 hAc
      · exact Or.inl (c.case_four_a hd hA0 (by omega))

/-- **The normal form of Section `an-rad`** ("Allowing moving coefficients"; Lemma A1 of
blueprint `paths`), proved. -/
theorem algRadNormalForm_holds : algRadNormalForm := by
  intro σ hσ hnr hpow P1 P2 hP1 hrel hex hna _
  exact normalForm_strong hσ hnr hpow hP1 hrel hex hna

/-- **`algRadPathUnbiased` from the paper's path case alone**: the normal form is proved and
class E is proved (`fullRankScalar_of_caseE`). -/
theorem algRadPathUnbiased_of_mobius' (hM : algRadMobiusUnbiased) : algRadPathUnbiased :=
  algRadPathUnbiased_of_mobius hM algRadNormalForm_holds

/-- **Theorem `an-main` without biases**, given the two class statements for polynomial
activations and the paper's path case `σ^m = M(z^m)` of Section `an-rad`. -/
theorem withoutBiases_of_mobius' (h1 : polyTwoPowers) (h2 : onePower)
    (hM : algRadMobiusUnbiased) : withoutBiases :=
  withoutBiases_of_mobius h1 h2 hM algRadNormalForm_holds

end AnalyticStatement

end ConservationLaws
