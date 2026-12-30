/-
Section `an-rad` of Appendix `sec:appendix-analytic` (sections/appendix/c2-analytic.tex),
"The case `a = 0`", without biases: the statement for the activation.

"Here `b, c, d ≠ 0`, `S = b/(cz^p + d)` has no zero, and `R = -(m/p)(z + (d/c) z^{1-p})`, so
that there is no moving pole in residue one. Let `p = km` with an integer `k ≥ 2`. We show
that `R(g)` belongs generically to no variation span, so that (3) descends to zero kernel and
this case does not reach the path argument below."
-/
import ConservationLaws.Algebraic.NetM

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ConservationLaws

namespace Alg

open scoped Topology Classical
open Finset Polynomial Filter Module ConservationLaws.Dilation
  ConservationLaws.AnalyticStatement

/-- The hypotheses of "The case `a = 0`" on the activation, without the normal form:
`R = -P₂/P₁ = -N/z^e` has the two exponents `1` and `-m` (`N = n₁ z^{e+1} + n₀ z^{e-m}`),
`σ^{m+1} = A₀/B₀`, the function `R σ^{-m-1} = -M₀/z^{e+e₀}` is a Laurent polynomial with an
exponent `j₁ = K - m ≥ 2` (the coefficient `i₁ = K + e₀ + e - m` of `M₀`),
`σ^{j₁-1} = A₁/B₁`, and `R σ^{j₁-1}` is not a Laurent polynomial. -/
structure CaseA0 (σ : ℝ → ℝ) (P1 P2 : ℝ[X]) : Prop where
  ex : ∃ (N A0 B0 A1 B1 M0 : ℝ[X]) (e e0 j0 K m i1 : ℕ) (n1 n0 : ℝ),
    X ^ e * P2 = N * P1 ∧ N = C n1 * X ^ (e + 1) + C n0 * X ^ j0 ∧ n0 ≠ 0 ∧ j0 + m = e ∧
    1 ≤ m ∧ (∀ z, B0.eval z * σ z ^ (m + 1) = A0.eval z) ∧ A0 ≠ 0 ∧ B0 ≠ 0 ∧
    X ^ e0 * (N * B0) = M0 * A0 ∧ M0.coeff i1 ≠ 0 ∧ i1 = K + e0 + j0 ∧ m + 2 ≤ K ∧
    (∀ z, B1.eval z * σ z ^ (K - m - 1) = A1.eval z) ∧ B1 ≠ 0 ∧
    ∀ (e' : ℕ) (M : ℝ[X]), X ^ e' * (N * A1) ≠ M * B1

/-- The data of "The case `a = 0`". -/
theorem exists_dataM {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) (hnr : ¬ IsRat σ)
    {P1 P2 : ℝ[X]} (hrel : ∀ z, P2.eval z * deriv σ z + P1.eval z * σ z = 0)
    (hP1 : P1 ≠ 0) (hna : ∀ a : ℝ, P2 ≠ C a * X * P1) (hc : CaseA0 σ P1 P2) :
    Nonempty (DataM σ) := by
  obtain ⟨N, A0, B0, A1, B1, M0, e, e0, j0, K, m, i1, n1, n0, hL, hN, hn0, hj0, hm, h0, hA0,
    hB0, hM0, hi1, hK, hKm, h1, hB1, hnl⟩ := hc.ex
  have hrel' : ∀ z, P2.eval z * deriv σ z + P1.eval z * σ z + (0 : ℝ[X]).eval z = 0 :=
    fun z => by
      rw [eval_zero, add_zero]
      exact hrel z
  have hP2 : P2 ≠ 0 := fun h => hna 0 (by rw [h]; simp)
  have hj : N.coeff j0 ≠ 0 := by
    rw [hN]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow]
    rw [if_neg (by omega)]
    simpa using hn0
  obtain ⟨RN, RD, hR, hcop, hRD, hRna, hexp⟩ := laurent_lowest hP1 hna hL hj
  exact ⟨{
    P1 := P1, P2 := P2, RN := RN, RD := RD, K := K, m := m
    hrel := hrel', hP1 := hP1, hR := hR, hRcop := hcop, hRD := hRD, hRna := hRna
    hRexp := fun κ e' he => by
      obtain ⟨j', hj', hje⟩ := hexp κ e' he
      exact ⟨j', hj', by omega⟩
    hR0 := base_zero hσ hnr hrel' hP1 hP2 hR
    hm := hm
    hKm := hKm
    hstep := fun g hg hgc V _ hV hgV hnot =>
      noSol_of_not_powMem2 hσ hnr hrel hP1 hP2 hL hN hj0 hm h0 hA0 hB0 hM0 hi1 hK hg hgc hV
        hgV hnot
    hmix := fun g hg hgc V _ hV =>
      noSolM_of_pole hrel hP1 hL h0 hA0 h1 hB1 (by omega) hM0 hnl hg hgc hV }⟩

end Alg

namespace AnalyticStatement

open Polynomial _root_.ConservationLaws.Dilation

/-- **Section `an-rad` without biases, "The case `a = 0`"**: a real-analytic `σ` which is not
rational, with `P₂ σ' + P₁ σ = 0` (`q = 0`), `P₁ ≠ 0`, `R = -P₂/P₁` not proportional to `z`,
and the hypotheses `Alg.CaseA0` (for example `σ^m = b/(cz^p + d)` with `p = κm`, `κ ≥ 2`), has
zero tangent kernel at a dense set of parameters without biases, hence full Lie rank (scalar
input and output, any widths). -/
theorem fullRankScalar_of_rad_a0 {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ)
    (hnr : ¬ IsRat σ) {P1 P2 : ℝ[X]}
    (hrel : ∀ z, P2.eval z * deriv σ z + P1.eval z * σ z = 0)
    (hP1 : P1 ≠ 0) (hna : ∀ a : ℝ, P2 ≠ C a * X * P1) (hc : Alg.CaseA0 σ P1 P2) :
    FullRankScalar False σ := by
  obtain ⟨A⟩ := Alg.exists_dataM hσ hnr hrel hP1 hna hc
  exact fullRankScalar_of_dataM hσ (Alg.indep2_of_not_isRat hσ hnr) A

/-- What is left of `algRadPoleUnbiased`: the radicals without a moving pole which are not in
"The case `a = 0`". In the normal form `σ^m = M(z^p)` of the paper this is the case `p = m` of
the path argument. Statement only. -/
def algRadPathUnbiased : Prop :=
  ∀ σ : ℝ → ℝ, AnalyticOnNhd ℝ σ Set.univ → ¬ IsRat σ →
    (∃ N : ℕ, 2 ≤ N ∧ IsRat (fun z => σ z ^ N)) →
    ∀ P1 P2 : ℝ[X], P1 ≠ 0 → (∀ z, P2.eval z * deriv σ z + P1.eval z * σ z = 0) →
      (∃ (e : ℕ) (N : ℝ[X]), X ^ e * P2 = N * P1 ∧
        ∀ j : ℕ, N.coeff j ≠ 0 → j ≠ e + 1 → ∃ A B : ℝ[X], A ≠ 0 ∧ B ≠ 0 ∧
          (∀ z, B.eval z * σ z ^ ((j : ℤ) - e - 1).natAbs = A.eval z) ∧
          ((e + 1 < j ∧ ∃ (e' : ℕ) (M : ℝ[X]), X ^ e' * (N * A) = M * B)
            ∨ (j < e ∧ ∃ (e' : ℕ) (M : ℝ[X]), X ^ e' * (N * B) = M * A))) →
      (∀ a : ℝ, P2 ≠ C a * X * P1) → ¬ Alg.CaseA0 σ P1 P2 → FullRankScalar False σ

/-- The radicals without a moving pole follow from the path case. -/
theorem algRadPoleUnbiased_of_path (h : algRadPathUnbiased) : algRadPoleUnbiased := by
  intro σ hσ hnr hpow P1 P2 hP1 hrel hex hna
  by_cases hc : Alg.CaseA0 σ P1 P2
  · exact fullRankScalar_of_rad_a0 hσ hnr hrel hP1 hna hc
  · exact h σ hσ hnr hpow P1 P2 hP1 hrel hex hna hc

/-- **Theorem `an-main` without biases**, given the two class statements for polynomial
activations and the path case of Section `an-rad`. -/
theorem withoutBiases_of_radPath (h1 : polyTwoPowers) (h2 : onePower)
    (h4 : algRadPathUnbiased) : withoutBiases :=
  withoutBiases_of_radPole h1 h2 (algRadPoleUnbiased_of_path h4)

end AnalyticStatement

end ConservationLaws
