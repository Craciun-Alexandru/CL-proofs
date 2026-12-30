/-
Section `an-rad` of Appendix `sec:appendix-analytic` (sections/appendix/c2-analytic.tex),
without biases, `q = 0`, `R` a Laurent polynomial: the residues of the exponents of `R`.

"If `ac ≠ 0`, `g^{1+p}` must be feasible at a layer witnessing `R(g)`. If `bd ≠ 0`, so must
`g^{1-p}` ... Residues other than zero and one are impossible by independence."

Here: if `R` has an exponent `k` such that `σ^{|k-1|}` is not rational, then (5) for the
power `k` and one neuron has no solution at a generic scale, and the descent gives zero
tangent kernel. What remains of the radicals has all exponents of `R` congruent to `1` modulo
the least `m` with `σ^m` rational.
-/
import ConservationLaws.Algebraic.DataU

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ConservationLaws

namespace Alg

open scoped Topology Classical
open Finset Polynomial Filter Module ConservationLaws.Dilation
  ConservationLaws.AnalyticStatement

/-- `R = -P₂/P₁ = -N/z^e` in lowest terms `RN/RD`, with the exponent `j - e`. -/
theorem laurent_lowest {P1 P2 : ℝ[X]} (hP1 : P1 ≠ 0) (hna : ∀ a : ℝ, P2 ≠ C a * X * P1)
    {e : ℕ} {N : ℝ[X]} (hL : X ^ e * P2 = N * P1) {j : ℕ} (hj : N.coeff j ≠ 0) :
    ∃ RN RD : ℝ[X], P1 * RN = -(P2 * RD) ∧ IsCoprime RN RD ∧ RD ≠ 0 ∧
      (∀ a : ℝ, RN ≠ C a * X * RD) ∧
      ∀ (κ : ℝ) (e' : ℕ), RD = C κ * X ^ e' →
        ∃ j', RN.coeff j' ≠ 0 ∧ (j' : ℤ) - e' = (j : ℤ) - e := by
  obtain ⟨G, RN, RD, hG, hN, hD, hcop, hRD⟩ := lowest_terms (-P2) P1 hP1
  have hR : P1 * RN = -(P2 * RD) := by
    rw [hD]
    linear_combination (-RD) * hN
  have hRna : ∀ a : ℝ, RN ≠ C a * X * RD := by
    intro a ha
    apply hna (-a)
    rw [C_neg]
    linear_combination (-1 : ℝ[X]) * hN - G * ha + (C a * X) * hD
  have hRN : RN * X ^ e = -(N * RD) := by
    apply mul_left_cancel₀ hP1
    linear_combination (X ^ e) * hR - RD * hL
  refine ⟨RN, RD, hR, hcop, hRD, hRna, ?_⟩
  intro κ e' he
  have hκ : κ ≠ 0 := by
    rintro rfl
    exact hRD (by rw [he]; simp)
  have hc : (RN * X ^ e).coeff (j + e') = (-(N * RD)).coeff (j + e') := by rw [hRN]
  have hr : (-(N * RD)).coeff (j + e') = -(κ * N.coeff j) := by
    rw [he, coeff_neg, show N * (C κ * X ^ e') = C κ * (N * X ^ e') by ring, coeff_C_mul,
      coeff_mul_X_pow]
  rw [hr, coeff_mul_X_pow'] at hc
  have hne : -(κ * N.coeff j) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hκ hj)
  split_ifs at hc with hle
  · refine ⟨j + e' - e, ?_, by omega⟩
    rw [hc]
    exact hne
  · exact absurd hc.symm hne

/-- The data of the class without biases for `q = 0` and a Laurent polynomial
`R = -P₂/P₁ = -N/z^e` with an exponent `k = j - e` such that (5) for the power `k` and one
neuron has no solution at a generic scale: the constant sequence of powers `k` and `T = R`. -/
theorem exists_dataU_const {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) (hnr : ¬ IsRat σ)
    {P1 P2 : ℝ[X]} (hrel : ∀ z, P2.eval z * deriv σ z + P1.eval z * σ z = 0)
    (hP1 : P1 ≠ 0) (hna : ∀ a : ℝ, P2 ≠ C a * X * P1) {e : ℕ} {N : ℝ[X]}
    (hL : X ^ e * P2 = N * P1) {j : ℕ} (hj : N.coeff j ≠ 0)
    (hbase : ∀ RN RD : ℝ[X], P1 * RN = -(P2 * RD) → BaseP σ ((j : ℤ) - e) RN RD) :
    Nonempty (DataU σ) := by
  have hrel' : ∀ z, P2.eval z * deriv σ z + P1.eval z * σ z + (0 : ℝ[X]).eval z = 0 :=
    fun z => by
      rw [eval_zero, add_zero]
      exact hrel z
  have hP2 : P2 ≠ 0 := fun h => hna 0 (by rw [h]; simp)
  obtain ⟨RN, RD, hR, hcop, hRD, hRna, hexp⟩ := laurent_lowest hP1 hna hL hj
  exact ⟨{
    P0 := 0, P1 := P1, P2 := P2, RN := RN, RD := RD
    kx := fun _ => (j : ℤ) - e
    TN := fun _ => RN
    TD := fun _ => RD
    hrel := hrel', hP1 := hP1, hR := hR, hRcop := hcop, hRD := hRD, hRna := hRna
    hRexp := hexp
    hR0 := base_zero hσ hnr hrel' hP1 hP2 hR
    hTcop := fun _ => hcop
    hTD := fun _ => hRD
    hTna := fun _ => hRna
    hTexp := fun _ => hexp
    hbase := fun _ => hbase RN RD hR }⟩

/-- The data for an exponent `k = j - e` of `R` such that `σ^{|k-1|}` is not rational. -/
theorem exists_dataU_exp {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) (hnr : ¬ IsRat σ)
    {P1 P2 : ℝ[X]} (hrel : ∀ z, P2.eval z * deriv σ z + P1.eval z * σ z = 0)
    (hP1 : P1 ≠ 0) (hna : ∀ a : ℝ, P2 ≠ C a * X * P1) {e : ℕ} {N : ℝ[X]}
    (hL : X ^ e * P2 = N * P1) {j : ℕ} (hj : N.coeff j ≠ 0)
    (hW : ¬ IsRat (fun z => σ z ^ ((j : ℤ) - e - 1).natAbs)) : Nonempty (DataU σ) := by
  have hrel' : ∀ z, P2.eval z * deriv σ z + P1.eval z * σ z + (0 : ℝ[X]).eval z = 0 :=
    fun z => by
      rw [eval_zero, add_zero]
      exact hrel z
  have hP2 : P2 ≠ 0 := fun h => hna 0 (by rw [h]; simp)
  have hj1 : (j : ℤ) - e ≠ 1 := by
    intro h
    apply hW
    have h0 : ((j : ℤ) - e - 1).natAbs = 0 := by omega
    rw [h0]
    exact isRat_of_const (r := 1) (fun z => pow_zero _)
  refine exists_dataU_const hσ hnr hrel hP1 hna hL hj fun TN TD hR => ?_
  by_cases hk0 : 0 ≤ (j : ℤ) - e
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hk0
    rw [hn]
    rcases Nat.lt_or_ge n 2 with hlt | hge
    · have hn0 : n = 0 := by omega
      subst hn0
      exact base_zero hσ hnr hrel' hP1 hP2 hR
    · refine base_pos_q0 hσ hnr hrel' rfl hP1 hP2 hge ?_
      have h0 : ((j : ℤ) - e - 1).natAbs = n - 1 := by omega
      rw [h0] at hW
      exact hW
  · refine base_neg_q0 hσ hnr hrel' rfl hP1 hP2 hk0 ?_
    have h0 : ((j : ℤ) - e - 1).natAbs = (-((j : ℤ) - e)).toNat + 1 := by omega
    rw [h0] at hW
    exact hW

end Alg

namespace AnalyticStatement

open Polynomial _root_.ConservationLaws.Dilation

/-- **Section `an-rad` without biases, the residues of the exponents**: a real-analytic `σ`
which is not rational, with `P₂ σ' + P₁ σ = 0` (`q = 0`), `P₁ ≠ 0`, such that
`R = -P₂/P₁ = -N/z^e` is a Laurent polynomial, not proportional to `z`, with an exponent
`k = j - e` for which `σ^{|k-1|}` is not rational, has zero tangent kernel at a dense set of
parameters without biases, hence full Lie rank (scalar input and output, any widths). In
particular this holds if `R` has a nonzero constant term (`k = 0`). -/
theorem fullRankScalar_of_rad_exp {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ)
    (hnr : ¬ IsRat σ) {P1 P2 : ℝ[X]}
    (hrel : ∀ z, P2.eval z * deriv σ z + P1.eval z * σ z = 0)
    (hP1 : P1 ≠ 0) (hna : ∀ a : ℝ, P2 ≠ C a * X * P1) {e : ℕ} {N : ℝ[X]}
    (hL : X ^ e * P2 = N * P1) {j : ℕ} (hj : N.coeff j ≠ 0)
    (hW : ¬ IsRat (fun z => σ z ^ ((j : ℤ) - e - 1).natAbs)) : FullRankScalar False σ := by
  obtain ⟨A⟩ := Alg.exists_dataU_exp hσ hnr hrel hP1 hna hL hj hW
  exact fullRankScalar_of_dataU hσ (Alg.indep2_of_not_isRat hσ hnr) A

/-- What is left of `algRadUnbiased`: a nonrational `σ` with a rational power `σ^N`, `N ≥ 2`,
and `P₂ σ' + P₁ σ = 0`, where `R = -P₂/P₁ = -N/z^e` is a Laurent polynomial which is not
proportional to `z`, and `σ^{|k-1|}` is rational for every exponent `k` of `R` (all exponents
of `R` are congruent to `1` modulo the least `m` with `σ^m` rational). Statement only. -/
def algRadExpUnbiased : Prop :=
  ∀ σ : ℝ → ℝ, AnalyticOnNhd ℝ σ Set.univ → ¬ IsRat σ →
    (∃ N : ℕ, 2 ≤ N ∧ IsRat (fun z => σ z ^ N)) →
    ∀ P1 P2 : ℝ[X], P1 ≠ 0 → (∀ z, P2.eval z * deriv σ z + P1.eval z * σ z = 0) →
      (∃ (e : ℕ) (N : ℝ[X]), X ^ e * P2 = N * P1 ∧
        ∀ j : ℕ, N.coeff j ≠ 0 → IsRat (fun z => σ z ^ ((j : ℤ) - e - 1).natAbs)) →
      (∀ a : ℝ, P2 ≠ C a * X * P1) → FullRankScalar False σ

/-- The radicals of Section `an-rad` follow from those whose `R` has all exponents in the
residue one. -/
theorem algRadUnbiased_of_exp (h : algRadExpUnbiased) : algRadUnbiased := by
  rintro σ hσ hnr hpow P1 P2 hP1 hrel ⟨e, N, hL⟩ hna
  by_cases hall : ∀ j : ℕ, N.coeff j ≠ 0 → IsRat (fun z => σ z ^ ((j : ℤ) - e - 1).natAbs)
  · exact h σ hσ hnr hpow P1 P2 hP1 hrel ⟨e, N, hL, hall⟩ hna
  · push Not at hall
    obtain ⟨j, hj, hW⟩ := hall
    exact fullRankScalar_of_rad_exp hσ hnr hrel hP1 hna hL hj hW

/-- **Theorem `an-main` without biases**, given the two class statements for polynomial
activations and the radicals of Section `an-rad` in the residue one. -/
theorem withoutBiases_of_radExp (h1 : polyTwoPowers) (h2 : onePower)
    (h4 : algRadExpUnbiased) : withoutBiases :=
  withoutBiases_of_rad h1 h2 (algRadUnbiased_of_exp h4)

end AnalyticStatement

end ConservationLaws
