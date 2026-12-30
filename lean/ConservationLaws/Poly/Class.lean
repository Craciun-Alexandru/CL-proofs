/-
The polynomial classes of Theorem `an-main` after P1 (`PolyMain.fullRankScalar_biased`):
with biases, the class statement `polyBiased` reduces to the shifted powers
`a (z - z₀)^n + c` (`polyBiased_of_shiftedPower`), hence Theorem `an-main` with biases reduces
to them (`withBiases_of_shiftedPower`). Without biases, `polyTwoPowers` splits into the case
`σ'(0) ≠ 0` (statement `polyNondegUnbiased`, P2 of the blueprint) and the flat case `σ'(0) = 0`
(statement `polyTwoPowersFlat`). P2 is proved when `σ''(0) ≠ 0`
(`PolyUnbiased.fullRankScalar_unbiased_second`); the case `σ''(0) = 0` is the statement
`polyNondegFlatUnbiased`, which follows from the frame lemma for the first nonlinear Taylor degree
`s ≥ 3` (`PolyUnbiased.SFrameUnbiased`). Both are proved in `Poly/SWitness.lean`
(`PolySWitness.sFrameUnbiased_holds`, `polyNondegUnbiased_holds`).
-/
import ConservationLaws.Poly.Unbiased
import ConservationLaws.FrobeniusApplied
import ConservationLaws.Algebraic.Mobius
import ConservationLaws.ClassH

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace ConservationLaws

namespace AnalyticStatement

open Set Module Polynomial

/-- The shifted powers `σ(z) = a (z - z₀)^n + c`, `a ≠ 0`, `c ≠ 0`, `n ≥ 2`, with biases (the
polynomials with biases not covered by P1 and without property (H)). Statement only. -/
def polyShiftedPowerBiased : Prop :=
  ∀ (a z₀ c : ℝ) (n : ℕ), a ≠ 0 → c ≠ 0 → 2 ≤ n →
    FullRankScalar True fun z => a * (z - z₀) ^ n + c

/-- **P2** of the blueprint `polynomial` (Section `an-fast`): polynomials of degree `≥ 2`
with `σ'(0) ≠ 0`, without biases. Proved: `AnalyticStatement.polyNondegUnbiased_holds`
(`Poly/SWitness.lean`). -/
def polyNondegUnbiased : Prop :=
  ∀ P : ℝ[X], 2 ≤ P.natDegree → (derivative P).eval 0 ≠ 0 →
    FullRankScalar False fun z => P.eval z

/-- The case `σ''(0) = 0` of P2: polynomials of degree `≥ 2` with `σ'(0) ≠ 0` and
`σ''(0) = 0`, without biases (first nonlinear Taylor degree `s ≥ 3`; the paper's frame
`ad_{C_1}^{s-2} C_s` in Section `an-fast`). Implied by `polyNondegUnbiased_holds`. -/
def polyNondegFlatUnbiased : Prop :=
  ∀ P : ℝ[X], 2 ≤ P.natDegree → (derivative P).eval 0 ≠ 0 →
    (derivative (derivative P)).eval 0 = 0 → FullRankScalar False fun z => P.eval z

/-- **P2 reduced to `σ''(0) = 0`** (Section `an-fast`): the case `σ''(0) ≠ 0` is
`PolyUnbiased.fullRankScalar_unbiased_second`. -/
theorem polyNondegUnbiased_of_flat2 (h : polyNondegFlatUnbiased) : polyNondegUnbiased := by
  intro P hn2 h1
  by_cases h2 : (derivative (derivative P)).eval 0 = 0
  · exact h P hn2 h1 h2
  · exact PolyUnbiased.fullRankScalar_unbiased_second P hn2 h1 h2

/-- **P2 from the frame for `s ≥ 3`** (Section `an-fast`): only the frame lemma
`PolyUnbiased.SFrameUnbiased` (Steps N2 and N5 for the first nonlinear Taylor degree `s ≥ 3`)
remains. -/
theorem polyNondegUnbiased_of_sFrame (hS : PolyUnbiased.SFrameUnbiased) : polyNondegUnbiased :=
  fun P hn2 h1 => PolyUnbiased.fullRankScalar_unbiased P hS hn2 h1

/-- The case `σ''(0) = 0` of P2 from the frame for `s ≥ 3`. -/
theorem polyNondegFlatUnbiased_of_sFrame (hS : PolyUnbiased.SFrameUnbiased) :
    polyNondegFlatUnbiased :=
  fun P hn2 h1 h2 => PolyUnbiased.fullRankScalar_unbiased_of_good P hn2 h1 (hS P hn2 h1 h2)

/-- Polynomials with two distinct positive powers and `σ'(0) = 0`, without biases. Statement
only. -/
def polyTwoPowersFlat : Prop :=
  ∀ P : ℝ[X], TwoPowers P → (derivative P).eval 0 = 0 → FullRankScalar False fun z => P.eval z

/-- **Polynomial activations with biases** (Sections `an-fast`, `an-bias`): by P1 only the
shifted powers `a (z - z₀)^n + c`, `c ≠ 0`, remain. Constant activations are excluded by
hypothesis; affine ones and `a (z - z₀)^n` have property (H). -/
theorem polyBiased_of_shiftedPower (h : polyShiftedPowerBiased) : polyBiased := by
  rintro σ ⟨P, rfl⟩ hc hH
  have hσa : AnalyticOnNhd ℝ (fun z => P.eval z) univ := PolyNet.analyticOnNhd_poly P
  have h0 : (fun z : ℝ => P.eval z) ≠ 0 := fun e => hc ⟨0, e⟩
  have hHc : ∀ (c z₀ : ℝ) (n : ℕ), c ≠ 0 → n ≠ 0 →
      (fun z => P.eval z) ≠ fun z => c * (z - z₀) ^ n := fun c z₀ n hc0 hn e =>
    hH ((analytic_propertyH_iff hσa h0).mpr (Or.inl ⟨c, z₀, n, hc0, hn, e⟩))
  by_cases hn : 2 ≤ P.natDegree
  · have hP0 : P ≠ 0 := fun e => by simp [e] at hn
    have hlc : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP0
    by_cases hs : ∃ z₀, P = C P.leadingCoeff * (X - C z₀) ^ P.natDegree + C (P.eval z₀)
    · obtain ⟨z₀, hz⟩ := hs
      have hfun : (fun z => P.eval z)
          = fun z => P.leadingCoeff * (z - z₀) ^ P.natDegree + P.eval z₀ := by
        funext z
        conv_lhs => rw [hz]
        simp
      by_cases hc0 : P.eval z₀ = 0
      · exfalso
        refine hHc P.leadingCoeff z₀ P.natDegree hlc (by omega) ?_
        rw [hfun, hc0]
        simp
      · rw [hfun]
        exact h _ _ _ _ hlc hc0 hn
    · simp only [not_exists] at hs
      exact PolyMain.fullRankScalar_biased P hn hs
  · exfalso
    have h1 : P.natDegree ≤ 1 := by omega
    have hP := eq_X_add_C_of_natDegree_le_one h1
    by_cases ha : P.coeff 1 = 0
    · refine hc ⟨P.coeff 0, funext fun z => ?_⟩
      rw [hP, ha]; simp
    · refine hHc (P.coeff 1) (-(P.coeff 0 / P.coeff 1)) 1 ha one_ne_zero (funext fun z => ?_)
      conv_lhs => rw [hP]
      simp only [eval_add, eval_mul, eval_C, eval_X, pow_one]
      field_simp
      ring

/-- **Theorem `an-main` with biases, reduced to the shifted powers**: with P1 proved, the only
remaining class statement is `polyShiftedPowerBiased`. -/
theorem withBiases_of_shiftedPower (h : polyShiftedPowerBiased) : withBiases :=
  withBiases_of_polyBiased (polyBiased_of_shiftedPower h)

/-- Two distinct positive powers: `σ'(0) ≠ 0` (P2) or `σ'(0) = 0` (the flat case). -/
theorem polyTwoPowers_of_flat (h2 : polyNondegUnbiased) (hf : polyTwoPowersFlat) :
    polyTwoPowers := by
  intro P hP
  by_cases h0 : (derivative P).eval 0 = 0
  · exact hf P hP h0
  · obtain ⟨i, j, hi, hij, -, hj⟩ := hP
    exact h2 P (le_trans (by omega) (le_natDegree_of_ne_zero hj)) h0

/-- **Theorem `an-main` without biases**, with the polynomial class `polyTwoPowers` split into
P2 (`polyNondegUnbiased`) and the flat case (`polyTwoPowersFlat`). -/
theorem withoutBiases_of_mobius_flat (h2 : polyNondegUnbiased) (hf : polyTwoPowersFlat)
    (h1 : onePower) (hM : algRadMobiusUnbiased) (hN : algRadNormalForm) : withoutBiases :=
  withoutBiases_of_mobius (polyTwoPowers_of_flat h2 hf) h1 hM hN

/-- Two distinct positive powers, with P2 reduced to its case `σ''(0) = 0`. -/
theorem polyTwoPowers_of_flat' (h2 : polyNondegFlatUnbiased) (hf : polyTwoPowersFlat) :
    polyTwoPowers :=
  polyTwoPowers_of_flat (polyNondegUnbiased_of_flat2 h2) hf

/-- **Theorem `an-main` without biases**, with P2 reduced to its case `σ''(0) = 0`
(`polyNondegFlatUnbiased`). -/
theorem withoutBiases_of_mobius_flat' (h2 : polyNondegFlatUnbiased) (hf : polyTwoPowersFlat)
    (h1 : onePower) (hM : algRadMobiusUnbiased) (hN : algRadNormalForm) : withoutBiases :=
  withoutBiases_of_mobius (polyTwoPowers_of_flat' h2 hf) h1 hM hN

/-- **Theorem `an-main` without biases**, with P2 reduced to the frame for `s ≥ 3`
(`PolyUnbiased.SFrameUnbiased`). -/
theorem withoutBiases_of_mobius_sFrame (hS : PolyUnbiased.SFrameUnbiased)
    (hf : polyTwoPowersFlat) (h1 : onePower) (hM : algRadMobiusUnbiased)
    (hN : algRadNormalForm) : withoutBiases :=
  withoutBiases_of_mobius_flat' (polyNondegFlatUnbiased_of_sFrame hS) hf h1 hM hN

end AnalyticStatement

end ConservationLaws
