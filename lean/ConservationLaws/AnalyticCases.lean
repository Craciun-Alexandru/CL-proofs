/-
Theorem `an-main` (= `thm:analytic`, `app-thm:analytic`): the division into cases.
Paper: Appendix `sec:appendix-analytic` (sections/appendix/c2-analytic.tex).

The paper proves full generic Lie rank for scalar input and output, separately for several
classes of activations. This file

* states each class of the paper as a `Prop` (`AnalyticStatement.polyBiased`, …), one for each
  part of the appendix; **none of them is proved here**;
* proves that these classes exhaust the activations of Theorem `an-main`
  (`scalarWithBiases_of_cases`, `scalarWithoutBiases_of_cases`), so that, by
  `withBiases_of_scalar`, `withoutBiases_of_scalar` (`ScalarReduction.lean`) and
  `noLaw_withBiases`, `noLaw_withoutBiases` (`NoLaw.lean`), Theorem `an-main` holds **given**
  the statements for the classes (`withBiases_of_cases`, `withoutBiases_of_cases`);
* states Lemma `an-dil` (the dilation test) for analytic data as a `Prop` (`DilationTest`); it is
  proved in `Dilation/Main.lean` (`Dilation.dilationTest`).

| Statement | Class of `σ` | Paper |
|---|---|---|
| `polyBiased` | polynomial, with biases | `an-fast`, Lemma `an-quad`, `an-bias`, Lemma `an-primitive` |
| `ratBiased`, `ratUnbiased` | rational, not polynomial | `an-retained`, second part |
| `polyExpBiased` | polynomial plus exponential, with biases | `an-retained`, first part |
| `otherBiased` | not rational, not polynomial plus exponential, with biases | `an-dilation`, `an-minimal` |
| `polyTwoPowers` | polynomial with two positive powers, without biases | `an-fast`, Lemma `an-quad` |
| `onePower` | `a z^n + c`, `ac ≠ 0`, `n ≥ 2`, without biases | `an-onepower`, (11), (12) |
| `otherUnbiased` | not rational, without biases | `an-dilation`, `an-minimal`, `an-rad` (chain lemma) |
-/
import ConservationLaws.ScalarReduction

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ConservationLaws

open scoped Classical Topology
open Module

namespace AnalyticStatement

/-- `σ` is a polynomial function. -/
def IsPoly (σ : ℝ → ℝ) : Prop := ∃ P : Polynomial ℝ, σ = fun z => P.eval z

/-- `σ` is a rational function without real poles. -/
def IsRat (σ : ℝ → ℝ) : Prop :=
  ∃ P Q : Polynomial ℝ, (∀ z : ℝ, Q.eval z ≠ 0) ∧ σ = fun z => P.eval z / Q.eval z

/-- `σ = p + a e^{μ z}` with a polynomial `p ≠ 0` and `a μ ≠ 0` (`an-retained`). -/
def IsPolyExp (σ : ℝ → ℝ) : Prop :=
  ∃ (P : Polynomial ℝ) (a μ : ℝ), P ≠ 0 ∧ a ≠ 0 ∧ μ ≠ 0 ∧
    σ = fun z => P.eval z + a * Real.exp (μ * z)

theorem IsPoly.isRat {σ : ℝ → ℝ} (h : IsPoly σ) : IsRat σ := by
  obtain ⟨P, rfl⟩ := h
  exact ⟨P, 1, fun z => by simp, by simp⟩

/-- Full Lie rank at some parameter, for every architecture `(1, d_1, …, d_{h-1}, 1)` with at
least one hidden layer; `wb` says whether the network has biases. -/
def FullRankScalar (wb : Prop) (σ : ℝ → ℝ) : Prop :=
  ∀ (h : ℕ) (d : Fin (h + 1) → ℕ), 2 ≤ h → (∀ ℓ, 0 < d ℓ) → d 0 = 1 → d (Fin.last h) = 1 →
    ∃ θ : (layered d wb).Param,
      ((layered d wb).family σ ∅).lieRank θ = finrank ℝ (layered d wb).Param

/-! ### The classes of the paper, as statements (not proved) -/

/-- Sections `an-fast`, `an-bias` (Lemmas `an-quad`, `an-primitive`, equations (7) to (10)):
polynomial activations with biases. Statement only. -/
def polyBiased : Prop :=
  ∀ σ : ℝ → ℝ, IsPoly σ → (¬ ∃ c : ℝ, σ = fun _ => c) →
    (¬ ∃ p q r : ℝ, PropertyH σ p q r) → FullRankScalar True σ

/-- Section `an-retained`, "Nonpolynomial rational `σ` without real poles", with biases.
Statement only. -/
def ratBiased : Prop := ∀ σ : ℝ → ℝ, IsRat σ → ¬ IsPoly σ → FullRankScalar True σ

/-- Section `an-retained`, "A polynomial plus an exponential with biases". Statement only. -/
def polyExpBiased : Prop := ∀ σ : ℝ → ℝ, IsPolyExp σ → FullRankScalar True σ

/-- Sections `an-dilation`, `an-minimal`: the remaining nonrational activations with biases.
Statement only. -/
def otherBiased : Prop :=
  ∀ σ : ℝ → ℝ, AnalyticOnNhd ℝ σ Set.univ → ¬ IsRat σ → ¬ IsPolyExp σ →
    (¬ ∃ p q r : ℝ, PropertyH σ p q r) → FullRankScalar True σ

/-- The polynomial has at least two distinct positive powers. -/
def TwoPowers (P : Polynomial ℝ) : Prop :=
  ∃ i j : ℕ, 0 < i ∧ i < j ∧ P.coeff i ≠ 0 ∧ P.coeff j ≠ 0

/-- Section `an-fast` (Lemma `an-quad` and "Reading the polynomial identity"): polynomial
activations with at least two distinct positive powers, without biases. Statement only. -/
def polyTwoPowers : Prop :=
  ∀ P : Polynomial ℝ, TwoPowers P → FullRankScalar False fun z => P.eval z

/-- Section `an-onepower` (with the assertions (11), (12)): `σ = a z^n + c`, `ac ≠ 0`, `n ≥ 2`,
without biases. Statement only. -/
def onePower : Prop :=
  ∀ (a c : ℝ) (n : ℕ), a ≠ 0 → c ≠ 0 → 2 ≤ n → FullRankScalar False fun z => a * z ^ n + c

/-- Section `an-retained`, rational nonpolynomial `σ`, without biases. Statement only. -/
def ratUnbiased : Prop := ∀ σ : ℝ → ℝ, IsRat σ → ¬ IsPoly σ → FullRankScalar False σ

/-- Sections `an-dilation`, `an-minimal`, `an-rad` (including the chain lemma): nonrational
activations without biases. Statement only. -/
def otherUnbiased : Prop :=
  ∀ σ : ℝ → ℝ, AnalyticOnNhd ℝ σ Set.univ → ¬ IsRat σ → FullRankScalar False σ

/-! ### The classes exhaust the activations of the theorem -/

/-- With biases, the four classes cover every nonconstant real-analytic activation without
property (H). -/
theorem scalarWithBiases_of_cases (h1 : polyBiased) (h2 : ratBiased) (h3 : polyExpBiased)
    (h4 : otherBiased) : scalarWithBiases := by
  intro σ hσ hc hH
  by_cases hP : IsPoly σ
  · exact h1 σ hP hc hH
  by_cases hR : IsRat σ
  · exact h2 σ hR hP
  by_cases hE : IsPolyExp σ
  · exact h3 σ hE
  exact h4 σ hσ hR hE hH

/-- A polynomial which is not affine has two distinct positive powers or is `a z^n + c` with
`a ≠ 0`, `n ≥ 2`. -/
theorem poly_cases (P : Polynomial ℝ)
    (hna : ¬ ∃ a b : ℝ, (fun z : ℝ => P.eval z) = fun z => a * z + b) :
    TwoPowers P ∨ ∃ n : ℕ, 2 ≤ n ∧ P.coeff n ≠ 0 ∧
      P = Polynomial.C (P.coeff 0) + Polynomial.C (P.coeff n) * Polynomial.X ^ n := by
  have hn2 : 2 ≤ P.natDegree := by
    by_contra hlt
    have h1 : P.natDegree ≤ 1 := by omega
    have h2 := Polynomial.eq_X_add_C_of_natDegree_le_one h1
    refine hna ⟨P.coeff 1, P.coeff 0, ?_⟩
    funext z
    have e : P.eval z = (Polynomial.C (P.coeff 1) * Polynomial.X + Polynomial.C (P.coeff 0)).eval z :=
      congrArg (Polynomial.eval z) h2
    rw [e, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_C]
  have hP0 : P ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hn2
    omega
  have hlead : P.coeff P.natDegree ≠ 0 := by
    exact Polynomial.leadingCoeff_ne_zero.mpr hP0
  by_cases h : ∃ i, 0 < i ∧ i < P.natDegree ∧ P.coeff i ≠ 0
  · obtain ⟨i, hi0, hin, hci⟩ := h
    exact Or.inl ⟨i, P.natDegree, hi0, hin, hci, hlead⟩
  · refine Or.inr ⟨P.natDegree, hn2, hlead, ?_⟩
    ext k
    rw [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have h0 : (0 : ℕ) ≠ P.natDegree := by omega
      simp [h0]
    · by_cases hkn : k = P.natDegree
      · simp [hkn, show P.natDegree ≠ 0 by omega]
      · have hk0 : k ≠ 0 := hk.ne'
        simp only [hk0, hkn, ite_false, mul_zero, add_zero]
        by_cases hlt : k < P.natDegree
        · by_contra hne
          exact h ⟨k, hk, hlt, hne⟩
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/-- Without biases, the four classes cover every real-analytic activation which is not affine
and does not have property (H₀). -/
theorem scalarWithoutBiases_of_cases (h1 : polyTwoPowers) (h2 : onePower) (h3 : ratUnbiased)
    (h4 : otherUnbiased) : scalarWithoutBiases := by
  intro σ hσ hna hH
  by_cases hP : IsPoly σ
  · obtain ⟨P, rfl⟩ := hP
    rcases poly_cases P hna with h | ⟨n, hn, hcn, hPn⟩
    · exact h1 P h
    · have hc0 : P.coeff 0 ≠ 0 := by
        intro h0
        refine hH ⟨1, n, ?_⟩
        have hpow := propertyH_pow (P.coeff n) 0 (n := n) (by omega)
        have e : (fun z : ℝ => P.eval z) = fun z => P.coeff n * (z - 0) ^ n := by
          funext z
          have e := congrArg (Polynomial.eval z) hPn
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X] at e
          rw [e, h0]; ring
        rw [e]
        simpa using hpow
      have e : (fun z : ℝ => P.eval z) = fun z => P.coeff n * z ^ n + P.coeff 0 := by
        funext z
        have e := congrArg (Polynomial.eval z) hPn
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X] at e
        rw [e]; ring
      rw [e]
      exact h2 (P.coeff n) (P.coeff 0) n hcn hc0 hn
  by_cases hR : IsRat σ
  · exact h3 σ hR hP
  exact h4 σ hσ hR

/-- **Theorem `an-main` with biases, given the statements for the four classes.** -/
theorem withBiases_of_cases (h1 : polyBiased) (h2 : ratBiased) (h3 : polyExpBiased)
    (h4 : otherBiased) : withBiases :=
  withBiases_of_scalar (scalarWithBiases_of_cases h1 h2 h3 h4)

/-- **Theorem `an-main` without biases, given the statements for the four classes.** -/
theorem withoutBiases_of_cases (h1 : polyTwoPowers) (h2 : onePower) (h3 : ratUnbiased)
    (h4 : otherUnbiased) : withoutBiases :=
  withoutBiases_of_scalar (scalarWithoutBiases_of_cases h1 h2 h3 h4)

/-! ### Lemma `an-dil`, as a statement -/

/-- **Lemma `an-dil` (dilation test), for analytic data, as a statement.** Proved in
`Dilation/Main.lean` (`Dilation.dilationTest`).
Let `f_1, …, f_q` be analytic at `0` and linearly independent over the polynomials (equivalently,
for real functions, over `ℂ(z)`), `g` analytic and not constant on `[a, b]`, and `e_1, …, e_N`
analytic on `[a, b]` (they span the space `V` of the paper). Then for all sufficiently small
`s ≠ 0` the functions `f_i(s g)` are independent with coefficients in `V`: if
`∑_i v_i · f_i(s g) = 0` on `[a, b]` with `v_i = ∑_k c_{ik} e_k`, then every `v_i` is zero.

The paper says "for generic small real `s`"; the set of the `s` near `0` for which the conclusion
fails is the zero set of an analytic function, so "generic small" and "all small `s ≠ 0`" are
the same here. The paper also allows meromorphic germs; this is the analytic case. -/
def DilationTest : Prop :=
  ∀ (q N : ℕ) (f : Fin q → ℝ → ℝ) (g : ℝ → ℝ) (e : Fin N → ℝ → ℝ) (a b : ℝ), a < b →
    (∀ i, AnalyticAt ℝ (f i) 0) →
    (∀ P : Fin q → Polynomial ℝ,
      (∀ᶠ z in 𝓝 (0 : ℝ), ∑ i, (P i).eval z * f i z = 0) → P = 0) →
    AnalyticOnNhd ℝ g (Set.Icc a b) → (¬ ∃ c : ℝ, ∀ x ∈ Set.Icc a b, g x = c) →
    (∀ k, AnalyticOnNhd ℝ (e k) (Set.Icc a b)) →
    ∀ᶠ s in 𝓝[≠] (0 : ℝ), ∀ c : Fin q → Fin N → ℝ,
      (∀ x ∈ Set.Icc a b, ∑ i, (∑ k, c i k * e k x) * f i (s * g x) = 0) →
      ∀ i, ∀ x ∈ Set.Icc a b, ∑ k, c i k * e k x = 0

end AnalyticStatement

end ConservationLaws
