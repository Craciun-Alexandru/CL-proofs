/-
The nonrational activations with `1, σ, σ'` dependent over the polynomials, split as in Section
`an-dilation` of Appendix `sec:appendix-analytic` (sections/appendix/c2-analytic.tex):

* "When the derivative alone is rational": a relation `P₀ + P₂ σ' = 0`;
* the relation `R σ' = σ - q` with rational `R, q` (Sections `an-minimal`, `an-rad`): a relation
  `P₀ + P₁ σ + P₂ σ' = 0` with `P₁ ≠ 0`, that is `R = -P₂/P₁`, `q = -P₀/P₁`.

Only the split is proved here. The two classes themselves are statements (named hypotheses).
-/
import ConservationLaws.Dilation.Descent

namespace ConservationLaws

namespace Dilation

open scoped Topology
open Polynomial Filter

/-- A polynomial relation `P₀ + P₁ σ + P₂ σ' = 0` near `0`. -/
def Rel3 (σ : ℝ → ℝ) (P : Fin 3 → ℝ[X]) : Prop :=
  ∀ᶠ z in 𝓝 (0 : ℝ), ∑ i, (P i).eval z * f3 σ i z = 0

/-- "The derivative alone is rational": a nontrivial relation `P₀ + P₂ σ' = 0`. -/
def RatDeriv (σ : ℝ → ℝ) : Prop := ∃ P : Fin 3 → ℝ[X], P ≠ 0 ∧ P 1 = 0 ∧ Rel3 σ P

/-- A relation `P₀ + P₁ σ + P₂ σ' = 0` with `P₁ ≠ 0`; in the paper `R σ' = σ - q` with
`R = -P₂/P₁`, `q = -P₀/P₁`. -/
def RatRel (σ : ℝ → ℝ) : Prop := ∃ P : Fin 3 → ℝ[X], P 1 ≠ 0 ∧ Rel3 σ P

theorem not_indep3_iff (σ : ℝ → ℝ) : ¬ Indep3 σ ↔ RatDeriv σ ∨ RatRel σ := by
  constructor
  · intro h
    unfold Indep3 at h
    push Not at h
    obtain ⟨P, hP, hP0⟩ := h
    by_cases h1 : P 1 = 0
    · exact Or.inl ⟨P, hP0, h1, hP⟩
    · exact Or.inr ⟨P, h1, hP⟩
  · rintro (⟨P, hP0, -, hP⟩ | ⟨P, h1, hP⟩) h
    · exact hP0 (h P hP)
    · exact h1 (by rw [h P hP]; rfl)

end Dilation

namespace AnalyticStatement

open _root_.ConservationLaws.Dilation

/-- Section `an-dilation`, "When the derivative alone is rational", with biases. Statement
only. -/
def ratDerivBiased : Prop :=
  ∀ σ : ℝ → ℝ, AnalyticOnNhd ℝ σ Set.univ → ¬ IsRat σ → ¬ IsPolyExp σ →
    (¬ ∃ p q r : ℝ, PropertyH σ p q r) → RatDeriv σ → FullRankScalar True σ

/-- Sections `an-dilation` (relation `R σ' = σ - q`), `an-minimal`, with biases. Statement
only. -/
def ratRelBiased : Prop :=
  ∀ σ : ℝ → ℝ, AnalyticOnNhd ℝ σ Set.univ → ¬ IsRat σ → ¬ IsPolyExp σ →
    (¬ ∃ p q r : ℝ, PropertyH σ p q r) → RatRel σ → FullRankScalar True σ

/-- Section `an-dilation`, "When the derivative alone is rational", without biases. Statement
only. -/
def ratDerivUnbiased : Prop :=
  ∀ σ : ℝ → ℝ, AnalyticOnNhd ℝ σ Set.univ → ¬ IsRat σ → RatDeriv σ → FullRankScalar False σ

/-- Sections `an-dilation` (relation `R σ' = σ - q`), `an-minimal`, `an-rad`, without biases.
Statement only. -/
def ratRelUnbiased : Prop :=
  ∀ σ : ℝ → ℝ, AnalyticOnNhd ℝ σ Set.univ → ¬ IsRat σ → RatRel σ → FullRankScalar False σ

theorem otherBiasedRem_of_split (ha : ratDerivBiased) (hb : ratRelBiased) : otherBiasedRem :=
  fun σ hσ h1 h2 h3 hi => ((not_indep3_iff σ).mp hi).elim (ha σ hσ h1 h2 h3) (hb σ hσ h1 h2 h3)

theorem otherUnbiasedRem_of_split (ha : ratDerivUnbiased) (hb : ratRelUnbiased) :
    otherUnbiasedRem :=
  fun σ hσ h1 hi => ((not_indep3_iff σ).mp hi).elim (ha σ hσ h1) (hb σ hσ h1)

/-- **Theorem `an-main` with biases**, given the five remaining class statements. -/
theorem withBiases_of_cases'' (h1 : polyBiased) (h2 : ratBiased) (h3 : polyExpBiased)
    (h4 : ratDerivBiased) (h5 : ratRelBiased) : withBiases :=
  withBiases_of_cases' h1 h2 h3 (otherBiasedRem_of_split h4 h5)

/-- **Theorem `an-main` without biases**, given the five remaining class statements. -/
theorem withoutBiases_of_cases'' (h1 : polyTwoPowers) (h2 : onePower) (h3 : ratUnbiased)
    (h4 : ratDerivUnbiased) (h5 : ratRelUnbiased) : withoutBiases :=
  withoutBiases_of_cases' h1 h2 h3 (otherUnbiasedRem_of_split h4 h5)

end AnalyticStatement

end ConservationLaws
