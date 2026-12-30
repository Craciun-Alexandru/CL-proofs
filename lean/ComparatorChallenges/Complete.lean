/-
Challenge: Theorem thm:complete (non-affine real-analytic σ with property (H), with biases,
h ≥ 1): K(θ) + S = D off the zero set of a nonzero real-analytic function, and every C¹ law is
locally a function of the S balances; and Theorem app-thm:exp (b): σ = c e^{γ z} without biases
has no nonconstant C¹ conservation law on a connected open set.
Solutions: ConservationLaws.complete_main, complete_laws_main, expThm_b_noLaw
(ConservationLaws/CompleteMain.lean).
-/
import ComparatorChallenges.Defs.Balance
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

namespace ConservationLaws

open scoped RealInnerProductSpace Gradient Topology Classical

open Module Set

/-- **Theorem `thm:complete`, rank form** (no hypothesis). Let `σ` be real-analytic, not affine,
with property (H). For every architecture `d = (d_0, …, d_h)`, `h ≥ 1`, with biases there is a
real-analytic `g ≢ 0` on the parameter space with `K(θ) + S = D` whenever `g(θ) ≠ 0`. -/
theorem complete_main {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hna : ¬ ∃ a b : ℝ, σ = fun z => a * z + b) (hH : ∃ p q r : ℝ, PropertyH σ p q r) {h : ℕ}
    (hh : 1 ≤ h) (d : Fin (h + 1) → ℕ) (hd : ∀ ℓ, 0 < d ℓ) :
    ∃ g : (layered d True).Param → ℝ, AnalyticOnNhd ℝ g univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 →
        ((layered d True).family σ ∅).lieRank θ + Fintype.card (layered d True).Hidden
          = finrank ℝ (layered d True).Param := sorry

/-- **Theorem `thm:complete`** (Completeness, no hypothesis), the form "every conservation law is
locally `H(θ) = Ψ((Λ_{ℓ,k}(θ))_{ℓ,k})` with `Ψ` of class `C¹`", near every parameter `θ₀` with
`g(θ₀) ≠ 0` and no zero coordinate. -/
theorem complete_laws_main {σ : ℝ → ℝ}
    (hσ : AnalyticOnNhd ℝ σ univ) (hna : ¬ ∃ a b : ℝ, σ = fun z => a * z + b) {p q r : ℝ}
    (hH : PropertyH σ p q r) {h : ℕ} (hh : 1 ≤ h) (d : Fin (h + 1) → ℕ) (hd : ∀ ℓ, 0 < d ℓ) :
    ∃ g : (layered d True).Param → ℝ, AnalyticOnNhd ℝ g univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ₀, g θ₀ ≠ 0 → (∀ i, θ₀ i ≠ 0) →
        ∀ (U : Set (layered d True).Param), IsOpen U → θ₀ ∈ U →
        ∀ H : (layered d True).Param → ℝ, ContDiffOn ℝ 1 H U →
          (∀ θ ∈ U, ∀ x o, ⟪∇ H θ, ((layered d True).family σ ∅).field θ x o⟫ = 0) →
          ∃ V' ∈ 𝓝 θ₀, ∃ W : Set ((layered d True).Hidden → ℝ), IsOpen W ∧
            ∃ Ψ : ((layered d True).Hidden → ℝ) → ℝ, ContDiffOn ℝ 1 Ψ W ∧
              ∀ θ ∈ V', (fun v : (layered d True).Hidden => Graph.Lambda p q r v.1 θ) ∈ W ∧
                H θ = Ψ fun v : (layered d True).Hidden => Graph.Lambda p q r v.1 θ := sorry

/-- **Theorem `app-thm:exp` (b), laws**: without biases there is no nonconstant `C¹` conservation
law on any connected open set of parameters. -/
theorem expThm_b_noLaw {c γ : ℝ} (hc : c ≠ 0) (hγ : γ ≠ 0) {h : ℕ} (hh : 1 ≤ h)
    (d : Fin (h + 1) → ℕ) (hd : ∀ ℓ, 0 < d ℓ) {U : Set (layered d False).Param}
    (hU : IsOpen U) (hconn : IsPreconnected U) {H : (layered d False).Param → ℝ}
    (hH1 : ContDiffOn ℝ 1 H U)
    (horth : ∀ θ ∈ U, ∀ x o, ⟪∇ H θ,
      ((layered d False).family (fun z => c * Real.exp (γ * z)) ∅).field θ x o⟫ = 0)
    {θ θ' : (layered d False).Param} (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' := sorry

end ConservationLaws
