/-
Trusted definition: near a generic parameter every conservation law is a C¹ function of the
balances.
Source: ConservationLaws/BalanceIff.lean.
Copied verbatim from the library by tools/extract_challenge.py; only Mathlib is imported.
-/
import ComparatorChallenges.Defs.Balance
import Mathlib.Analysis.Analytic.Basic

namespace ConservationLaws

open scoped RealInnerProductSpace Gradient Topology ContDiff Classical

open Set Filter Module

namespace Graph

variable {V : Type*} [Fintype V] {G : Graph V}

/-- **"Near a generic parameter every conservation law is a function of the balances"**
(Lemma `app-lem:balances`): there is a real-analytic `g ≢ 0` such that near every `θ₀` with
`g(θ₀) ≠ 0` and no zero coordinate, every `C¹` law on an open set containing `θ₀` is near `θ₀` a
`C¹` function of the balances `Λ_v = Λ^{p,q,r}_v`, `v` hidden. -/
def BalanceComplete (G : Graph V) (σ : ℝ → ℝ) (p q r : ℝ) : Prop :=
  ∃ g : G.Param → ℝ, AnalyticOnNhd ℝ g univ ∧ (∃ θ, g θ ≠ 0) ∧
    ∀ θ₀, g θ₀ ≠ 0 → (∀ i, θ₀ i ≠ 0) →
      ∀ (U : Set G.Param), IsOpen U → θ₀ ∈ U → ∀ H : G.Param → ℝ, ContDiffOn ℝ 1 H U →
        (∀ θ ∈ U, ∀ x o, ⟪∇ H θ, (G.family σ ∅).field θ x o⟫ = 0) →
        ∃ V' ∈ 𝓝 θ₀, ∃ W : Set (G.Hidden → ℝ), IsOpen W ∧ ∃ Ψ : (G.Hidden → ℝ) → ℝ,
          ContDiffOn ℝ 1 Ψ W ∧ ∀ θ ∈ V', (fun v : G.Hidden => Lambda p q r v.1 θ) ∈ W ∧
            H θ = Ψ fun v : G.Hidden => Lambda p q r v.1 θ

end Graph

end ConservationLaws
