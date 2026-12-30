/-
Challenge: Theorem app-thm:kernel (b) on every directed acyclic graph, with any set of biased
vertices: for σ(z) = c e^{γ z}, N(θ) is spanned by the vectors ζ_v(θ) of the biased hidden
neurons for generic θ; with biases every law is locally a C¹ function of the S laws Λ_v.
Solutions: ConservationLaws.Graph.kernel_eq_biasedZetaSpan_generic_exp,
Graph.IsLaw.exists_eq_comp_Lambda_exp (ConservationLaws/Kernel/Exp.lean).
-/
import ComparatorChallenges.Defs.Balance
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

namespace ConservationLaws

namespace Graph

open scoped Topology Classical Gradient

open Finset Filter Module

variable {V : Type*} [Fintype V] {G : Graph V}

variable (G) in
/-- The span of the vectors `ζ_v(θ)`, `(p, q, r) = (0, 1, γ)`, of the hidden neurons `v` which
carry a bias. -/
noncomputable def biasedZetaSpan (γ : ℝ) (θ : G.Param) : Submodule ℝ G.Param :=
  Submodule.span ℝ (Set.range fun v : {v // G.IsHidden v ∧ G.biased v} => zeta 0 1 γ v.1 θ)

/-- **Theorem `app-thm:kernel` (b).** For `σ(z) = c e^{γ z}`, `c, γ ≠ 0`, on every directed
acyclic graph with any set of biased vertices: there is a real-analytic function `g ≢ 0` on the
parameter space such that, wherever `g(θ) ≠ 0`, `N(θ)` is the span of the vectors `ζ_v(θ)` of
the hidden neurons which carry a bias, and its dimension is their number. -/
theorem kernel_eq_biasedZetaSpan_generic_exp {c γ : ℝ} (hc : c ≠ 0) (hγ : γ ≠ 0) :
    ∃ g : G.Param → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 →
        (G.family (fun z => c * Real.exp (γ * z)) ∅).kernel θ = G.biasedZetaSpan γ θ ∧
          finrank ℝ ((G.family (fun z => c * Real.exp (γ * z)) ∅).kernel θ)
            = Fintype.card {v // G.IsHidden v ∧ G.biased v} := sorry

/-- **The laws `Λ_v` are complete** (the sentence after Theorem `app-thm:kernel`, case (b) with
biases, by Theorem `app-thm:M`): for `σ(z) = c e^{γ z}` with biases, every conservation law on an
open set `U` is, near every point of `U`, a `C¹` function of the `S` laws
`Λ_v = b_v - (γ/2) ∑_t w_{vt}²`. -/
theorem IsLaw.exists_eq_comp_Lambda_exp (hG : G.WithBiases) {c γ : ℝ} (hc : c ≠ 0)
    (hγ : γ ≠ 0) {U : Set G.Param} {H : G.Param → ℝ}
    (hH : (G.family (fun z => c * Real.exp (γ * z)) ∅).IsLaw U H) {θ₀ : G.Param}
    (hθ₀ : θ₀ ∈ U) :
    ∃ N ∈ 𝓝 θ₀, ∃ W : Set (G.Hidden → ℝ), IsOpen W ∧ ∃ Ψ : (G.Hidden → ℝ) → ℝ,
      ContDiffOn ℝ 1 Ψ W ∧
        ∀ θ ∈ N, (fun v : G.Hidden => Lambda 0 1 γ v.1 θ) ∈ W ∧
          H θ = Ψ fun v : G.Hidden => Lambda 0 1 γ v.1 θ := sorry

end Graph

end ConservationLaws
