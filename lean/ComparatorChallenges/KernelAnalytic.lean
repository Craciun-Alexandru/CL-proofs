/-
Challenge: Theorem app-thm:kernel (a) on every directed acyclic graph, with any set of biased
vertices: if 1, σ, σ' are linearly independent over the polynomials (Indep3, copied below), then
N(θ) = 0 for generic θ, and every conservation law on a connected set is constant.
Solutions: ConservationLaws.Graph.kernel_eq_bot_generic_of_indep3, Graph.IsLaw.eq_of_indep3
(ConservationLaws/Kernel/Analytic.lean).
-/
import ComparatorChallenges.Defs.Network
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic

namespace ConservationLaws

namespace Dilation

open scoped Topology

open Finset Polynomial Filter Module

/-- The functions `1, σ, σ'`. -/
noncomputable def f3 (σ : ℝ → ℝ) : Fin 3 → ℝ → ℝ := ![fun _ => 1, σ, deriv σ]

/-- `1, σ, σ'` are linearly independent over the polynomials (near `0`; for real-analytic `σ`
this is independence over `ℂ(z)`). -/
def Indep3 (σ : ℝ → ℝ) : Prop :=
  ∀ P : Fin 3 → ℝ[X], (∀ᶠ z in 𝓝 (0 : ℝ), ∑ i, (P i).eval z * f3 σ i z = 0) → P = 0

end Dilation

end ConservationLaws

namespace ConservationLaws

namespace Graph

open scoped Topology Classical

open Finset Filter Polynomial

variable {V : Type*} [Fintype V] {G : Graph V}

/-- **Theorem `app-thm:kernel` (a).** Let `σ` be real analytic on `ℝ` such that `1, σ, σ'` are
linearly independent over the polynomials. On every directed acyclic graph, with any set of
biased vertices (in particular with and without biases), `N(θ) = 0` for generic `θ`: there is
a real-analytic function `g ≢ 0` on the parameter space with `N(θ) = 0` wherever
`g(θ) ≠ 0`. -/
theorem kernel_eq_bot_generic_of_indep3 {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ)
    (hind : Dilation.Indep3 σ) :
    ∃ g : G.Param → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 → (G.family σ ∅).kernel θ = ⊥ := sorry

/-- **No conservation laws** (the sentence after Theorem `app-thm:kernel`): under the hypotheses
of (a), every conservation law on a connected open set is constant. -/
theorem IsLaw.eq_of_indep3 {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ)
    (hind : Dilation.Indep3 σ) {U : Set G.Param} {H : G.Param → ℝ}
    (hH : (G.family σ ∅).IsLaw U H) (hconn : IsPreconnected U) {θ θ' : G.Param} (hθ : θ ∈ U)
    (hθ' : θ' ∈ U) : H θ = H θ' := sorry

end Graph

end ConservationLaws
