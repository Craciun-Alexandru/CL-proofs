/-
Challenge: Proposition prop:onelayer: the network (d, m, 1) with biases, σ real analytic and not
rational (Indep2, copied below) with R σ' = σ - Q for rational R ≠ 0 and Q, in the polynomial
form P₂ σ' + P₁ σ + P₀ = 0, P₁, P₂ ≠ 0 (RelData, copied below; R = -P₂/P₁, Q = -P₀/P₁). If a C¹
conservation law on a connected open set is not constant, then R(z) = p z + q is affine,
Q = 0, and σ has property (H) with r = 1; in the contrapositive form, if R is not affine or
Q ≠ 0, every C¹ law on a connected open set is constant.
Solutions: ConservationLaws.OneLayer.onelayer_dm, onelayer_noLaw
(ConservationLaws/OneLayer/Main.lean).
-/
import ComparatorChallenges.Defs.Network
import ComparatorChallenges.Defs.PropertyH
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic

namespace ConservationLaws

namespace Dilation

open scoped Topology

open Finset Polynomial Filter Module

/-- The functions `1, σ`. -/
noncomputable def f2 (σ : ℝ → ℝ) : Fin 2 → ℝ → ℝ := ![fun _ => 1, σ]

/-- `1, σ` are independent over the polynomials: `σ` is not rational. -/
def Indep2 (σ : ℝ → ℝ) : Prop :=
  ∀ P : Fin 2 → ℝ[X], (∀ᶠ z in 𝓝 (0 : ℝ), ∑ i, (P i).eval z * f2 σ i z = 0) → P = 0

end Dilation

end ConservationLaws

namespace ConservationLaws

namespace NonPoly

open scoped RealInnerProductSpace Gradient Topology ContDiff Classical

open Set Module Filter Polynomial _root_.ConservationLaws.Dilation

variable {h : ℕ} {d : Fin (h + 1) → ℕ} {wb : Prop}

/-- **Equation `na-eq:R` in polynomial form**: `P₂ σ' + P₁ σ + P₀ = 0` on `ℝ` with `P₁ ≠ 0`,
`P₂ ≠ 0`, for `σ` not rational. In the paper `R = -P₂/P₁` and `q = -P₀/P₁`. -/
structure RelData (σ : ℝ → ℝ) where
  P0 : ℝ[X]
  P1 : ℝ[X]
  P2 : ℝ[X]
  hrel : ∀ z : ℝ, P2.eval z * deriv σ z + P1.eval z * σ z + P0.eval z = 0
  hP1 : P1 ≠ 0
  hP2 : P2 ≠ 0
  hind : Indep2 σ

end NonPoly

end ConservationLaws

namespace ConservationLaws

namespace OneLayer

open scoped RealInnerProductSpace Gradient Topology Classical

open Finset Set Filter Polynomial

variable {D : Fin 3 → ℕ} (hd : ∀ ℓ, 0 < D ℓ)

/-- **Proposition `prop:onelayer`** for the architecture `(d, m, 1)`, `d, m ≥ 1`. -/
theorem onelayer_dm {d m : ℕ} (hd0 : 0 < d) (hm : 0 < m) {σ : ℝ → ℝ}
    (hσ : AnalyticOnNhd ℝ σ univ) (A : NonPoly.RelData σ)
    {U : Set (layered ![d, m, 1] True).Param} (hU : IsOpen U) (hconn : IsPreconnected U)
    {H : (layered ![d, m, 1] True).Param → ℝ} (hH : ContDiffOn ℝ 1 H U)
    (hlaw : ∀ θ ∈ U, ∀ x o, ⟪∇ H θ, ((layered ![d, m, 1] True).family σ ∅).field θ x o⟫ = 0)
    (hnc : ∃ θ ∈ U, ∃ θ' ∈ U, H θ ≠ H θ') :
    ∃ p q : ℝ, A.P2 = -(C p * X + C q) * A.P1 ∧ A.P0 = 0 ∧ PropertyH σ p q 1 := sorry

/-- **Proposition `prop:onelayer`, contrapositive form**: if `R` is not affine or `Q ≠ 0`, every
`C¹` conservation law of the network `(d, m, 1)` with biases on a connected open set is
constant. -/
theorem onelayer_noLaw {d m : ℕ} (hd0 : 0 < d) (hm : 0 < m) {σ : ℝ → ℝ}
    (hσ : AnalyticOnNhd ℝ σ univ) (A : NonPoly.RelData σ)
    (hA : ¬ ∃ p q : ℝ, A.P2 = -(C p * X + C q) * A.P1 ∧ A.P0 = 0)
    {U : Set (layered ![d, m, 1] True).Param} (hU : IsOpen U) (hconn : IsPreconnected U)
    {H : (layered ![d, m, 1] True).Param → ℝ} (hH : ContDiffOn ℝ 1 H U)
    (hlaw : ∀ θ ∈ U, ∀ x o, ⟪∇ H θ, ((layered ![d, m, 1] True).family σ ∅).field θ x o⟫ = 0) :
    ∀ θ ∈ U, ∀ θ' ∈ U, H θ = H θ' := sorry

end OneLayer

end ConservationLaws
