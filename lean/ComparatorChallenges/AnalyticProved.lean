/-
Challenge: Theorem thm:analytic / an-main, the part proved without hypothesis: full Lie rank at
some parameter of every architecture for tanh, the logistic sigmoid, sin, every rational
activation without real poles which is not a polynomial, and (with biases) every real-analytic
nonrational σ with P₂σ' + P₁σ + P₀ = 0, P₁ ≠ 0, -P₂/P₁ not affine; no C² law for tanh.
The theorem in full is the challenge `AnalyticMain`.
Solutions: ConservationLaws.AnalyticStatement.fullRank_tanh, fullRank_sigmoid, fullRank_sin,
noLaw_tanh, fullRank_rational, fullRank_of_relation (ConservationLaws/AnalyticProved.lean).
-/
import ComparatorChallenges.Defs.Network
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic

namespace ConservationLaws

open scoped RealInnerProductSpace Gradient Topology ContDiff Classical

open Set Module Polynomial

namespace AnalyticStatement

variable {h : ℕ}

/-- **Theorem `thm:analytic` for `σ = tanh`** (Section `an-dilation`): every architecture
`(d_0, …, d_h)` with positive widths and at least one hidden layer, with biases (`wb = True`)
or without (`wb = False`), has full Lie rank at some parameter. -/
theorem fullRank_tanh (wb : Prop) (d : Fin (h + 1) → ℕ) (hh : 2 ≤ h) (hd : ∀ ℓ, 0 < d ℓ) :
    ∃ θ : (layered d wb).Param,
      ((layered d wb).family Real.tanh ∅).lieRank θ = finrank ℝ (layered d wb).Param := sorry

/-- **Theorem `thm:analytic` for the logistic sigmoid** (Section `an-dilation`). -/
theorem fullRank_sigmoid (wb : Prop) (d : Fin (h + 1) → ℕ) (hh : 2 ≤ h) (hd : ∀ ℓ, 0 < d ℓ) :
    ∃ θ : (layered d wb).Param,
      ((layered d wb).family Real.sigmoid ∅).lieRank θ = finrank ℝ (layered d wb).Param := sorry

/-- **Theorem `thm:analytic` for `σ = sin`** (Section `an-dilation`). -/
theorem fullRank_sin (wb : Prop) (d : Fin (h + 1) → ℕ) (hh : 2 ≤ h) (hd : ∀ ℓ, 0 < d ℓ) :
    ∃ θ : (layered d wb).Param,
      ((layered d wb).family Real.sin ∅).lieRank θ = finrank ℝ (layered d wb).Param := sorry

/-- **Theorem `thm:analytic` for `σ = tanh`, in the form about laws**: a network with
activation `tanh`, of any architecture, with or without biases, has no nonconstant `C²`
conservation law on any connected open set of parameters. -/
theorem noLaw_tanh (wb : Prop) (d : Fin (h + 1) → ℕ) (hh : 2 ≤ h) (hd : ∀ ℓ, 0 < d ℓ)
    {U : Set (layered d wb).Param} (hU : IsOpen U) (hconn : IsPreconnected U)
    {H : (layered d wb).Param → ℝ} (hH2 : ContDiffOn ℝ 2 H U)
    (horth : ∀ θ ∈ U, ∀ x o, ⟪∇ H θ, ((layered d wb).family Real.tanh ∅).field θ x o⟫ = 0)
    {θ θ' : (layered d wb).Param} (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' := sorry

/-- **Theorem `thm:analytic` for rational activations** (Section `an-retained`, "Nonpolynomial
rational `σ` without real poles"): if `σ = P/Q` with `Q` without real zero and `σ` is not a
polynomial function, every architecture, with or without biases, has full Lie rank at some
parameter. -/
theorem fullRank_rational (wb : Prop) (P Q : ℝ[X]) (hQ : ∀ z : ℝ, Q.eval z ≠ 0)
    (hnp : ¬ ∃ p : ℝ[X], ∀ z : ℝ, P.eval z / Q.eval z = p.eval z)
    (d : Fin (h + 1) → ℕ) (hh : 2 ≤ h) (hd : ∀ ℓ, 0 < d ℓ) :
    ∃ θ : (layered d wb).Param,
      ((layered d wb).family (fun z => P.eval z / Q.eval z) ∅).lieRank θ
        = finrank ℝ (layered d wb).Param := sorry

/-- **Theorem `thm:analytic` with biases for the activations of Section `an-minimal`**: let `σ`
be real-analytic and not rational, with `P₂ σ' + P₁ σ + P₀ = 0` for polynomials with `P₁ ≠ 0`
such that `-P₂/P₁` is not affine. Then every architecture with biases has full Lie rank at some
parameter. This contains every algebraic nonrational `σ` with `1, σ, σ'` dependent over the
polynomials (`algRemBiased_holds`), for example `√(1+z²)` and `z/√(1+z²)`. -/
theorem fullRank_of_relation {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hnr : ¬ ∃ P Q : ℝ[X], (∀ z : ℝ, Q.eval z ≠ 0) ∧ σ = fun z => P.eval z / Q.eval z)
    {P0 P1 P2 : ℝ[X]}
    (hrel : ∀ z, P2.eval z * deriv σ z + P1.eval z * σ z + P0.eval z = 0) (hP1 : P1 ≠ 0)
    (hna : ∀ a b : ℝ, P2 ≠ (C a * X + C b) * P1)
    (d : Fin (h + 1) → ℕ) (hh : 2 ≤ h) (hd : ∀ ℓ, 0 < d ℓ) :
    ∃ θ : (layered d True).Param,
      ((layered d True).family σ ∅).lieRank θ = finrank ℝ (layered d True).Param := sorry

end AnalyticStatement

end ConservationLaws
