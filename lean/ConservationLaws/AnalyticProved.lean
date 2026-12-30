/-
Theorem `an-main` (= `thm:analytic`, `app-thm:analytic`) of Appendix `sec:appendix-analytic`
(sections/appendix/c2-analytic.tex): the part which is proved without any hypothesis, stated for
every architecture `(d_0, …, d_h)` and with no auxiliary definition, so that the statements can
be read with the definitions of networks alone.

The classes of activations are proved for scalar input and scalar output
(`AnalyticStatement.FullRankScalar`); the paragraph "It suffices to prove full rank for scalar
input and scalar output" of "Rank conventions" is `layered.exists_fullRank_of_scalar`. This file
combines the two.

* `fullRank_of_fullRankScalar`, `noLaw_of_fullRankScalar`: the combination, for any activation.
* `fullRank_tanh`, `fullRank_sigmoid`, `fullRank_sin`, `noLaw_tanh`: three activations of the
  class "`1, σ, σ'` independent over the polynomials" (Section `an-dilation`).
* `fullRank_rational`: every rational activation without real poles which is not a polynomial
  (Section `an-retained`), with and without biases.
* `fullRank_of_relation`: with biases, every real-analytic nonrational `σ` with
  `P₂ σ' + P₁ σ + P₀ = 0`, `P₁ ≠ 0`, `-P₂/P₁` not affine (Section `an-minimal`).

The theorem in full is in `AnalyticMain.lean`.
-/
import ConservationLaws.Algebraic.ExampleA0

namespace ConservationLaws

open scoped RealInnerProductSpace Gradient Topology ContDiff Classical
open Set Module Polynomial

namespace AnalyticStatement

variable {h : ℕ}

/-- **Scalar input and output suffice** ("Rank conventions", last paragraph): a real-analytic
activation with full Lie rank at some parameter of every architecture `(1, d_1, …, d_{h-1}, 1)`
has full Lie rank at some parameter of every architecture `(d_0, …, d_h)`. -/
theorem fullRank_of_fullRankScalar (wb : Prop) {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hs : FullRankScalar wb σ) (d : Fin (h + 1) → ℕ) (hh : 2 ≤ h) (hd : ∀ ℓ, 0 < d ℓ) :
    ∃ θ : (layered d wb).Param,
      ((layered d wb).family σ ∅).lieRank θ = finrank ℝ (layered d wb).Param := by
  obtain ⟨θ', hθ'⟩ := hs h (layered.sc d) hh (layered.sc_pos hd) (layered.sc_zero d)
    (layered.sc_last d)
  exact layered.exists_fullRank_of_scalar d hd (by omega) wb hσ θ' hθ'

/-- The same in the form about laws: every `C²` function on a connected open set of parameters
whose gradient is orthogonal to all fields `∇_θ f^o_θ(x)` is constant. -/
theorem noLaw_of_fullRankScalar (wb : Prop) {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hs : FullRankScalar wb σ) (d : Fin (h + 1) → ℕ) (hh : 2 ≤ h) (hd : ∀ ℓ, 0 < d ℓ)
    {U : Set (layered d wb).Param} (hU : IsOpen U) (hconn : IsPreconnected U)
    {H : (layered d wb).Param → ℝ} (hH2 : ContDiffOn ℝ 2 H U)
    (horth : ∀ θ ∈ U, ∀ x o, ⟪∇ H θ, ((layered d wb).family σ ∅).field θ x o⟫ = 0)
    {θ θ' : (layered d wb).Param} (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' := by
  obtain ⟨θ₀, h0⟩ := fullRank_of_fullRankScalar wb hσ hs d hh hd
  exact (layered d wb).eq_of_lieRank_eq_finrank hσ h0 hU hconn hH2 horth hθ hθ'

/-- **Theorem `thm:analytic` for `σ = tanh`** (Section `an-dilation`): every architecture
`(d_0, …, d_h)` with positive widths and at least one hidden layer, with biases (`wb = True`)
or without (`wb = False`), has full Lie rank at some parameter. -/
theorem fullRank_tanh (wb : Prop) (d : Fin (h + 1) → ℕ) (hh : 2 ≤ h) (hd : ∀ ℓ, 0 < d ℓ) :
    ∃ θ : (layered d wb).Param,
      ((layered d wb).family Real.tanh ∅).lieRank θ = finrank ℝ (layered d wb).Param :=
  fullRank_of_fullRankScalar wb Dilation.analyticOnNhd_tanh (fullRankScalar_tanh wb) d hh hd

/-- **Theorem `thm:analytic` for the logistic sigmoid** (Section `an-dilation`). -/
theorem fullRank_sigmoid (wb : Prop) (d : Fin (h + 1) → ℕ) (hh : 2 ≤ h) (hd : ∀ ℓ, 0 < d ℓ) :
    ∃ θ : (layered d wb).Param,
      ((layered d wb).family Real.sigmoid ∅).lieRank θ = finrank ℝ (layered d wb).Param :=
  fullRank_of_fullRankScalar wb _root_.analyticOnNhd_sigmoid (fullRankScalar_sigmoid wb) d hh hd

/-- **Theorem `thm:analytic` for `σ = sin`** (Section `an-dilation`). -/
theorem fullRank_sin (wb : Prop) (d : Fin (h + 1) → ℕ) (hh : 2 ≤ h) (hd : ∀ ℓ, 0 < d ℓ) :
    ∃ θ : (layered d wb).Param,
      ((layered d wb).family Real.sin ∅).lieRank θ = finrank ℝ (layered d wb).Param :=
  fullRank_of_fullRankScalar wb Real.analyticOnNhd_sin (fullRankScalar_sin wb) d hh hd

/-- **Theorem `thm:analytic` for `σ = tanh`, in the form about laws**: a network with
activation `tanh`, of any architecture, with or without biases, has no nonconstant `C²`
conservation law on any connected open set of parameters. -/
theorem noLaw_tanh (wb : Prop) (d : Fin (h + 1) → ℕ) (hh : 2 ≤ h) (hd : ∀ ℓ, 0 < d ℓ)
    {U : Set (layered d wb).Param} (hU : IsOpen U) (hconn : IsPreconnected U)
    {H : (layered d wb).Param → ℝ} (hH2 : ContDiffOn ℝ 2 H U)
    (horth : ∀ θ ∈ U, ∀ x o, ⟪∇ H θ, ((layered d wb).family Real.tanh ∅).field θ x o⟫ = 0)
    {θ θ' : (layered d wb).Param} (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' :=
  noLaw_of_fullRankScalar wb Dilation.analyticOnNhd_tanh (fullRankScalar_tanh wb) d hh hd hU
    hconn hH2 horth hθ hθ'

/-- **Theorem `thm:analytic` for rational activations** (Section `an-retained`, "Nonpolynomial
rational `σ` without real poles"): if `σ = P/Q` with `Q` without real zero and `σ` is not a
polynomial function, every architecture, with or without biases, has full Lie rank at some
parameter. -/
theorem fullRank_rational (wb : Prop) (P Q : ℝ[X]) (hQ : ∀ z : ℝ, Q.eval z ≠ 0)
    (hnp : ¬ ∃ p : ℝ[X], ∀ z : ℝ, P.eval z / Q.eval z = p.eval z)
    (d : Fin (h + 1) → ℕ) (hh : 2 ≤ h) (hd : ∀ ℓ, 0 < d ℓ) :
    ∃ θ : (layered d wb).Param,
      ((layered d wb).family (fun z => P.eval z / Q.eval z) ∅).lieRank θ
        = finrank ℝ (layered d wb).Param := by
  have hr : IsRat fun z : ℝ => P.eval z / Q.eval z := ⟨P, Q, hQ, rfl⟩
  have hp : ¬ IsPoly fun z : ℝ => P.eval z / Q.eval z := fun ⟨p, hp⟩ =>
    hnp ⟨p, fun z => congrFun hp z⟩
  obtain ⟨D⟩ := Dilation.exists_ratData hr hp
  exact fullRank_of_fullRankScalar wb D.analytic (fullRankScalar_of_rat hr hp wb) d hh hd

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
      ((layered d True).family σ ∅).lieRank θ = finrank ℝ (layered d True).Param :=
  fullRank_of_fullRankScalar True hσ (fullRankScalar_of_rel_not_affine hσ hnr hrel hP1 hna) d
    hh hd

end AnalyticStatement

end ConservationLaws
