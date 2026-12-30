/-
Theorem `app-thm:known` (2) for Swish, SiLU, softplus, Mish and GELU: full Lie rank and no `C¹` law.

Paper: Theorem `app-thm:known` (2), Corollary `app-s-cor:list` (`sections/appendix/c-no-laws.tex`).
The paper states, for softplus, SiLU, Swish (`β ≠ 0`), Mish and GELU and all architectures with
or without biases: `N(θ) = 0` outside a proper analytic subset, and no nonconstant conservation
law on any connected open set.

Proved here for Swish, SiLU, softplus, Mish and GELU:
* `AnalyticStatement.fullRank_swish`, `fullRank_silu`, `fullRank_softplus`, `fullRank_mish`,
  `fullRank_gelu`:
  full Lie rank at some parameter, every architecture `(d_0, …, d_h)`, with and without biases;
* `AnalyticStatement.noLaw_swish`, `noLaw_silu`, `noLaw_softplus`, `noLaw_mish`, `noLaw_gelu`: no
  nonconstant `C¹` law on any connected open set of parameters.

The route is that of Section `an-dilation` (`1, σ, σ'` independent over the polynomials,
`Dilation/KnownActivations.lean`, `Dilation/Mish.lean`, `Dilation/Gelu.lean`), not the paper's
Theorem `app-s-thm:deep`. Not proved: the vanishing of the kernel `N(θ)`.
-/
import ConservationLaws.NoLawC1
import ConservationLaws.Dilation.Mish
import ConservationLaws.Dilation.Gelu

namespace ConservationLaws

open scoped RealInnerProductSpace Gradient Topology ContDiff Classical
open Set Module

namespace AnalyticStatement

open _root_.ConservationLaws.Dilation

variable {h : ℕ}

theorem fullRankScalar_swish {β : ℝ} (hβ : β ≠ 0) (wb : Prop) : FullRankScalar wb (swish β) :=
  fullRankScalar_of_indep3 (analyticOnNhd_swish β) (indep3_swish hβ) wb

theorem fullRankScalar_softplus (wb : Prop) : FullRankScalar wb softplus :=
  fullRankScalar_of_indep3 analyticOnNhd_softplus indep3_softplus wb

/-- **Theorem `app-thm:known` (2), rank part, for Swish** `z / (1 + e^{-βz})`, `β ≠ 0`: every
architecture `(d_0, …, d_h)` with positive widths and at least one hidden layer, with biases
(`wb = True`) or without (`wb = False`), has full Lie rank at some parameter. -/
theorem fullRank_swish {β : ℝ} (hβ : β ≠ 0) (wb : Prop) (d : Fin (h + 1) → ℕ) (hh : 2 ≤ h)
    (hd : ∀ ℓ, 0 < d ℓ) :
    ∃ θ : (layered d wb).Param,
      ((layered d wb).family (swish β) ∅).lieRank θ = finrank ℝ (layered d wb).Param :=
  fullRank_of_fullRankScalar wb (analyticOnNhd_swish β) (fullRankScalar_swish hβ wb) d hh hd

/-- **Theorem `app-thm:known` (2), rank part, for SiLU** `z / (1 + e^{-z})`. -/
theorem fullRank_silu (wb : Prop) (d : Fin (h + 1) → ℕ) (hh : 2 ≤ h) (hd : ∀ ℓ, 0 < d ℓ) :
    ∃ θ : (layered d wb).Param,
      ((layered d wb).family silu ∅).lieRank θ = finrank ℝ (layered d wb).Param :=
  fullRank_swish one_ne_zero wb d hh hd

/-- **Theorem `app-thm:known` (2), rank part, for softplus** `log(1 + e^z)`. -/
theorem fullRank_softplus (wb : Prop) (d : Fin (h + 1) → ℕ) (hh : 2 ≤ h) (hd : ∀ ℓ, 0 < d ℓ) :
    ∃ θ : (layered d wb).Param,
      ((layered d wb).family softplus ∅).lieRank θ = finrank ℝ (layered d wb).Param :=
  fullRank_of_fullRankScalar wb analyticOnNhd_softplus (fullRankScalar_softplus wb) d hh hd

/-- **Theorem `app-thm:known` (2), law part, for Swish** (`β ≠ 0`): a network with activation
Swish, of any architecture, with or without biases, has no nonconstant `C¹` conservation law on
any connected open set of parameters. -/
theorem noLaw_swish {β : ℝ} (hβ : β ≠ 0) (wb : Prop) (d : Fin (h + 1) → ℕ) (hh : 2 ≤ h)
    (hd : ∀ ℓ, 0 < d ℓ) {U : Set (layered d wb).Param} (hU : IsOpen U)
    (hconn : IsPreconnected U) {H : (layered d wb).Param → ℝ} (hH1 : ContDiffOn ℝ 1 H U)
    (horth : ∀ θ ∈ U, ∀ x o, ⟪∇ H θ, ((layered d wb).family (swish β) ∅).field θ x o⟫ = 0)
    {θ θ' : (layered d wb).Param} (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' :=
  noLaw_of_fullRankScalar_one wb (analyticOnNhd_swish β) (fullRankScalar_swish hβ wb) d hh hd
    hU hconn hH1 horth hθ hθ'

/-- **Theorem `app-thm:known` (2), law part, for SiLU.** -/
theorem noLaw_silu (wb : Prop) (d : Fin (h + 1) → ℕ) (hh : 2 ≤ h) (hd : ∀ ℓ, 0 < d ℓ)
    {U : Set (layered d wb).Param} (hU : IsOpen U) (hconn : IsPreconnected U)
    {H : (layered d wb).Param → ℝ} (hH1 : ContDiffOn ℝ 1 H U)
    (horth : ∀ θ ∈ U, ∀ x o, ⟪∇ H θ, ((layered d wb).family silu ∅).field θ x o⟫ = 0)
    {θ θ' : (layered d wb).Param} (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' :=
  noLaw_swish one_ne_zero wb d hh hd hU hconn hH1 horth hθ hθ'

/-- **Theorem `app-thm:known` (2), law part, for softplus.** -/
theorem noLaw_softplus (wb : Prop) (d : Fin (h + 1) → ℕ) (hh : 2 ≤ h) (hd : ∀ ℓ, 0 < d ℓ)
    {U : Set (layered d wb).Param} (hU : IsOpen U) (hconn : IsPreconnected U)
    {H : (layered d wb).Param → ℝ} (hH1 : ContDiffOn ℝ 1 H U)
    (horth : ∀ θ ∈ U, ∀ x o, ⟪∇ H θ, ((layered d wb).family softplus ∅).field θ x o⟫ = 0)
    {θ θ' : (layered d wb).Param} (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' :=
  noLaw_of_fullRankScalar_one wb analyticOnNhd_softplus (fullRankScalar_softplus wb) d hh hd
    hU hconn hH1 horth hθ hθ'

theorem fullRankScalar_mish (wb : Prop) : FullRankScalar wb mish :=
  fullRankScalar_of_indep3 analyticOnNhd_mish indep3_mish wb

/-- **Theorem `app-thm:known` (2), rank part, for Mish** `z · tanh(log(1 + e^z))`. -/
theorem fullRank_mish (wb : Prop) (d : Fin (h + 1) → ℕ) (hh : 2 ≤ h) (hd : ∀ ℓ, 0 < d ℓ) :
    ∃ θ : (layered d wb).Param,
      ((layered d wb).family mish ∅).lieRank θ = finrank ℝ (layered d wb).Param :=
  fullRank_of_fullRankScalar wb analyticOnNhd_mish (fullRankScalar_mish wb) d hh hd

/-- **Theorem `app-thm:known` (2), law part, for Mish.** -/
theorem noLaw_mish (wb : Prop) (d : Fin (h + 1) → ℕ) (hh : 2 ≤ h) (hd : ∀ ℓ, 0 < d ℓ)
    {U : Set (layered d wb).Param} (hU : IsOpen U) (hconn : IsPreconnected U)
    {H : (layered d wb).Param → ℝ} (hH1 : ContDiffOn ℝ 1 H U)
    (horth : ∀ θ ∈ U, ∀ x o, ⟪∇ H θ, ((layered d wb).family mish ∅).field θ x o⟫ = 0)
    {θ θ' : (layered d wb).Param} (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' :=
  noLaw_of_fullRankScalar_one wb analyticOnNhd_mish (fullRankScalar_mish wb) d hh hd
    hU hconn hH1 horth hθ hθ'

theorem fullRankScalar_gelu (wb : Prop) : FullRankScalar wb gelu :=
  fullRankScalar_of_indep3 analyticOnNhd_gelu indep3_gelu wb

/-- **Theorem `app-thm:known` (2), rank part, for GELU** `z Φ(z)`, `Φ` the distribution function
of the standard normal law. -/
theorem fullRank_gelu (wb : Prop) (d : Fin (h + 1) → ℕ) (hh : 2 ≤ h) (hd : ∀ ℓ, 0 < d ℓ) :
    ∃ θ : (layered d wb).Param,
      ((layered d wb).family gelu ∅).lieRank θ = finrank ℝ (layered d wb).Param :=
  fullRank_of_fullRankScalar wb analyticOnNhd_gelu (fullRankScalar_gelu wb) d hh hd

/-- **Theorem `app-thm:known` (2), law part, for GELU.** -/
theorem noLaw_gelu (wb : Prop) (d : Fin (h + 1) → ℕ) (hh : 2 ≤ h) (hd : ∀ ℓ, 0 < d ℓ)
    {U : Set (layered d wb).Param} (hU : IsOpen U) (hconn : IsPreconnected U)
    {H : (layered d wb).Param → ℝ} (hH1 : ContDiffOn ℝ 1 H U)
    (horth : ∀ θ ∈ U, ∀ x o, ⟪∇ H θ, ((layered d wb).family gelu ∅).field θ x o⟫ = 0)
    {θ θ' : (layered d wb).Param} (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' :=
  noLaw_of_fullRankScalar_one wb analyticOnNhd_gelu (fullRankScalar_gelu wb) d hh hd
    hU hconn hH1 horth hθ hθ'

end AnalyticStatement

end ConservationLaws
