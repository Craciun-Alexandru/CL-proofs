/-
**Theorem `app-thm:known` (2)** (= Corollary `app-s-cor:list`): for softplus, SiLU, Swish, Mish
and GELU, in every architecture with `h ≥ 2`, with or without biases, the tangent kernel
`N(θ)` vanishes outside of a proper analytic subset, and there is no nonconstant conservation
law on any connected open set.

This file only combines Theorem `app-s-thm:deep` (ii) (`DeepKernel.deep_two`) with the regular
tails of `DeepKernel/Tail/*.lean`. For GELU the Lemma `app-s-lem:mills` is
`millsModerate_holds` (`DeepKernel/Tail/MillsModerate.lean`).
-/
import ConservationLaws.DeepKernel.Paper
import ConservationLaws.DeepKernel.Tail.Softplus
import ConservationLaws.DeepKernel.Tail.Mish
import ConservationLaws.DeepKernel.Tail.Gelu
import ConservationLaws.DeepKernel.Tail.MillsModerate

namespace ConservationLaws

open Set Dilation

open scoped Classical

namespace DeepKernel

variable {h : ℕ} {d : Fin (h + 1) → ℕ}

/-- The conclusion of Corollary `app-s-cor:list` for an activation `σ` and an architecture:
`N(θ) = 0` off the zero set of an analytic function `g ≢ 0`, and every conservation law on a
connected set is constant. -/
def KnownTwo (σ : ℝ → ℝ) (d : Fin (h + 1) → ℕ) (wb : Prop) : Prop :=
  (∃ g : (layered d wb).Param → ℝ, AnalyticOnNhd ℝ g univ ∧ (∃ θ, g θ ≠ 0) ∧
    ∀ θ, g θ ≠ 0 → ((layered d wb).family σ ∅).kernel θ = ⊥) ∧
  ∀ (U : Set (layered d wb).Param) (H : (layered d wb).Param → ℝ), IsPreconnected U →
    ((layered d wb).family σ ∅).IsLaw U H → ∀ θ ∈ U, ∀ θ' ∈ U, H θ = H θ'

/-- **`app-thm:known` (2), softplus** (`app-s-cor:list`). -/
theorem known_two_softplus (wb : Prop) (hh : 2 ≤ h) (hd : ∀ ℓ, 0 < d ℓ) :
    KnownTwo softplus d wb :=
  deep_two (Or.inl hasRegularTail_softplus) analyticOnNhd_softplus wb hh hd

/-- **`app-thm:known` (2), Swish** `z ς(βz)`, `β ≠ 0` (`app-s-cor:list`). -/
theorem known_two_swish {β : ℝ} (hβ : β ≠ 0) (wb : Prop) (hh : 2 ≤ h) (hd : ∀ ℓ, 0 < d ℓ) :
    KnownTwo (swish β) d wb :=
  deep_two (hasRegularTail_swish_or hβ) (analyticOnNhd_swish β) wb hh hd

/-- **`app-thm:known` (2), SiLU** (`app-s-cor:list`). -/
theorem known_two_silu (wb : Prop) (hh : 2 ≤ h) (hd : ∀ ℓ, 0 < d ℓ) :
    KnownTwo silu d wb :=
  deep_two (Or.inl hasRegularTail_silu) (analyticOnNhd_swish 1) wb hh hd

/-- **`app-thm:known` (2), Mish** (`app-s-cor:list`). -/
theorem known_two_mish (wb : Prop) (hh : 2 ≤ h) (hd : ∀ ℓ, 0 < d ℓ) :
    KnownTwo mish d wb :=
  deep_two (Or.inl hasRegularTail_mish) analyticOnNhd_mish wb hh hd

/-- **`app-thm:known` (2), GELU** (`app-s-cor:list`), given Lemma `app-s-lem:mills` as the named
hypothesis `MillsModerate`. -/
theorem known_two_gelu (hM : MillsModerate) (wb : Prop) (hh : 2 ≤ h) (hd : ∀ ℓ, 0 < d ℓ) :
    KnownTwo gelu d wb :=
  deep_two (Or.inl (hasRegularTail_gelu hM)) analyticOnNhd_gelu wb hh hd

/-- **`app-thm:known` (2), GELU** (`app-s-cor:list`), without hypothesis. -/
theorem known_two_gelu_holds (wb : Prop) (hh : 2 ≤ h) (hd : ∀ ℓ, 0 < d ℓ) :
    KnownTwo gelu d wb :=
  known_two_gelu millsModerate_holds wb hh hd

end DeepKernel

end ConservationLaws
