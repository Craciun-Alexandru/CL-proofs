/-
Challenge: Proposition prop:classH, Proposition thm:H and Theorem thm:analytic of the main text,
in the paper's form, for fully connected networks (d_0, …, d_h). prop:classH: a nonconstant
real-analytic σ has property (H) iff σ = c (z - z₀)^n, n ≥ 1, or σ = c e^{γ z}, c, γ ≠ 0, and
property (H₀) iff σ = c z^n, n ≥ 1. thm:H: with (H) and biases, resp. (H₀) without biases, the
S functions Λ_v are conservation laws on the whole parameter space and are independent off the
zero set of a real-analytic function which is not identically zero. thm:analytic: σ
real-analytic and not affine, h ≥ 2, positive widths, with biases: with (H) the Λ_v are laws,
independent and complete near θ₀ (CompleteNear) at every θ₀ off the zero set of one
real-analytic function which is not identically zero; without (H) every law on a preconnected
set is constant.
Solutions: ConservationLaws.MainText.FC.propertyH_iff, propertyH₀_iff
(ConservationLaws/MainText/Activations.lean), neuronLaws_withBiases, neuronLaws_withoutBiases
(ConservationLaws/MainText/NeuronLaws.lean), classification
(ConservationLaws/MainText/Classification.lean).
-/
import ComparatorChallenges.Defs.Balance
import ComparatorChallenges.Defs.MainText
import Mathlib.Analysis.Analytic.Basic

namespace ConservationLaws.MainText.FC

open Set

/-- **Proposition `prop:classH`**, first sentence. A nonconstant real-analytic function has
property (H) if and only if it equals `c (z - z₀)^n` with an integer `n ≥ 1`, or `c e^{γ z}`,
where `c, γ ≠ 0`. -/
theorem propertyH_iff {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hc : ¬ ∃ c : ℝ, σ = fun _ => c) :
    (∃ p q r : ℝ, PropertyH σ p q r) ↔
      (∃ (c z₀ : ℝ) (n : ℕ), c ≠ 0 ∧ 1 ≤ n ∧ σ = fun z => c * (z - z₀) ^ n) ∨
      (∃ c γ : ℝ, c ≠ 0 ∧ γ ≠ 0 ∧ σ = fun z => c * Real.exp (γ * z)) := sorry

/-- **Proposition `prop:classH`**, second sentence. A nonconstant real-analytic function has
property (H₀) if and only if it is a monomial `c z^n` with `c ≠ 0` and an integer `n ≥ 1`. -/
theorem propertyH₀_iff {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hc : ¬ ∃ c : ℝ, σ = fun _ => c) :
    (∃ p r : ℝ, PropertyH σ p 0 r) ↔ ∃ (c : ℝ) (n : ℕ), c ≠ 0 ∧ 1 ≤ n ∧ σ = fun z => c * z ^ n := sorry

end ConservationLaws.MainText.FC

namespace ConservationLaws.MainText.FC

open Set

open scoped Gradient Classical

variable {V : Type*} [Fintype V] {G : Graph V}

/-- **Proposition `thm:H`, with biases.** Let `σ` be differentiable with property (H) for
`(p, q, r)`, and consider the fully connected network `d = (d_0, …, d_h)` with biases. For every
hidden neuron `v`, `Λ_v = p/2 (‖w‖² + b²) + q b - r/2 ‖a‖²` is a conservation law on the whole
parameter space, and these `S` neuron laws are independent at a generic parameter: there is a
real-analytic `g ≢ 0` such that their gradients are linearly independent wherever `g ≠ 0`. -/
theorem neuronLaws_withBiases {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) {p q r : ℝ}
    (hH : PropertyH σ p q r) {h : ℕ} (d : Fin (h + 1) → ℕ) :
    (∀ v : (layered d True).Hidden,
        ((layered d True).family σ ∅).IsLaw univ (Graph.Lambda p q r v.1)) ∧
      ∃ g : (layered d True).Param → ℝ, AnalyticOnNhd ℝ g univ ∧ (∃ θ, g θ ≠ 0) ∧
        ∀ θ, g θ ≠ 0 →
          LinearIndependent ℝ fun v : (layered d True).Hidden => ∇ (Graph.Lambda p q r v.1) θ := sorry

/-- **Proposition `thm:H`, without biases.** Let `σ` be differentiable with property (H₀) for
`(p, r)`, and consider the fully connected network `d = (d_0, …, d_h)` without biases. For every
hidden neuron `v`, `Λ_v = p/2 ‖w‖² - r/2 ‖a‖²` is a conservation law on the whole parameter space,
and these `S` neuron laws are independent at a generic parameter: there is a real-analytic
`g ≢ 0` such that their gradients are linearly independent wherever `g ≠ 0`. -/
theorem neuronLaws_withoutBiases {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) {p r : ℝ}
    (hH : PropertyH σ p 0 r) {h : ℕ} (d : Fin (h + 1) → ℕ) :
    (∀ v : (layered d False).Hidden,
        ((layered d False).family σ ∅).IsLaw univ (Graph.Lambda p 0 r v.1)) ∧
      ∃ g : (layered d False).Param → ℝ, AnalyticOnNhd ℝ g univ ∧ (∃ θ, g θ ≠ 0) ∧
        ∀ θ, g θ ≠ 0 →
          LinearIndependent ℝ fun v : (layered d False).Hidden => ∇ (Graph.Lambda p 0 r v.1) θ := sorry

end ConservationLaws.MainText.FC

namespace ConservationLaws.MainText.FC

open Set Filter

open scoped RealInnerProductSpace Gradient Topology Classical

/-- **Theorem `thm:analytic`** (Classification). Let `σ` be real-analytic and not affine, and
consider the fully connected network `d = (d_0, …, d_h)`, `h ≥ 2`, positive widths, with biases.
(i) If `σ` has property (H) for `(p, q, r)`, the `S` neuron laws `Λ_v` are conservation laws, and
there is a real-analytic `g ≢ 0` such that at every `θ₀` with `g(θ₀) ≠ 0` they are independent and
complete near `θ₀`. (ii) Otherwise, every conservation law on a (pre)connected open set is
constant. -/
theorem classification {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hna : ¬ ∃ a b : ℝ, σ = fun z => a * z + b) {h : ℕ} (hh : 2 ≤ h) (d : Fin (h + 1) → ℕ)
    (hd : ∀ ℓ, 0 < d ℓ) :
    (∀ p q r : ℝ, PropertyH σ p q r →
      (∀ v : (layered d True).Hidden,
        ((layered d True).family σ ∅).IsLaw univ (Graph.Lambda p q r v.1)) ∧
      ∃ g : (layered d True).Param → ℝ, AnalyticOnNhd ℝ g univ ∧ (∃ θ, g θ ≠ 0) ∧
        ∀ θ₀, g θ₀ ≠ 0 →
          LinearIndependent ℝ
            (fun v : (layered d True).Hidden => ∇ (Graph.Lambda p q r v.1) θ₀) ∧
          CompleteNear ((layered d True).family σ ∅)
            (fun v : (layered d True).Hidden => Graph.Lambda p q r v.1) θ₀) ∧
    ((¬ ∃ p q r : ℝ, PropertyH σ p q r) →
      ∀ (U : Set (layered d True).Param) (H : (layered d True).Param → ℝ),
        IsPreconnected U → ((layered d True).family σ ∅).IsLaw U H →
          ∀ θ ∈ U, ∀ θ' ∈ U, H θ = H θ') := sorry

end ConservationLaws.MainText.FC
