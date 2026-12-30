/-
Challenge: Theorem thm:recurrent of the main text, in the paper's form: one recurrent hidden
layer (the model is in Defs/Recurrent.lean), feedforward part (d_0, d_1, d_2) with positive
widths, σ real-analytic and not affine. With biases: with (H) the Λ_k are conservation laws,
independent and complete near θ₀ (CompleteNear) at every θ₀ off the zero set of a real-analytic
function which is not identically zero; without (H) every law on a preconnected set is
constant. Without biases the same with (H₀), completeness for d_0 ≥ 2.
Solutions: ConservationLaws.MainText.Rnn.recurrent_withBiases, recurrent_withoutBiases
(ConservationLaws/MainText/Recurrent.lean).
-/
import ComparatorChallenges.Defs.Recurrent
import ComparatorChallenges.Defs.MainText
import Mathlib.Analysis.Analytic.Basic

namespace ConservationLaws

namespace MainText

namespace Rnn

open scoped RealInnerProductSpace Gradient Topology Classical

open Set Filter ConservationLaws.Recurrent

variable {d : Fin 3 → ℕ}

/-- **Theorem `thm:recurrent`, with biases.** Let `σ` be real-analytic and not affine, and
consider the recurrent layer with biases, `m = d_1` hidden units, inputs in `ℝ^{d_0}` and
outputs in `ℝ^{d_2}`.
* If `σ` has property (H) for `(p, q, r)`, then the `m` functions `Λ_k` are conservation
  laws, and there is a real-analytic `g ≢ 0` on the parameter space such that at every `θ₀`
  with `g(θ₀) ≠ 0` the `Λ_k` are independent and complete near `θ₀`.
* Otherwise, every conservation law on a connected open set is constant. -/
theorem recurrent_withBiases {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hna : ¬ ∃ a b : ℝ, σ = fun z => a * z + b) (d : Fin 3 → ℕ) (hd : ∀ ℓ, 0 < d ℓ) :
    (∀ p q r : ℝ, PropertyH σ p q r →
      (∀ k, (family (layered d True) σ).IsLaw univ (Lambda p q r k)) ∧
      ∃ g : RParam (layered d True) → ℝ, AnalyticOnNhd ℝ g univ ∧ (∃ θ, g θ ≠ 0) ∧
        ∀ θ₀, g θ₀ ≠ 0 →
          LinearIndependent ℝ (fun k : (layered d True).Hidden => ∇ (Lambda p q r k) θ₀) ∧
          CompleteNear (family (layered d True) σ) (fun k => Lambda p q r k) θ₀) ∧
    ((¬ ∃ p q r : ℝ, PropertyH σ p q r) →
      ∀ (Ω : Set (RParam (layered d True))) (H : RParam (layered d True) → ℝ),
        (family (layered d True) σ).IsLaw Ω H → IsPreconnected Ω →
        ∀ θ ∈ Ω, ∀ θ' ∈ Ω, H θ = H θ') := sorry

/-- **Theorem `thm:recurrent`, without biases.** Let `σ` be real-analytic and not affine, and
consider the recurrent layer without biases, `m = d_1` hidden units, inputs in `ℝ^{d}`,
`d = d_0`, and outputs in `ℝ^{d_2}`.
* If `σ` has property (H₀) for `(p, r)`, then the `m` functions `Λ_k` (with `q = 0`) are
  conservation laws, and there is a real-analytic `g ≢ 0` on the parameter space such that at
  every `θ₀` with `g(θ₀) ≠ 0` the `Λ_k` are independent, and complete near `θ₀` if `d ≥ 2`.
* Otherwise, every conservation law on a connected open set is constant. -/
theorem recurrent_withoutBiases {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hna : ¬ ∃ a b : ℝ, σ = fun z => a * z + b) (d : Fin 3 → ℕ) (hd : ∀ ℓ, 0 < d ℓ) :
    (∀ p r : ℝ, PropertyH σ p 0 r →
      (∀ k, (family (layered d False) σ).IsLaw univ (Lambda p 0 r k)) ∧
      ∃ g : RParam (layered d False) → ℝ, AnalyticOnNhd ℝ g univ ∧ (∃ θ, g θ ≠ 0) ∧
        ∀ θ₀, g θ₀ ≠ 0 →
          LinearIndependent ℝ (fun k : (layered d False).Hidden => ∇ (Lambda p 0 r k) θ₀) ∧
          (2 ≤ d 0 → CompleteNear (family (layered d False) σ) (fun k => Lambda p 0 r k) θ₀)) ∧
    ((¬ ∃ p r : ℝ, PropertyH σ p 0 r) →
      ∀ (Ω : Set (RParam (layered d False))) (H : RParam (layered d False) → ℝ),
        (family (layered d False) σ).IsLaw Ω H → IsPreconnected Ω →
        ∀ θ ∈ Ω, ∀ θ' ∈ Ω, H θ = H θ') := sorry

end Rnn

end MainText

end ConservationLaws
