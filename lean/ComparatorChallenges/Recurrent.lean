/-
Challenge: Theorem thm:recurrent (one recurrent hidden layer; feedforward part (d_0, d_1, d_2)).
(1) With property (H), every Λ_k is a conservation law, for every time and every input sequence
(k biased, or q = 0), and the gradients of the Λ_k are independent where no column V[:,k]
vanishes. (2) σ real-analytic, not affine, without (H) (with biases), resp. without (H₀)
(without biases): every C¹ function on a connected open set which satisfies the law equations
for t = 1, 2 is constant. (3) Completeness: with biases and (H), resp. without biases for
σ = z^r, r ≥ 2, d_0 ≥ 2: off the zero set of a real-analytic function of η which is not
identically zero, the gradient of every C¹ function satisfying the law equations for t = 1, 2
near θ₀ lies in the span of the gradients of the Λ_k at θ₀.
Solutions: ConservationLaws.Recurrent.isLaw_Lambda, linearIndependent_gradient_Lambda
(ConservationLaws/Recurrent/Law.lean), noLaw_withBiases, noLaw_withoutBiases
(ConservationLaws/Recurrent/NoLawLayered.lean), complete_withBiases, complete_withoutBiases_pow
(ConservationLaws/Recurrent/CompleteLayered.lean).
-/
import ComparatorChallenges.Defs.Recurrent
import Mathlib.Analysis.Analytic.Basic

namespace ConservationLaws

namespace Recurrent

open scoped RealInnerProductSpace Gradient Topology Classical

open Finset

variable {V : Type*} [Fintype V] {G : Graph V}

/-- **Theorem `thm:recurrent`, the laws.** If `σ` is differentiable and has property (H) with
`(p, q, r)`, and the hidden neuron `k` is biased or `q = 0`, then
`Λ_k = p/2 (‖W[k,:]‖² + ‖U[k,:]‖² + b_k²) + q b_k - r/2 (‖W[:,k]‖² + ‖V[:,k]‖²)` is a
conservation law of the recurrent network on the whole parameter space: for every time `t`,
every input sequence and every output. -/
theorem isLaw_Lambda {σ : ℝ → ℝ} {p q r : ℝ} (hσ : PropertyH σ p q r)
    (hd : Differentiable ℝ σ) {k : G.Hidden} (hbias : G.biased k.1 ∨ q = 0) :
    (family G σ).IsLaw Set.univ (Lambda p q r k) := sorry

/-- `Λ_1, …, Λ_m` have linearly independent gradients where no column `V[:,k]` vanishes. -/
theorem linearIndependent_gradient_Lambda (p q : ℝ) {r : ℝ} (hr : r ≠ 0) (θ : RParam G)
    (hV : ∀ k : G.Hidden, ∃ o : G.Output, Graph.weight (eta θ) k o ≠ 0) :
    LinearIndependent ℝ fun k : G.Hidden => ∇ (Lambda p q r k) θ := sorry

end Recurrent

end ConservationLaws

namespace ConservationLaws

namespace Recurrent

open scoped RealInnerProductSpace Gradient Topology Classical

open Set

variable {d : Fin 3 → ℕ}

/-- **Theorem `thm:recurrent`, no law, with biases.** Let `σ` be real-analytic, not affine,
without property (H), and let the feedforward part `(d_0, d_1, d_2)` have biases. Then every
`C¹` function `H` on a connected open set `Ω` with `⟨∇H(θ), ∇_θ y^o_t⟩ = 0` for `t = 1, 2`, all
input sequences and all outputs is constant on `Ω`. -/
theorem noLaw_withBiases {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hna : ¬ ∃ a b : ℝ, σ = fun z => a * z + b) (hH : ¬ ∃ p q r : ℝ, PropertyH σ p q r)
    (d : Fin 3 → ℕ) (hd : ∀ ℓ, 0 < d ℓ) {Ω : Set (RParam (layered d True))} (hΩ : IsOpen Ω)
    (hconn : IsPreconnected Ω) {H : RParam (layered d True) → ℝ} (hH1 : ContDiffOn ℝ 1 H Ω)
    (horth : ∀ θ ∈ Ω, ∀ t < 2, ∀ xs o,
      ⟪∇ H θ, (family (layered d True) σ).field θ (t, xs) o⟫ = 0)
    {θ θ' : RParam (layered d True)} (hθ : θ ∈ Ω) (hθ' : θ' ∈ Ω) : H θ = H θ' := sorry

/-- **Theorem `thm:recurrent`, no law, without biases.** Let `σ` be real-analytic, not affine,
without property (H₀), and let the feedforward part `(d_0, d_1, d_2)` have no biases
(`d_0 ≥ 1`). Then every `C¹` function on a connected open set satisfying the law equations for
`t = 1, 2` is constant. -/
theorem noLaw_withoutBiases {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hna : ¬ ∃ a b : ℝ, σ = fun z => a * z + b) (hH : ¬ ∃ p r : ℝ, PropertyH σ p 0 r)
    (d : Fin 3 → ℕ) (hd : ∀ ℓ, 0 < d ℓ) {Ω : Set (RParam (layered d False))} (hΩ : IsOpen Ω)
    (hconn : IsPreconnected Ω) {H : RParam (layered d False) → ℝ} (hH1 : ContDiffOn ℝ 1 H Ω)
    (horth : ∀ θ ∈ Ω, ∀ t < 2, ∀ xs o,
      ⟪∇ H θ, (family (layered d False) σ).field θ (t, xs) o⟫ = 0)
    {θ θ' : RParam (layered d False)} (hθ : θ ∈ Ω) (hθ' : θ' ∈ Ω) : H θ = H θ' := sorry

end Recurrent

end ConservationLaws

namespace ConservationLaws

namespace Recurrent

open scoped RealInnerProductSpace Gradient Topology Classical

open Finset Set Module

variable {d : Fin 3 → ℕ}

/-- **Theorem `thm:recurrent`, completeness, with biases.** Let `σ` be real-analytic, not
affine, with property (H) for `(p, q, r)`, and let the feedforward part `(d_0, d_1, d_2)` have
biases. There is an analytic function `g` of the feedforward parameter, not identically zero,
such that for every `θ₀ = (η₀, W₀)` with `g(η₀) ≠ 0` and every `C¹` function `H` on an open
neighbourhood `Ω` of `θ₀` with `⟨∇H(θ), ∇_θ y^o_t⟩ = 0` for `t = 1, 2`, all input sequences and
all outputs, `∇H(θ₀)` lies in the span of the `∇Λ_k(θ₀)`. -/
theorem complete_withBiases {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hna : ¬ ∃ a b : ℝ, σ = fun z => a * z + b) {p q r : ℝ} (hH : PropertyH σ p q r)
    (d : Fin 3 → ℕ) (hd : ∀ ℓ, 0 < d ℓ) :
    ∃ g : (layered d True).Param → ℝ, AnalyticOnNhd ℝ g univ ∧ (∃ η, g η ≠ 0) ∧
      ∀ θ₀ : RParam (layered d True), g (eta θ₀) ≠ 0 →
      ∀ {Ω : Set (RParam (layered d True))}, IsOpen Ω → θ₀ ∈ Ω →
      ∀ {H : RParam (layered d True) → ℝ}, ContDiffOn ℝ 1 H Ω →
      (∀ θ ∈ Ω, ∀ t < 2, ∀ xs o, ⟪∇ H θ, (family (layered d True) σ).field θ (t, xs) o⟫ = 0) →
      ∇ H θ₀ ∈ Submodule.span ℝ
        (Set.range fun k : (layered d True).Hidden => ∇ (Lambda p q r k) θ₀) := sorry

/-- **Theorem `thm:recurrent`, completeness, without biases, for `σ(z) = z^r`.** Let `r ≥ 2`
and let the feedforward part `(d_0, d_1, d_2)` have no biases, with `d_0 ≥ 2`. There is an
analytic function `g` of the feedforward parameter, not identically zero, such that for every
`θ₀ = (η₀, W₀)` with `g(η₀) ≠ 0` and every `C¹` function `H` on an open neighbourhood of `θ₀`
which satisfies the law equations for `t = 1, 2`, `∇H(θ₀)` lies in the span of the `∇Λ_k(θ₀)`,
`Λ_k = L_k + 1/2 ‖W[k, :]‖² - r/2 ‖W[:, k]‖²`. -/
theorem complete_withoutBiases_pow {r : ℕ} (hr : 2 ≤ r) (d : Fin 3 → ℕ) (hd : ∀ ℓ, 0 < d ℓ)
    (hd0 : 2 ≤ d 0) :
    ∃ g : (layered d False).Param → ℝ, AnalyticOnNhd ℝ g univ ∧ (∃ η, g η ≠ 0) ∧
      ∀ θ₀ : RParam (layered d False), g (eta θ₀) ≠ 0 →
      ∀ {Ω : Set (RParam (layered d False))}, IsOpen Ω → θ₀ ∈ Ω →
      ∀ {H : RParam (layered d False) → ℝ}, ContDiffOn ℝ 1 H Ω →
      (∀ θ ∈ Ω, ∀ t < 2, ∀ xs o,
        ⟪∇ H θ, (family (layered d False) (fun z => z ^ r)).field θ (t, xs) o⟫ = 0) →
      ∇ H θ₀ ∈ Submodule.span ℝ
        (Set.range fun k : (layered d False).Hidden => ∇ (Lambda 1 0 r k) θ₀) := sorry

end Recurrent

end ConservationLaws
