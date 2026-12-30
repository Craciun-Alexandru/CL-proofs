/-
**Theorem `thm:recurrent`** (Recurrent layer), sections/results.tex.

The recurrent layer `h_t = σ(W h_{t-1} + U x_t + b)`, `h_0 = 0`, `y_t = V h_t + c`, with
`m` hidden units and inputs `x_t ∈ ℝ^d`, is `Recurrent.family (layered d wb) σ`, the feedforward
part being the architecture `(d_0, d_1, d_2) = (d, m, n)` with (`wb = True`: the hidden units
carry `b`, the outputs carry `c`) or without (`wb = False`) biases. A conservation law is a
`C¹` function `H` on an open set with `⟨∇H(θ), ∇_θ y^o_t(x_1, …, x_t)⟩ = 0` for every time
`t ≥ 1`, every input sequence and every output `o`: the loss may depend on all outputs.
-/
import ConservationLaws.MainText.RecurrentParts
import ConservationLaws.MainText.Basic

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace MainText

namespace Rnn

open scoped RealInnerProductSpace Gradient Topology Classical
open Set Filter ConservationLaws.Recurrent

variable {d : Fin 3 → ℕ}

theorem continuous_of_analytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} (hg : AnalyticOnNhd ℝ g univ) : Continuous g :=
  continuousOn_univ.mp hg.continuousOn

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
        ∀ θ ∈ Ω, ∀ θ' ∈ Ω, H θ = H θ') := by
  have hdiff : Differentiable ℝ σ := fun z => (hσ z (mem_univ z)).differentiableAt
  refine ⟨fun p q r hH => ⟨fun k => isLaw_Lambda hH hdiff (Or.inl ⟨trivial, k.2.1⟩), ?_⟩, ?_⟩
  · obtain ⟨g₀, hg₀, hg₀ne, hspan⟩ := complete_withBiases hσ hna hH d hd
    obtain ⟨hga, hgne⟩ := genericFun_analytic hg₀ hg₀ne
    refine ⟨genericFun g₀, hga, hgne, fun θ₀ hθ₀ => ⟨?_, fun Ω H hlaw hθΩ => ?_⟩⟩
    · refine linearIndependent_gradient_Lambda p q hH.r_ne θ₀ fun k =>
        exists_output_weight_ne (layered_hiddenOfInput hd True) ?_
      exact Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hθ₀) k (Finset.mem_univ k)
    · exact complete_fun_of_span (layered_hiddenOfInput hd True) hH.r_ne
        (continuous_of_analytic hg₀) (fun θ₀ h => hspan θ₀ h) hθ₀ hlaw hθΩ
  · intro hnH Ω H hlaw hconn θ hθ θ' hθ'
    exact noLaw_withBiases hσ hna hnH d hd hlaw.isOpen hconn hlaw.contDiffOn
      (fun θ hθ t _ xs o => hlaw.orth θ hθ (t, xs) (mem_univ _) o) hθ hθ'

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
        ∀ θ ∈ Ω, ∀ θ' ∈ Ω, H θ = H θ') := by
  have hdiff : Differentiable ℝ σ := fun z => (hσ z (mem_univ z)).differentiableAt
  refine ⟨fun p r hH => ⟨fun k => isLaw_Lambda hH hdiff (Or.inr rfl), ?_⟩, ?_⟩
  · have hli : ∀ {g₀ : (layered d False).Param → ℝ} (θ₀ : RParam (layered d False)),
        genericFun g₀ θ₀ ≠ 0 →
        LinearIndependent ℝ (fun k : (layered d False).Hidden => ∇ (Lambda p 0 r k) θ₀) :=
      fun θ₀ hθ₀ => linearIndependent_gradient_Lambda p 0 hH.r_ne θ₀ fun k =>
        exists_output_weight_ne (layered_hiddenOfInput hd False)
          (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hθ₀) k (Finset.mem_univ k))
    by_cases hd0 : 2 ≤ d 0
    · obtain ⟨c, n, hc, hn, rfl⟩ := eq_const_mul_pow_of_propertyH₀ hσ hna hH
      obtain ⟨g₀, hg₀, hg₀ne, hspan⟩ := complete_withoutBiases_const_mul_pow hc hn hH d hd hd0
      obtain ⟨hga, hgne⟩ := genericFun_analytic hg₀ hg₀ne
      refine ⟨genericFun g₀, hga, hgne, fun θ₀ hθ₀ => ⟨hli θ₀ hθ₀, fun _ Ω H hlaw hθΩ => ?_⟩⟩
      exact complete_fun_of_span (layered_hiddenOfInput hd False) hH.r_ne
        (continuous_of_analytic hg₀) (fun θ₀ h => hspan θ₀ h) hθ₀ hlaw hθΩ
    · obtain ⟨hga, hgne⟩ := genericFun_analytic (G := layered d False)
        (g := fun _ => (1 : ℝ)) (fun _ _ => analyticAt_const) ⟨0, one_ne_zero⟩
      exact ⟨genericFun (fun _ => (1 : ℝ)), hga, hgne, fun θ₀ hθ₀ =>
        ⟨hli θ₀ hθ₀, fun h => absurd h hd0⟩⟩
  · intro hnH Ω H hlaw hconn θ hθ θ' hθ'
    exact noLaw_withoutBiases hσ hna hnH d hd hlaw.isOpen hconn hlaw.contDiffOn
      (fun θ hθ t _ xs o => hlaw.orth θ hθ (t, xs) (mem_univ _) o) hθ hθ'

end Rnn

end MainText

end ConservationLaws
