/-
Proposition `thm:H` (Neuron laws) of the main text, in the paper's form, for fully connected
networks with and without biases.

The law property is `Graph.isLaw_Lambda` (`NeuronLawDAG.lean`). Independence there holds at every
parameter at which, for each hidden neuron `v`, some `p w_{av}` or `p b_v + q` is nonzero; here
this condition is implied by `g(θ) ≠ 0` for one real-analytic `g` which is not identically zero.
-/
import ConservationLaws.NeuronLawDAG
import ConservationLaws.MainText.Generic
import ConservationLaws.Layered

namespace ConservationLaws.MainText.FC

open Set
open scoped Gradient Classical

variable {V : Type*} [Fintype V] {G : Graph V}

/-- **Independence of the `S` functions `Λ_v` at a generic parameter**, on any graph. If `p ≠ 0`,
or `q ≠ 0` and every hidden neuron carries a bias, there is a real-analytic `g ≢ 0` on the parameter
space such that the gradients of the `Λ_v`, `v` hidden, are linearly independent wherever
`g ≠ 0`. -/
theorem exists_analytic_linearIndependent_gradient_Lambda (p q r : ℝ)
    (hpq : p ≠ 0 ∨ (q ≠ 0 ∧ ∀ v, G.IsHidden v → G.biased v)) :
    ∃ g : G.Param → ℝ, AnalyticOnNhd ℝ g univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 → LinearIndependent ℝ fun v : G.Hidden => ∇ (Graph.Lambda p q r v.1) θ := by
  by_cases hp : p = 0
  · obtain ⟨hq, hb⟩ := hpq.resolve_left (not_not.mpr hp)
    refine ⟨fun _ => 1, fun _ _ => analyticAt_const, ⟨0, one_ne_zero⟩, fun θ _ => ?_⟩
    refine Graph.linearIndependent_gradient_Lambda p q r θ fun v hv => Or.inr ⟨hb v hv, ?_⟩
    rw [hp, zero_mul, zero_add]
    exact hq
  · -- one incoming edge `a_v → v` for each hidden neuron
    let e : G.Hidden → G.Index := fun v => Sum.inl ⟨(v.2.1.choose, v.1), v.2.1.choose_spec⟩
    refine ⟨fun θ => ∏ v : G.Hidden, θ (e v), fun θ _ =>
      Finset.analyticAt_fun_prod _ fun v _ => analyticOnNhd_coord (e v) θ (mem_univ θ),
      ⟨WithLp.toLp 2 fun _ => 1, by simp⟩, fun θ hθ => ?_⟩
    rw [Finset.prod_ne_zero_iff] at hθ
    refine Graph.linearIndependent_gradient_Lambda p q r θ fun v hv =>
      Or.inl ⟨hv.1.choose, hv.1.choose_spec, mul_ne_zero hp ?_⟩
    have := hθ ⟨v, hv⟩ (Finset.mem_univ _)
    simpa [Graph.weight, hv.1.choose_spec, e] using this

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
          LinearIndependent ℝ fun v : (layered d True).Hidden => ∇ (Graph.Lambda p q r v.1) θ := by
  refine ⟨fun v => Graph.isLaw_Lambda_of_withBiases hH (fun z _ => hσ z)
    (layered.withBiases d) v.2, exists_analytic_linearIndependent_gradient_Lambda p q r ?_⟩
  by_cases hp : p = 0
  · exact Or.inr ⟨hH.pq_ne.resolve_left (not_not.mpr hp), fun v hv => ⟨trivial, hv.1⟩⟩
  · exact Or.inl hp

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
          LinearIndependent ℝ fun v : (layered d False).Hidden => ∇ (Graph.Lambda p 0 r v.1) θ :=
  ⟨fun v => Graph.isLaw_Lambda_of_propertyH₀ hH (fun z _ => hσ z) v.2,
    exists_analytic_linearIndependent_gradient_Lambda p 0 r
      (Or.inl (hH.pq_ne.resolve_right (not_not.mpr rfl)))⟩

end ConservationLaws.MainText.FC
