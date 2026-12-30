/-
Theorem `thm:analytic` (Classification) of the main text, in the paper's form: fully connected
networks with biases.

Part (i) is `complete_laws_main` (`CompleteMain.lean`), whose generic condition (`g(θ₀) ≠ 0` and no
zero coordinate) is merged here into one real-analytic function. Part (ii) is
`AnalyticStatement.noLaw_withBiases_unified` (`Unified/Analytic.lean`).
-/
import ConservationLaws.CompleteMain
import ConservationLaws.Unified.Analytic
import ConservationLaws.TanhKernel.Reparam
import ConservationLaws.MainText.Generic
import ConservationLaws.MainText.Basic

namespace ConservationLaws.MainText.FC

open Set Filter
open scoped RealInnerProductSpace Gradient Topology Classical

/-- A conservation law of a fully connected network with an everywhere differentiable activation
is orthogonal to the gradients `∇_θ f^i_θ(x)` for every input `x` (all inputs are admissible). -/
theorem orth_of_isLaw {wb : Prop} {h : ℕ} {d : Fin (h + 1) → ℕ} {σ : ℝ → ℝ}
    {U : Set (layered d wb).Param} {H : (layered d wb).Param → ℝ}
    (hL : ((layered d wb).family σ ∅).IsLaw U H) :
    ∀ θ ∈ U, ∀ x o, ⟪∇ H θ, ((layered d wb).family σ ∅).field θ x o⟫ = 0 := fun θ hθ x o =>
  hL.orth θ hθ x (show x ∈ (layered d wb).admissible σ ∅ θ by
    rw [layered.admissible_empty]; exact mem_univ x) o

/-- A function which is not affine is not constant. -/
theorem not_const_of_not_affine {σ : ℝ → ℝ} (hna : ¬ ∃ a b : ℝ, σ = fun z => a * z + b) :
    ¬ ∃ c : ℝ, σ = fun _ => c := by
  rintro ⟨c, rfl⟩
  exact hna ⟨0, c, by simp⟩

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
          ∀ θ ∈ U, ∀ θ' ∈ U, H θ = H θ') := by
  refine ⟨fun p q r hH => ⟨fun v => Graph.isLaw_Lambda_of_withBiases hH
    (fun z _ => (hσ z (mem_univ z)).differentiableAt) (layered.withBiases d) v.2, ?_⟩,
    fun hH U H hconn hL θ hθ θ' hθ' => ?_⟩
  · obtain ⟨g, hg, hg0, hcomp⟩ := complete_laws_main hσ hna hH (by omega) d hd
    obtain ⟨g', hg', hg'0, hg'g⟩ := exists_analytic_ne_zero_and_coord hg hg0
    refine ⟨g', hg', hg'0, fun θ₀ hθ₀ => ⟨?_, fun U H hL hU => ?_⟩⟩
    · obtain ⟨-, h2⟩ := hg'g θ₀ hθ₀
      refine Graph.linearIndependent_gradient_Lambda p q r θ₀ fun v hv => ?_
      by_cases hp : p = 0
      · exact Or.inr ⟨⟨trivial, hv.1⟩, by
          rw [hp, zero_mul, zero_add]; exact hH.pq_ne.resolve_left (not_not.mpr hp)⟩
      · obtain ⟨a, ha⟩ := hv.1
        exact Or.inl ⟨a, ha, mul_ne_zero hp (Graph.weight_ne_zero_of_forall_ne_zero h2 ha)⟩
    · obtain ⟨h1, h2⟩ := hg'g θ₀ hθ₀
      exact hcomp θ₀ h1 h2 U hL.isOpen hU H hL.contDiffOn (orth_of_isLaw hL)
  · exact AnalyticStatement.noLaw_withBiases_unified hσ (not_const_of_not_affine hna) hH d hh hd
      hL.isOpen hconn hL.contDiffOn (orth_of_isLaw hL) hθ hθ'

end ConservationLaws.MainText.FC
