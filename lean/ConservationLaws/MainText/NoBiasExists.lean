/-
Theorem `thm:monomial` (Networks without biases) of the main text, first sentence: a nonconstant
conservation law exists on some connected open set if and only if `σ(z) = c z^r` with an integer
`r ≥ 2`.

"If": the neuron law `Λ_v` of a hidden neuron (Proposition `thm:H`) is nonconstant, since its
gradient does not vanish at a generic parameter. "Only if": without property (H₀) every law on a
connected open set is constant (`AnalyticStatement.noLaw_withoutBiases_unified`), and a real-analytic
function which is not affine and has property (H₀) is `c z^r` with `r ≥ 2`
(Proposition `prop:classH`).
-/
import ConservationLaws.MainText.Activations
import ConservationLaws.MainText.NeuronLaws
import ConservationLaws.MainText.Classification

namespace ConservationLaws.MainText.FC

open Set
open scoped Gradient Classical

/-- **Theorem `thm:monomial`, first sentence.** Let `σ` be real-analytic and not affine, and
consider the fully connected network `d = (d_0, …, d_h)`, `h ≥ 2`, positive widths, without biases.
A nonconstant conservation law exists on some connected open set if and only if `σ(z) = c z^r` with
`c ≠ 0` and an integer `r ≥ 2`. -/
theorem exists_nonconstant_law_iff {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hna : ¬ ∃ a b : ℝ, σ = fun z => a * z + b) {h : ℕ} (hh : 2 ≤ h) (d : Fin (h + 1) → ℕ)
    (hd : ∀ ℓ, 0 < d ℓ) :
    (∃ U : Set (layered d False).Param, IsConnected U ∧ ∃ H : (layered d False).Param → ℝ,
        ((layered d False).family σ ∅).IsLaw U H ∧ ∃ θ ∈ U, ∃ θ' ∈ U, H θ ≠ H θ') ↔
      ∃ c : ℝ, c ≠ 0 ∧ ∃ r : ℕ, 2 ≤ r ∧ σ = fun z => c * z ^ r := by
  have hc := not_const_of_not_affine hna
  constructor
  · rintro ⟨U, hconn, H, hL, θ, hθ, θ', hθ', hne⟩
    have hH₀ : ∃ p r : ℝ, PropertyH σ p 0 r := by
      by_contra hno
      exact hne (AnalyticStatement.noLaw_withoutBiases_unified hσ hna hno d hh hd hL.isOpen
        hconn.isPreconnected hL.contDiffOn (orth_of_isLaw hL) hθ hθ')
    obtain ⟨c, n, hc0, hn, rfl⟩ := (propertyH₀_iff hσ hc).mp hH₀
    refine ⟨c, hc0, n, ?_, rfl⟩
    by_contra hlt
    obtain rfl : n = 1 := by omega
    exact hna ⟨c, 0, by simp⟩
  · rintro ⟨c, hc0, r, hr, rfl⟩
    -- the hidden neuron `0` of layer `1`
    let v : (layered d False).Hidden :=
      ⟨⟨⟨1, by omega⟩, ⟨0, hd _⟩⟩, (layered.isHidden_iff hd _).mpr ⟨by simp, by simp; omega⟩⟩
    obtain ⟨hlaw, g, -, ⟨θ, hθ⟩, hli⟩ := neuronLaws_withoutBiases
      (fun z => (differentiableAt_id.pow r).const_mul c) (propertyH₀_const_mul_pow r (by omega)) d
    refine ⟨univ, isConnected_univ, Graph.Lambda 1 0 r v.1, hlaw v, ?_⟩
    by_contra hconst
    push Not at hconst
    have hfun : Graph.Lambda (G := layered d False) 1 0 r v.1 =
        Function.const _ (Graph.Lambda (G := layered d False) 1 0 r v.1 0) :=
      funext fun θ' => hconst θ' (mem_univ _) 0 (mem_univ _)
    exact (hli θ hθ).ne_zero v (by rw [hfun, gradient_const])

end ConservationLaws.MainText.FC
