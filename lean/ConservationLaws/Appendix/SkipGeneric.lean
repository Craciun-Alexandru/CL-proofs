/-
Theorem `dag-thm:skip` (Appendix H) at a generic parameter: for `σ(z) = z^r`, `r ≥ 2`, and the
layered network `(d_0, …, d_{h-1}, 1)` with `d_0, …, d_{h-2} ≥ 2` and an arbitrary set of skip
connections, without biases, `K(θ) = D - S` at a generic parameter, and near a generic parameter
every conservation law is a `C¹` function of the balances.

`skipLayered.skip` gives `K + S = D` at one parameter; `Graph.exists_analytic_le_lieRank` spreads
the lower bound to a generic parameter, and `Graph.lieRank_add_card_hidden_le` is the upper bound
`K + S ≤ D` from the `S` laws. The laws form is `skipLayered.skip_balances`, whose generic
condition (`g(θ₀) ≠ 0` and no zero coordinate) is merged into one analytic function.
-/
import ConservationLaws.Skip.Main
import ConservationLaws.MainText.Generic
import ConservationLaws.MainText.Basic

namespace ConservationLaws.Appendix.SkipGeneric

open Set Module
open scoped Classical

variable {h : ℕ} {d : Fin (h + 1) → ℕ} {S : LayeredVertex d → LayeredVertex d → Prop}
  {hS : ∀ a v, S a v → a.1.val + 2 ≤ v.1.val}

/-- **Theorem `dag-thm:skip`** at a generic parameter. Let `r ≥ 2` be an integer, `σ(z) = z^r`,
and let `G` be obtained from the layered network `(d_0, …, d_{h-1}, 1)`, `h ≥ 2`, positive widths,
`d_0, …, d_{h-2} ≥ 2`, without biases, by adding an arbitrary set of skip connections (edges from
a layer `i` to a layer `j ≥ i + 2`). There is a real-analytic `g ≢ 0` such that
`K(θ) = D - S` wherever `g(θ) ≠ 0`, and a real-analytic `g' ≢ 0` such that at every `θ₀` with
`g'(θ₀) ≠ 0` the balances are complete near `θ₀`. -/
theorem skip_generic {r : ℕ} (hr : 2 ≤ r) (hd : ∀ ℓ, 0 < d ℓ) (hh : 2 ≤ h)
    (hlast : d (Fin.last h) = 1) (hwide : ∀ ℓ : Fin (h + 1), ℓ.val + 2 ≤ h → 2 ≤ d ℓ) :
    (∃ g : (skipLayered d S hS).Param → ℝ, AnalyticOnNhd ℝ g univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 →
        ((skipLayered d S hS).family (fun z => z ^ r) ∅).lieRank θ
          = finrank ℝ (skipLayered d S hS).Param - Fintype.card (skipLayered d S hS).Hidden) ∧
    ∃ g : (skipLayered d S hS).Param → ℝ, AnalyticOnNhd ℝ g univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ₀, g θ₀ ≠ 0 →
        MainText.CompleteNear ((skipLayered d S hS).family (fun z => z ^ r) ∅)
          (fun v : (skipLayered d S hS).Hidden => Graph.Lambda 1 0 r v.1) θ₀ := by
  have hσ : AnalyticOnNhd ℝ (fun z : ℝ => z ^ r) univ := fun z _ => analyticAt_id.pow r
  obtain ⟨θ₀, hθ₀⟩ := skipLayered.skip (S := S) (hS := hS) hr hd hh hlast hwide
  obtain ⟨g, hg, hg0, hgK⟩ := (skipLayered d S hS).exists_analytic_le_lieRank hσ θ₀
  refine ⟨⟨g, hg, ⟨θ₀, hg0⟩, fun θ hθ => ?_⟩, ?_⟩
  · have hle := Graph.lieRank_add_card_hidden_le (G := skipLayered d S hS) hσ
      (propertyH₀_monomial (n := r) (by omega)) (Or.inr rfl) θ
    have := hgK θ hθ
    omega
  · obtain ⟨g₁, hg₁, hg₁0, hcomp⟩ := skipLayered.skip_balances (S := S) (hS := hS) hr hd hh hlast
      hwide
    obtain ⟨g', hg', hg'0, hg'g⟩ := MainText.FC.exists_analytic_ne_zero_and_coord hg₁ hg₁0
    refine ⟨g', hg', hg'0, fun θ₁ hθ₁ Ω H hL hΩ => ?_⟩
    obtain ⟨h1, h2⟩ := hg'g θ₁ hθ₁
    exact hcomp θ₁ h1 h2 Ω hL.isOpen hΩ H hL.contDiffOn
      (fun θ hθ x o => hL.orth θ hθ x (fun _ _ => notMem_empty _) o)

end ConservationLaws.Appendix.SkipGeneric
