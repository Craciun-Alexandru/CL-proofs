/-
Theorem `thm:kernel` (Tangent kernel, Appendix, proof details of Step 1) for fully connected
networks `d = (d_0, …, d_h)`, with and without biases.

(i) If `1, σ, σ'` are linearly independent over the rational functions, then `N(θ) = 0` at a
generic parameter, and every conservation law on a connected open set is constant.
(ii) If `σ(z) = c e^{γ z}` with `c, γ ≠ 0`, then at a generic parameter `N(θ)` is spanned by the
`S` vectors `ζ_v(θ)` (with `(p, q, r) = (0, 1, γ)`) with biases, and `N(θ) = 0` without biases;
without biases every conservation law on a connected open set is constant.

The fully connected network is the instance `layered d wb` of the directed acyclic graphs of
`Kernel/Analytic.lean` and `Kernel/Exp.lean`.
-/
import ConservationLaws.Kernel.Exp
import ConservationLaws.MainText.RationalIndep

namespace ConservationLaws.Appendix.KernelFC

open Set Module
open scoped Classical

/-- **Theorem `thm:kernel`** (Tangent kernel). Let `σ` be real-analytic and let
`d = (d_0, …, d_h)` be a fully connected architecture. A generic parameter is one off the zero
set of a real-analytic function `g ≢ 0` on the parameter space.
(i) If `1, σ, σ'` are linearly independent over the rational functions, then, with and without
biases, `N(θ) = 0` at a generic parameter, and every conservation law on a connected open set is
constant.
(ii) If `σ(z) = c e^{γ z}` with `c, γ ≠ 0`, then at a generic parameter `N(θ)` is spanned by the
`S` vectors `ζ_v(θ)`, `v` hidden, with biases (and has dimension `S`), and `N(θ) = 0` without
biases; without biases every conservation law on a connected open set is constant. -/
theorem tangent_kernel {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ) {h : ℕ}
    (d : Fin (h + 1) → ℕ) :
    (MainText.IndepRatFun σ →
      ∀ wb : Prop,
        (∃ g : (layered d wb).Param → ℝ, AnalyticOnNhd ℝ g univ ∧ (∃ θ, g θ ≠ 0) ∧
          ∀ θ, g θ ≠ 0 → ((layered d wb).family σ ∅).kernel θ = ⊥) ∧
        ∀ (U : Set (layered d wb).Param) (H : (layered d wb).Param → ℝ),
          IsPreconnected U → ((layered d wb).family σ ∅).IsLaw U H →
            ∀ θ ∈ U, ∀ θ' ∈ U, H θ = H θ') ∧
    (∀ c γ : ℝ, c ≠ 0 → γ ≠ 0 → σ = (fun z => c * Real.exp (γ * z)) →
      (∃ g : (layered d True).Param → ℝ, AnalyticOnNhd ℝ g univ ∧ (∃ θ, g θ ≠ 0) ∧
        ∀ θ, g θ ≠ 0 →
          ((layered d True).family σ ∅).kernel θ
              = Submodule.span ℝ
                  (range fun v : (layered d True).Hidden => Graph.zeta 0 1 γ v.1 θ) ∧
            finrank ℝ (((layered d True).family σ ∅).kernel θ)
              = Fintype.card (layered d True).Hidden) ∧
      (∃ g : (layered d False).Param → ℝ, AnalyticOnNhd ℝ g univ ∧ (∃ θ, g θ ≠ 0) ∧
        ∀ θ, g θ ≠ 0 → ((layered d False).family σ ∅).kernel θ = ⊥) ∧
      ∀ (U : Set (layered d False).Param) (H : (layered d False).Param → ℝ),
        IsPreconnected U → ((layered d False).family σ ∅).IsLaw U H →
          ∀ θ ∈ U, ∀ θ' ∈ U, H θ = H θ') := by
  refine ⟨fun hind wb => ?_, fun c γ hc hγ hσe => ?_⟩
  · have h3 := (MainText.indepRatFun_iff_indep3 hσ).1 hind
    exact ⟨Graph.kernel_eq_bot_generic_of_indep3 hσ h3,
      fun U H hconn hL θ hθ θ' hθ' => Graph.IsLaw.eq_of_indep3 hσ h3 hL hconn hθ hθ'⟩
  · subst hσe
    obtain ⟨g, hg, ⟨θ₀, hθ₀⟩, hgK⟩ :=
      Graph.kernel_eq_bot_generic_exp (G := layered d False) (layered.withoutBiases d) hc hγ
    refine ⟨Graph.kernel_eq_zetaSpan_generic_exp (layered.withBiases d) hc hγ,
      ⟨g, hg, ⟨θ₀, hθ₀⟩, hgK⟩, fun U H hconn hL θ hθ θ' hθ' => ?_⟩
    exact Graph.IsLaw.eq_of_kernel_eq_bot_of_analytic hσ (hgK θ₀ hθ₀) hL hconn hθ hθ'

end ConservationLaws.Appendix.KernelFC
