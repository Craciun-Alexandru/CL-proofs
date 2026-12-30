/-
A GELU block at the end of a composition.
Paper: sections/discussion.tex, after Proposition `prop:glue`: "If the MLP uses GELU, it adds no
law beyond its first linear layer."

This is Proposition `prop:glue` (c) for `σ = gelu`, `z Φ(z)`, for which `1, σ, σ'` are linearly
independent over the polynomials, hence (`σ` being real analytic) over the rational functions.
-/
import ConservationLaws.MainText.GlueTail
import ConservationLaws.Dilation.Gelu

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Appendix

namespace GlueGelu

open Graph Blocks ConservationLaws.MainText ConservationLaws.MainText.Glue
open scoped Topology Classical
open Set

variable {ιA : Type*} [Fintype ιA]

/-- `1, gelu, gelu'` are linearly independent over the rational functions. -/
theorem indepRatFun_gelu : IndepRatFun Dilation.gelu :=
  (indepRatFun_iff_indep3 Dilation.analyticOnNhd_gelu).mpr Dilation.indep3_gelu

/-- **A GELU MLP adds no law beyond its first linear layer** (discussion after Proposition
`prop:glue`). Let the last block of a composition be the fully connected network with
activation GELU of architecture `(d_0, …, d_h)` with positive widths, with or without biases,
and let the composition `h(α, x)` of the other blocks be real analytic in `(α, x)` and, for
some `α`, not constant in `x`. Every conservation law `H` of the composition on an open set `U`
depends locally only on the parameters `α` of the other blocks and on the first linear layer
`(B, b)` of the MLP (on every convex subset of `U`, in particular near every point of `U`), and
is a conservation law of the truncated network `x ↦ B h(α, x) + b` on `U`. -/
theorem glue_tail_gelu {hl : ℕ} {d : Fin (hl + 1) → ℕ} (hd : ∀ ℓ, 0 < d ℓ) {wb : Prop}
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {h : EuclideanSpace ℝ ιA → X → (layered d wb).Input → ℝ}
    (hh : ∀ a, AnalyticOnNhd ℝ (fun p : EuclideanSpace ℝ ιA × X => h p.1 p.2 a) univ)
    (hnc : ∃ α x x', h α x ≠ h α x')
    {U : Set (CParam (layered d wb) ιA)} {H : CParam (layered d wb) ιA → ℝ}
    (hH : (compFamily (layered d wb) Dilation.gelu h).IsLaw U H) :
    (∀ S ⊆ U, Convex ℝ S → ∀ θ ∈ S, ∀ θ' ∈ S, cAlpha θ = cAlpha θ' →
      (∀ a v, (layered d wb).IsInput a → weight (cEta θ) a v = weight (cEta θ') a v) →
      (∀ v, IsFirst (layered d wb) v → bias (cEta θ) v = bias (cEta θ') v) → H θ = H θ') ∧
    (∀ θ₀ ∈ U, ∃ W ∈ 𝓝 θ₀, W ⊆ U ∧ ∀ θ ∈ W, ∀ θ' ∈ W, cAlpha θ = cAlpha θ' →
      (∀ a v, (layered d wb).IsInput a → weight (cEta θ) a v = weight (cEta θ') a v) →
      (∀ v, IsFirst (layered d wb) v → bias (cEta θ) v = bias (cEta θ') v) → H θ = H θ') ∧
    (truncFamily (layered d wb) h).IsLaw U H :=
  glue_tail hd Dilation.analyticOnNhd_gelu indepRatFun_gelu hh hnc hH

end GlueGelu

end Appendix

end ConservationLaws
