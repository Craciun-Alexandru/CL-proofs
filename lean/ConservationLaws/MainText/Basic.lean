/-
The definitions of the main text (sections/results.tex) that the statements of the directory
`MainText/` share.

A conservation law of a family `F` on an open set `U` is `Family.IsLaw U H` (Definition
`def:law`). Laws are *independent* at `θ` if their gradients at `θ` are linearly independent.
A collection of laws is *complete* near `θ₀` if every law defined near `θ₀` is locally a `C¹`
function of the collection (`CompleteNear`). A property holds at a *generic* parameter if it
holds off the zero set of a real-analytic function on the parameter space which is not
identically zero.
-/
import ConservationLaws.Abstract

namespace ConservationLaws

namespace MainText

open scoped Topology

/-- **The laws `Λ_k`, `k ∈ κ`, are complete near `θ₀`**: every conservation law `H` of `F` on
an open set containing `θ₀` is, on a neighbourhood of `θ₀`, a `C¹` function `Ψ` of the `Λ_k`. -/
def CompleteNear {E X ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [Fintype κ] (F : Family E X ι) (Λ : κ → E → ℝ) (θ₀ : E) : Prop :=
  ∀ (Ω : Set E) (H : E → ℝ), F.IsLaw Ω H → θ₀ ∈ Ω →
    ∃ V ∈ 𝓝 θ₀, ∃ W : Set (κ → ℝ), IsOpen W ∧ ∃ Ψ : (κ → ℝ) → ℝ,
      ContDiffOn ℝ 1 Ψ W ∧ ∀ θ ∈ V, (fun k => Λ k θ) ∈ W ∧ H θ = Ψ fun k => Λ k θ

end MainText

end ConservationLaws
