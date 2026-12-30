/-
Trusted definition for the statements of the main text: a collection of laws is complete near
θ₀ if every conservation law on an open set containing θ₀ is, near θ₀, a C¹ function of the
collection.
Source: ConservationLaws/MainText/Basic.lean.
Copied verbatim from the library by tools/extract_challenge.py; only Mathlib is imported.
-/
import ComparatorChallenges.Defs.Family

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
