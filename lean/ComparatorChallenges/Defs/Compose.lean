/-
Trusted definition for Proposition prop:glue (a): the composition of a block with the rest of
the network.
Source: ConservationLaws/Blocks/Compose.lean.
Copied verbatim from the library by tools/extract_challenge.py; only Mathlib is imported.
-/
import ComparatorChallenges.Defs.Family
import Mathlib.Analysis.InnerProductSpace.ProdL2

namespace ConservationLaws

namespace Blocks

open scoped RealInnerProductSpace Gradient Topology

open Set

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
  {X Y κ ι : Type*} [Fintype κ]

/-- The composition of the block `F` with the rest of the network: the block receives the input
`y(θ₂, x)`, and the output of the composition is `Ψ(θ₂, x, F_{θ₁}(y(θ₂, x)))`. The parameter
is `θ = (θ₁, θ₂) ∈ E₁ ⊕ E₂`, and `dom` is the set of the admissible inputs of the
composition. -/
def comp (F : Family E₁ Y κ) (y : E₂ → X → Y) (Ψ : E₂ → X → (κ → ℝ) → ι → ℝ)
    (dom : WithLp 2 (E₁ × E₂) → Set X) : Family (WithLp 2 (E₁ × E₂)) X ι where
  f θ x := Ψ θ.snd x (F.f θ.fst (y θ.snd x))
  dom := dom

end Blocks

end ConservationLaws
