/-
Challenge: Proposition prop:glue (a), (b) of the main text, in the paper's form. (a) For a
composition f = F_{L-1} ∘ ⋯ ∘ F_0 of differentiable blocks (chain, block, in Defs/Chain.lean),
every law H of a block F_ℓ on U gives the law θ ↦ H(θ_ℓ) of f on {θ : θ_ℓ ∈ U}. (b) If a family
depends on the matrices A and B only through A B (LinParam, matA, matB, rest, copied below), in
particular for x ↦ Φ(ϑ, x, u(ϑ, x) A B), every entry of AᵀA - BBᵀ (balance) is a law on the
whole parameter space.
Solutions: ConservationLaws.MainText.Glue.isLaw_chain, isLaw_balance, isLaw_balance_mul
(ConservationLaws/MainText/GlueBlocks.lean).
-/
import ComparatorChallenges.Defs.Chain
import Mathlib.Data.Matrix.Mul

namespace ConservationLaws

namespace Blocks

open scoped RealInnerProductSpace Gradient Topology Matrix

open Set

variable {p q r : ℕ} {κ : Type*} [Fintype κ]

/-- The parameter space `ℝ^{p q} ⊕ ℝ^{q r} ⊕ ℝ^κ` of the pairs of matrices `(A, B)` and the
further coordinates. -/
abbrev LinParam (p q r : ℕ) (κ : Type*) : Type _ :=
  EuclideanSpace ℝ ((Fin p × Fin q) ⊕ ((Fin q × Fin r) ⊕ κ))

/-- The matrix `A` of a parameter. -/
def matA (θ : LinParam p q r κ) : Matrix (Fin p) (Fin q) ℝ :=
  Matrix.of fun i j => θ (Sum.inl (i, j))

/-- The matrix `B` of a parameter. -/
def matB (θ : LinParam p q r κ) : Matrix (Fin q) (Fin r) ℝ :=
  Matrix.of fun j k => θ (Sum.inr (Sum.inl (j, k)))

/-- The further coordinates `ϑ` of a parameter. -/
def rest (θ : LinParam p q r κ) : κ → ℝ := fun c => θ (Sum.inr (Sum.inr c))

/-- The function `(AᵀA - BBᵀ)_{jl}`. -/
def balance (j l : Fin q) (θ : LinParam p q r κ) : ℝ :=
  ((matA θ)ᵀ * matA θ - matB θ * (matB θ)ᵀ) j l

end Blocks

end ConservationLaws

namespace ConservationLaws

namespace MainText

namespace Glue

open scoped RealInnerProductSpace Gradient Topology

open Set

section Chain

variable {E : ℕ → Type*} [∀ k, NormedAddCommGroup (E k)] [∀ k, InnerProductSpace ℝ (E k)]
  [∀ k, CompleteSpace (E k)] {n : ℕ → ℕ} {L : ℕ}

/-- **Proposition `prop:glue` (a).** Let `f_θ = F_{L-1} ∘ ⋯ ∘ F_0`, where each block `F_k` is a
differentiable function of its own parameters `θ_k` and of its input. Every conservation law
`H` of a block `F_ℓ` on `U` gives the conservation law `θ ↦ H(θ_ℓ)` of `f` on
`{θ : θ_ℓ ∈ U}`. -/
theorem isLaw_chain (F : (k : ℕ) → E k → Sig n k → Sig n (k + 1))
    (hF : ∀ k, k < L → Differentiable ℝ fun p : E k × Sig n k => F k p.1 p.2)
    (ℓ : Fin L) {U : Set (E ℓ)} {H : E ℓ → ℝ} (hH : (block F ℓ).IsLaw U H) :
    (chain L F).IsLaw {θ | θ ℓ ∈ U} (fun θ => H (θ ℓ)) := sorry

end Chain

section Balance

variable {p q r : ℕ} {κ : Type*} [Fintype κ]

open Blocks

open scoped Matrix

/-- **Proposition `prop:glue` (b).** Suppose that a block ends with a linear map `y = uA` of
its signals `u` (`A` of size `p × q`) and that the next block uses `y` only through `yB` (`B` of
size `q × r`), so that the network depends on `(A, B)` only through `AB`. Then every entry of
`AᵀA - BBᵀ` is a conservation law. -/
theorem isLaw_balance {X ι : Type*} (F : Family (LinParam p q r κ) X ι)
    (hF : ∀ θ θ' x, matA θ * matB θ = matA θ' * matB θ' → rest θ = rest θ' →
      F.f θ x = F.f θ' x)
    (j l : Fin q) : F.IsLaw univ (balance j l) := sorry

/-- **Proposition `prop:glue` (b), the network `x ↦ Φ(ϑ, x, u(ϑ, x) A B)`.** The signals
`u(ϑ, x)` (an `m × p` matrix, one row per token or sample) are mapped to `y = uA`, and the rest
of the network uses `y` only through `yB`; `Φ` and `u` are arbitrary functions of the further
parameters `ϑ` and the input. Every entry of `AᵀA - BBᵀ` is a conservation law. -/
theorem isLaw_balance_mul {X ι : Type*} {m : ℕ} (u : (κ → ℝ) → X → Matrix (Fin m) (Fin p) ℝ)
    (Φ : (κ → ℝ) → X → Matrix (Fin m) (Fin r) ℝ → ι → ℝ) (dom : LinParam p q r κ → Set X)
    (j l : Fin q) :
    (⟨fun θ x => Φ (rest θ) x (u (rest θ) x * matA θ * matB θ), dom⟩ :
      Family (LinParam p q r κ) X ι).IsLaw univ (balance j l) := sorry

end Balance

end Glue

end MainText

end ConservationLaws
