/-
Trusted definitions for Proposition prop:glue (a) of the main text: the composition of L blocks
F_k, each with its own parameter space E_k, the parameter of the composition in the orthogonal
sum of the E_k, and a block as a family of its own.
Source: ConservationLaws/MainText/GlueBlocks.lean.
Copied verbatim from the library by tools/extract_challenge.py; only Mathlib is imported.
-/
import ComparatorChallenges.Defs.Family

namespace ConservationLaws

namespace MainText

namespace Glue

open scoped RealInnerProductSpace Gradient Topology

open Set

section Chain

variable {E : ℕ → Type*} [∀ k, NormedAddCommGroup (E k)] [∀ k, InnerProductSpace ℝ (E k)]
  [∀ k, CompleteSpace (E k)] {n : ℕ → ℕ} {L : ℕ}

/-- The signals between the blocks: `ℝ^{n_k}` before the block `F_k`. -/
abbrev Sig (n : ℕ → ℕ) (k : ℕ) : Type := EuclideanSpace ℝ (Fin (n k))

variable (E L) in
/-- The parameter space of the composition of `L` blocks: the orthogonal sum of the `E_k`. -/
abbrev ChainParam : Type _ := PiLp 2 fun k : Fin L => E k

/-- The signal after the first `k` blocks, `F_{k-1}(θ_{k-1}, ⋯ F_0(θ_0, x))`. -/
noncomputable def run (F : (k : ℕ) → E k → Sig n k → Sig n (k + 1)) (θ : ChainParam E L)
    (x : Sig n 0) : (k : ℕ) → k ≤ L → Sig n k
  | 0, _ => x
  | k + 1, hk => F k (θ ⟨k, hk⟩) (run F θ x k (Nat.le_of_succ_le hk))

variable (L) in
/-- **The composition** `f_θ = F_{L-1} ∘ ⋯ ∘ F_0` of `L` blocks, a family with inputs
`x ∈ ℝ^{n_0}` and the `n_L` coordinates of the last signal as outputs. -/
noncomputable def chain (F : (k : ℕ) → E k → Sig n k → Sig n (k + 1)) :
    Family (ChainParam E L) (Sig n 0) (Fin (n L)) where
  f θ x i := run F θ x L le_rfl i
  dom _ := univ

/-- **The block** `F_k` as a family: parameter `ϑ ∈ E_k`, inputs `y ∈ ℝ^{n_k}`, and the `n_{k+1}`
coordinates of `F_k(ϑ, y)` as outputs. -/
noncomputable def block (F : (k : ℕ) → E k → Sig n k → Sig n (k + 1)) (k : ℕ) :
    Family (E k) (Sig n k) (Fin (n (k + 1))) where
  f ϑ y i := F k ϑ y i
  dom _ := univ

end Chain

end Glue

end MainText

end ConservationLaws
