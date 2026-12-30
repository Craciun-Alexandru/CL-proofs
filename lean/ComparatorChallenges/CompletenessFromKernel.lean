/-
Challenge: Proposition prop:kernel = Theorem app-thm:M (completeness from the kernel).
Solution: ConservationLaws.Family.IsLaw.exists_eq_comp_of_kernel_eq_span
(ConservationLaws/Completeness.lean).
-/
import ComparatorChallenges.Defs.Family

namespace ConservationLaws

open scoped RealInnerProductSpace Gradient Topology

open Set Filter Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Family

variable {X ι : Type*} {F : Family E X ι}

/-- **Completeness from the kernel** (Proposition `prop:kernel` = Theorem `app-thm:M`).
Let `H_1, …, H_m` be conservation laws on the open set `U` whose gradients are linearly
independent at every point of `U`, and assume that `N(θ) = span{∇H_1(θ), …, ∇H_m(θ)}` for
all `θ` in a dense subset `S` of `U`. Then every conservation law `G` on `U` is locally a
function of `H_1, …, H_m`: every point `θ₀ ∈ U` has a neighbourhood `V` such that
`G = Ψ(H_1, …, H_m)` on `V`, with `Ψ` of class `C¹` on an open set `W ⊆ ℝ^m` which contains
the image of `V`. -/
theorem IsLaw.exists_eq_comp_of_kernel_eq_span {U S : Set E} {m : ℕ} {H : Fin m → E → ℝ}
    (hH : ∀ j, F.IsLaw U (H j)) (hli : ∀ θ ∈ U, LinearIndependent ℝ fun j => ∇ (H j) θ)
    (hS : U ⊆ closure S)
    (hN : ∀ θ ∈ S, θ ∈ U → F.kernel θ = Submodule.span ℝ (range fun j => ∇ (H j) θ))
    {G : E → ℝ} (hG : F.IsLaw U G) {θ₀ : E} (hθ₀ : θ₀ ∈ U) :
    ∃ V ∈ 𝓝 θ₀, ∃ W : Set (Fin m → ℝ), IsOpen W ∧ ∃ Ψ : (Fin m → ℝ) → ℝ,
      ContDiffOn ℝ 1 Ψ W ∧ ∀ θ ∈ V, (fun j => H j θ) ∈ W ∧ G θ = Ψ fun j => H j θ := sorry

end Family

end ConservationLaws
