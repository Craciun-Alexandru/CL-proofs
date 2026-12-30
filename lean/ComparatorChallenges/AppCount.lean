/-
Challenge: Theorem app-thm:M with the count, Proposition arch-prop:finite, and Theorem
dag-thm:skip at a generic parameter. app-thm:M: laws H_1, …, H_m on an open set U with
independent gradients on U and N = span{∇H_j} on a set dense in U are complete near every point
of U (CompleteNear); laws on an open subset of U with gradients independent at one point number
at most m; on the dense set the fields span a space of dimension D - m, and K = D - m if the
fields are smooth and every input is admissible. arch-prop:finite: for a family analytic in θ
there is a finite set X_0 of inputs such that a C¹ function H on an open set U orthogonal to the
gradients at the inputs of X_0 is a law on U, orthogonal to the gradients at every input, and
constant on every connected component of U if K(θ_1) = D at some θ_1. dag-thm:skip: σ(z) = z^r,
r ≥ 2, the layered network (d_0, …, d_{h-1}, 1), h ≥ 2, positive widths, d_0, …, d_{h-2} ≥ 2,
without biases, with any set of skip connections (skipLayered, copied below): K = D - S off the
zero set of a real-analytic function which is not identically zero, and the balances are
complete near every parameter off the zero set of a second such function.
Solutions: ConservationLaws.Appendix.KernelCount.complete_and_count
(ConservationLaws/Appendix/KernelCount.lean), ConservationLaws.Appendix.FiniteInputs.finite_inputs
(ConservationLaws/Appendix/FiniteInputs.lean), ConservationLaws.Appendix.SkipGeneric.skip_generic
(ConservationLaws/Appendix/SkipGeneric.lean).
-/
import ComparatorChallenges.Defs.Balance
import ComparatorChallenges.Defs.MainText
import Mathlib.Analysis.Analytic.Basic

namespace ConservationLaws

open scoped RealInnerProductSpace Gradient Topology ContDiff Classical

open Set Module

variable {h : ℕ}

/-- The layered architecture `(d_0, …, d_h)` without biases with the additional edges `S`
(skip connections, from layer `i` to layer `j ≥ i + 2`). -/
def skipLayered (d : Fin (h + 1) → ℕ) (S : LayeredVertex d → LayeredVertex d → Prop)
    (hS : ∀ a v, S a v → a.1.val + 2 ≤ v.1.val) : Graph (LayeredVertex d) where
  adj := fun a v => a.1.val + 1 = v.1.val ∨ S a v
  acyclic := by
    refine Subrelation.wf (r := InvImage (· < ·) fun v : LayeredVertex d => v.1.val) ?_
      (InvImage.wf _ Nat.lt_wfRel.wf)
    intro a v hav
    show a.1.val < v.1.val
    rcases hav with h1 | h1
    · omega
    · have := hS a v h1; omega
  biased := fun _ => False
  biased_not_input := fun _ h => h.elim

end ConservationLaws

namespace ConservationLaws.Appendix.KernelCount

open Set Module

open scoped RealInnerProductSpace Gradient ContDiff

variable {E X ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Family E X ι}

/-- **Theorem `app-thm:M`** (Completeness from the kernel). Let `U` be open and let
`H_1, …, H_m` be conservation laws on `U` with linearly independent gradients everywhere on `U`.
If `N(θ) = span{∇H_1(θ), …, ∇H_m(θ)}` on a dense subset `S` of `U`, then:
(1) the `H_j` are complete near every point of `U`;
(2) there are exactly `m` independent conservation laws on `U`: any conservation laws `G_k`,
`k ∈ κ`, on an open subset of `U` whose gradients are linearly independent at one point satisfy
`|κ| ≤ m`;
(3) at every `θ ∈ S ∩ U` the vectors `X^i_x(θ)` span a space of dimension `D - m`;
(4) if the fields `X^i_x` are smooth and every input is admissible at every parameter, then
`K(θ) = D - m` at every `θ ∈ S ∩ U`. -/
theorem complete_and_count {U S : Set E} (hU : IsOpen U) {m : ℕ} {H : Fin m → E → ℝ}
    (hH : ∀ j, F.IsLaw U (H j)) (hli : ∀ θ ∈ U, LinearIndependent ℝ fun j => ∇ (H j) θ)
    (hS : U ⊆ closure S)
    (hN : ∀ θ ∈ S, θ ∈ U → F.kernel θ = Submodule.span ℝ (range fun j => ∇ (H j) θ)) :
    (∀ θ₀ ∈ U, MainText.CompleteNear F H θ₀) ∧
    (∀ (Ω : Set E), IsOpen Ω → Ω ⊆ U → ∀ (κ : Type*) [Fintype κ] (G : κ → E → ℝ),
      (∀ k, F.IsLaw Ω (G k)) → ∀ θ ∈ Ω, LinearIndependent ℝ (fun k => ∇ (G k) θ) →
        Fintype.card κ ≤ m) ∧
    (∀ θ ∈ S, θ ∈ U → finrank ℝ (Submodule.span ℝ (F.fields θ)) = finrank ℝ E - m) ∧
    ((∀ x i, ContDiff ℝ ∞ fun θ => F.field θ x i) → (∀ θ x, x ∈ F.dom θ) →
      ∀ θ ∈ S, θ ∈ U → F.lieRank θ = finrank ℝ E - m) := sorry

end ConservationLaws.Appendix.KernelCount

namespace ConservationLaws.Appendix.FiniteInputs

open Set Module

open scoped RealInnerProductSpace Gradient ContDiff

variable {E X ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Family E X ι}

/-- **Proposition `arch-prop:finite`.** Let `f_θ(x)` be a family of functions that is analytic in
`θ`. There is a finite set `X₀` of inputs with the following property. If a `C¹` function `H` on
an open set `U` satisfies `⟨∇H, ∇_θ f^i_θ(x)⟩ = 0` on `U` for all `x ∈ X₀` and all `i`, then `H`
is a conservation law of the family on `U`, and `⟨∇H, ∇_θ f^i_θ(x)⟩ = 0` on `U` for every input
`x`. If moreover `K = D`, that is, `K(θ₁) = D` at some parameter `θ₁`, then `H` is constant on
every connected component of `U`. -/
theorem finite_inputs (hF : ∀ x i, AnalyticOnNhd ℝ (fun θ => F.f θ x i) univ) :
    ∃ X₀ : Finset X, ∀ (U : Set E) (H : E → ℝ), IsOpen U → ContDiffOn ℝ 1 H U →
      (∀ θ ∈ U, ∀ x ∈ X₀, ∀ i, ⟪∇ H θ, F.field θ x i⟫ = 0) →
        F.IsLaw U H ∧ (∀ θ ∈ U, ∀ x i, ⟪∇ H θ, F.field θ x i⟫ = 0) ∧
        ((∃ θ₁, F.lieRank θ₁ = finrank ℝ E) →
          ∀ θ ∈ U, ∀ θ' ∈ connectedComponentIn U θ, H θ' = H θ) := sorry

end ConservationLaws.Appendix.FiniteInputs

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
          (fun v : (skipLayered d S hS).Hidden => Graph.Lambda 1 0 r v.1) θ₀ := sorry

end ConservationLaws.Appendix.SkipGeneric
