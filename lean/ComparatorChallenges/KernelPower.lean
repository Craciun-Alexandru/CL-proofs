/-
Challenge: Theorem app-thm:kernel (c) on a directed acyclic graph with biases, or with z_0 = 0
and two antecedents for every hidden neuron: for σ = c_± |z - z_0|^r with r > 0 not an integer,
N(θ) = span{ζ_v(θ)} for almost every θ in the set U (powerU, copied below); the exceptional set
powerU \ powerGood is a Lebesgue null set.
Solution: ConservationLaws.Graph.ae_kernel_eq_span_zeta_power_of_case
(ConservationLaws/Kernel/PowerNull.lean).
-/
import ComparatorChallenges.Defs.Balance
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

namespace ConservationLaws

namespace Graph

open scoped Topology Classical

open Finset Filter

variable {V : Type*} [Fintype V] {G : Graph V}

variable (G) in
/-- The set `U` of Theorem `app-thm:kernel`(c): the parameters for which some input puts every
hidden pre-activation strictly on a side of `z₀` on which `σ = c_± |z - z₀|^r` does not vanish
identically. -/
def powerU (cp cm z0 r : ℝ) : Set G.Param :=
  {θ | ∃ x : G.Input → ℝ, ∀ v, G.IsHidden v →
    (z0 < G.pre (powerAbout cp cm z0 r) θ x v ∧ cp ≠ 0) ∨
      (G.pre (powerAbout cp cm z0 r) θ x v < z0 ∧ cm ≠ 0)}

end Graph

end ConservationLaws

namespace ConservationLaws

namespace Graph

open scoped Topology Classical

open Finset Filter Polynomial

variable {V : Type*} [Fintype V] {G : Graph V}

section Generic

variable {cp cm z0 r : ℝ}

variable (G) in
/-- The parameters `θ ∈ U` with `N(θ) = span{ζ_v(θ) : v hidden}`, `(p, q, r) = (1, -z₀, r)`. -/
def powerGood (cp cm z0 r : ℝ) : Set G.Param :=
  {θ | θ ∈ G.powerU cp cm z0 r ∧ (G.family (powerAbout cp cm z0 r) {z0}).kernel θ
    = Submodule.span ℝ (Set.range fun v : G.Hidden => zeta 1 (-z0) r v.1 θ)}

end Generic

end Graph

end ConservationLaws

namespace ConservationLaws

namespace Graph

open MeasureTheory Filter

open scoped Topology Classical

variable {V : Type*} [Fintype V] {G : Graph V}

section Power

variable {cp cm z0 r : ℝ}

/-- **Theorem `app-thm:kernel` (c), for almost every `θ ∈ U`, with the hypothesis of the
paper**: the network has biases, or `z₀ = 0` and every hidden neuron has at least two
antecedents. -/
theorem ae_kernel_eq_span_zeta_power_of_case (hr0 : 0 < r) (hr : ∀ n : ℤ, r ≠ n)
    (hG : G.WithBiases ∨
      (z0 = 0 ∧ ∀ v, G.IsHidden v → ∃ b₁ b₂, b₁ ≠ b₂ ∧ G.adj b₁ v ∧ G.adj b₂ v)) :
    volume (G.powerU cp cm z0 r \ G.powerGood cp cm z0 r) = 0 ∧
      ∀ᵐ θ : G.Param, θ ∈ G.powerU cp cm z0 r →
        (G.family (powerAbout cp cm z0 r) {z0}).kernel θ
          = Submodule.span ℝ (Set.range fun v : G.Hidden => zeta 1 (-z0) r v.1 θ) := sorry

end Power

end Graph

end ConservationLaws
