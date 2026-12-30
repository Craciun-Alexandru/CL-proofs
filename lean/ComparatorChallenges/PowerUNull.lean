/-
Challenge: Theorem app-thm:kernel (c), last clause: if c₊ c₋ ≠ 0, the complement of the set U
(powerU, copied below) is a Lebesgue null set; hence, under the hypotheses of app-thm:kernel (c),
N(θ) = span{ζ_v(θ)} for almost every θ of the whole parameter space.
Solutions: ConservationLaws.Graph.volume_compl_powerU,
ConservationLaws.Graph.ae_kernel_eq_span_zeta_power_of_ne_zero
(ConservationLaws/Kernel/PowerUNull.lean).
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

open MeasureTheory Filter Finset

open scoped Topology Classical

variable {V : Type*} [Fintype V] {G : Graph V}

/-- **The complement of `U` is a null set if `c₊ c₋ ≠ 0`** (Theorem `app-thm:kernel`(c)). For
almost every `θ` the input `(1, …, 1)` itself puts every hidden pre-activation off `z₀`. -/
theorem volume_compl_powerU {cp cm z0 : ℝ} (r : ℝ) (hcp : cp ≠ 0) (hcm : cm ≠ 0) :
    volume (G.powerU cp cm z0 r)ᶜ = 0 := sorry

/-- **Theorem `app-thm:kernel`(c) for almost every `θ` if `c₊ c₋ ≠ 0`.** Let
`σ = c_± |z - z₀|^r` with `r > 0` not an integer and `c₊ c₋ ≠ 0`, and let the network have
biases, or `z₀ = 0` and every hidden neuron have at least two antecedents. Then
`N(θ) = span{ζ_v(θ) : v hidden}` for almost every `θ` of the parameter space. -/
theorem ae_kernel_eq_span_zeta_power_of_ne_zero {cp cm z0 r : ℝ} (hr0 : 0 < r)
    (hr : ∀ n : ℤ, r ≠ n) (hcp : cp ≠ 0) (hcm : cm ≠ 0)
    (hG : G.WithBiases ∨
      (z0 = 0 ∧ ∀ v, G.IsHidden v → ∃ b₁ b₂, b₁ ≠ b₂ ∧ G.adj b₁ v ∧ G.adj b₂ v)) :
    ∀ᵐ θ : G.Param, (G.family (powerAbout cp cm z0 r) {z0}).kernel θ
      = Submodule.span ℝ (Set.range fun v : G.Hidden => zeta 1 (-z0) r v.1 θ) := sorry

end Graph

end ConservationLaws
