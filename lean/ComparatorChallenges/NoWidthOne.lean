/-
Challenge: Theorem app-thm:analytic for polynomial activations without biases, the case without
an inner layer of width one (Appendix E, Section pt-sec): networks (1, d_1, …, d_{h-1}, 1),
h ≥ 2, d_1, …, d_{h-2} ≥ 2; every C¹ law on a connected open set is constant.
Solution: ConservationLaws.layered.noLaw_noWidthOne_main (ConservationLaws/Poly/NoWidthOneMain.lean).
-/
import ComparatorChallenges.Defs.Network
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Defs

namespace ConservationLaws

open Filter Topology Set

open scoped Classical RealInnerProductSpace Gradient

namespace layered

variable {h : ℕ} {d : Fin (h + 1) → ℕ}

/-- **No inner layer of width one**, in the form about `C¹` laws: for the network
`(1, d_1, …, d_{h-1}, 1)` without biases with `h ≥ 2`, `d_1, …, d_{h-2} ≥ 2` and a polynomial
activation of degree `r ≥ 2` which is not a monomial, every `C¹` law on a connected open set is
constant. -/
theorem noLaw_noWidthOne_main (hh : 2 ≤ h) (d : Fin (h + 1) → ℕ)
    (hfirst : d 0 = 1) (hlast : d (Fin.last h) = 1) (hpos : ∀ ℓ, 0 < d ℓ)
    (hd : ∀ ℓ : Fin (h + 1), 1 ≤ (ℓ : ℕ) → (ℓ : ℕ) + 2 ≤ h → 2 ≤ d ℓ)
    {s : _root_.Polynomial ℝ} {p : ℕ} (hr : 2 ≤ s.natDegree) (hp : p < s.natDegree)
    (hsp : s.coeff p ≠ 0) (hgap : ∀ i, p < i → i < s.natDegree → s.coeff i = 0)
    {U : Set (layered d False).Param} (hU : IsOpen U) (hconn : IsPreconnected U)
    {H : (layered d False).Param → ℝ} (hH : ContDiffOn ℝ 1 H U)
    (horth : ∀ θ ∈ U, ∀ x o,
      ⟪∇ H θ, ((layered d False).family (fun z => s.eval z) ∅).field θ x o⟫ = 0)
    {θ θ' : (layered d False).Param} (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' := sorry

end layered

end ConservationLaws
