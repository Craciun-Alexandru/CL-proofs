/-
Challenge: Theorem app-thm:analytic for polynomial activations without biases (Appendix E,
Section pt-sec, proof by induction on the depth with the splitting at a layer of width one):
σ a polynomial of degree r ≥ 2 which is not a monomial, every layered architecture
(d_0, …, d_h) without biases with h ≥ 2: full Lie rank at some parameter, full Lie rank on a
dense open set, and every C¹ law on a connected open set is constant.
Solution: ConservationLaws.layered.exists_fullRank_withoutBiases_unified,
ConservationLaws.layered.generic_withoutBiases_unified,
ConservationLaws.layered.noLaw_withoutBiases_unified_main (ConservationLaws/Poly/NoBiasFinal.lean).
-/
import ComparatorChallenges.Defs.Network
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Defs

namespace ConservationLaws

open Filter Topology Set Module

open _root_.Polynomial

open scoped Classical RealInnerProductSpace Gradient

namespace layered

/-- **Theorem `app-thm:analytic` for polynomials without biases, full rank**: if `σ = s` has
degree `r ≥ 2` and is not a monomial, then every architecture `(d_0, …, d_h)` without biases,
`h ≥ 2`, has a parameter of full Lie rank. -/
theorem exists_fullRank_withoutBiases_unified {s : ℝ[X]} (hr : 2 ≤ s.natDegree)
    (hmon : ∃ i < s.natDegree, s.coeff i ≠ 0) {h : ℕ} (d : Fin (h + 1) → ℕ) (hh : 2 ≤ h)
    (hd : ∀ ℓ, 0 < d ℓ) :
    ∃ θ, ((layered d False).family (fun z => s.eval z) ∅).lieRank θ
      = finrank ℝ (layered d False).Param := sorry

/-- **Theorem `app-thm:analytic` for polynomials without biases, generic form**: the parameters
of full Lie rank form a dense open set. -/
theorem generic_withoutBiases_unified {s : ℝ[X]} (hr : 2 ≤ s.natDegree)
    (hmon : ∃ i < s.natDegree, s.coeff i ≠ 0) {h : ℕ} (d : Fin (h + 1) → ℕ) (hh : 2 ≤ h)
    (hd : ∀ ℓ, 0 < d ℓ) :
    IsOpen {θ | ((layered d False).family (fun z => s.eval z) ∅).lieRank θ
        = finrank ℝ (layered d False).Param} ∧
      Dense {θ | ((layered d False).family (fun z => s.eval z) ∅).lieRank θ
        = finrank ℝ (layered d False).Param} := sorry

/-- **Theorem `app-thm:analytic` for polynomials without biases, in the form about `C¹` laws**
(compare `AnalyticStatement.noLaw_withoutBiases_main`): if `σ = s` has degree `r ≥ 2` and is not
a monomial, then for every architecture `(d_0, …, d_h)` without biases, `h ≥ 2`, every `C¹` law
on a connected open set is constant. -/
theorem noLaw_withoutBiases_unified_main {s : ℝ[X]} (hr : 2 ≤ s.natDegree)
    (hmon : ∃ i < s.natDegree, s.coeff i ≠ 0) {h : ℕ} (d : Fin (h + 1) → ℕ) (hh : 2 ≤ h)
    (hd : ∀ ℓ, 0 < d ℓ) {U : Set (layered d False).Param} (hU : IsOpen U)
    (hconn : IsPreconnected U) {H : (layered d False).Param → ℝ} (hH1 : ContDiffOn ℝ 1 H U)
    (horth : ∀ θ ∈ U, ∀ x o,
      ⟪∇ H θ, ((layered d False).family (fun z => s.eval z) ∅).field θ x o⟫ = 0)
    {θ θ' : (layered d False).Param} (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' := sorry

end layered

end ConservationLaws
