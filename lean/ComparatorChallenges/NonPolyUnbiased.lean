/-
Challenge: Theorem app-thm:nonpoly without biases, by the argument of the paper: σ real analytic
on ℝ and not a polynomial (IsPoly, copied below); every C¹ conservation law of a layered network
without biases, h ≥ 2, on a connected open set is constant.
Solution: ConservationLaws.NonPoly.noLaw_withoutBiases_nonPoly_unified
(ConservationLaws/NonPoly/PairsAssembly.lean).
-/
import ComparatorChallenges.Defs.Network
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs

namespace ConservationLaws

open scoped Classical Topology

open Module

namespace AnalyticStatement

/-- `σ` is a polynomial function. -/
def IsPoly (σ : ℝ → ℝ) : Prop := ∃ P : Polynomial ℝ, σ = fun z => P.eval z

end AnalyticStatement

end ConservationLaws

namespace ConservationLaws

namespace NonPoly

open scoped RealInnerProductSpace Gradient Topology Classical ContDiff

open Set Module Filter Polynomial AnalyticStatement

variable {h : ℕ} {d : Fin (h + 1) → ℕ}

/-- **Theorem `app-thm:nonpoly` without biases, in the form about `C¹` laws**: for `σ` analytic
and not a polynomial, every `C¹` conservation law of a layered network without biases of depth at
least two, on a connected open set, is constant. -/
theorem noLaw_withoutBiases_nonPoly_unified {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hP : ¬ IsPoly σ)
    (d : Fin (h + 1) → ℕ) (hh : 2 ≤ h) (hd : ∀ ℓ, 0 < d ℓ) {U : Set (layered d False).Param}
    (hU : IsOpen U) (hconn : IsPreconnected U) {H : (layered d False).Param → ℝ}
    (hH1 : ContDiffOn ℝ 1 H U)
    (horth : ∀ θ ∈ U, ∀ x o, ⟪∇ H θ, ((layered d False).family σ ∅).field θ x o⟫ = 0)
    {θ θ' : (layered d False).Param} (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' := sorry

end NonPoly

end ConservationLaws
