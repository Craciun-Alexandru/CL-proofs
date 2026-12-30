/-
Theorem `app-thm:analytic` for polynomial activations without biases.
Paper: Appendix E (sections/appendix/e-polynomial.tex), Subsection `pt-sec`, "Proof of Theorem
`app-thm:analytic` for polynomials without biases".

The induction on the depth of `ConservationLaws.Poly.NoBiasMain` assumed the motion step
`IsoMotion` of Lemma `pt-insert` and the case `z₀ ≠ 0`, `q ≥ 2` of the splitting. Both hold
(`layered.isoMotion`, `layered.shiftedSplitExcluded`), so for a polynomial `σ = s` of degree
`r ≥ 2` which is not a monomial:

* `layered.gradZero_unified_main`: for `(1, d_1, …, d_{k-1}, 1)`, `k ≥ 1`, every `C¹` law on an
  open set has zero gradient;
* `layered.exists_fullRank_withoutBiases_unified`, `layered.generic_withoutBiases_unified`: for
  every architecture `(d_0, …, d_h)` without biases, `h ≥ 2`, some parameter, and then a dense
  open set of parameters, has full Lie rank;
* `layered.noLaw_withoutBiases_unified_main`: every `C¹` law on a connected open set is constant
  (compare `AnalyticStatement.noLaw_withoutBiases_main`).
-/
import ConservationLaws.Poly.NoBiasMain
import ConservationLaws.Poly.SplitShiftCase
import ConservationLaws.AnalyticNonPoly

set_option linter.unusedSectionVars false

namespace ConservationLaws

open Filter Topology Set Module
open _root_.Polynomial
open scoped Classical RealInnerProductSpace Gradient

namespace layered

/-- **Theorem `app-thm:analytic` for polynomials without biases, `d_0 = d_h = 1`**: let `σ = s`
have degree `r ≥ 2` and let `p < r` be the second largest exponent with `σ_p ≠ 0`. For every
architecture `(1, d_1, …, d_{k-1}, 1)`, `k ≥ 1`, without biases, every `C¹` law on an open set
has zero gradient. -/
theorem gradZero_unified_main {s : ℝ[X]} (hr : 2 ≤ s.natDegree) {p : ℕ} (hp : p < s.natDegree)
    (hsp : s.coeff p ≠ 0) (hgap : ∀ i, p < i → i < s.natDegree → s.coeff i = 0) :
    ∀ (k : ℕ) (e : Fin (k + 1) → ℕ), 1 ≤ k → (∀ ℓ, 0 < e ℓ) → e 0 = 1 →
      e (Fin.last k) = 1 → GradZero e fun z => s.eval z :=
  gradZero_unified hr hp hsp hgap (fun _ _ _ _ _ hpos hd _ ho => isoMotion hpos hd hr p ho)
    (shiftedSplitExcluded hr)

/-- **Theorem `app-thm:analytic` for polynomials without biases, full rank**: if `σ = s` has
degree `r ≥ 2` and is not a monomial, then every architecture `(d_0, …, d_h)` without biases,
`h ≥ 2`, has a parameter of full Lie rank. -/
theorem exists_fullRank_withoutBiases_unified {s : ℝ[X]} (hr : 2 ≤ s.natDegree)
    (hmon : ∃ i < s.natDegree, s.coeff i ≠ 0) {h : ℕ} (d : Fin (h + 1) → ℕ) (hh : 2 ≤ h)
    (hd : ∀ ℓ, 0 < d ℓ) :
    ∃ θ, ((layered d False).family (fun z => s.eval z) ∅).lieRank θ
      = finrank ℝ (layered d False).Param := by
  obtain ⟨p, hp, hsp, hgap⟩ := exists_second_exponent hmon
  have hσ : AnalyticOnNhd ℝ (fun z => s.eval z) univ :=
    AnalyticStatement.IsPoly.analyticOnNhd ⟨s, rfl⟩
  have hlaw : AnalyticStatement.NoLawScalarOne False fun z => s.eval z :=
    fun k e hk hpos h0 hl U hU hconn H hH horth θ hθ θ' hθ' =>
      Family.eq_of_gradient_eq_zero_of_isPreconnected hU hconn hH
        (gradZero_unified_main hr hp hsp hgap k e (by omega) hpos h0 hl U hU H hH horth) hθ hθ'
  have hfull := (AnalyticStatement.fullRankScalar_iff_noLawScalarOne hσ).mpr hlaw
  obtain ⟨θ₁, h₁⟩ := hfull h (sc d) hh (sc_pos hd) (sc_zero d) (sc_last d)
  exact exists_fullRank_of_scalar d hd (by omega) False hσ θ₁ h₁

/-- **Theorem `app-thm:analytic` for polynomials without biases, generic form**: the parameters
of full Lie rank form a dense open set. -/
theorem generic_withoutBiases_unified {s : ℝ[X]} (hr : 2 ≤ s.natDegree)
    (hmon : ∃ i < s.natDegree, s.coeff i ≠ 0) {h : ℕ} (d : Fin (h + 1) → ℕ) (hh : 2 ≤ h)
    (hd : ∀ ℓ, 0 < d ℓ) :
    IsOpen {θ | ((layered d False).family (fun z => s.eval z) ∅).lieRank θ
        = finrank ℝ (layered d False).Param} ∧
      Dense {θ | ((layered d False).family (fun z => s.eval z) ∅).lieRank θ
        = finrank ℝ (layered d False).Param} :=
  have ⟨_, h0⟩ := exists_fullRank_withoutBiases_unified hr hmon d hh hd
  AnalyticStatement.generic_of_fullRank (AnalyticStatement.IsPoly.analyticOnNhd ⟨s, rfl⟩) False d
    h0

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
    {θ θ' : (layered d False).Param} (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' :=
  have ⟨_, h0⟩ := exists_fullRank_withoutBiases_unified hr hmon d hh hd
  (layered d False).eq_of_lieRank_eq_finrank_one (AnalyticStatement.IsPoly.analyticOnNhd ⟨s, rfl⟩)
    h0 hU hconn hH1 horth hθ hθ'

end layered

end ConservationLaws
