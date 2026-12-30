/-
**Theorem `app-thm:analytic` in the form about `C¹` laws, assembled from the proofs of the
appendices C and E** (sections/appendix/c-no-laws.tex, e-polynomial.tex).

* Nonpolynomial `σ`: Theorem `app-thm:nonpoly` (`NonPoly.noLaw_withBiases_nonPoly_unified`,
  `NonPoly.noLaw_withoutBiases_nonPoly_unified`).
* Polynomial `σ` with biases: Theorem `app-bias-thm`; the shifted powers `a (z - z₀)^n + c`
  by `AnalyticStatement.polyShiftedPowerBiased_unified`, the other polynomials by
  `PolyBias.fullRankScalar_notShifted` (`AnalyticStatement.withBiases_polyUnified`).
* Polynomial `σ` without biases: `layered.noLaw_withoutBiases_unified_main`.

The rank forms (`withBiases_unified`, `withoutBiases_unified`, `generic_withBiases_unified`,
`generic_withoutBiases_unified`) follow from the forms about laws by the theorem of Frobenius.
The statements are those of the theorems `*_main` of `AnalyticMain.lean`.
-/
import ConservationLaws.NonPoly.BiasedR
import ConservationLaws.NonPoly.PairsAssembly
import ConservationLaws.Poly.BiasGeneral
import ConservationLaws.Poly.NoBiasFinal

namespace ConservationLaws

open scoped RealInnerProductSpace Gradient Classical
open Set Module _root_.Polynomial

namespace AnalyticStatement

variable {h : ℕ}

/-- **Theorem `app-thm:analytic` with biases, in the form about `C¹` laws.** -/
theorem noLaw_withBiases_unified {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hc : ¬ ∃ c : ℝ, σ = fun _ => c) (hH : ¬ ∃ p q r : ℝ, PropertyH σ p q r)
    (d : Fin (h + 1) → ℕ) (hh : 2 ≤ h) (hd : ∀ ℓ, 0 < d ℓ) {U : Set (layered d True).Param}
    (hU : IsOpen U) (hconn : IsPreconnected U) {H : (layered d True).Param → ℝ}
    (hH1 : ContDiffOn ℝ 1 H U)
    (horth : ∀ θ ∈ U, ∀ x o, ⟪∇ H θ, ((layered d True).family σ ∅).field θ x o⟫ = 0)
    {θ θ' : (layered d True).Param} (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' := by
  by_cases hP : IsPoly σ
  · have ⟨_, h0⟩ := withBiases_polyUnified σ hσ hc hH h d hh hd
    exact (layered d True).eq_of_lieRank_eq_finrank_one hσ h0 hU hconn hH1 horth hθ hθ'
  · exact NonPoly.noLaw_withBiases_nonPoly_unified hσ hH hP d hh hd hU hconn hH1 horth hθ hθ'

/-- **Theorem `app-thm:analytic` without biases, in the form about `C¹` laws.** -/
theorem noLaw_withoutBiases_unified {σ : ℝ → ℝ}
    (hσ : AnalyticOnNhd ℝ σ univ) (hc : ¬ ∃ a b : ℝ, σ = fun z => a * z + b)
    (hH : ¬ ∃ p r : ℝ, PropertyH σ p 0 r) (d : Fin (h + 1) → ℕ) (hh : 2 ≤ h)
    (hd : ∀ ℓ, 0 < d ℓ) {U : Set (layered d False).Param}
    (hU : IsOpen U) (hconn : IsPreconnected U) {H : (layered d False).Param → ℝ}
    (hH1 : ContDiffOn ℝ 1 H U)
    (horth : ∀ θ ∈ U, ∀ x o, ⟪∇ H θ, ((layered d False).family σ ∅).field θ x o⟫ = 0)
    {θ θ' : (layered d False).Param} (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' := by
  by_cases hP : IsPoly σ
  · obtain ⟨s, rfl⟩ := hP
    have hr : 2 ≤ s.natDegree := by
      by_contra hlt
      have h1 : s.natDegree ≤ 1 := by omega
      refine hc ⟨s.coeff 1, s.coeff 0, funext fun z => ?_⟩
      conv_lhs => rw [eq_X_add_C_of_natDegree_le_one h1]
      simp
    have hmon : ∃ i < s.natDegree, s.coeff i ≠ 0 := by
      by_contra hno
      push Not at hno
      have hs : s = C s.leadingCoeff * X ^ s.natDegree := by
        ext i
        rw [coeff_C_mul_X_pow]
        split_ifs with hi
        · rw [hi]; rfl
        · rcases lt_or_gt_of_ne hi with hi' | hi'
          · exact hno i hi'
          · exact coeff_eq_zero_of_natDegree_lt hi'
      refine hH ⟨1, s.natDegree, ?_⟩
      have := propertyH_pow s.leadingCoeff 0 (n := s.natDegree) (by omega)
      have e : (fun z => s.eval z) = fun z => s.leadingCoeff * (z - 0) ^ s.natDegree := by
        funext z
        conv_lhs => rw [hs]
        simp
      rw [e]
      simpa using this
    exact layered.noLaw_withoutBiases_unified_main hr hmon d hh hd hU hconn hH1 horth hθ hθ'
  · exact NonPoly.noLaw_withoutBiases_nonPoly_unified hσ hP d hh hd hU hconn hH1 horth hθ hθ'

/-! ### The rank forms -/

/-- **Theorem `app-thm:analytic` with biases, rank form**: full Lie rank at some parameter. From
`noLaw_withBiases_unified` and the theorem of Frobenius ("Rank conventions"). The statement of
`withBiases_main`. -/
theorem withBiases_unified {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hc : ¬ ∃ c : ℝ, σ = fun _ => c) (hH : ¬ ∃ p q r : ℝ, PropertyH σ p q r)
    (d : Fin (h + 1) → ℕ) (hh : 2 ≤ h) (hd : ∀ ℓ, 0 < d ℓ) :
    ∃ θ : (layered d True).Param,
      ((layered d True).family σ ∅).lieRank θ = finrank ℝ (layered d True).Param :=
  Family.exists_lieRank_eq_finrank_of_noLaw_one'
    (fun x o => (layered d True).contDiff_field hσ x o)
    fun _ hU hconn _ hH1 horth _ hθ _ hθ' =>
      noLaw_withBiases_unified hσ hc hH d hh hd hU hconn hH1 horth hθ hθ'

/-- **Theorem `app-thm:analytic` with biases, generic form**: the parameters of full Lie rank
form a dense open set. The statement of `generic_withBiases_main`. -/
theorem generic_withBiases_unified {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hc : ¬ ∃ c : ℝ, σ = fun _ => c) (hH : ¬ ∃ p q r : ℝ, PropertyH σ p q r)
    (d : Fin (h + 1) → ℕ) (hh : 2 ≤ h) (hd : ∀ ℓ, 0 < d ℓ) :
    IsOpen {θ | ((layered d True).family σ ∅).lieRank θ = finrank ℝ (layered d True).Param} ∧
      Dense {θ | ((layered d True).family σ ∅).lieRank θ = finrank ℝ (layered d True).Param} :=
  have ⟨_, h0⟩ := withBiases_unified hσ hc hH d hh hd
  generic_of_fullRank hσ True d h0

/-- **Theorem `app-thm:analytic` without biases, rank form**: full Lie rank at some parameter.
The statement of `withoutBiases_main`. -/
theorem withoutBiases_unified {σ : ℝ → ℝ}
    (hσ : AnalyticOnNhd ℝ σ univ) (hc : ¬ ∃ a b : ℝ, σ = fun z => a * z + b)
    (hH : ¬ ∃ p r : ℝ, PropertyH σ p 0 r) (d : Fin (h + 1) → ℕ) (hh : 2 ≤ h)
    (hd : ∀ ℓ, 0 < d ℓ) :
    ∃ θ : (layered d False).Param,
      ((layered d False).family σ ∅).lieRank θ = finrank ℝ (layered d False).Param :=
  Family.exists_lieRank_eq_finrank_of_noLaw_one'
    (fun x o => (layered d False).contDiff_field hσ x o)
    fun _ hU hconn _ hH1 horth _ hθ _ hθ' =>
      noLaw_withoutBiases_unified hσ hc hH d hh hd hU hconn hH1 horth hθ hθ'

/-- **Theorem `app-thm:analytic` without biases, generic form.** The statement of
`generic_withoutBiases_main`. -/
theorem generic_withoutBiases_unified {σ : ℝ → ℝ}
    (hσ : AnalyticOnNhd ℝ σ univ) (hc : ¬ ∃ a b : ℝ, σ = fun z => a * z + b)
    (hH : ¬ ∃ p r : ℝ, PropertyH σ p 0 r) (d : Fin (h + 1) → ℕ) (hh : 2 ≤ h)
    (hd : ∀ ℓ, 0 < d ℓ) :
    IsOpen {θ | ((layered d False).family σ ∅).lieRank θ = finrank ℝ (layered d False).Param} ∧
      Dense {θ | ((layered d False).family σ ∅).lieRank θ = finrank ℝ (layered d False).Param} :=
  have ⟨_, h0⟩ := withoutBiases_unified hσ hc hH d hh hd
  generic_of_fullRank hσ False d h0

end AnalyticStatement

end ConservationLaws
