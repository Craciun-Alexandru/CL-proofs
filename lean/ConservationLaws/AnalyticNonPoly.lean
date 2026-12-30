/-
**Theorem `an-main` (= `thm:analytic`, `app-thm:analytic`) for activations which are not
polynomials, without hypotheses** (Appendix `sec:appendix-analytic`, Sections `an-retained`,
`an-dilation`, `an-minimal`, `an-rad`).

The remaining named hypotheses of the analytic theorem (`polyShiftedPowerBiased`, `onePower`,
`polyTwoPowersFlat`) concern polynomial activations only. The case split of
`scalarWithBiases_of_cases` / `scalarWithoutBiases_of_cases` applies the polynomial class
statements to `σ` itself only, and only when `IsPoly σ`; all other classes are proved:

* rational, not polynomial: `ratBiased_holds`, `ratUnbiased_holds`;
* a polynomial plus an exponential, with biases: `polyExpBiased_holds` (theorem of Frobenius);
* the nonrational rest: `otherBiased_holds`, `otherUnbiased_holds` (this file, assembled from
  `fullRankScalar_of_indep3`, `ratDerivBiased_holds`, `ratDerivUnbiased_holds`,
  `algRemBiased_holds`, and the radicals of Section `an-rad`, `algRadMobiusUnbiased_holds`).

Main results: `withBiases_nonPoly`, `withoutBiases_nonPoly` (full Lie rank at some parameter, in
all input/output dimensions), the forms about `C¹` laws `noLaw_withBiases_nonPoly`,
`noLaw_withoutBiases_nonPoly`, and the generic forms `generic_withBiases_nonPoly`,
`generic_withoutBiases_nonPoly` (full rank on a dense open set of parameters).

Without biases the property (H₀) is not needed: an analytic `σ` with (H₀) is `c (z - z₀)^n` or
`c e^{γ z}` (`analytic_propertyH_iff`), and `c e^{γ z}` is covered by `otherUnbiased_holds`
(`fullRankScalar_nonPoly_unbiased`).
-/
import ConservationLaws.NoLawC1
import ConservationLaws.FrobeniusApplied
import ConservationLaws.Paths.NetMobius

namespace ConservationLaws

open scoped RealInnerProductSpace Gradient Classical
open Set Module

namespace AnalyticStatement

variable {h : ℕ}

/-- **The nonrational activations with biases** (Sections `an-dilation`, `an-minimal`):
`otherBiased` holds. -/
theorem otherBiased_holds : otherBiased :=
  otherBiased_of_rem (otherBiasedRem_of_split ratDerivBiased_holds
    (ratRelBiased_of_alg algRemBiased_holds))

/-- **The nonrational activations without biases** (Sections `an-dilation`, `an-minimal`,
`an-rad`): `otherUnbiased` holds. -/
theorem otherUnbiased_holds : otherUnbiased :=
  otherUnbiased_of_rem (otherUnbiasedRem_of_split ratDerivUnbiased_holds
    (ratRelUnbiased_of_alg (algRemUnbiased_of_alg (algUnbiased_of_rad (algRadUnbiased_of_exp
      (algRadExpUnbiased_of_pole (algRadPoleUnbiased_of_path
        (algRadPathUnbiased_of_mobius' algRadMobiusUnbiased_holds))))))))

/-- **Scalar input and output, with biases, `σ` not a polynomial.** -/
theorem fullRankScalar_nonPoly_biased {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hP : ¬ IsPoly σ) (hH : ¬ ∃ p q r : ℝ, PropertyH σ p q r) : FullRankScalar True σ := by
  by_cases hR : IsRat σ
  · exact ratBiased_holds σ hR hP
  by_cases hE : IsPolyExp σ
  · exact polyExpBiased_holds σ hE
  exact otherBiased_holds σ hσ hR hE hH

/-- **Scalar input and output, without biases, `σ` not a polynomial** (no further
hypothesis). -/
theorem fullRankScalar_nonPoly_unbiased {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hP : ¬ IsPoly σ) : FullRankScalar False σ := by
  by_cases hR : IsRat σ
  · exact ratUnbiased_holds σ hR hP
  exact otherUnbiased_holds σ hσ hR

/-- **Theorem `an-main` with biases for nonpolynomial activations**: the hypotheses of
`withBiases` and `¬ IsPoly σ`; full Lie rank at some parameter of every architecture
`(d_0, …, d_h)`, `h ≥ 2`. -/
theorem withBiases_nonPoly {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (_hc : ¬ ∃ c : ℝ, σ = fun _ => c) (hH : ¬ ∃ p q r : ℝ, PropertyH σ p q r)
    (hP : ¬ IsPoly σ) (d : Fin (h + 1) → ℕ) (hh : 2 ≤ h) (hd : ∀ ℓ, 0 < d ℓ) :
    ∃ θ : (layered d True).Param,
      ((layered d True).family σ ∅).lieRank θ = finrank ℝ (layered d True).Param :=
  fullRank_of_fullRankScalar True hσ (fullRankScalar_nonPoly_biased hσ hP hH) d hh hd

/-- **Theorem `an-main` without biases for nonpolynomial activations**: the hypotheses of
`withoutBiases` and `¬ IsPoly σ` (only analyticity and `¬ IsPoly σ` are used). -/
theorem withoutBiases_nonPoly {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (_hc : ¬ ∃ a b : ℝ, σ = fun z => a * z + b) (_hH : ¬ ∃ p r : ℝ, PropertyH σ p 0 r)
    (hP : ¬ IsPoly σ) (d : Fin (h + 1) → ℕ) (hh : 2 ≤ h) (hd : ∀ ℓ, 0 < d ℓ) :
    ∃ θ : (layered d False).Param,
      ((layered d False).family σ ∅).lieRank θ = finrank ℝ (layered d False).Param :=
  fullRank_of_fullRankScalar False hσ (fullRankScalar_nonPoly_unbiased hσ hP) d hh hd

/-- **Theorem `thm:analytic` with biases, nonpolynomial `σ`, in the form about `C¹` laws**:
every `C¹` function on a connected open set of parameters whose gradient is orthogonal to all
fields `∇_θ f^o_θ(x)` is constant. -/
theorem noLaw_withBiases_nonPoly {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hH : ¬ ∃ p q r : ℝ, PropertyH σ p q r) (hP : ¬ IsPoly σ)
    (d : Fin (h + 1) → ℕ) (hh : 2 ≤ h) (hd : ∀ ℓ, 0 < d ℓ) {U : Set (layered d True).Param}
    (hU : IsOpen U) (hconn : IsPreconnected U) {H : (layered d True).Param → ℝ}
    (hH1 : ContDiffOn ℝ 1 H U)
    (horth : ∀ θ ∈ U, ∀ x o, ⟪∇ H θ, ((layered d True).family σ ∅).field θ x o⟫ = 0)
    {θ θ' : (layered d True).Param} (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' :=
  noLaw_of_fullRankScalar_one True hσ (fullRankScalar_nonPoly_biased hσ hP hH) d hh hd hU hconn
    hH1 horth hθ hθ'

/-- **Theorem `thm:analytic` without biases, nonpolynomial `σ`, in the form about `C¹`
laws.** -/
theorem noLaw_withoutBiases_nonPoly {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hP : ¬ IsPoly σ) (d : Fin (h + 1) → ℕ) (hh : 2 ≤ h) (hd : ∀ ℓ, 0 < d ℓ)
    {U : Set (layered d False).Param} (hU : IsOpen U) (hconn : IsPreconnected U)
    {H : (layered d False).Param → ℝ} (hH1 : ContDiffOn ℝ 1 H U)
    (horth : ∀ θ ∈ U, ∀ x o, ⟪∇ H θ, ((layered d False).family σ ∅).field θ x o⟫ = 0)
    {θ θ' : (layered d False).Param} (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' :=
  noLaw_of_fullRankScalar_one False hσ (fullRankScalar_nonPoly_unbiased hσ hP) d hh hd hU hconn
    hH1 horth hθ hθ'

/-- Full rank at one parameter gives full rank on a dense open set of parameters. -/
theorem generic_of_fullRank {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ) (wb : Prop)
    (d : Fin (h + 1) → ℕ) {θ₀ : (layered d wb).Param}
    (h0 : ((layered d wb).family σ ∅).lieRank θ₀ = finrank ℝ (layered d wb).Param) :
    IsOpen {θ | ((layered d wb).family σ ∅).lieRank θ = finrank ℝ (layered d wb).Param} ∧
      Dense {θ | ((layered d wb).family σ ∅).lieRank θ = finrank ℝ (layered d wb).Param} := by
  have hle : ∀ θ, ((layered d wb).family σ ∅).lieRank θ ≤ finrank ℝ (layered d wb).Param :=
    fun θ => Submodule.finrank_le _
  have hset : {θ | ((layered d wb).family σ ∅).lieRank θ = finrank ℝ (layered d wb).Param}
      = {θ | finrank ℝ (layered d wb).Param ≤ ((layered d wb).family σ ∅).lieRank θ} := by
    ext θ
    exact ⟨fun e => e.ge, fun e => le_antisymm (hle θ) e⟩
  refine ⟨hset ▸ Family.isOpen_setOf_le_lieRank
    (fun x o => (layered d wb).contDiff_field hσ x o) _, ?_⟩
  obtain ⟨g, hg, hg0, hgK⟩ := (layered d wb).exists_analytic_le_lieRank hσ θ₀
  refine (Family.dense_ne_zero_of_analytic hg hg0).mono fun θ hθ => ?_
  exact le_antisymm (hle θ) (h0 ▸ hgK θ hθ)

/-- **Generic form, with biases**: for nonpolynomial `σ` without (H), the parameters of full
Lie rank form a dense open set. -/
theorem generic_withBiases_nonPoly {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hH : ¬ ∃ p q r : ℝ, PropertyH σ p q r) (hP : ¬ IsPoly σ)
    (d : Fin (h + 1) → ℕ) (hh : 2 ≤ h) (hd : ∀ ℓ, 0 < d ℓ) :
    IsOpen {θ | ((layered d True).family σ ∅).lieRank θ = finrank ℝ (layered d True).Param} ∧
      Dense {θ | ((layered d True).family σ ∅).lieRank θ = finrank ℝ (layered d True).Param} :=
  have ⟨_, h0⟩ := fullRank_of_fullRankScalar True hσ (fullRankScalar_nonPoly_biased hσ hP hH)
    d hh hd
  generic_of_fullRank hσ True d h0

/-- **Generic form, without biases**: for nonpolynomial `σ`, the parameters of full Lie rank
form a dense open set. -/
theorem generic_withoutBiases_nonPoly {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hP : ¬ IsPoly σ) (d : Fin (h + 1) → ℕ) (hh : 2 ≤ h) (hd : ∀ ℓ, 0 < d ℓ) :
    IsOpen {θ | ((layered d False).family σ ∅).lieRank θ = finrank ℝ (layered d False).Param} ∧
      Dense {θ | ((layered d False).family σ ∅).lieRank θ = finrank ℝ (layered d False).Param} :=
  have ⟨_, h0⟩ := fullRank_of_fullRankScalar False hσ (fullRankScalar_nonPoly_unbiased hσ hP)
    d hh hd
  generic_of_fullRank hσ False d h0

end AnalyticStatement

end ConservationLaws
