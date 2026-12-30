/-
The theorem of Frobenius as a named hypothesis, and the two forms of Theorem `an-main`.

Paper: paragraph "Rank conventions" of `sections/appendix/c2-analytic.tex`: "At locally
constant Lie rank Frobenius gives smooth local first integrals of the complementary dimension."

Theorem `an-main` says "every law is constant". The appendix proves "full Lie rank at some
parameter" and passes between the two statements with the theorem of Frobenius, which is not in
Mathlib. One direction needs no Frobenius and is proved in `NoLaw.lean`:

  full Lie rank at one parameter  ⟹  every `C²` law on a connected open set is constant.

The other direction is used by the parts of the appendix which argue with a law or with a
primitive and not with the tangent kernel ("A polynomial plus an exponential with biases" in
`an-retained`; `an-fast`, `an-bias`, `an-onepower`). Here it is proved from the hypothesis
`Family.FrobeniusHyp`, which is the statement of the theorem of Frobenius needed for it. The
theorems below take the hypothesis as an explicit argument; it is **proved for every family** in
`Frobenius.lean` (`Family.frobeniusHyp`, from the theorem of Frobenius for involutive frames in
`ForMathlib/Frobenius/`), which also gives the versions of the theorems below without it
(`FrobeniusApplied.lean` for `polyExpBiased` and `withBiases`).

* `Family.FrobeniusHyp F`: if the fields are smooth and `K(θ) < D` on a nonempty open set `U`,
  there is a smooth law on a connected open subset of `U` which is not constant.
* `Family.exists_lieRank_eq_finrank_of_noLaw`: given `FrobeniusHyp`, if every `C²` law on a
  connected open set is constant, then `K(θ) = D` for some `θ`.
* `AnalyticStatement.NoLawScalar wb σ`: the conclusion of Theorem `an-main` for scalar input and
  output (all depths, all widths).
* `AnalyticStatement.noLawScalar_of_fullRankScalar` (no hypothesis) and
  `AnalyticStatement.fullRankScalar_of_noLawScalar` (given `FrobeniusLayered`).
* The classes of `AnalyticCases.lean` whose proof in the paper ends with a law, in the form
  about laws (`polyExpNoLaw`, `polyBiasedNoLaw`, `polyTwoPowersNoLaw`, `onePowerNoLaw`;
  statements only), and the rank statements derived from them given `FrobeniusLayered`.
-/
import ConservationLaws.NoLaw
import ConservationLaws.AnalyticCases
import Mathlib.Analysis.Analytic.Polynomial

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ConservationLaws

open scoped RealInnerProductSpace Gradient Topology ContDiff Classical
open Set Module

namespace Family

variable {E X ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The theorem of Frobenius, as a hypothesis on a family** ("Rank conventions" in the proof
of Theorem `an-main`). If the fields `X^i_x` are smooth and `K(θ) < D` for all `θ` in a nonempty
open set `U`, then there are a connected open set `U' ⊆ U` and a smooth function `H` on `U'`
with `⟨∇H, X^i_x⟩ = 0` on `U'` which is not constant.

(Proved in `Frobenius.lean`, `Family.frobeniusHyp`: at a point of `U` where `K` is maximal on
`U`, `K` is locally constant by lower semicontinuity (`isOpen_setOf_le_lieRank`); the spaces
`ev_θ 𝔏` form a smooth involutive distribution of rank `K < D` near this point, which has
a smooth first integral with nonzero differential near the point.) -/
def FrobeniusHyp (F : Family E X ι) : Prop :=
  (∀ x i, ContDiff ℝ ∞ fun θ => F.field θ x i) →
    ∀ U : Set E, IsOpen U → U.Nonempty → (∀ θ ∈ U, F.lieRank θ < finrank ℝ E) →
      ∃ U' : Set E, U' ⊆ U ∧ IsOpen U' ∧ IsPreconnected U' ∧ ∃ H : E → ℝ,
        ContDiffOn ℝ ∞ H U' ∧ (∀ θ ∈ U', ∀ x i, ⟪∇ H θ, F.field θ x i⟫ = 0) ∧
          ∃ θ ∈ U', ∃ θ' ∈ U', H θ ≠ H θ'

/-- **No law implies full rank at some parameter, given Frobenius** ("Rank conventions").
If the fields are smooth and every `C²` function on a connected open set whose gradient is
orthogonal to the fields is constant, then `K(θ) = D` for some `θ`. -/
theorem exists_lieRank_eq_finrank_of_noLaw {F : Family E X ι} (hfrob : F.FrobeniusHyp)
    (hF : ∀ x i, ContDiff ℝ ∞ fun θ => F.field θ x i)
    (hno : ∀ U : Set E, IsOpen U → IsPreconnected U → ∀ H : E → ℝ, ContDiffOn ℝ 2 H U →
      (∀ θ ∈ U, ∀ x i, ⟪∇ H θ, F.field θ x i⟫ = 0) → ∀ θ ∈ U, ∀ θ' ∈ U, H θ = H θ') :
    ∃ θ, F.lieRank θ = finrank ℝ E := by
  by_contra hne
  push Not at hne
  have hlt : ∀ θ ∈ (univ : Set E), F.lieRank θ < finrank ℝ E := fun θ _ =>
    lt_of_le_of_ne (Submodule.finrank_le _) (hne θ)
  obtain ⟨U', -, hU', hc, H, hH, horth, θ, hθ, θ', hθ', hne'⟩ :=
    hfrob hF univ isOpen_univ ⟨0, mem_univ _⟩ hlt
  exact hne' (hno U' hU' hc H (hH.of_le (by norm_num)) horth θ hθ θ' hθ')

end Family

namespace AnalyticStatement

/-- **The conclusion of Theorem `an-main` for scalar input and output**: for all depths and all
widths with `d_0 = d_h = 1`, every `C²` function on a connected open set of parameters whose
gradient is orthogonal to the fields of the network is constant. (`C¹` in the paper.) -/
def NoLawScalar (wb : Prop) (σ : ℝ → ℝ) : Prop :=
  ∀ (h : ℕ) (d : Fin (h + 1) → ℕ), 2 ≤ h → (∀ ℓ, 0 < d ℓ) → d 0 = 1 → d (Fin.last h) = 1 →
    ∀ U : Set (layered d wb).Param, IsOpen U → IsPreconnected U →
      ∀ H : (layered d wb).Param → ℝ, ContDiffOn ℝ 2 H U →
        (∀ θ ∈ U, ∀ x o, ⟪∇ H θ, ((layered d wb).family σ ∅).field θ x o⟫ = 0) →
          ∀ θ ∈ U, ∀ θ' ∈ U, H θ = H θ'

/-- The hypothesis `Family.FrobeniusHyp` for all layered networks with activation `σ`. -/
def FrobeniusLayered (wb : Prop) (σ : ℝ → ℝ) : Prop :=
  ∀ (h : ℕ) (d : Fin (h + 1) → ℕ), ((layered d wb).family σ ∅).FrobeniusHyp

/-- Full Lie rank at one parameter excludes laws ("Rank conventions"; no Frobenius). -/
theorem noLawScalar_of_fullRankScalar {wb : Prop} {σ : ℝ → ℝ}
    (hσ : AnalyticOnNhd ℝ σ univ) (hfull : FullRankScalar wb σ) : NoLawScalar wb σ := by
  intro h d hh hd hd0 hdl U hU hconn H hH horth θ hθ θ' hθ'
  obtain ⟨θ₀, h0⟩ := hfull h d hh hd hd0 hdl
  exact (layered d wb).eq_of_lieRank_eq_finrank hσ h0 hU hconn hH horth hθ hθ'

/-- **No law implies full Lie rank at some parameter, given Frobenius** ("Rank conventions"). -/
theorem fullRankScalar_of_noLawScalar {wb : Prop} {σ : ℝ → ℝ}
    (hσ : AnalyticOnNhd ℝ σ univ) (hfrob : FrobeniusLayered wb σ) (hno : NoLawScalar wb σ) :
    FullRankScalar wb σ := by
  intro h d hh hd hd0 hdl
  exact Family.exists_lieRank_eq_finrank_of_noLaw (hfrob h d)
    (fun x o => (layered d wb).contDiff_field hσ x o) (hno h d hh hd hd0 hdl)

/-- Given Frobenius, the two forms of the statement for scalar networks are equivalent. -/
theorem fullRankScalar_iff_noLawScalar {wb : Prop} {σ : ℝ → ℝ}
    (hσ : AnalyticOnNhd ℝ σ univ) (hfrob : FrobeniusLayered wb σ) :
    FullRankScalar wb σ ↔ NoLawScalar wb σ :=
  ⟨noLawScalar_of_fullRankScalar hσ, fullRankScalar_of_noLawScalar hσ hfrob⟩

theorem IsPoly.analyticOnNhd {σ : ℝ → ℝ} (h : IsPoly σ) : AnalyticOnNhd ℝ σ univ := by
  obtain ⟨P, rfl⟩ := h
  have h : AnalyticOnNhd ℝ (fun z : ℝ => Polynomial.aeval z P) univ :=
    (analyticOnNhd_id (𝕜 := ℝ) (E := ℝ) (s := univ)).aeval_polynomial P
  simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using h

theorem IsPolyExp.analyticOnNhd {σ : ℝ → ℝ} (h : IsPolyExp σ) : AnalyticOnNhd ℝ σ univ := by
  obtain ⟨P, a, μ, -, -, -, rfl⟩ := h
  have hP : AnalyticOnNhd ℝ (fun z : ℝ => P.eval z) univ := IsPoly.analyticOnNhd ⟨P, rfl⟩
  intro z _
  exact (hP z (mem_univ z)).add
    (analyticAt_const.mul ((analyticAt_const.mul analyticAt_id).rexp))

/-! ### The classes whose proof in the paper ends with a law -/

/-- Section `an-retained`, "A polynomial plus an exponential with biases", in the form in which
the paper proves it: every law is constant. Proved in `PolyExp/Law.lean`
(`PolyExp.polyExpNoLaw_holds`). -/
def polyExpNoLaw : Prop := ∀ σ : ℝ → ℝ, IsPolyExp σ → NoLawScalar True σ

/-- Sections `an-fast`, `an-bias` (Lemmas `an-quad`, `an-primitive`): polynomial activations
with biases, in the form about laws. Statement only. -/
def polyBiasedNoLaw : Prop :=
  ∀ σ : ℝ → ℝ, IsPoly σ → (¬ ∃ c : ℝ, σ = fun _ => c) →
    (¬ ∃ p q r : ℝ, PropertyH σ p q r) → NoLawScalar True σ

/-- Section `an-fast`: polynomial activations with two distinct positive powers, without
biases, in the form about laws. Statement only. -/
def polyTwoPowersNoLaw : Prop :=
  ∀ P : Polynomial ℝ, TwoPowers P → NoLawScalar False fun z => P.eval z

/-- Section `an-onepower`: `σ = a z^n + c`, `ac ≠ 0`, `n ≥ 2`, without biases, in the form
about laws. Statement only. -/
def onePowerNoLaw : Prop :=
  ∀ (a c : ℝ) (n : ℕ), a ≠ 0 → c ≠ 0 → 2 ≤ n → NoLawScalar False fun z => a * z ^ n + c

/-- `polyExpBiased` from its form about laws, given Frobenius (`an-retained`). -/
theorem polyExpBiased_of_noLaw (hfrob : ∀ σ : ℝ → ℝ, IsPolyExp σ → FrobeniusLayered True σ)
    (h : polyExpNoLaw) : polyExpBiased :=
  fun σ hσ => fullRankScalar_of_noLawScalar hσ.analyticOnNhd (hfrob σ hσ) (h σ hσ)

/-- `polyBiased` from its form about laws, given Frobenius. -/
theorem polyBiased_of_noLaw (hfrob : ∀ σ : ℝ → ℝ, IsPoly σ → FrobeniusLayered True σ)
    (h : polyBiasedNoLaw) : polyBiased :=
  fun σ hσ hc hH => fullRankScalar_of_noLawScalar hσ.analyticOnNhd (hfrob σ hσ) (h σ hσ hc hH)

/-- `polyTwoPowers` from its form about laws, given Frobenius. -/
theorem polyTwoPowers_of_noLaw (hfrob : ∀ σ : ℝ → ℝ, IsPoly σ → FrobeniusLayered False σ)
    (h : polyTwoPowersNoLaw) : polyTwoPowers :=
  fun P hP => fullRankScalar_of_noLawScalar (IsPoly.analyticOnNhd ⟨P, rfl⟩) (hfrob _ ⟨P, rfl⟩)
    (h P hP)

/-- `onePower` from its form about laws, given Frobenius. -/
theorem onePower_of_noLaw (hfrob : ∀ σ : ℝ → ℝ, IsPoly σ → FrobeniusLayered False σ)
    (h : onePowerNoLaw) : onePower := by
  intro a c n ha hc hn
  have hp : IsPoly fun z : ℝ => a * z ^ n + c :=
    ⟨Polynomial.C a * Polynomial.X ^ n + Polynomial.C c, by funext z; simp⟩
  exact fullRankScalar_of_noLawScalar hp.analyticOnNhd (hfrob _ hp) (h a c n ha hc hn)

end AnalyticStatement

end ConservationLaws
