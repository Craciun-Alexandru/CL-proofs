/-
Conservation laws of class `C¹`: the remaining statements about laws which were stated for
`C²` laws only.

Paper: the laws are `C¹` (Section `subsec:setting`; Appendix A, "Counting laws"; Section
`sec:brackets`). The orthogonality of the gradient of a `C¹` law to the whole Lie algebra is
`Family.LieGen.inner_gradient_eq_zero_of_contDiffOn_one` (`LawCount.lean`); the no-law theorems
for `C¹` laws of `NoLaw.lean` and `AnalyticProved.lean` are in `NoLawC1.lean`. This file adds the
`C¹` versions of the remaining statements:

* `ChainExample.noLaw_one`: the chain `(1,1,1,1)` with `σ(z) = z/√(1+z²)` has no nonconstant
  `C¹` law (C² version `ChainExample.noLaw`);
* `Family.exists_lieRank_eq_finrank_of_noLaw_one`, `Family.exists_lieRank_eq_finrank_of_noLaw_one'`:
  "no `C¹` law ⟹ full rank somewhere" (these follow from the `C²` forms, whose hypothesis is
  weaker; stated for completeness);
* `AnalyticStatement.NoLawScalarOne`: the form about `C¹` laws of the conclusion of Theorem
  `an-main` for scalar networks (C² version `NoLawScalar`), with
  `noLawScalarOne_of_fullRankScalar`, `fullRankScalar_iff_noLawScalarOne` and
  `noLawScalar_iff_noLawScalarOne` (for analytic `σ` the `C²` and the `C¹` forms are
  equivalent);
* `AnalyticStatement.polyExpNoLawOne` (proved: `polyExpNoLawOne_holds`), `polyBiasedNoLawOne`,
  `polyTwoPowersNoLawOne`, `onePowerNoLawOne`, each equivalent to its `C²` form.
-/
import ConservationLaws.NoLawC1
import ConservationLaws.Frobenius
import ConservationLaws.ChainExample
import ConservationLaws.PolyExp.Law

namespace ConservationLaws

open scoped RealInnerProductSpace Gradient Topology ContDiff Classical
open Set Module

namespace ChainExample

/-- **The chain `(1,1,1,1)` with `σ(z) = z/√(1+z²)` has no nonconstant `C¹` conservation
law**: every `C¹` function on a connected open set of parameters whose gradient is orthogonal to
all `∇_θ f_θ(x)` is constant. -/
theorem noLaw_one {U : Set CP} (hU : IsOpen U) (hconn : IsPreconnected U) {H : CP → ℝ}
    (hH : ContDiffOn ℝ 1 H U)
    (horth : ∀ θ ∈ U, ∀ x o, ⟪∇ H θ, (CG.family sig ∅).field θ x o⟫ = 0) {θ θ' : CP}
    (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' :=
  CG.eq_of_lieRank_eq_finrank_one analytic_sig lieRank_θ1 hU hconn hH horth hθ hθ'

end ChainExample

namespace Family

variable {E X ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **No `C¹` law implies full rank at some parameter, given Frobenius** ("Rank conventions"). -/
theorem exists_lieRank_eq_finrank_of_noLaw_one {F : Family E X ι} (hfrob : F.FrobeniusHyp)
    (hF : ∀ x i, ContDiff ℝ ∞ fun θ => F.field θ x i)
    (hno : ∀ U : Set E, IsOpen U → IsPreconnected U → ∀ H : E → ℝ, ContDiffOn ℝ 1 H U →
      (∀ θ ∈ U, ∀ x i, ⟪∇ H θ, F.field θ x i⟫ = 0) → ∀ θ ∈ U, ∀ θ' ∈ U, H θ = H θ') :
    ∃ θ, F.lieRank θ = finrank ℝ E :=
  exists_lieRank_eq_finrank_of_noLaw hfrob hF fun U hU hc H hH =>
    hno U hU hc H (hH.of_le (by norm_num))

/-- **No `C¹` law implies full rank at some parameter** ("Rank conventions"), without
hypothesis. -/
theorem exists_lieRank_eq_finrank_of_noLaw_one' {F : Family E X ι}
    (hF : ∀ x i, ContDiff ℝ ∞ fun θ => F.field θ x i)
    (hno : ∀ U : Set E, IsOpen U → IsPreconnected U → ∀ H : E → ℝ, ContDiffOn ℝ 1 H U →
      (∀ θ ∈ U, ∀ x i, ⟪∇ H θ, F.field θ x i⟫ = 0) → ∀ θ ∈ U, ∀ θ' ∈ U, H θ = H θ') :
    ∃ θ, F.lieRank θ = finrank ℝ E :=
  exists_lieRank_eq_finrank_of_noLaw_one F.frobeniusHyp hF hno

end Family

namespace AnalyticStatement

/-- **The conclusion of Theorem `an-main` for scalar input and output, for `C¹` laws** (as in
the paper): for all depths and all widths with `d_0 = d_h = 1`, every `C¹` function on a
connected open set of parameters whose gradient is orthogonal to the fields of the network is
constant. -/
def NoLawScalarOne (wb : Prop) (σ : ℝ → ℝ) : Prop :=
  ∀ (h : ℕ) (d : Fin (h + 1) → ℕ), 2 ≤ h → (∀ ℓ, 0 < d ℓ) → d 0 = 1 → d (Fin.last h) = 1 →
    ∀ U : Set (layered d wb).Param, IsOpen U → IsPreconnected U →
      ∀ H : (layered d wb).Param → ℝ, ContDiffOn ℝ 1 H U →
        (∀ θ ∈ U, ∀ x o, ⟪∇ H θ, ((layered d wb).family σ ∅).field θ x o⟫ = 0) →
          ∀ θ ∈ U, ∀ θ' ∈ U, H θ = H θ'

/-- The form about `C¹` laws implies the form about `C²` laws. -/
theorem noLawScalar_of_noLawScalarOne {wb : Prop} {σ : ℝ → ℝ} (h : NoLawScalarOne wb σ) :
    NoLawScalar wb σ :=
  fun h' d hh hd hd0 hdl U hU hconn H hH =>
    h h' d hh hd hd0 hdl U hU hconn H (hH.of_le (by norm_num))

/-- Full Lie rank at one parameter excludes `C¹` laws ("Rank conventions"; no Frobenius). -/
theorem noLawScalarOne_of_fullRankScalar {wb : Prop} {σ : ℝ → ℝ}
    (hσ : AnalyticOnNhd ℝ σ univ) (hfull : FullRankScalar wb σ) : NoLawScalarOne wb σ := by
  intro h d hh hd hd0 hdl U hU hconn H hH horth θ hθ θ' hθ'
  obtain ⟨θ₀, h0⟩ := hfull h d hh hd hd0 hdl
  exact (layered d wb).eq_of_lieRank_eq_finrank_one hσ h0 hU hconn hH horth hθ hθ'

/-- **The two forms of Theorem `an-main` for scalar networks are equivalent, for `C¹` laws**
("Rank conventions"): full Lie rank at some parameter iff every `C¹` law is constant. -/
theorem fullRankScalar_iff_noLawScalarOne {wb : Prop} {σ : ℝ → ℝ}
    (hσ : AnalyticOnNhd ℝ σ univ) : FullRankScalar wb σ ↔ NoLawScalarOne wb σ :=
  ⟨noLawScalarOne_of_fullRankScalar hσ, fun h =>
    (fullRankScalar_iff_noLawScalar' hσ).mpr (noLawScalar_of_noLawScalarOne h)⟩

/-- For analytic `σ`, "every `C²` law is constant" and "every `C¹` law is constant" are
equivalent. -/
theorem noLawScalar_iff_noLawScalarOne {wb : Prop} {σ : ℝ → ℝ}
    (hσ : AnalyticOnNhd ℝ σ univ) : NoLawScalar wb σ ↔ NoLawScalarOne wb σ :=
  (fullRankScalar_iff_noLawScalar' hσ).symm.trans (fullRankScalar_iff_noLawScalarOne hσ)

/-- Section `an-retained`, "A polynomial plus an exponential with biases", in the form about
`C¹` laws. -/
def polyExpNoLawOne : Prop := ∀ σ : ℝ → ℝ, IsPolyExp σ → NoLawScalarOne True σ

/-- **Section `an-retained`, a polynomial plus an exponential with biases**: every `C¹` law on
a connected open set is constant. -/
theorem polyExpNoLawOne_holds : polyExpNoLawOne := fun σ hσ =>
  (noLawScalar_iff_noLawScalarOne hσ.analyticOnNhd).mp (PolyExp.polyExpNoLaw_holds σ hσ)

/-- Sections `an-fast`, `an-bias`: polynomial activations with biases, in the form about `C¹`
laws. Statement only. -/
def polyBiasedNoLawOne : Prop :=
  ∀ σ : ℝ → ℝ, IsPoly σ → (¬ ∃ c : ℝ, σ = fun _ => c) →
    (¬ ∃ p q r : ℝ, PropertyH σ p q r) → NoLawScalarOne True σ

/-- Section `an-fast`: two distinct positive powers, without biases, in the form about `C¹`
laws. Statement only. -/
def polyTwoPowersNoLawOne : Prop :=
  ∀ P : Polynomial ℝ, TwoPowers P → NoLawScalarOne False fun z => P.eval z

/-- Section `an-onepower`: `σ = a z^n + c`, `ac ≠ 0`, `n ≥ 2`, without biases, in the form
about `C¹` laws. Statement only. -/
def onePowerNoLawOne : Prop :=
  ∀ (a c : ℝ) (n : ℕ), a ≠ 0 → c ≠ 0 → 2 ≤ n → NoLawScalarOne False fun z => a * z ^ n + c

theorem polyBiasedNoLaw_iff_one : polyBiasedNoLaw ↔ polyBiasedNoLawOne :=
  forall₂_congr fun _ hσ => forall₂_congr fun _ _ =>
    noLawScalar_iff_noLawScalarOne hσ.analyticOnNhd

theorem polyTwoPowersNoLaw_iff_one : polyTwoPowersNoLaw ↔ polyTwoPowersNoLawOne :=
  forall₂_congr fun P _ => noLawScalar_iff_noLawScalarOne (IsPoly.analyticOnNhd ⟨P, rfl⟩)

theorem onePowerNoLaw_iff_one : onePowerNoLaw ↔ onePowerNoLawOne := by
  refine forall₂_congr fun a c => forall_congr' fun n => ?_
  refine forall₃_congr fun _ _ _ => noLawScalar_iff_noLawScalarOne ?_
  exact IsPoly.analyticOnNhd
    ⟨Polynomial.C a * Polynomial.X ^ n + Polynomial.C c, by funext z; simp⟩

end AnalyticStatement

end ConservationLaws
