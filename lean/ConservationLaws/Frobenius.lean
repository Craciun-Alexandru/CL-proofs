/-
**The theorem of Frobenius for the Lie algebra of a family**: the hypothesis
`Family.FrobeniusHyp` holds for every family.

Paper: paragraph "Rank conventions" of `sections/appendix/c2-analytic.tex`: "At locally
constant Lie rank Frobenius gives smooth local first integrals of the complementary dimension."

Proof: at a point `θ₀` of `U` where `K` is maximal on `U`, `K` is locally constant (lower
semicontinuity, `isOpen_setOf_le_lieRank`). Elements `Z_1, …, Z_r` of the Lie algebra whose values
at `θ₀` form a basis of `ev_{θ₀} 𝔏` stay independent near `θ₀`, hence span `ev_θ 𝔏` there; their
brackets lie in `𝔏`, so the frame is involutive. The theorem of Frobenius for an involutive frame
(`Frobenius.exists_firstIntegral_of_involutive`, `ForMathlib/Frobenius/Frame.lean`) gives a smooth
`H` near `θ₀` annihilated by the `Z_i`, hence by `ev_θ 𝔏 ∋ X^i_x(θ)`, with `DH(θ₀) ≠ 0`.
-/
import ConservationLaws.FrobeniusHyp
import ConservationLaws.ForMathlib.Frobenius.Frame

set_option linter.unusedSectionVars false

namespace ConservationLaws

open scoped RealInnerProductSpace Gradient Topology ContDiff
open Set Filter Module VectorField

namespace Family

variable {E X ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The theorem of Frobenius, as needed for the families** ("Rank conventions" in the proof
of Theorem `an-main`): the hypothesis `Family.FrobeniusHyp` holds for every family. -/
theorem frobeniusHyp (F : Family E X ι) : F.FrobeniusHyp := by
  intro hF U hU hUne hlt
  classical
  -- a point of `U` where `K` is maximal on `U`
  have hbdd : BddAbove (F.lieRank '' U) :=
    ⟨finrank ℝ E, by rintro _ ⟨θ, -, rfl⟩; exact Submodule.finrank_le _⟩
  obtain ⟨θ₀, hθ₀U, hθ₀max⟩ : ∃ θ₀ ∈ U, ∀ θ ∈ U, F.lieRank θ ≤ F.lieRank θ₀ := by
    obtain ⟨θ₀, hθ₀, hθ₀eq⟩ := Nat.sSup_mem (hUne.image _) hbdd
    exact ⟨θ₀, hθ₀, fun θ hθ => hθ₀eq ▸ le_csSup hbdd ⟨θ, hθ, rfl⟩⟩
  -- Lie elements whose values at `θ₀` form a basis of `ev_{θ₀} 𝔏`
  obtain ⟨b, hbsub, hbspan, hbli⟩ :=
    exists_linearIndependent ℝ {w | ∃ Y, F.LieGen Y ∧ Y θ₀ = w}
  have hfin : b.Finite := hbli.setFinite
  have : Fintype b := hfin.fintype
  choose Z hZ hZw using fun w : b => hbsub w.2
  have hli0 : LinearIndependent ℝ fun w : b => Z w θ₀ := by
    have : (fun w : b => Z w θ₀) = fun w : b => (w : E) := funext hZw
    rw [this]
    exact hbli
  have hcard : F.lieRank θ₀ = Fintype.card b := by
    unfold lieRank lieEval
    rw [← hbspan]
    have := finrank_span_eq_card hbli
    rwa [Subtype.range_coe] at this
  have hZcd : ∀ w, ContDiff ℝ ∞ (Z w) := fun w => (hZ w).contDiff hF
  -- near `θ₀` the `Z_w` span `ev_θ 𝔏`
  have hcont : ContinuousAt (fun θ => fun w : b => Z w θ) θ₀ :=
    continuousAt_pi.mpr fun w => (hZcd w).continuous.continuousAt
  have hli : ∀ᶠ θ in 𝓝 θ₀, LinearIndependent ℝ fun w : b => Z w θ :=
    hcont.eventually (isOpen_setOfPred_linearIndependent.mem_nhds hli0)
  have hge : ∀ᶠ θ in 𝓝 θ₀, F.lieRank θ₀ ≤ F.lieRank θ :=
    (isOpen_setOf_le_lieRank hF (F.lieRank θ₀)).mem_nhds (show F.lieRank θ₀ ≤ F.lieRank θ₀ from le_rfl)
  have hspan : ∀ᶠ θ in 𝓝 θ₀,
      Submodule.span ℝ (range fun w : b => Z w θ) = F.lieEval θ := by
    filter_upwards [hli, hge, hU.mem_nhds hθ₀U] with θ hθli hθge hθU
    have hle : Submodule.span ℝ (range fun w : b => Z w θ) ≤ F.lieEval θ := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨w, rfl⟩
      exact (hZ w).mem_lieEval θ
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    rw [finrank_span_eq_card hθli]
    have h1 := hθ₀max θ hθU
    unfold lieRank at h1 hθge hcard
    omega
  -- the frame is involutive
  have hinv : ∀ᶠ θ in 𝓝 θ₀, ∀ v w, lieBracket ℝ (Z v) (Z w) θ ∈
      Submodule.span ℝ (range fun u : b => Z u θ) := by
    filter_upwards [hspan] with θ hθ v w
    rw [hθ]
    exact (LieGen.bracket (hZ v) (hZ w)).mem_lieEval θ
  have hcardlt : Fintype.card b < finrank ℝ E := hcard ▸ hlt θ₀ hθ₀U
  obtain ⟨H, hHcd, hHZ, hH0⟩ := Frobenius.exists_firstIntegral_of_involutive
    (n := ⊤) (by simp) hZcd hli0 hinv hcardlt
  -- a ball around `θ₀`
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((show ∀ᶠ θ in 𝓝 θ₀, θ ∈ U from hU.mem_nhds hθ₀U).and (hHcd.and (hHZ.and hspan)))
  refine ⟨Metric.ball θ₀ ε, fun θ hθ => (hball θ hθ).1, Metric.isOpen_ball,
    (convex_ball θ₀ ε).isPreconnected, H, ?_, ?_, ?_⟩
  · exact fun θ hθ => (hball θ hθ).2.1.contDiffWithinAt
  · intro θ hθ x i
    obtain ⟨-, -, hθZ, hθspan⟩ := hball θ hθ
    have hmem : F.field θ x i ∈ F.lieEval θ := (LieGen.field x i).mem_lieEval θ
    rw [← hθspan] at hmem
    have hker : Submodule.span ℝ (range fun w : b => Z w θ) ≤
        LinearMap.ker (fderiv ℝ H θ : E →ₗ[ℝ] ℝ) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨w, rfl⟩
      exact hθZ w
    have h0 : fderiv ℝ H θ (F.field θ x i) = 0 := hker hmem
    rw [← h0]
    exact InnerProductSpace.toDual_symm_apply
  · by_contra hconst
    push Not at hconst
    apply hH0
    have hev : H =ᶠ[𝓝 θ₀] fun _ => H θ₀ := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε)] with θ hθ
      exact hconst θ hθ θ₀ (Metric.mem_ball_self hε)
    exact ((hasFDerivAt_const (H θ₀) θ₀).congr_of_eventuallyEq hev).fderiv

/-- **No law implies full rank at some parameter** ("Rank conventions"), without hypothesis:
if the fields are smooth and every `C²` law on a connected open set is constant, then
`K(θ) = D` for some `θ`. -/
theorem exists_lieRank_eq_finrank_of_noLaw' {F : Family E X ι}
    (hF : ∀ x i, ContDiff ℝ ∞ fun θ => F.field θ x i)
    (hno : ∀ U : Set E, IsOpen U → IsPreconnected U → ∀ H : E → ℝ, ContDiffOn ℝ 2 H U →
      (∀ θ ∈ U, ∀ x i, ⟪∇ H θ, F.field θ x i⟫ = 0) → ∀ θ ∈ U, ∀ θ' ∈ U, H θ = H θ') :
    ∃ θ, F.lieRank θ = finrank ℝ E :=
  exists_lieRank_eq_finrank_of_noLaw F.frobeniusHyp hF hno

end Family

namespace AnalyticStatement

open scoped Classical

/-- The hypothesis `FrobeniusLayered` holds for all layered networks. -/
theorem frobeniusLayered (wb : Prop) (σ : ℝ → ℝ) : FrobeniusLayered wb σ :=
  fun _ d => Family.frobeniusHyp ((layered d wb).family σ ∅)

/-- **The two forms of Theorem `an-main` for scalar networks are equivalent** ("Rank
conventions"): full Lie rank at some parameter iff every law is constant. -/
theorem fullRankScalar_iff_noLawScalar' {wb : Prop} {σ : ℝ → ℝ}
    (hσ : AnalyticOnNhd ℝ σ univ) : FullRankScalar wb σ ↔ NoLawScalar wb σ :=
  fullRankScalar_iff_noLawScalar hσ (frobeniusLayered wb σ)

/-- `polyBiased` from its form about laws (no hypothesis). -/
theorem polyBiased_of_polyBiasedNoLaw (h : polyBiasedNoLaw) : polyBiased :=
  polyBiased_of_noLaw (fun σ _ => frobeniusLayered True σ) h

/-- `polyTwoPowers` from its form about laws (no hypothesis). -/
theorem polyTwoPowers_of_polyTwoPowersNoLaw (h : polyTwoPowersNoLaw) : polyTwoPowers :=
  polyTwoPowers_of_noLaw (fun σ _ => frobeniusLayered False σ) h

/-- `onePower` from its form about laws (no hypothesis). -/
theorem onePower_of_onePowerNoLaw (h : onePowerNoLaw) : onePower :=
  onePower_of_noLaw (fun σ _ => frobeniusLayered False σ) h

end AnalyticStatement

end ConservationLaws
