/-
The induction and the case analysis of the proof of Theorem `app-thm:nonpoly`
(sections/appendix/c-no-laws.tex, proof of the theorem).

"By Theorem `app-thm:kernel` (a), (d) it remains to consider the case that `σ` is not rational
and that `1, σ, σ'` are linearly dependent over `ℝ(z)`." Then `σ'` is rational, or
`(na-eq:R)` holds; in the second case `R ∈ 𝒯` or not.

* `StepAt wb σ`: the induction step, from the layers `1, …, m + 1` to the layer `m + 2`.
* `noLawScalarOne_of_stepAt`: the induction ("We use induction on the depth"), with the base
  case `noLawAt_one`.
* `stepAt_ratDeriv`: the case that `σ'` is rational.
* `RInT wb A`: `R = -P₂/P₁ ∈ 𝒯`, with `𝒯 = span{1, z}` with biases and `𝒯 = span{z}` without.
* `NotExactBelow wb σ A`: `R` is not exact at any layer below a layer where the induction
  hypothesis holds; `stepAt_of_notExactBelow` is the step in this case.
* `fullRankScalar_unified`, `noLaw_withBiases_nonPoly_of_steps`,
  `noLaw_withoutBiases_nonPoly_of_steps`: the theorem, given the step for `R ∈ 𝒯` and the
  non-exactness of `R ∉ 𝒯` as explicit hypotheses (the cases "`R ∈ 𝒯`" and "`R ∉ 𝒯` with
  biases / without biases" of the proof). The rational case and the case that `1, σ, σ'` are
  independent use the kernel (Theorem `app-thm:kernel` (a), (d)).
-/
import ConservationLaws.NonPoly.Step
import ConservationLaws.Kernel.Rational
import ConservationLaws.Kernel.Analytic
import ConservationLaws.Dilation.RatDerivClass
import ConservationLaws.Dilation.RatRelClass
import ConservationLaws.Algebraic.Data
import ConservationLaws.Complete

namespace ConservationLaws

namespace NonPoly

open scoped RealInnerProductSpace Gradient Topology ContDiff Classical
open Set Module Filter Polynomial _root_.ConservationLaws.Dilation AnalyticStatement

/-! ### The induction -/

/-- **The induction step**: if the scalar networks ending at the neurons of the layers
`1, …, m + 1` have only constant laws, so do those ending at the neurons of the layer
`m + 2`. -/
def StepAt (wb : Prop) (σ : ℝ → ℝ) : Prop :=
  ∀ (h : ℕ) (d : Fin (h + 1) → ℕ), (∀ ℓ, 0 < d ℓ) → d 0 = 1 →
    ∀ (m : ℕ) (hm : m + 1 + 1 < h + 1),
      (∀ v : LayeredVertex d, 0 < v.1.val → v.1.val ≤ m + 1 → NoLawAt wb σ v) →
        ∀ j, NoLawAt wb σ (⟨⟨m + 1 + 1, hm⟩, j⟩ : LayeredVertex d)

/-- **The induction on the depth.** -/
theorem noLawAt_of_stepAt {wb : Prop} {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ)
    (hs : StepAt wb σ) {h : ℕ} {d : Fin (h + 1) → ℕ} (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) :
    ∀ v : LayeredVertex d, 0 < v.1.val → NoLawAt wb σ v := by
  suffices H : ∀ n, ∀ v : LayeredVertex d, v.1.val = n → 0 < n → NoLawAt wb σ v from
    fun v hv => H _ v rfl hv
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro v hv hn
    obtain ⟨⟨k, hk⟩, jv⟩ := v
    simp only at hv
    subst hv
    match k, hk, jv, ih with
    | 0, _, _, _ => exact absurd hn (lt_irrefl 0)
    | 1, hk, jv, _ => exact noLawAt_one hσ hd hd0 hk jv
    | m + 1 + 1, hk, jv, ih =>
      exact hs h d hd hd0 m hk (fun w hw0 hwle => ih w.1.val (by omega) w rfl hw0) jv

/-- From the induction step to Theorem `app-thm:nonpoly` for scalar networks. -/
theorem noLawScalarOne_of_stepAt {wb : Prop} {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ)
    (hs : StepAt wb σ) : NoLawScalarOne wb σ :=
  noLawScalarOne_of_noLawAt wb σ fun h d hh hd hd0 _ =>
    noLawAt_of_stepAt hσ hs hd hd0 _ (by simp only [Fin.val_last]; omega)

/-! ### The cases of the step -/

/-- **The case that `σ'` is rational**, for `σ` not rational. -/
theorem stepAt_ratDeriv {wb : Prop} {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hc : ¬ ∃ c, ∀ z, σ z = c) (hnr : ¬ IsRat σ) (hrd : RatDeriv σ) : StepAt wb σ := by
  obtain ⟨D⟩ := ratDerivData_of hσ hnr hrd
  intro h d hd hd0 m hm hlaw j
  exact noLawAt_succ_ratDeriv (by omega) hm j hσ hc (Alg.indep2_of_not_isRat hσ hnr) D.hQ D.hd hd
    hd0 fun l => hlaw _ (by simp) le_rfl

/-- **`R` is not exact below the induction hypothesis**: for every architecture and every
layer `m + 1` such that the scalar networks ending at the layers `1, …, m + 1` have only
constant laws, `R = -P₂/P₁` is not exact at the neurons of the layer `m + 1`. -/
def NotExactBelow (wb : Prop) {σ : ℝ → ℝ} (A : RelData σ) : Prop :=
  ∀ (h : ℕ) (d : Fin (h + 1) → ℕ), (∀ ℓ, 0 < d ℓ) → d 0 = 1 → ∀ (m : ℕ) (hm1 : m + 1 < h + 1),
    (∀ v : LayeredVertex d, 0 < v.1.val → v.1.val ≤ m + 1 → NoLawAt wb σ v) →
      ∀ l, ¬ ExactCl wb σ (⟨⟨m + 1, hm1⟩, l⟩ : LayeredVertex d) A.P1 (-A.P2)

/-- **The case that `R` is not exact.** -/
theorem stepAt_of_notExactBelow {wb : Prop} {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hc : ¬ ∃ c, ∀ z, σ z = c) (A : RelData σ) (hN : NotExactBelow wb A) : StepAt wb σ := by
  intro h d hd hd0 m hm hlaw j
  have hm1 : m + 1 < h + 1 := by omega
  exact noLawAt_succ_of_not_exact hm1 hm j hσ hc A hd hd0 (fun l => hlaw _ (by simp) le_rfl)
    (hN h d hd hd0 m hm1 hlaw)

/-- **`R = -P₂/P₁ ∈ 𝒯`**: `R = -(a z + b)`, with `b = 0` without biases. -/
def RInT (wb : Prop) {σ : ℝ → ℝ} (A : RelData σ) : Prop :=
  ∃ a b : ℝ, (¬ wb → b = 0) ∧ A.P2 = (C a * X + C b) * A.P1

/-- A relation `P₂ σ' + P₁ σ + P₀ = 0` with `P₁ ≠ 0`, for `σ` not rational, has `P₂ ≠ 0`. -/
theorem relData_of_ratRel {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ) (hnr : ¬ IsRat σ)
    {P : Fin 3 → ℝ[X]} (hP1 : P 1 ≠ 0) (hrel : Rel3 σ P) :
    ∃ A : RelData σ, A.P0 = P 0 ∧ A.P1 = P 1 ∧ A.P2 = P 2 := by
  have hglob := rel3_global hσ hrel
  have hind := Alg.indep2_of_not_isRat hσ hnr
  have hP2 : P 2 ≠ 0 := by
    intro h2
    have h0 := hind ![P 0, P 1] (Eventually.of_forall fun z => by
      have := hglob z
      rw [h2, eval_zero, zero_mul, zero_add] at this
      simp only [Fin.sum_univ_two, f2, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
      linarith)
    exact hP1 (by simpa using congrFun h0 1)
  exact ⟨⟨P 0, P 1, P 2, hglob, hP1, hP2, hind⟩, rfl, rfl, rfl⟩

/-! ### The theorem -/

/-- Full rank from a parameter with trivial kernel. -/
theorem fullRankScalar_of_kernel {wb : Prop} {σ : ℝ → ℝ}
    (hk : ∀ (h : ℕ) (d : Fin (h + 1) → ℕ), 2 ≤ h → (∀ ℓ, 0 < d ℓ) →
      ∃ θ : (layered d wb).Param, ((layered d wb).family σ ∅).kernel θ = ⊥) :
    FullRankScalar wb σ := by
  intro h d hh hd _ _
  obtain ⟨θ, hθ⟩ := hk h d hh hd
  refine ⟨θ, le_antisymm (Submodule.finrank_le _) ?_⟩
  have := (layered d wb).finrank_le_lieRank_add_kernel σ θ
  rwa [hθ, finrank_bot, add_zero] at this

/-- **Theorem `app-thm:nonpoly` for scalar networks**, given the step for `R ∈ 𝒯` and the
non-exactness of `R ∉ 𝒯`. -/
theorem fullRankScalar_unified (wb : Prop) {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hP : ¬ IsPoly σ) (hT : ∀ A : RelData σ, RInT wb A → StepAt wb σ)
    (hN : ∀ A : RelData σ, ¬ RInT wb A → NotExactBelow wb A) : FullRankScalar wb σ := by
  have hc : ¬ ∃ c, ∀ z, σ z = c := by
    rintro ⟨c, hc⟩
    exact hP ⟨C c, funext fun z => by simp [hc z]⟩
  by_cases hr : IsRat σ
  · exact fullRankScalar_of_kernel fun h d hh hd =>
      layered.exists_kernel_eq_bot_rat hr hP wb d hd (by omega)
  by_cases hi : Indep3 σ
  · exact fullRankScalar_of_kernel fun h d _ _ =>
      Graph.exists_kernel_eq_bot_of_indep3 (G := layered d wb) hσ hi
  have hσd : Differentiable ℝ σ := fun z => (hσ z (mem_univ _)).differentiableAt
  refine (fullRankScalar_iff_noLawScalarOne hσ).mpr (noLawScalarOne_of_stepAt hσd ?_)
  rcases (not_indep3_iff σ).mp hi with hrd | ⟨P, hP1, hrel⟩
  · exact stepAt_ratDeriv hσ hc hr hrd
  · obtain ⟨A, -, -, -⟩ := relData_of_ratRel hσ hr hP1 hrel
    by_cases hA : RInT wb A
    · exact hT A hA
    · exact stepAt_of_notExactBelow hσ hc A (hN A hA)

variable {h : ℕ}

/-- **Theorem `app-thm:nonpoly` with biases, in the form about `C¹` laws**, given the step for
`R ∈ 𝒯` and the non-exactness of `R ∉ 𝒯` as explicit hypotheses. -/
theorem noLaw_withBiases_nonPoly_of_steps {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hP : ¬ IsPoly σ) (hT : ∀ A : RelData σ, RInT True A → StepAt True σ)
    (hN : ∀ A : RelData σ, ¬ RInT True A → NotExactBelow True A)
    (d : Fin (h + 1) → ℕ) (hh : 2 ≤ h) (hd : ∀ ℓ, 0 < d ℓ) {U : Set (layered d True).Param}
    (hU : IsOpen U) (hconn : IsPreconnected U) {H : (layered d True).Param → ℝ}
    (hH1 : ContDiffOn ℝ 1 H U)
    (horth : ∀ θ ∈ U, ∀ x o, ⟪∇ H θ, ((layered d True).family σ ∅).field θ x o⟫ = 0)
    {θ θ' : (layered d True).Param} (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' :=
  noLaw_of_fullRankScalar_one True hσ (fullRankScalar_unified True hσ hP hT hN) d hh hd hU
    hconn hH1 horth hθ hθ'

/-- **Theorem `app-thm:nonpoly` without biases, in the form about `C¹` laws**, given the step
for `R ∈ 𝒯` and the non-exactness of `R ∉ 𝒯` as explicit hypotheses. -/
theorem noLaw_withoutBiases_nonPoly_of_steps {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hP : ¬ IsPoly σ) (hT : ∀ A : RelData σ, RInT False A → StepAt False σ)
    (hN : ∀ A : RelData σ, ¬ RInT False A → NotExactBelow False A)
    (d : Fin (h + 1) → ℕ) (hh : 2 ≤ h) (hd : ∀ ℓ, 0 < d ℓ) {U : Set (layered d False).Param}
    (hU : IsOpen U) (hconn : IsPreconnected U) {H : (layered d False).Param → ℝ}
    (hH1 : ContDiffOn ℝ 1 H U)
    (horth : ∀ θ ∈ U, ∀ x o, ⟪∇ H θ, ((layered d False).family σ ∅).field θ x o⟫ = 0)
    {θ θ' : (layered d False).Param} (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' :=
  noLaw_of_fullRankScalar_one False hσ (fullRankScalar_unified False hσ hP hT hN) d hh hd hU
    hconn hH1 horth hθ hθ'

end NonPoly

end ConservationLaws
