/-
**Theorem `thm:recurrent`, the direction "no law"**, for the architecture `(d, m, n)` of the
feedforward part.

* With biases: if `σ` is analytic, not affine, and does not have property (H), every `C¹`
  function on a connected open set which satisfies the law equations for `t = 1, 2` is
  constant (`noLaw_withBiases`).
* Without biases: the same if `σ` does not have property (H₀), for every `d ≥ 1`
  (`noLaw_withoutBiases`).

The feedforward network `(d, m, n)` has no nonconstant law in these cases by Theorem
`app-thm:analytic` (`AnalyticStatement.noLaw_withBiases_unified`,
`AnalyticStatement.noLaw_withoutBiases_unified`), and the recurrent network then has none by
steps (ii)-(v) of the proof (`eq_of_onlyConst`).
-/
import ConservationLaws.Recurrent.NoLaw

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Recurrent

open scoped RealInnerProductSpace Gradient Topology Classical
open Set

variable {d : Fin 3 → ℕ}

/-- The first input `⟨0, 0⟩` of the architecture `(d_0, d_1, d_2)`. -/
def inputVertex (hd : ∀ ℓ, 0 < d ℓ) (wb : Prop) : (layered d wb).Input :=
  ⟨⟨0, ⟨0, hd 0⟩⟩, (layered.isInput_iff hd _).mpr rfl⟩

/-- The first output `⟨2, 0⟩` of the architecture `(d_0, d_1, d_2)`. -/
def outputVertex (hd : ∀ ℓ, 0 < d ℓ) (wb : Prop) : (layered d wb).Output :=
  ⟨⟨2, ⟨0, hd 2⟩⟩, (layered.isOutput_iff hd (by norm_num) _).mpr rfl⟩

theorem layer_hidden (hd : ∀ ℓ, 0 < d ℓ) {wb : Prop} (v : (layered d wb).Hidden) :
    v.1.1.val = 1 := by
  have := (layered.isHidden_iff hd v.1).mp v.2
  omega

theorem adj_inputVertex (hd : ∀ ℓ, 0 < d ℓ) (wb : Prop) (v : (layered d wb).Hidden) :
    (layered d wb).adj (inputVertex hd wb : LayeredVertex d) v := by
  show (0 : ℕ) + 1 = v.1.1.val
  rw [layer_hidden hd v]

theorem adj_outputVertex (hd : ∀ ℓ, 0 < d ℓ) (wb : Prop) (v : (layered d wb).Hidden) :
    (layered d wb).adj (v : LayeredVertex d) (outputVertex hd wb) := by
  show v.1.1.val + 1 = 2
  rw [layer_hidden hd v]

/-- **Theorem `thm:recurrent`, no law, with biases.** Let `σ` be real-analytic, not affine,
without property (H), and let the feedforward part `(d_0, d_1, d_2)` have biases. Then every
`C¹` function `H` on a connected open set `Ω` with `⟨∇H(θ), ∇_θ y^o_t⟩ = 0` for `t = 1, 2`, all
input sequences and all outputs is constant on `Ω`. -/
theorem noLaw_withBiases {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hna : ¬ ∃ a b : ℝ, σ = fun z => a * z + b) (hH : ¬ ∃ p q r : ℝ, PropertyH σ p q r)
    (d : Fin 3 → ℕ) (hd : ∀ ℓ, 0 < d ℓ) {Ω : Set (RParam (layered d True))} (hΩ : IsOpen Ω)
    (hconn : IsPreconnected Ω) {H : RParam (layered d True) → ℝ} (hH1 : ContDiffOn ℝ 1 H Ω)
    (horth : ∀ θ ∈ Ω, ∀ t < 2, ∀ xs o,
      ⟪∇ H θ, (family (layered d True) σ).field θ (t, xs) o⟫ = 0)
    {θ θ' : RParam (layered d True)} (hθ : θ ∈ Ω) (hθ' : θ' ∈ Ω) : H θ = H θ' := by
  have hc : ¬ ∃ c : ℝ, σ = fun _ => c := fun ⟨c, hc⟩ => hna ⟨0, c, by rw [hc]; simp⟩
  exact eq_of_onlyConst (layered_outOfHidden hd True) (layered_hiddenOfInput hd True)
    (adj_inputVertex hd True) (adj_outputVertex hd True) hσ hna
    (fun _ hU hc' _ hH1' hor _ hη _ hη' =>
      AnalyticStatement.noLaw_withBiases_unified hσ hc hH d le_rfl hd hU hc' hH1' hor hη hη')
    hΩ hconn hH1 horth hθ hθ'

/-- **Theorem `thm:recurrent`, no law, without biases.** Let `σ` be real-analytic, not affine,
without property (H₀), and let the feedforward part `(d_0, d_1, d_2)` have no biases
(`d_0 ≥ 1`). Then every `C¹` function on a connected open set satisfying the law equations for
`t = 1, 2` is constant. -/
theorem noLaw_withoutBiases {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hna : ¬ ∃ a b : ℝ, σ = fun z => a * z + b) (hH : ¬ ∃ p r : ℝ, PropertyH σ p 0 r)
    (d : Fin 3 → ℕ) (hd : ∀ ℓ, 0 < d ℓ) {Ω : Set (RParam (layered d False))} (hΩ : IsOpen Ω)
    (hconn : IsPreconnected Ω) {H : RParam (layered d False) → ℝ} (hH1 : ContDiffOn ℝ 1 H Ω)
    (horth : ∀ θ ∈ Ω, ∀ t < 2, ∀ xs o,
      ⟪∇ H θ, (family (layered d False) σ).field θ (t, xs) o⟫ = 0)
    {θ θ' : RParam (layered d False)} (hθ : θ ∈ Ω) (hθ' : θ' ∈ Ω) : H θ = H θ' :=
  eq_of_onlyConst (layered_outOfHidden hd False) (layered_hiddenOfInput hd False)
    (adj_inputVertex hd False) (adj_outputVertex hd False) hσ hna
    (fun _ hU hc' _ hH1' hor _ hη _ hη' =>
      AnalyticStatement.noLaw_withoutBiases_unified hσ hna hH d le_rfl hd hU hc' hH1' hor hη hη')
    hΩ hconn hH1 horth hθ hθ'

end Recurrent

end ConservationLaws
