/-
Theorem `thm:conv` (b) for the activations named after it.
Paper: sections/results.tex, the sentence after Theorem `thm:conv`: "Part (b) covers softplus,
SiLU, GELU, `tanh`, and the sigmoid."

For each of these activations `1, σ, σ'` are linearly independent over the polynomials, which
for real-analytic `σ` is independence over the rational functions; such a `σ` is not affine.
Part (b) then gives: every conservation law on a connected open set is constant, with and
without biases, both for the last layer on all positions and for the last layer after pooling.
-/
import ConservationLaws.MainText.Conv
import ConservationLaws.Dilation.Examples
import ConservationLaws.Dilation.KnownActivations
import ConservationLaws.Dilation.Gelu

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Appendix

namespace ConvKnown

open scoped Topology Classical
open Set _root_.Polynomial Filter ConservationLaws.Conv ConservationLaws.MainText
open ConservationLaws.MainText.Cnn ConservationLaws.Dilation

/-- If `1, σ, σ'` are independent over the polynomials, `σ` is not affine. -/
theorem not_affine_of_indep3 {σ : ℝ → ℝ} (hind : Indep3 σ) :
    ¬ ∃ a b : ℝ, σ = fun z => a * z + b := by
  rintro ⟨a, b, rfl⟩
  have h := hind ![-(C a * X + C b), 1, 0] (Eventually.of_forall fun z => by
    simp [Fin.sum_univ_three, f3])
  have := congrFun h 1
  simp at this

/-- The activations named after Theorem `thm:conv`: softplus `log(1 + e^z)`, SiLU
`z / (1 + e^{-z})`, GELU `z Φ(z)`, `tanh` and the sigmoid. -/
noncomputable def convList : Set (ℝ → ℝ) := {softplus, silu, gelu, Real.tanh, Real.sigmoid}

theorem analytic_indep3_of_mem_convList {σ : ℝ → ℝ} (hσ : σ ∈ convList) :
    AnalyticOnNhd ℝ σ univ ∧ Indep3 σ := by
  rcases hσ with rfl | rfl | rfl | rfl | rfl
  · exact ⟨analyticOnNhd_softplus, indep3_softplus⟩
  · exact ⟨analyticOnNhd_swish 1, indep3_silu⟩
  · exact ⟨analyticOnNhd_gelu, indep3_gelu⟩
  · exact ⟨analyticOnNhd_tanh, indep3_tanh⟩
  · exact ⟨_root_.analyticOnNhd_sigmoid, indep3_sigmoid⟩

/-- **Theorem `thm:conv` (b) for softplus, SiLU, GELU, `tanh` and the sigmoid.** For each of
these activations, a convolutional network without padding (`L` hidden levels with positive
channel numbers, any strides, windows and spatial dimension, the windows inside the boxes of
their levels), with or without biases, has only constant conservation laws on connected open
sets: for the last layer on all positions, and for the last layer after pooling with any
factor `κ ≠ 0` (`κ = 1/N` is global average pooling). -/
theorem conv_const_of_mem_convList {σ : ℝ → ℝ} (hσ : σ ∈ convList) (B : ConvBox)
    (hC : ∀ n ≤ B.L + 1, 0 < B.C n) (hfit : ∀ n ≤ B.L, ∀ j ∈ B.J n, j ∈ B.P n) (wb : Prop) :
    (∀ (Ω : Set ((B.toReadArch hfit).toArch.Param wb))
        (H : (B.toReadArch hfit).toArch.Param wb → ℝ),
        ((B.toReadArch hfit).toArch.family wb σ ∅).IsLaw Ω H → IsPreconnected Ω →
        ∀ θ ∈ Ω, ∀ θ' ∈ Ω, H θ = H θ') ∧
    ∀ κ : ℝ, κ ≠ 0 → ∀ (Ω : Set ((B.toReadArch hfit).SParam wb))
        (H : (B.toReadArch hfit).SParam wb → ℝ),
        (poolFamily (B.toReadArch hfit) wb σ κ).IsLaw Ω H → IsPreconnected Ω →
        ∀ θ ∈ Ω, ∀ θ' ∈ Ω, H θ = H θ' := by
  obtain ⟨han, hind⟩ := analytic_indep3_of_mem_convList hσ
  have hb : IndepRatFun σ ∨ (IsRationalFun σ ∧ ¬ AnalyticStatement.IsPoly σ) :=
    Or.inl ((indepRatFun_iff_indep3 han).mpr hind)
  exact ⟨(conv_allPositions han (not_affine_of_indep3 hind) B hC hfit).2.2.1 hb wb,
    fun κ hκ => (conv_pool han (not_affine_of_indep3 hind) B hC hfit hκ).2.2.1 hb wb⟩

end ConvKnown

end Appendix

end ConservationLaws
