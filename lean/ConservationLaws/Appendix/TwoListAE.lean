/-
Corollary `app-s-cor:twolist` (Appendix G) with "almost every parameter": two-layer networks
`(d_0, m, d_2)`, `d_0 ≥ 2`, every width, with or without biases.

The conclusion `Kinks.TwoListConclusionMulti` states `N(θ) = 0` off the zero set of a polynomial
`g ≢ 0` in the parameters; the zero set of a real-analytic function `≢ 0` is a null set
(`ae_of_exists_analyticOnNhd_ne_zero`). As in `Kinks/TwoListMulti.lean`, kernels and laws are
those of the network with the kink set `{0}`.
-/
import ConservationLaws.Kinks.TwoListMulti
import ConservationLaws.ForMathlib.AnalyticNull
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

namespace ConservationLaws.Appendix.TwoListAE

open Set MeasureTheory Polynomial
open scoped Classical

variable {d : Fin 3 → ℕ}

/-- The conclusion of Corollary `app-s-cor:twolist` for the activation `σ` and the network
`d = (d_0, m, d_2)` with (`wb = True`) or without (`wb = False`) biases: `N(θ) = 0` for almost
every parameter `θ`, and every conservation law on a connected open set is constant. -/
def Conclusion (d : Fin 3 → ℕ) (wb : Prop) (σ : ℝ → ℝ) : Prop :=
  (∀ᵐ θ : (layered d wb).Param, ((layered d wb).family σ {0}).kernel θ = ⊥) ∧
    ∀ (U : Set (layered d wb).Param) (H : (layered d wb).Param → ℝ), IsPreconnected U →
      ((layered d wb).family σ {0}).IsLaw U H → ∀ θ ∈ U, ∀ θ' ∈ U, H θ = H θ'

/-- `N(θ) = 0` off a proper analytic subset gives `N(θ) = 0` for almost every `θ`. -/
theorem conclusion_of_multi {wb : Prop} {σ : ℝ → ℝ} (h : Kinks.TwoListConclusionMulti d wb σ) :
    Conclusion d wb σ := by
  obtain ⟨θ₀, hθ₀⟩ := h.dense.nonempty
  exact ⟨ae_of_exists_analyticOnNhd_ne_zero volume ⟨_, h.analytic, ⟨θ₀, hθ₀⟩, h.kernel⟩,
    fun U H hconn hL => h.noLaw U H hL hconn⟩

/-- **Corollary `app-s-cor:twolist`.** Let `d = (d_0, m, d_2)` with positive widths and
`d_0 ≥ 2`. With or without biases, the two-layer network has `N(θ) = 0` at almost every parameter
and no nonconstant conservation law on a connected open set, for `tanh`, the sigmoid, softplus,
GELU, SiLU, Mish, ELU (`z` for `z ≥ 0`, `α (e^z - 1)` for `z < 0`, any `α ≠ 0`) and `sin`. The
same holds for `e^z` without biases, and for every real-analytic `σ` that is not a polynomial
(without biases), or not a polynomial plus an exponential (with biases). -/
theorem twoList (hd : ∀ ℓ, 0 < d ℓ) (h0 : 2 ≤ d 0) :
    (∀ wb : Prop,
      Conclusion d wb Real.tanh ∧ Conclusion d wb Real.sigmoid ∧
      Conclusion d wb Dilation.softplus ∧ Conclusion d wb Dilation.gelu ∧
      Conclusion d wb Dilation.silu ∧ Conclusion d wb Dilation.mish ∧
      (∀ α : ℝ, α ≠ 0 → Conclusion d wb (TwoLayer.elu α)) ∧ Conclusion d wb Real.sin) ∧
    Conclusion d False Real.exp ∧
    (∀ σ : ℝ → ℝ, AnalyticOnNhd ℝ σ univ → (¬ ∃ P : ℝ[X], σ = fun z => P.eval z) →
      Conclusion d False σ) ∧
    (∀ σ : ℝ → ℝ, AnalyticOnNhd ℝ σ univ →
      (¬ ∃ (P : ℝ[X]) (c l : ℝ), σ = fun z => P.eval z + c * Real.exp (l * z)) →
      Conclusion d True σ) :=
  ⟨fun wb => ⟨conclusion_of_multi (Kinks.twoListMulti_tanh hd h0 wb),
      conclusion_of_multi (Kinks.twoListMulti_sigmoid hd h0 wb),
      conclusion_of_multi (Kinks.twoListMulti_softplus hd h0 wb),
      conclusion_of_multi (Kinks.twoListMulti_gelu hd h0 wb),
      conclusion_of_multi (Kinks.twoListMulti_silu hd h0 wb),
      conclusion_of_multi (Kinks.twoListMulti_mish hd h0 wb),
      fun _ hα => conclusion_of_multi (Kinks.twoListMulti_elu hd h0 hα wb),
      conclusion_of_multi (Kinks.twoListMulti_sin hd h0 wb)⟩,
    conclusion_of_multi (Kinks.twoListMulti_exp_withoutBiases hd h0),
    fun _ hσ hP => conclusion_of_multi (Kinks.twoListMulti_withoutBiases_of_analytic hd h0 hσ hP),
    fun _ hσ hE => conclusion_of_multi (Kinks.twoListMulti_withBiases_of_analytic hd h0 hσ hE)⟩

end ConservationLaws.Appendix.TwoListAE
