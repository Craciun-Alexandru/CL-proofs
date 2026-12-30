/-
Theorem `app-thm:kernel` (sections/appendix/c-no-laws.tex, Section `app-sec:kernel`) for almost
every parameter, for the Lebesgue measure on the parameter space.

* `Graph.ae_kernel_eq_span_zeta_power`, `Graph.ae_kernel_eq_span_zeta_power_of_case`: case (c),
  `σ = c_± |z - z₀|^r`. The parameters `θ ∈ U` with `N(θ) ≠ span{ζ_v(θ) : v hidden}` form a null
  set. Every point of `U` has a connected open neighbourhood in which they lie in the zero set of
  a real-analytic function `≢ 0` (`Graph.exists_analytic_powerGood`); such a zero set is a null
  set (`AnalyticOnNhd.addHaar_setOf_eq_zero`).
* `Graph.ae_kernel_eq_bot_of_indep3`: case (a), `N(θ) = 0` for almost every `θ`.
* `Graph.ae_kernel_eq_biasedZetaSpan_exp`: case (b), `N(θ)` is spanned by the vectors `ζ_v(θ)`
  of the biased hidden neurons for almost every `θ`.
-/
import ConservationLaws.Kernel.Power
import ConservationLaws.Kernel.Exp
import ConservationLaws.ForMathlib.AnalyticNull
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Graph

open MeasureTheory Filter
open scoped Topology Classical

variable {V : Type*} [Fintype V] {G : Graph V}

section Power

variable {cp cm z0 r : ℝ}

/-- **Theorem `app-thm:kernel` (c), for almost every `θ ∈ U`.** Let `σ = c_± |z - z₀|^r` with
`r > 0` not an integer. Let every hidden neuron carry a bias or have two antecedents, and let
every hidden neuron carry a bias if `z₀ ≠ 0`. The parameters `θ ∈ U` with
`N(θ) ≠ span{ζ_v(θ) : v hidden}`, `(p, q, r) = (1, -z₀, r)`, form a Lebesgue null set. -/
theorem volume_powerU_diff_powerGood (hr0 : 0 < r) (hr : ∀ n : ℤ, r ≠ n)
    (hcase : ∀ v, G.IsHidden v → G.biased v ∨ ∃ b₁ b₂, b₁ ≠ b₂ ∧ G.adj b₁ v ∧ G.adj b₂ v)
    (hbias : ∀ v, G.IsHidden v → G.biased v ∨ z0 = 0) :
    volume (G.powerU cp cm z0 r \ G.powerGood cp cm z0 r) = 0 := by
  refine measure_null_of_locally_null _ fun θ₀ hθ₀ => ?_
  obtain ⟨Ω, hΩ, hc, hθ₀Ω, -, m, hm, hne, hgood⟩ :=
    exists_analytic_powerGood hr0 hr hcase hbias hθ₀.1
  refine ⟨Ω ∩ (G.powerU cp cm z0 r \ G.powerGood cp cm z0 r),
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨Ω, hΩ.mem_nhds hθ₀Ω, fun θ hθ => hθ⟩, ?_⟩
  refine measure_mono_null (fun θ hθ => ?_) (hm.addHaar_setOf_eq_zero volume hΩ hc hne)
  refine ⟨hθ.1, ?_⟩
  by_contra h
  exact hθ.2.2 (hgood θ hθ.1 h)

/-- **Theorem `app-thm:kernel` (c), for almost every `θ ∈ U`**, in the form of the paper: for
almost every `θ ∈ U` we have `N(θ) = span{ζ_v(θ) : v hidden}`. -/
theorem ae_kernel_eq_span_zeta_power (hr0 : 0 < r) (hr : ∀ n : ℤ, r ≠ n)
    (hcase : ∀ v, G.IsHidden v → G.biased v ∨ ∃ b₁ b₂, b₁ ≠ b₂ ∧ G.adj b₁ v ∧ G.adj b₂ v)
    (hbias : ∀ v, G.IsHidden v → G.biased v ∨ z0 = 0) :
    ∀ᵐ θ : G.Param, θ ∈ G.powerU cp cm z0 r →
      (G.family (powerAbout cp cm z0 r) {z0}).kernel θ
        = Submodule.span ℝ (Set.range fun v : G.Hidden => zeta 1 (-z0) r v.1 θ) := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp
    (volume_powerU_diff_powerGood (cp := cp) (cm := cm) hr0 hr hcase hbias)] with θ hθ hU
  by_contra h
  exact hθ ⟨hU, fun hg => h hg.2⟩

/-- **Theorem `app-thm:kernel` (c), for almost every `θ ∈ U`, with the hypothesis of the
paper**: the network has biases, or `z₀ = 0` and every hidden neuron has at least two
antecedents. -/
theorem ae_kernel_eq_span_zeta_power_of_case (hr0 : 0 < r) (hr : ∀ n : ℤ, r ≠ n)
    (hG : G.WithBiases ∨
      (z0 = 0 ∧ ∀ v, G.IsHidden v → ∃ b₁ b₂, b₁ ≠ b₂ ∧ G.adj b₁ v ∧ G.adj b₂ v)) :
    volume (G.powerU cp cm z0 r \ G.powerGood cp cm z0 r) = 0 ∧
      ∀ᵐ θ : G.Param, θ ∈ G.powerU cp cm z0 r →
        (G.family (powerAbout cp cm z0 r) {z0}).kernel θ
          = Submodule.span ℝ (Set.range fun v : G.Hidden => zeta 1 (-z0) r v.1 θ) := by
  rcases hG with hG | ⟨hz, h2⟩
  · have hcase : ∀ v, G.IsHidden v → G.biased v ∨
        ∃ b₁ b₂, b₁ ≠ b₂ ∧ G.adj b₁ v ∧ G.adj b₂ v :=
      fun v hv => Or.inl (biased_of_withBiases hG hv)
    have hbias : ∀ v, G.IsHidden v → G.biased v ∨ z0 = 0 :=
      fun v hv => Or.inl (biased_of_withBiases hG hv)
    exact ⟨volume_powerU_diff_powerGood hr0 hr hcase hbias,
      ae_kernel_eq_span_zeta_power hr0 hr hcase hbias⟩
  · have hcase : ∀ v, G.IsHidden v → G.biased v ∨
        ∃ b₁ b₂, b₁ ≠ b₂ ∧ G.adj b₁ v ∧ G.adj b₂ v :=
      fun v hv => Or.inr (h2 v hv)
    have hbias : ∀ v, G.IsHidden v → G.biased v ∨ z0 = 0 := fun _ _ => Or.inr hz
    exact ⟨volume_powerU_diff_powerGood hr0 hr hcase hbias,
      ae_kernel_eq_span_zeta_power hr0 hr hcase hbias⟩

end Power

/-- **Theorem `app-thm:kernel` (a), for almost every `θ`.** Let `σ` be real analytic on `ℝ` such
that `1, σ, σ'` are linearly independent over the polynomials. On every directed acyclic graph,
with any set of biased vertices, `N(θ) = 0` for almost every `θ`. -/
theorem ae_kernel_eq_bot_of_indep3 {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ)
    (hind : Dilation.Indep3 σ) :
    ∀ᵐ θ : G.Param, (G.family σ ∅).kernel θ = ⊥ :=
  ae_of_exists_analyticOnNhd_ne_zero volume (kernel_eq_bot_generic_of_indep3 hσ hind)

/-- **Theorem `app-thm:kernel` (b), for almost every `θ`.** For `σ(z) = c e^{γ z}`, `c, γ ≠ 0`, on
every directed acyclic graph, for almost every `θ` the kernel `N(θ)` is spanned by the vectors
`ζ_v(θ)` of the hidden neurons `v` which carry a bias, and its dimension is their number. -/
theorem ae_kernel_eq_biasedZetaSpan_exp {c γ : ℝ} (hc : c ≠ 0) (hγ : γ ≠ 0) :
    ∀ᵐ θ : G.Param,
      (G.family (fun z => c * Real.exp (γ * z)) ∅).kernel θ = G.biasedZetaSpan γ θ ∧
        Module.finrank ℝ ((G.family (fun z => c * Real.exp (γ * z)) ∅).kernel θ)
          = Fintype.card {v // G.IsHidden v ∧ G.biased v} :=
  ae_of_exists_analyticOnNhd_ne_zero volume (kernel_eq_biasedZetaSpan_generic_exp hc hγ)

end Graph

end ConservationLaws
