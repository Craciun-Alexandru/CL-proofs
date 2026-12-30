/-
Theorem `app-thm:kernel` (b) (sections/appendix/c-no-laws.tex, Section `app-sec:kernel`): for
`σ(z) = c e^{γ z}`, `c, γ ≠ 0`, on every directed acyclic graph, `N(θ)` is spanned by the
vectors `ζ_v(θ)` (with `(p, q, r) = (0, 1, γ)`) of the hidden neurons `v` which carry a bias, for
generic `θ`. With biases these are all hidden neurons; without biases `N(θ) = 0`.

The parameter is chosen as in case (a) (`Graph.exists_scaledParam_sepAt`), with Lemma
`na-lem:sep` in the form `Dilation.sepRow_exp` (`R = 1/γ`, `q = 0`). The descent is
`Graph.kernel_le_span_zeta_of_sepAt`, and the vectors `ζ_v` lie in the kernel by
Proposition `dag-prop:H` (`Graph.zeta_mem_kernel`). The generic statement follows from Lemma
`app-s-lem:generic` for the dimension (`Graph.exists_analytic_finrank_kernel_le`), as in the
layered version `expThm_a_kernel`.

* `Graph.exists_kernel_eq_biasedZetaSpan_exp`: one parameter.
* `Graph.kernel_eq_biasedZetaSpan_generic_exp`: generic parameters, any set of biased vertices.
* `Graph.kernel_eq_zetaSpan_generic_exp` (with biases), `Graph.kernel_eq_bot_generic_exp`
  (without biases).
* `Graph.IsLaw.exists_eq_comp_Lambda_exp`: with biases, every conservation law is locally a
  `C¹` function of the `S` laws `Λ_v`, near every parameter.
-/
import ConservationLaws.Kernel.Analytic

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Graph

open scoped Topology Classical Gradient
open Finset Filter Module

variable {V : Type*} [Fintype V] {G : Graph V}

variable (G) in
/-- The span of the vectors `ζ_v(θ)`, `(p, q, r) = (0, 1, γ)`, of the hidden neurons `v` which
carry a bias. -/
noncomputable def biasedZetaSpan (γ : ℝ) (θ : G.Param) : Submodule ℝ G.Param :=
  Submodule.span ℝ (Set.range fun v : {v // G.IsHidden v ∧ G.biased v} => zeta 0 1 γ v.1 θ)

/-- The vectors `ζ_v(θ)` of the biased hidden neurons are linearly independent: `ζ_v` has the
entry `1` at the bias of `v` and `0` at the other biases. -/
theorem linearIndependent_biasedZeta (γ : ℝ) (θ : G.Param) :
    LinearIndependent ℝ fun v : {v // G.IsHidden v ∧ G.biased v} => zeta 0 1 γ v.1 θ := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h := congrArg (fun ξ : G.Param => bias ξ i.1) hg
  simp only [bias_sum, bias_smul, bias_zeta, bias_zero, i.2.2, zero_mul, zero_add, mul_ite,
    mul_one, mul_zero, ↓reduceIte] at h
  rw [Finset.sum_eq_single i] at h
  · simpa using h
  · intro j _ hj
    have : i.1 ≠ j.1 := fun e => hj (Subtype.ext e).symm
    simp [this]
  · simp

theorem finrank_biasedZetaSpan (γ : ℝ) (θ : G.Param) :
    finrank ℝ (G.biasedZetaSpan γ θ) = Fintype.card {v // G.IsHidden v ∧ G.biased v} :=
  finrank_span_eq_card (linearIndependent_biasedZeta γ θ)

theorem analyticOnNhd_exp (c γ : ℝ) :
    AnalyticOnNhd ℝ (fun z => c * Real.exp (γ * z)) Set.univ := fun _ _ =>
  analyticAt_const.mul (AnalyticAt.comp (g := Real.exp) (f := fun z => γ * z) analyticAt_rexp
    (analyticAt_const.mul analyticAt_id))

theorem biasedZetaSpan_le_kernel_exp (c : ℝ) {γ : ℝ} (hγ : γ ≠ 0) (θ : G.Param) :
    G.biasedZetaSpan γ θ ≤ (G.family (fun z => c * Real.exp (γ * z)) ∅).kernel θ := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨v, rfl⟩
  exact zeta_mem_kernel (propertyH_exp c hγ)
    (fun z _ => ((analyticOnNhd_exp c γ) z (Set.mem_univ _)).differentiableAt) v.2.1
    (Or.inl v.2.2) θ

/-- Lemma `na-lem:sep` for `σ = c e^{γ z}` in the form `RowSep`. -/
theorem rowSep_exp {c γ : ℝ} (hc : c ≠ 0) (hγ : γ ≠ 0) :
    RowSep (fun z => c * Real.exp (γ * z))
      (fun α y => ∀ ξ ∈ Set.Icc (0 : ℝ) 1, α ξ + γ * y ξ = 0) := by
  intro g hg hgc E _ hE
  filter_upwards [Dilation.sepRow_exp hc hγ zero_lt_one hg hgc E hE]
    with s hs α hα y hy z hz hrel
  have h := hs α hα y hy z hz hrel
  exact ⟨fun x hx => (h x hx).2, fun x hx => (h x hx).1⟩

/-- **Theorem `app-thm:kernel` (b), one parameter.** For `σ(z) = c e^{γ z}`, `c, γ ≠ 0`, on every
directed acyclic graph with any set of biased vertices, there is a parameter (all biases zero,
all weights nonzero) at which `N(θ)` is the span of the `ζ_v(θ)` of the biased hidden
neurons. -/
theorem exists_kernel_eq_biasedZetaSpan_exp {c γ : ℝ} (hc : c ≠ 0) (hγ : γ ≠ 0) :
    ∃ θ : G.Param,
      (G.family (fun z => c * Real.exp (γ * z)) ∅).kernel θ = G.biasedZetaSpan γ θ := by
  set σ : ℝ → ℝ := fun z => c * Real.exp (γ * z) with hσdef
  have hσ : AnalyticOnNhd ℝ σ Set.univ := analyticOnNhd_exp c γ
  have hσd : Differentiable ℝ σ := fun z => (hσ z (Set.mem_univ _)).differentiableAt
  obtain ⟨κ, hκ⟩ := G.exists_isTopNumbering
  have hQ1 : ¬ (fun α y : ℝ → ℝ => ∀ ξ ∈ Set.Icc (0 : ℝ) 1, α ξ + γ * y ξ = 0)
      (fun _ => 1) 0 := fun h => by
    have := h 0 ⟨le_rfl, zero_le_one⟩
    simp at this
  obtain ⟨s, hs0, hs⟩ := exists_scaledParam_sepAt hσ hκ hQ1 (rowSep_exp hc hγ)
  refine ⟨G.scaledParam s, le_antisymm ?_ (biasedZetaSpan_le_kernel_exp c hγ _)⟩
  refine kernel_le_span_zeta_of_sepAt hσd hκ (curveIndep_momentCurve hκ.1) hγ
    (fun a t hat _ => ?_) hs
  simp only [weight_scaledParam, hat, ↓reduceIte]
  exact hs0 t

/-- **Theorem `app-thm:kernel` (b).** For `σ(z) = c e^{γ z}`, `c, γ ≠ 0`, on every directed
acyclic graph with any set of biased vertices: there is a real-analytic function `g ≢ 0` on the
parameter space such that, wherever `g(θ) ≠ 0`, `N(θ)` is the span of the vectors `ζ_v(θ)` of
the hidden neurons which carry a bias, and its dimension is their number. -/
theorem kernel_eq_biasedZetaSpan_generic_exp {c γ : ℝ} (hc : c ≠ 0) (hγ : γ ≠ 0) :
    ∃ g : G.Param → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 →
        (G.family (fun z => c * Real.exp (γ * z)) ∅).kernel θ = G.biasedZetaSpan γ θ ∧
          finrank ℝ ((G.family (fun z => c * Real.exp (γ * z)) ∅).kernel θ)
            = Fintype.card {v // G.IsHidden v ∧ G.biased v} := by
  obtain ⟨θ₀, h0⟩ := exists_kernel_eq_biasedZetaSpan_exp (G := G) hc hγ
  have hn : finrank ℝ ((G.family (fun z => c * Real.exp (γ * z)) ∅).kernel θ₀)
      ≤ Fintype.card {v // G.IsHidden v ∧ G.biased v} := by
    rw [h0, finrank_biasedZetaSpan]
  obtain ⟨g, hg, hg0, hgK⟩ := G.exists_analytic_finrank_kernel_le (analyticOnNhd_exp c γ) hn
  refine ⟨g, hg, ⟨θ₀, hg0⟩, fun θ hθ => ?_⟩
  have hle := biasedZetaSpan_le_kernel_exp (G := G) c hγ θ
  have heq := Submodule.eq_of_le_of_finrank_le hle
    (by rw [finrank_biasedZetaSpan]; exact hgK θ hθ)
  exact ⟨heq.symm, by rw [← heq, finrank_biasedZetaSpan]⟩

/-- **Theorem `app-thm:kernel` (b), with biases.** `N(θ) = span{ζ_v(θ)}` over all hidden
neurons, and `dim N(θ) = S`, for generic `θ`. -/
theorem kernel_eq_zetaSpan_generic_exp (hG : G.WithBiases) {c γ : ℝ} (hc : c ≠ 0)
    (hγ : γ ≠ 0) :
    ∃ g : G.Param → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 →
        (G.family (fun z => c * Real.exp (γ * z)) ∅).kernel θ
            = Submodule.span ℝ (Set.range fun v : G.Hidden => zeta 0 1 γ v.1 θ) ∧
          finrank ℝ ((G.family (fun z => c * Real.exp (γ * z)) ∅).kernel θ)
            = Fintype.card G.Hidden := by
  obtain ⟨g, hg, hg0, hgK⟩ := kernel_eq_biasedZetaSpan_generic_exp (G := G) hc hγ
  have hrange : ∀ θ : G.Param, (Set.range fun v : {v // G.IsHidden v ∧ G.biased v} => zeta 0 1 γ v.1 θ)
      = Set.range fun v : G.Hidden => zeta 0 1 γ v.1 θ := by
    intro θ
    ext ξ
    constructor
    · rintro ⟨v, rfl⟩; exact ⟨⟨v.1, v.2.1⟩, rfl⟩
    · rintro ⟨v, rfl⟩; exact ⟨⟨v.1, v.2, biased_of_withBiases hG v.2⟩, rfl⟩
  have hcard : Fintype.card {v // G.IsHidden v ∧ G.biased v} = Fintype.card G.Hidden :=
    Fintype.card_congr
      { toFun := fun v => ⟨v.1, v.2.1⟩
        invFun := fun v => ⟨v.1, v.2, biased_of_withBiases hG v.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  refine ⟨g, hg, hg0, fun θ hθ => ?_⟩
  obtain ⟨h1, h2⟩ := hgK θ hθ
  exact ⟨by rw [h1, biasedZetaSpan, hrange], by rw [h2, hcard]⟩

/-- **Theorem `app-thm:kernel` (b), without biases.** `N(θ) = 0` for generic `θ`. -/
theorem kernel_eq_bot_generic_exp (hG : G.WithoutBiases) {c γ : ℝ} (hc : c ≠ 0)
    (hγ : γ ≠ 0) :
    ∃ g : G.Param → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 → (G.family (fun z => c * Real.exp (γ * z)) ∅).kernel θ = ⊥ := by
  obtain ⟨g, hg, hg0, hgK⟩ := kernel_eq_biasedZetaSpan_generic_exp (G := G) hc hγ
  refine ⟨g, hg, hg0, fun θ hθ => ?_⟩
  rw [(hgK θ hθ).1, biasedZetaSpan]
  have : (Set.range fun v : {v // G.IsHidden v ∧ G.biased v} => zeta 0 1 γ v.1 θ) = ∅ := by
    rw [Set.range_eq_empty_iff]
    exact ⟨fun v => hG v.1 v.2.2⟩
  rw [this, Submodule.span_empty]

/-- **The laws `Λ_v` are complete** (the sentence after Theorem `app-thm:kernel`, case (b) with
biases, by Theorem `app-thm:M`): for `σ(z) = c e^{γ z}` with biases, every conservation law on an
open set `U` is, near every point of `U`, a `C¹` function of the `S` laws
`Λ_v = b_v - (γ/2) ∑_t w_{vt}²`. -/
theorem IsLaw.exists_eq_comp_Lambda_exp (hG : G.WithBiases) {c γ : ℝ} (hc : c ≠ 0)
    (hγ : γ ≠ 0) {U : Set G.Param} {H : G.Param → ℝ}
    (hH : (G.family (fun z => c * Real.exp (γ * z)) ∅).IsLaw U H) {θ₀ : G.Param}
    (hθ₀ : θ₀ ∈ U) :
    ∃ N ∈ 𝓝 θ₀, ∃ W : Set (G.Hidden → ℝ), IsOpen W ∧ ∃ Ψ : (G.Hidden → ℝ) → ℝ,
      ContDiffOn ℝ 1 Ψ W ∧
        ∀ θ ∈ N, (fun v : G.Hidden => Lambda 0 1 γ v.1 θ) ∈ W ∧
          H θ = Ψ fun v : G.Hidden => Lambda 0 1 γ v.1 θ := by
  obtain ⟨g, hg, ⟨θ₁, hθ₁⟩, hgK⟩ := kernel_eq_zetaSpan_generic_exp (G := G) hG hc hγ
  have hdense : Dense {θ | g θ ≠ 0} := Family.dense_ne_zero_of_analytic hg hθ₁
  refine IsLaw.exists_eq_comp_Lambda (propertyH_exp c hγ)
    (fun z _ => ((analyticOnNhd_exp c γ) z (Set.mem_univ _)).differentiableAt)
    (Or.inl fun v hv => biased_of_withBiases hG hv) (S := {θ | g θ ≠ 0})
    (fun θ _ v hv => Or.inr ⟨biased_of_withBiases hG hv, by simp⟩)
    (fun θ _ => hdense.closure_eq ▸ Set.mem_univ θ) (fun θ hθ _ => ?_) hH hθ₀
  rw [(hgK θ hθ).1]
  congr 1
  ext ξ
  simp only [Set.mem_range, gradient_Lambda]

end Graph

end ConservationLaws
