/-
**Theorem `app-thm:known` (2), kernel part: the reduction to one parameter**
(sections/appendix/c-no-laws.tex, Theorem `app-s-thm:deep` and Corollary `app-s-cor:list`).

The paper proves (2) through Theorem `app-s-thm:deep` (asymptotic expansions in several
exponential scales along a ray, Section `app-s-sec:calc`). That theorem is formalized in
`ConservationLaws.DeepKernel` (`DeepKernel.deepKernelAt_of_hasRegularTail`,
`DeepKernel.deepKernelAt_of_neg`, `DeepKernel.deep_one`, `DeepKernel.deep_two`), which imports this
file. This file isolates exactly what of it is needed: one parameter `(W, 0)` with zero biases at which
the network with biases has `N = 0` (`DeepKernelAt σ`, a named hypothesis; for the activations
of Corollary `app-s-cor:list` it is the content of the proof of `app-s-thm:deep` (i), whose good
parameters are described by conditions on the weights only). From it, Lemmas `app-s-lem:sub` (a)
and `app-s-lem:generic` give the statement of (2), with and without biases
(`known_two_of_deepKernelAt`).
-/
import ConservationLaws.TanhKernel.Reparam

set_option linter.unusedSectionVars false

namespace ConservationLaws

open scoped Classical
open Set

namespace TanhKernel

/-- **The consequence of Theorem `app-s-thm:deep` (i) used for `app-thm:known` (2)**, as a named
hypothesis here; it is proved for every activation with a regular tail in
`DeepKernel.deepKernelAt_of_hasRegularTail`: for every architecture with `h ≥ 2` and positive
widths there is a weight vector `W` such that the network with biases has `N((W, 0)) = 0`. -/
def DeepKernelAt (σ : ℝ → ℝ) : Prop :=
  ∀ (h : ℕ) (d : Fin (h + 1) → ℕ), 2 ≤ h → (∀ ℓ, 0 < d ℓ) →
    ∃ W : (layered d False).Param,
      ((layered d True).family σ ∅).kernel (layered.toBiased W) = ⊥

/-- **`app-thm:known` (2), kernel part, from `DeepKernelAt σ`**: for a real-analytic `σ`
(softplus, SiLU, Swish, Mish, GELU) and every architecture with `h ≥ 2`, with or without
biases, `N(θ) = 0` off the zero set of a real-analytic `g ≢ 0`. -/
theorem known_two_of_deepKernelAt {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hdeep : DeepKernelAt σ) (wb : Prop) {h : ℕ} (hh : 2 ≤ h) (d : Fin (h + 1) → ℕ)
    (hd : ∀ ℓ, 0 < d ℓ) :
    ∃ g : (layered d wb).Param → ℝ, AnalyticOnNhd ℝ g univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 → ((layered d wb).family σ ∅).kernel θ = ⊥ := by
  obtain ⟨W, hW⟩ := hdeep h d hh hd
  have hdiff : Differentiable ℝ σ := fun z => (hσ z (mem_univ z)).differentiableAt
  -- the parameter `(W, 0)` of `layered d wb`
  let θ₀ : (layered d wb).Param := Graph.paramOf (fun a v => Graph.weight W a v) (fun _ => 0)
  have hθ₀ : layered.toBiased θ₀ = layered.toBiased W := by
    refine Graph.ext_weight_bias (fun a v => ?_) (fun v => ?_)
    · simp only [layered.toBiased_apply, layered.weight_toBiasedFun, θ₀, Graph.weight_paramOf]
      split_ifs with hadj
      · rfl
      · exact (Graph.weight_of_not_adj W hadj).symm
    · simp only [layered.toBiased_apply, layered.bias_toBiasedFun, θ₀, Graph.bias_paramOf]
      rw [Graph.bias_of_not_biased W fun hb => hb.1]
      split_ifs <;> rfl
  have h0 : ((layered d wb).family σ ∅).kernel θ₀ = ⊥ :=
    layered.kernel_eq_bot_of_toBiased hdiff (by rw [hθ₀]; exact hW)
  obtain ⟨g, hg, hg0, hgk⟩ := (layered d wb).exists_analytic_kernel_eq_bot hσ h0
  exact ⟨g, hg, ⟨_, hg0⟩, hgk⟩

end TanhKernel

end ConservationLaws
