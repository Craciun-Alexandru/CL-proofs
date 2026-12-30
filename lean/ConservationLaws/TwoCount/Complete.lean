/-
**Theorem `app-thm:two-count`, "Consequently"** (sections/appendix/g-other.tex): on an open set
of parameters as in (a) or (b), every conservation law is locally a `C¹` function of
`Λ_1, …, Λ_m` (via Theorem `app-thm:M` in the form `Graph.IsLaw.exists_eq_comp_Lambda`).
-/
import ConservationLaws.TwoCount.Main
import ConservationLaws.NetworkRegularity

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace TwoCount

open scoped Classical Gradient Topology
open Set TwoLayer

variable {d : Fin 3 → ℕ} {wb : Prop} {cp cm r z0 : ℝ}

/-- The hypotheses of `app-thm:two-count` (a)/(b) at `θ`: all `a_k ≠ 0`, all `w_k ≠ 0`, and the
affine functions `⟨w_k, x⟩ + b_k - z₀` pairwise non-proportional. -/
def TwoCountGood (hd : ∀ ℓ, 0 < d ℓ) (z0 : ℝ) (θ : (layered d wb).Param) : Prop :=
  (∀ k : Fin (d 1), Graph.weight θ ⟨1, k⟩ (outV hd) ≠ 0) ∧
  (∀ k : Fin (d 1), ∃ i : Fin (d 0), Graph.weight θ ⟨0, i⟩ ⟨1, k⟩ ≠ 0) ∧
  (∀ j k : Fin (d 1), j ≠ k → ∀ s : ℝ,
    (∃ i : Fin (d 0), Graph.weight θ ⟨0, i⟩ ⟨1, j⟩ ≠ s * Graph.weight θ ⟨0, i⟩ ⟨1, k⟩) ∨
      Graph.bias θ ⟨1, j⟩ - z0 ≠ s * (Graph.bias θ ⟨1, k⟩ - z0))

/-- **Theorem `app-thm:two-count`, completeness.** On an open set `U` of parameters satisfying
the hypotheses of (a) (`wb`) or (b) (`¬ wb`, `z₀ = 0`), every conservation law `H` is locally a
`C¹` function of the laws `Λ_k = ½(‖w_k‖² + (b_k - z₀)²) - (r/2) a_k²`. -/
theorem isLaw_exists_eq_comp_Lambda (hd : ∀ ℓ, 0 < d ℓ) (hout : d 2 = 1) (hr0 : 0 < r)
    (hcls : ClassPNonPoly cp cm r) (hbias : wb ∨ z0 = 0) {U : Set (layered d wb).Param}
    (hU : ∀ θ ∈ U, TwoCountGood hd z0 θ) {H : (layered d wb).Param → ℝ}
    (hH : ((layered d wb).family (powerAbout cp cm z0 r) {z0}).IsLaw U H)
    {θ₀ : (layered d wb).Param} (hθ₀ : θ₀ ∈ U) :
    ∃ N ∈ 𝓝 θ₀, ∃ W : Set ((layered d wb).Hidden → ℝ), IsOpen W ∧
      ∃ Ψ : ((layered d wb).Hidden → ℝ) → ℝ, ContDiffOn ℝ 1 Ψ W ∧
        ∀ θ ∈ N, (fun v : (layered d wb).Hidden => Graph.Lambda 1 (-z0) r v.1 θ) ∈ W ∧
          H θ = Ψ fun v : (layered d wb).Hidden => Graph.Lambda 1 (-z0) r v.1 θ := by
  have hbias' : (∀ v, (layered d wb).IsHidden v → (layered d wb).biased v) ∨ -z0 = 0 := by
    rcases hbias with hwb | hz
    · left
      intro v hv
      have := (layered.isHidden_iff hd v).mp hv
      exact ⟨hwb, ⟨⟨v.1.val - 1, by omega⟩, ⟨0, hd _⟩⟩, by show v.1.val - 1 + 1 = v.1.val; omega⟩
    · right; simp [hz]
  refine Graph.IsLaw.exists_eq_comp_Lambda (propertyH_powerAbout cp cm z0 hr0)
    (fun z hz => (isActivation_powerAbout cp cm z0 hr0).differentiableAt hz) hbias'
    (S := U) ?_ subset_closure ?_ hH hθ₀
  · intro θ hθ v hv
    left
    obtain ⟨ℓ, k⟩ := v
    have h1 := (layered.isHidden_iff hd _).mp hv
    have hℓ : ℓ = 1 := Fin.ext (by simp at h1 ⊢; omega)
    subst hℓ
    obtain ⟨i, hi⟩ := (hU θ hθ).2.1 k
    exact ⟨⟨0, i⟩, by rw [layered.adj_iff]; simp, by rw [one_mul]; exact hi⟩
  · intro θ hθ _
    obtain ⟨ha, hw, hpar⟩ := hU θ hθ
    rw [kernel_eq_zetaSpan hd hout hr0 hcls hbias θ ha hw hpar, layered.zetaSpan]
    congr 1
    ext ξ
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨⟨v, hv⟩, Graph.gradient_Lambda _ _ _ _ _⟩
    · rintro ⟨v, rfl⟩
      exact ⟨v.1, v.2, Graph.gradient_Lambda _ _ _ _ _⟩

end TwoCount

end ConservationLaws
