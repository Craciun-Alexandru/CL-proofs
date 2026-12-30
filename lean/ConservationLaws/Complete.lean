/-
Theorem `thm:complete` of the main text (sections/results.tex): for a non-affine real-analytic
activation with property (H), a fully connected network with biases has exactly `S`
independent conservation laws near a generic parameter.

By Proposition `prop:classH` the activation is `c (z - z_0)^n` with `n ≥ 2` or `c e^{γ z}`.
* For powers this is Theorem `app-m-thm:ext` (ii), proved in `BiasCount.lean`.
* For exponentials it is Theorem `app-thm:exp` (a) (sections/appendix/g-other.tex), whose proof
  uses the theorem of Ax. It enters here as the explicit hypothesis
  `ExpKernelStatement`, now proved without Ax (`expKernelStatement_holds` in
  `ExpKernel/Main.lean`; unconditional versions in `CompleteMain.lean`), which is a consequence of `app-thm:exp` (a): `dim N(θ) ≤ S` at some
  parameter (the paper proves `N(θ) = span{ζ_{ℓ,k}(θ)}` for generic `θ`).

`complete_of_exp`: given `ExpKernelStatement`, the rank form of Theorem `thm:complete`:
`K(θ) + S = D` off the zero set of a real-analytic function which is not identically zero. The
sentence "any conservation law is locally a function of the `Λ_{ℓ,k}`" follows from this by
Theorem `app-thm:MGP` (Frobenius): `complete_laws_of_exp` in `BalanceCount.lean`.
-/
import ConservationLaws.BiasCount
import ConservationLaws.ClassH

namespace ConservationLaws

open scoped Classical
open Module Set

/-- **A consequence of Theorem `app-thm:exp` (a), as a statement** (proved:
`expKernelStatement_holds`, `ExpKernel/Main.lean`): for
`σ(z) = c e^{γ z}` and every architecture with biases there is a parameter `θ` with
`dim N(θ) ≤ S`. -/
def ExpKernelStatement : Prop :=
  ∀ c γ : ℝ, c ≠ 0 → γ ≠ 0 → ∀ (h : ℕ) (d : Fin (h + 1) → ℕ), 1 ≤ h → (∀ ℓ, 0 < d ℓ) →
    ∃ θ : (layered d True).Param,
      finrank ℝ (((layered d True).family (fun z => c * Real.exp (γ * z)) ∅).kernel θ)
        ≤ Fintype.card (layered d True).Hidden

namespace Graph

variable {V : Type*} [Fintype V] (G : Graph V)

/-- `D ≤ K(θ) + dim N(θ)`: the fields `X^i_x(θ)` span the orthogonal complement of the kernel
and lie in the evaluation of the Lie algebra. -/
theorem finrank_le_lieRank_add_kernel (σ : ℝ → ℝ) (θ : G.Param) :
    finrank ℝ G.Param
      ≤ (G.family σ ∅).lieRank θ + finrank ℝ ((G.family σ ∅).kernel θ) := by
  have h1 : Submodule.span ℝ ((G.family σ ∅).fields θ) ≤ (G.family σ ∅).lieEval θ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, _, i, rfl⟩
    exact (Family.LieGen.field x i).mem_lieEval θ
  have h2 := Submodule.finrank_mono h1
  have h3 := (Submodule.span ℝ ((G.family σ ∅).fields θ)).finrank_add_finrank_orthogonal
  rw [← Family.kernel_eq_orthogonal] at h3
  unfold Family.lieRank
  omega

end Graph

/-- **Theorem `thm:complete`, rank form, given the exponential case.** Let `σ` be real-analytic,
not affine, with property (H). Assume `ExpKernelStatement` (a consequence of Theorem
`app-thm:exp` (a)). Then for every architecture `d = (d_0, …, d_h)` with biases there is a
real-analytic function `g` on the parameter space, not identically zero, such that
`K(θ) + S = D` for all `θ` with `g(θ) ≠ 0`. For `σ = c (z - z_0)^n` the hypothesis is not
used (`layered.monomial_bias`). -/
theorem complete_of_exp (hexp : ExpKernelStatement) {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hna : ¬ ∃ a b : ℝ, σ = fun z => a * z + b) (hH : ∃ p q r : ℝ, PropertyH σ p q r) {h : ℕ}
    (hh : 1 ≤ h) (d : Fin (h + 1) → ℕ) (hd : ∀ ℓ, 0 < d ℓ) :
    ∃ g : (layered d True).Param → ℝ, AnalyticOnNhd ℝ g univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 →
        ((layered d True).family σ ∅).lieRank θ + Fintype.card (layered d True).Hidden
          = finrank ℝ (layered d True).Param := by
  have h0 : σ ≠ 0 := by
    rintro rfl
    exact hna ⟨0, 0, by funext z; simp⟩
  have hex : ∃ θ₀ : (layered d True).Param, finrank ℝ (layered d True).Param
      ≤ ((layered d True).family σ ∅).lieRank θ₀ + Fintype.card (layered d True).Hidden := by
    rcases (analytic_propertyH_iff hσ h0).mp hH with ⟨c, z₀, n, hc, hn, rfl⟩ | ⟨c, γ, hc, hγ, rfl⟩
    · have hn2 : 2 ≤ n := by
        by_contra hlt
        have h1 : n = 1 := by omega
        subst h1
        exact hna ⟨c, -(c * z₀), by funext z; ring⟩
      exact layered.exists_le_lieRank_bias hc z₀ hn2 hh d hd
    · obtain ⟨θ, hθ⟩ := hexp c γ hc hγ h d hh hd
      refine ⟨θ, ?_⟩
      have := (layered d True).finrank_le_lieRank_add_kernel (fun z => c * Real.exp (γ * z)) θ
      omega
  obtain ⟨θ₀, hθ₀⟩ := hex
  obtain ⟨p, q, r, hpqr⟩ := hH
  obtain ⟨g, hg, hg0, hgK⟩ := (layered d True).exists_analytic_le_lieRank hσ θ₀
  refine ⟨g, hg, ⟨θ₀, hg0⟩, fun θ hθ => ?_⟩
  have hle := Graph.lieRank_add_card_hidden_le (G := layered d True) hσ hpqr
    (Or.inl (layered.biased_of_isHidden d)) θ
  have := hgK θ hθ
  omega

end ConservationLaws
