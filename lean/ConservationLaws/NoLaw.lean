/-
Full Lie rank excludes conservation laws.

Paper: paragraph "Rank conventions" of `sections/appendix/c2-analytic.tex` (Theorem `an-main`,
which is Theorem `thm:analytic` of the main text), and Section `sec:brackets` of the main text:
"Hence the gradient of any law vanishes wherever the determinant is nonzero. As the determinant
is analytic, this set is dense, so every law is constant on its connected domain."

* `Family.eq_of_lieRank_eq_finrank`: if `K(θ) = D` on a dense subset of a connected open set
  `U`, every `C²` function on `U` whose gradient is orthogonal to the fields is constant.
* `Graph.eq_of_lieRank_eq_finrank`: for a network with a real-analytic activation it suffices
  that `K(θ₀) = D` at one parameter `θ₀`.
* `AnalyticStatement.withBiases`, `AnalyticStatement.withoutBiases`: the statement of Theorem
  `an-main` in the form in which the paper proves it (full Lie rank at some parameter), as
  propositions. They are proved in `AnalyticMain.lean`; the two theorems
  `AnalyticStatement.noLaw_withBiases`, `AnalyticStatement.noLaw_withoutBiases` derive the
  statement about laws from them.

The laws are of class `C²` here, `C¹` in the paper.
-/
import ConservationLaws.Generic
import ConservationLaws.Layered
import ConservationLaws.ClassH

namespace ConservationLaws

open scoped RealInnerProductSpace Gradient Topology ContDiff Classical
open Set Module

namespace Family

variable {E X ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Family E X ι}

/-- **Full rank on a dense set excludes laws.** Let the fields `X^i_x` be smooth and let
`K(θ) = D` for `θ` in a dense subset of the connected open set `U`. Then every `C²` function
`H` on `U` with `⟨∇H, X^i_x⟩ = 0` is constant on `U`. -/
theorem eq_of_lieRank_eq_finrank (hF : ∀ x i, ContDiff ℝ ∞ fun θ => F.field θ x i)
    {U S : Set E} (hU : IsOpen U) (hconn : IsPreconnected U) {H : E → ℝ}
    (hH : ContDiffOn ℝ 2 H U) (horth : ∀ θ ∈ U, ∀ x i, ⟪∇ H θ, F.field θ x i⟫ = 0)
    (hS : U ⊆ closure S) (hK : ∀ θ ∈ S, θ ∈ U → F.lieRank θ = finrank ℝ E) {θ θ' : E}
    (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' := by
  have hH1 : ContDiffOn ℝ 1 H U := hH.of_le (by norm_num)
  refine eq_of_gradient_eq_zero_of_isPreconnected hU hconn hH1 (fun θ₁ hθ₁ => ?_) hθ hθ'
  refine gradient_eq_zero_of_dense hU hH1 hS (fun θ₂ h₂S h₂U => ?_) hθ₁
  have htop : F.lieEval θ₂ = ⊤ := Submodule.eq_top_of_finrank_eq (hK θ₂ h₂S h₂U)
  have hmem : ∇ H θ₂ ∈ F.lieEval θ₂ := htop ▸ Submodule.mem_top
  have hz : ∀ w ∈ F.lieEval θ₂, ⟪∇ H θ₂, w⟫ = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨Y, hY, rfl⟩ := hw
      exact hY.inner_gradient_eq_zero hF hU hH horth θ₂ h₂U
    | zero => simp
    | add _ _ _ _ h1 h2 => rw [inner_add_right, h1, h2, add_zero]
    | smul c _ _ h1 => rw [inner_smul_right, h1, mul_zero]
  exact inner_self_eq_zero.mp (hz _ hmem)

end Family

namespace Graph

variable {V : Type*} [Fintype V] (G : Graph V)

/-- **For an analytic network, full rank at one parameter excludes laws.** If `σ` is
real-analytic and `K(θ₀) = D` at one parameter `θ₀`, then every `C²` function `H` on a connected
open set `U` of parameters with `⟨∇H(θ), ∇_θ f^o_θ(x)⟩ = 0` for all `θ ∈ U`, all inputs `x` and
all outputs `o` is constant. -/
theorem eq_of_lieRank_eq_finrank {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ) {θ₀ : G.Param}
    (h0 : (G.family σ ∅).lieRank θ₀ = finrank ℝ G.Param) {U : Set G.Param} (hU : IsOpen U)
    (hconn : IsPreconnected U) {H : G.Param → ℝ} (hH : ContDiffOn ℝ 2 H U)
    (horth : ∀ θ ∈ U, ∀ x o, ⟪∇ H θ, (G.family σ ∅).field θ x o⟫ = 0) {θ θ' : G.Param}
    (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' := by
  obtain ⟨g, hg, hg0, hgK⟩ := G.exists_analytic_le_lieRank hσ θ₀
  refine Family.eq_of_lieRank_eq_finrank (F := G.family σ ∅) (S := {θ | g θ ≠ 0})
    (fun x o => G.contDiff_field hσ x o) hU hconn hH horth ?_ (fun θ₂ h₂ _ => ?_) hθ hθ'
  · rw [(Family.dense_ne_zero_of_analytic hg hg0).closure_eq]
    exact subset_univ _
  · have h1 := hgK θ₂ h₂
    have h2 : (G.family σ ∅).lieRank θ₂ ≤ finrank ℝ G.Param := Submodule.finrank_le _
    omega

end Graph

/-! ### The statement of Theorem `an-main` -/

namespace AnalyticStatement

/-- **Theorem `an-main` (= `thm:analytic`, `app-thm:analytic`), with biases, as a statement.**
For every nonconstant real-analytic `σ` without property (H) and every architecture
`(d_0, …, d_h)` with positive widths and at least one hidden layer, the network with biases has
full Lie rank at some parameter. By Proposition `prop:classH` (`analytic_propertyH_iff`) the
activations with property (H) are `c (z - z_0)^n` and `c e^{γ z}`. -/
def withBiases : Prop :=
  ∀ σ : ℝ → ℝ, AnalyticOnNhd ℝ σ univ → (¬ ∃ c : ℝ, σ = fun _ => c) →
    (¬ ∃ p q r : ℝ, PropertyH σ p q r) →
    ∀ (h : ℕ) (d : Fin (h + 1) → ℕ), 2 ≤ h → (∀ ℓ, 0 < d ℓ) →
      ∃ θ : (layered d True).Param,
        ((layered d True).family σ ∅).lieRank θ = finrank ℝ (layered d True).Param

/-- **Theorem `an-main`, without biases, as a statement**: the same for every nonconstant
real-analytic `σ` which is not affine and does not have property (H₀). -/
def withoutBiases : Prop :=
  ∀ σ : ℝ → ℝ, AnalyticOnNhd ℝ σ univ → (¬ ∃ a b : ℝ, σ = fun z => a * z + b) →
    (¬ ∃ p r : ℝ, PropertyH σ p 0 r) →
    ∀ (h : ℕ) (d : Fin (h + 1) → ℕ), 2 ≤ h → (∀ ℓ, 0 < d ℓ) →
      ∃ θ : (layered d False).Param,
        ((layered d False).family σ ∅).lieRank θ = finrank ℝ (layered d False).Param

/-- Theorem `thm:analytic` with biases, in the form about laws, **given** `withBiases`: a
network with a nonconstant real-analytic activation without property (H) has no nonconstant
`C²` conservation law on any connected open set of parameters. -/
theorem noLaw_withBiases (hmain : withBiases) {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hc : ¬ ∃ c : ℝ, σ = fun _ => c) (hH : ¬ ∃ p q r : ℝ, PropertyH σ p q r) {h : ℕ}
    (d : Fin (h + 1) → ℕ) (hh : 2 ≤ h) (hd : ∀ ℓ, 0 < d ℓ) {U : Set (layered d True).Param}
    (hU : IsOpen U) (hconn : IsPreconnected U) {H : (layered d True).Param → ℝ}
    (hH2 : ContDiffOn ℝ 2 H U)
    (horth : ∀ θ ∈ U, ∀ x o, ⟪∇ H θ, ((layered d True).family σ ∅).field θ x o⟫ = 0)
    {θ θ' : (layered d True).Param} (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' := by
  obtain ⟨θ₀, h0⟩ := hmain σ hσ hc hH h d hh hd
  exact (layered d True).eq_of_lieRank_eq_finrank hσ h0 hU hconn hH2 horth hθ hθ'

/-- Theorem `thm:analytic` without biases, in the form about laws, **given** `withoutBiases`. -/
theorem noLaw_withoutBiases (hmain : withoutBiases) {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hc : ¬ ∃ a b : ℝ, σ = fun z => a * z + b) (hH : ¬ ∃ p r : ℝ, PropertyH σ p 0 r) {h : ℕ}
    (d : Fin (h + 1) → ℕ) (hh : 2 ≤ h) (hd : ∀ ℓ, 0 < d ℓ) {U : Set (layered d False).Param}
    (hU : IsOpen U) (hconn : IsPreconnected U) {H : (layered d False).Param → ℝ}
    (hH2 : ContDiffOn ℝ 2 H U)
    (horth : ∀ θ ∈ U, ∀ x o, ⟪∇ H θ, ((layered d False).family σ ∅).field θ x o⟫ = 0)
    {θ θ' : (layered d False).Param} (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' := by
  obtain ⟨θ₀, h0⟩ := hmain σ hσ hc hH h d hh hd
  exact (layered d False).eq_of_lieRank_eq_finrank hσ h0 hU hconn hH2 horth hθ hθ'

end AnalyticStatement

end ConservationLaws
