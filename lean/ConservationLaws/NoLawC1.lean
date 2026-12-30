/-
Full Lie rank excludes conservation laws of class `C¹`.

Paper: Section `sec:brackets` of the main text ("every law is constant on its connected
domain"), Theorem `app-thm:analytic` / `an-main` in the form about laws, Theorem
`app-thm:known` (3) (law part, for `tanh` and the sigmoid).

`NoLaw.lean` and `AnalyticProved.lean` state the absence of laws for laws of class `C²`, because the orthogonality of the gradient of a law to brackets was proved
for `C²` laws only. With `Family.LieGen.inner_gradient_eq_zero_of_contDiffOn_one` (`LawCount.lean`,
a flow box argument) this holds for `C¹` laws, which is the class of the paper. This file restates
the no-law theorems for `C¹` laws:

* `Family.eq_of_lieRank_eq_finrank_one`, `Graph.eq_of_lieRank_eq_finrank_one`;
* `AnalyticStatement.noLaw_withBiases_one`, `noLaw_withoutBiases_one` (given the statement of
  Theorem `an-main`), `noLaw_of_fullRankScalar_one`;
* `AnalyticStatement.noLaw_tanh_one`, `noLaw_sigmoid`, `noLaw_sin`: no `C¹` law for `tanh`,
  the sigmoid and `sin`, in every architecture, with and without biases.
-/
import ConservationLaws.LawCount
import ConservationLaws.AnalyticProved

namespace ConservationLaws

open scoped RealInnerProductSpace Gradient Topology ContDiff Classical
open Set Module

namespace Family

variable {E X ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Family E X ι}

/-- **Full rank on a dense set excludes `C¹` laws** (Section `sec:brackets`). Let the fields
`X^i_x` be smooth and let `K(θ) = D` for `θ` in a dense subset of the connected open set `U`.
Then every `C¹` function `H` on `U` with `⟨∇H, X^i_x⟩ = 0` is constant on `U`. -/
theorem eq_of_lieRank_eq_finrank_one (hF : ∀ x i, ContDiff ℝ ∞ fun θ => F.field θ x i)
    {U S : Set E} (hU : IsOpen U) (hconn : IsPreconnected U) {H : E → ℝ}
    (hH : ContDiffOn ℝ 1 H U) (horth : ∀ θ ∈ U, ∀ x i, ⟪∇ H θ, F.field θ x i⟫ = 0)
    (hS : U ⊆ closure S) (hK : ∀ θ ∈ S, θ ∈ U → F.lieRank θ = finrank ℝ E) {θ θ' : E}
    (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' := by
  refine eq_of_gradient_eq_zero_of_isPreconnected hU hconn hH (fun θ₁ hθ₁ => ?_) hθ hθ'
  refine gradient_eq_zero_of_dense hU hH hS (fun θ₂ h₂S h₂U => ?_) hθ₁
  have htop : F.lieEval θ₂ = ⊤ := Submodule.eq_top_of_finrank_eq (hK θ₂ h₂S h₂U)
  have hmem : ∇ H θ₂ ∈ F.lieEval θ₂ := htop ▸ Submodule.mem_top
  have hz : ∀ w ∈ F.lieEval θ₂, ⟪∇ H θ₂, w⟫ = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨Y, hY, rfl⟩ := hw
      exact hY.inner_gradient_eq_zero_of_contDiffOn_one hF hU hH horth θ₂ h₂U
    | zero => simp
    | add _ _ _ _ h1 h2 => rw [inner_add_right, h1, h2, add_zero]
    | smul c _ _ h1 => rw [inner_smul_right, h1, mul_zero]
  exact inner_self_eq_zero.mp (hz _ hmem)

end Family

namespace Graph

variable {V : Type*} [Fintype V] (G : Graph V)

/-- **For an analytic network, full rank at one parameter excludes `C¹` laws.** If `σ` is
real-analytic and `K(θ₀) = D` at one parameter `θ₀`, then every `C¹` function `H` on a connected
open set `U` of parameters with `⟨∇H(θ), ∇_θ f^o_θ(x)⟩ = 0` for all `θ ∈ U`, all inputs `x` and
all outputs `o` is constant. -/
theorem eq_of_lieRank_eq_finrank_one {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ) {θ₀ : G.Param}
    (h0 : (G.family σ ∅).lieRank θ₀ = finrank ℝ G.Param) {U : Set G.Param} (hU : IsOpen U)
    (hconn : IsPreconnected U) {H : G.Param → ℝ} (hH : ContDiffOn ℝ 1 H U)
    (horth : ∀ θ ∈ U, ∀ x o, ⟪∇ H θ, (G.family σ ∅).field θ x o⟫ = 0) {θ θ' : G.Param}
    (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' := by
  obtain ⟨g, hg, hg0, hgK⟩ := G.exists_analytic_le_lieRank hσ θ₀
  refine Family.eq_of_lieRank_eq_finrank_one (F := G.family σ ∅) (S := {θ | g θ ≠ 0})
    (fun x o => G.contDiff_field hσ x o) hU hconn hH horth ?_ (fun θ₂ h₂ _ => ?_) hθ hθ'
  · rw [(Family.dense_ne_zero_of_analytic hg hg0).closure_eq]
    exact subset_univ _
  · have h1 := hgK θ₂ h₂
    have h2 : (G.family σ ∅).lieRank θ₂ ≤ finrank ℝ G.Param := Submodule.finrank_le _
    omega

end Graph

namespace AnalyticStatement

variable {h : ℕ}

/-- **Theorem `thm:analytic` / `app-thm:analytic` with biases, in the form about `C¹` laws,
given `withBiases`** (the statement of Theorem `an-main`, not proved): a network with a
nonconstant real-analytic activation without property (H) has no nonconstant `C¹` conservation
law on any connected open set of parameters. -/
theorem noLaw_withBiases_one (hmain : withBiases) {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hc : ¬ ∃ c : ℝ, σ = fun _ => c) (hH : ¬ ∃ p q r : ℝ, PropertyH σ p q r)
    (d : Fin (h + 1) → ℕ) (hh : 2 ≤ h) (hd : ∀ ℓ, 0 < d ℓ) {U : Set (layered d True).Param}
    (hU : IsOpen U) (hconn : IsPreconnected U) {H : (layered d True).Param → ℝ}
    (hH1 : ContDiffOn ℝ 1 H U)
    (horth : ∀ θ ∈ U, ∀ x o, ⟪∇ H θ, ((layered d True).family σ ∅).field θ x o⟫ = 0)
    {θ θ' : (layered d True).Param} (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' := by
  obtain ⟨θ₀, h0⟩ := hmain σ hσ hc hH h d hh hd
  exact (layered d True).eq_of_lieRank_eq_finrank_one hσ h0 hU hconn hH1 horth hθ hθ'

/-- **Theorem `thm:analytic` / `app-thm:analytic` without biases, in the form about `C¹` laws,
given `withoutBiases`** (not proved). -/
theorem noLaw_withoutBiases_one (hmain : withoutBiases) {σ : ℝ → ℝ}
    (hσ : AnalyticOnNhd ℝ σ univ) (hc : ¬ ∃ a b : ℝ, σ = fun z => a * z + b)
    (hH : ¬ ∃ p r : ℝ, PropertyH σ p 0 r) (d : Fin (h + 1) → ℕ) (hh : 2 ≤ h)
    (hd : ∀ ℓ, 0 < d ℓ) {U : Set (layered d False).Param} (hU : IsOpen U)
    (hconn : IsPreconnected U) {H : (layered d False).Param → ℝ} (hH1 : ContDiffOn ℝ 1 H U)
    (horth : ∀ θ ∈ U, ∀ x o, ⟪∇ H θ, ((layered d False).family σ ∅).field θ x o⟫ = 0)
    {θ θ' : (layered d False).Param} (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' := by
  obtain ⟨θ₀, h0⟩ := hmain σ hσ hc hH h d hh hd
  exact (layered d False).eq_of_lieRank_eq_finrank_one hσ h0 hU hconn hH1 horth hθ hθ'

/-- Full Lie rank for scalar input and output, in the form about `C¹` laws: every `C¹` function
on a connected open set of parameters whose gradient is orthogonal to all fields is constant. -/
theorem noLaw_of_fullRankScalar_one (wb : Prop) {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hs : FullRankScalar wb σ) (d : Fin (h + 1) → ℕ) (hh : 2 ≤ h) (hd : ∀ ℓ, 0 < d ℓ)
    {U : Set (layered d wb).Param} (hU : IsOpen U) (hconn : IsPreconnected U)
    {H : (layered d wb).Param → ℝ} (hH1 : ContDiffOn ℝ 1 H U)
    (horth : ∀ θ ∈ U, ∀ x o, ⟪∇ H θ, ((layered d wb).family σ ∅).field θ x o⟫ = 0)
    {θ θ' : (layered d wb).Param} (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' := by
  obtain ⟨θ₀, h0⟩ := fullRank_of_fullRankScalar wb hσ hs d hh hd
  exact (layered d wb).eq_of_lieRank_eq_finrank_one hσ h0 hU hconn hH1 horth hθ hθ'

/-- **Theorem `app-thm:known` (3), law part, for `tanh`** (Corollary `app-s-cor:tanh`, here by
Section `an-dilation` instead of the theorem of Grohs and Trödler): a network with activation
`tanh`, of any architecture, with or without biases, has no nonconstant `C¹` conservation law on
any connected open set of parameters. -/
theorem noLaw_tanh_one (wb : Prop) (d : Fin (h + 1) → ℕ) (hh : 2 ≤ h) (hd : ∀ ℓ, 0 < d ℓ)
    {U : Set (layered d wb).Param} (hU : IsOpen U) (hconn : IsPreconnected U)
    {H : (layered d wb).Param → ℝ} (hH1 : ContDiffOn ℝ 1 H U)
    (horth : ∀ θ ∈ U, ∀ x o, ⟪∇ H θ, ((layered d wb).family Real.tanh ∅).field θ x o⟫ = 0)
    {θ θ' : (layered d wb).Param} (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' :=
  noLaw_of_fullRankScalar_one wb Dilation.analyticOnNhd_tanh (fullRankScalar_tanh wb) d hh hd
    hU hconn hH1 horth hθ hθ'

/-- **Theorem `app-thm:known` (3), law part, for the logistic sigmoid** (Corollary
`app-s-cor:tanh`): no nonconstant `C¹` conservation law, for every architecture, with or
without biases. -/
theorem noLaw_sigmoid (wb : Prop) (d : Fin (h + 1) → ℕ) (hh : 2 ≤ h) (hd : ∀ ℓ, 0 < d ℓ)
    {U : Set (layered d wb).Param} (hU : IsOpen U) (hconn : IsPreconnected U)
    {H : (layered d wb).Param → ℝ} (hH1 : ContDiffOn ℝ 1 H U)
    (horth : ∀ θ ∈ U, ∀ x o, ⟪∇ H θ, ((layered d wb).family Real.sigmoid ∅).field θ x o⟫ = 0)
    {θ θ' : (layered d wb).Param} (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' :=
  noLaw_of_fullRankScalar_one wb _root_.analyticOnNhd_sigmoid (fullRankScalar_sigmoid wb) d hh
    hd hU hconn hH1 horth hθ hθ'

/-- **No `C¹` law for `σ = sin`** (Section `an-dilation`; deep `sin` networks are not covered by
Theorem `app-thm:known`, see the remark after it), every architecture, with or without
biases. -/
theorem noLaw_sin (wb : Prop) (d : Fin (h + 1) → ℕ) (hh : 2 ≤ h) (hd : ∀ ℓ, 0 < d ℓ)
    {U : Set (layered d wb).Param} (hU : IsOpen U) (hconn : IsPreconnected U)
    {H : (layered d wb).Param → ℝ} (hH1 : ContDiffOn ℝ 1 H U)
    (horth : ∀ θ ∈ U, ∀ x o, ⟪∇ H θ, ((layered d wb).family Real.sin ∅).field θ x o⟫ = 0)
    {θ θ' : (layered d wb).Param} (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' :=
  noLaw_of_fullRankScalar_one wb Real.analyticOnNhd_sin (fullRankScalar_sin wb) d hh hd hU
    hconn hH1 horth hθ hθ'

end AnalyticStatement

end ConservationLaws
