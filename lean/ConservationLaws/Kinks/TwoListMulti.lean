/-
**Corollary `app-s-cor:twolist`** (sections/appendix/g-other.tex) for two-layer networks
`(d_0, m, d_2)` with any number `d_2` of outputs: for `d_0 ≥ 2` and every width, with or
without biases, `N(θ) = 0` at almost every parameter and there is no nonconstant conservation
law, for `tanh`, the sigmoid, softplus, GELU, SiLU, Mish, ELU and `sin`; the same for `e^z`
without biases, and for every real-analytic `σ` which is not a polynomial (without biases),
respectively not a polynomial plus an exponential (with biases).

The one-output version is `TwoLayer.TwoListConclusion` (`TwoLayer/TwoList.lean`). Here the
conclusion `Kinks.TwoListConclusionMulti` uses `TwoLayer.goodPolyMulti`, whose nonvanishing set
(all `a_k ∈ ℝ^{d_2}` nonzero, all `w_k ≠ 0`, the `w_k` pairwise non-parallel) is dense, and
Theorem `app-s-thm:two` (i) for any number of outputs (`TwoLayer.kernel_eq_bot_multi`,
`TwoLayer.eq_of_isLaw_multi`). As in the one-output files, kernels and laws are those of
`family σ {0}`.
-/
import ConservationLaws.TwoLayer.TwoList
import ConservationLaws.TwoLayer.Multi

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Kinks

open scoped Topology Classical
open Polynomial Set Filter TwoLayer

variable {d : Fin 3 → ℕ}

/-- The conclusion of Corollary `app-s-cor:twolist` for the two-layer architecture
`d = (d_0, m, d_2)`, any `d_2`, with (`wb = True`) or without (`wb = False`) biases. -/
structure TwoListConclusionMulti (d : Fin 3 → ℕ) (wb : Prop) (σ : ℝ → ℝ) : Prop where
  /-- `goodPolyMulti` is analytic (a polynomial) in the parameters. -/
  analytic : AnalyticOnNhd ℝ (goodPolyMulti (d := d) (wb := wb)) univ
  /-- Its nonvanishing set is dense: the bad set is a proper analytic subset. -/
  dense : Dense {θ : (layered d wb).Param | goodPolyMulti θ ≠ 0}
  /-- `N(θ) = 0` outside of the bad set. -/
  kernel : ∀ θ : (layered d wb).Param, goodPolyMulti θ ≠ 0 →
    ((layered d wb).family σ {0}).kernel θ = ⊥
  /-- No nonconstant conservation law on a connected open set. -/
  noLaw : ∀ (U : Set (layered d wb).Param) (H : (layered d wb).Param → ℝ),
    ((layered d wb).family σ {0}).IsLaw U H → IsPreconnected U →
      ∀ θ ∈ U, ∀ θ' ∈ U, H θ = H θ'

/-- **`app-s-thm:two` (i)**, any number of outputs, in the form of the conclusion of
`app-s-cor:twolist`. -/
theorem twoListMulti_of_notResonantFor (hd : ∀ ℓ, 0 < d ℓ) (h0 : 2 ≤ d 0)
    {wb : Prop} {σ : ℝ → ℝ} (hσ : ∀ y, y ≠ 0 → AnalyticAt ℝ σ y)
    (hnp : ¬ PolyOn σ (Ioi 0) ∨ ¬ PolyOn σ (Iio 0)) (hres : NotResonantFor wb σ) :
    TwoListConclusionMulti d wb σ where
  analytic := analytic_goodPolyMulti
  dense := dense_goodPolyMulti hd h0
  kernel θ hθ := by
    obtain ⟨ha, hw, hpar⟩ := hyp_of_goodPolyMulti hθ
    exact kernel_eq_bot_multi hd hσ hnp hres θ ha hw hpar
  noLaw _ _ hH hU _ hθ _ hθ' := eq_of_isLaw_multi hd h0 hσ hnp hres hH hU hθ hθ'

/-- **`app-s-cor:twolist`, ELU** (`α ≠ 0`; the paper has `α = 1`), any number of outputs. -/
theorem twoListMulti_elu (hd : ∀ ℓ, 0 < d ℓ) (h0 : 2 ≤ d 0) {α : ℝ} (hα : α ≠ 0)
    (wb : Prop) : TwoListConclusionMulti d wb (elu α) :=
  twoListMulti_of_notResonantFor hd h0 (fun _ hy => analyticAt_elu α hy)
    (Or.inr (not_polyOn_Iio_elu hα)) (notResonantFor_elu hα wb)

/-- **`app-s-cor:twolist`, `e^z` without biases**, any number of outputs. -/
theorem twoListMulti_exp_withoutBiases (hd : ∀ ℓ, 0 < d ℓ) (h0 : 2 ≤ d 0) :
    TwoListConclusionMulti d False Real.exp :=
  twoListMulti_of_notResonantFor hd h0 (fun _ _ => analyticAt_rexp)
    (Or.inr not_polyOn_Iio_exp) notResonantFor_exp

/-- **`app-s-cor:twolist`, without biases**, any number of outputs: `σ` real-analytic and not
a polynomial. -/
theorem twoListMulti_withoutBiases_of_analytic (hd : ∀ ℓ, 0 < d ℓ) (h0 : 2 ≤ d 0)
    {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ) (hP : ¬ AnalyticStatement.IsPoly σ) :
    TwoListConclusionMulti d False σ :=
  twoListMulti_of_notResonantFor hd h0 (fun y _ => hσ y (mem_univ y))
    (Or.inl (not_polyOn_Ioi hσ hP))
    (notResonantFor_false fun h => hP ((Dilation.resonant_iff_isPoly hσ).mp h))

/-- **`app-s-cor:twolist`, with biases**, any number of outputs: `σ` real-analytic and not of
the form `p(z) + c e^{λ z}`. -/
theorem twoListMulti_withBiases_of_analytic (hd : ∀ ℓ, 0 < d ℓ) (h0 : 2 ≤ d 0)
    {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hE : ¬ ∃ (p : ℝ[X]) (c l : ℝ), σ = fun z => p.eval z + c * Real.exp (l * z)) :
    TwoListConclusionMulti d True σ := by
  have hP : ¬ AnalyticStatement.IsPoly σ := by
    rintro ⟨p, rfl⟩
    exact hE ⟨p, 0, 0, by simp⟩
  exact twoListMulti_of_notResonantFor hd h0 (fun y _ => hσ y (mem_univ y))
    (Or.inl (not_polyOn_Ioi hσ hP))
    (notResonantFor_true fun h => hE ((Dilation.resonantBiases_iff hσ).mp h))

/-- `app-s-cor:twolist` for an analytic `σ` with `Dilation.Indep3 σ`, any number of outputs. -/
theorem twoListMulti_of_indep3 (hd : ∀ ℓ, 0 < d ℓ) (h0 : 2 ≤ d 0)
    {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ) (h : Dilation.Indep3 σ) (wb : Prop) :
    TwoListConclusionMulti d wb σ :=
  twoListMulti_of_notResonantFor hd h0 (fun y _ => hσ y (mem_univ y))
    (Or.inl (not_polyOn_Ioi hσ (not_isPoly_of_notResonantFor (notResonantFor_of_indep3 hσ h wb))))
    (notResonantFor_of_indep3 hσ h wb)

/-- **`app-s-cor:twolist`, `tanh`**, any number of outputs. -/
theorem twoListMulti_tanh (hd : ∀ ℓ, 0 < d ℓ) (h0 : 2 ≤ d 0) (wb : Prop) :
    TwoListConclusionMulti d wb Real.tanh :=
  twoListMulti_of_indep3 hd h0 Dilation.analyticOnNhd_tanh Dilation.indep3_tanh wb

/-- **`app-s-cor:twolist`, the sigmoid**, any number of outputs. -/
theorem twoListMulti_sigmoid (hd : ∀ ℓ, 0 < d ℓ) (h0 : 2 ≤ d 0) (wb : Prop) :
    TwoListConclusionMulti d wb Real.sigmoid :=
  twoListMulti_of_indep3 hd h0 _root_.analyticOnNhd_sigmoid Dilation.indep3_sigmoid wb

/-- **`app-s-cor:twolist`, softplus**, any number of outputs. -/
theorem twoListMulti_softplus (hd : ∀ ℓ, 0 < d ℓ) (h0 : 2 ≤ d 0) (wb : Prop) :
    TwoListConclusionMulti d wb Dilation.softplus :=
  twoListMulti_of_indep3 hd h0 Dilation.analyticOnNhd_softplus Dilation.indep3_softplus wb

/-- **`app-s-cor:twolist`, GELU**, any number of outputs. -/
theorem twoListMulti_gelu (hd : ∀ ℓ, 0 < d ℓ) (h0 : 2 ≤ d 0) (wb : Prop) :
    TwoListConclusionMulti d wb Dilation.gelu :=
  twoListMulti_of_indep3 hd h0 Dilation.analyticOnNhd_gelu Dilation.indep3_gelu wb

/-- **`app-s-cor:twolist`, SiLU**, any number of outputs. -/
theorem twoListMulti_silu (hd : ∀ ℓ, 0 < d ℓ) (h0 : 2 ≤ d 0) (wb : Prop) :
    TwoListConclusionMulti d wb Dilation.silu :=
  twoListMulti_of_indep3 hd h0 (Dilation.analyticOnNhd_swish 1) Dilation.indep3_silu wb

/-- **`app-s-cor:twolist`, Mish**, any number of outputs. -/
theorem twoListMulti_mish (hd : ∀ ℓ, 0 < d ℓ) (h0 : 2 ≤ d 0) (wb : Prop) :
    TwoListConclusionMulti d wb Dilation.mish :=
  twoListMulti_of_indep3 hd h0 Dilation.analyticOnNhd_mish Dilation.indep3_mish wb

/-- **`app-s-cor:twolist`, `sin`**, any number of outputs. -/
theorem twoListMulti_sin (hd : ∀ ℓ, 0 < d ℓ) (h0 : 2 ≤ d 0) (wb : Prop) :
    TwoListConclusionMulti d wb Real.sin :=
  twoListMulti_of_indep3 hd h0 Real.analyticOnNhd_sin Dilation.indep3_sin wb

end Kinks

end ConservationLaws
