/-
**Corollary `app-s-cor:twolist`** and **Theorem `app-thm:known` (1)**
(sections/appendix/c-no-laws.tex): for `d_0 ≥ 2` and every width, two-layer networks
`(d_0, m, 1)` with or without biases have `N(θ) = 0` at a generic parameter and no
nonconstant conservation law on a connected open set, for `tanh`, the sigmoid, softplus,
GELU, SiLU, Mish, ELU and `sin`; the same for `e^z` without biases, and for every real-analytic
`σ` which is not a polynomial (without biases), respectively not a polynomial plus `c e^{λ z}`
(with biases).

The conclusion is `TwoListConclusion d hd wb σ`: the explicit polynomial `goodPoly` of the
parameters is analytic and its nonvanishing set is dense (so its zero set is a proper analytic
subset); `N(θ) = 0` wherever `goodPoly θ ≠ 0`; every conservation law on a preconnected set is
constant. Kernels and laws are those of `family σ {0}` (inputs with all pre-activations
`≠ 0`, the convention for a kink at `0`); for smooth `σ` this asks less of a law, so the no-law
statement is stronger.

* `twoList_of_notResonantFor`: the general statement from `app-s-thm:two` (i).
* `twoList_elu` (`α ≠ 0`; the paper has `α = 1`), `twoList_exp_withoutBiases`,
  `twoList_withoutBiases_of_analytic`, `twoList_withBiases_of_analytic`, and
  `twoList_tanh`, `twoList_sigmoid`, `twoList_softplus`, `twoList_gelu`, `twoList_silu`,
  `twoList_mish`, `twoList_sin` (each with or without biases, through `Dilation.Indep3`:
  `1, σ, σ'` independent over the polynomials excludes `σ = p + c e^{λ z}`).
-/
import ConservationLaws.TwoLayer.Known
import ConservationLaws.TwoLayer.Elu
import ConservationLaws.Dilation.KnownActivations
import ConservationLaws.Dilation.Mish
import ConservationLaws.Dilation.Gelu

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace TwoLayer

open scoped Topology Classical
open Polynomial Set Filter

variable {d : Fin 3 → ℕ}

/-- The conclusion of Corollary `app-s-cor:twolist` for the two-layer architecture `d`
(`d 2 = 1`), with (`wb = True`) or without (`wb = False`) biases, and the activation `σ`. -/
structure TwoListConclusion (d : Fin 3 → ℕ) (hd : ∀ ℓ, 0 < d ℓ) (wb : Prop) (σ : ℝ → ℝ) :
    Prop where
  /-- `goodPoly` is analytic (a polynomial) in the parameters. -/
  analytic : AnalyticOnNhd ℝ (goodPoly (wb := wb) hd) univ
  /-- Its nonvanishing set is dense: the bad set is a proper analytic subset. -/
  dense : Dense {θ : (layered d wb).Param | goodPoly hd θ ≠ 0}
  /-- `N(θ) = 0` outside of the bad set. -/
  kernel : ∀ θ : (layered d wb).Param, goodPoly hd θ ≠ 0 →
    ((layered d wb).family σ {0}).kernel θ = ⊥
  /-- No nonconstant conservation law on a connected open set. -/
  noLaw : ∀ (U : Set (layered d wb).Param) (H : (layered d wb).Param → ℝ),
    ((layered d wb).family σ {0}).IsLaw U H → IsPreconnected U →
      ∀ θ ∈ U, ∀ θ' ∈ U, H θ = H θ'

theorem NotResonantFor.of_true {σ : ℝ → ℝ} (h : NotResonantFor True σ) (wb : Prop) :
    NotResonantFor wb σ :=
  fun A B Γ q _ hq => h A B Γ q (Or.inl trivial) hq

/-- **`app-s-thm:two` (i)** in the form of the conclusion of `app-s-cor:twolist`. -/
theorem twoList_of_notResonantFor (hd : ∀ ℓ, 0 < d ℓ) (hout : d 2 = 1) (h0 : 2 ≤ d 0)
    {wb : Prop} {σ : ℝ → ℝ} (hσ : ∀ y, y ≠ 0 → AnalyticAt ℝ σ y)
    (hnp : ¬ PolyOn σ (Ioi 0) ∨ ¬ PolyOn σ (Iio 0)) (hres : NotResonantFor wb σ) :
    TwoListConclusion d hd wb σ where
  analytic := analytic_goodPoly hd
  dense := dense_goodPoly hd h0
  kernel θ hθ := by
    obtain ⟨ha, hw, hpar⟩ := hyp_of_goodPoly hd hθ
    exact kernel_eq_bot hd hout hσ hnp hres θ ha hw hpar
  noLaw _ _ hH hU _ hθ _ hθ' := eq_of_isLaw hd hout h0 hσ hnp hres hH hU hθ hθ'

/-- A globally polynomial `σ` is resonant: `1 · σ + 0 · σ' = σ`. -/
theorem not_isPoly_of_notResonantFor {wb : Prop} {σ : ℝ → ℝ} (h : NotResonantFor wb σ) :
    ¬ AnalyticStatement.IsPoly σ := by
  rintro ⟨p, rfl⟩
  have := (h 1 0 0 p (Or.inr rfl) fun z _ => by simp).1
  exact one_ne_zero this

/-! ### ELU and `e^z` -/

/-- **Corollary `app-s-cor:twolist`, ELU**, with or without biases: `elu α` with `α ≠ 0` (the
paper: `α = 1`). -/
theorem twoList_elu (hd : ∀ ℓ, 0 < d ℓ) (hout : d 2 = 1) (h0 : 2 ≤ d 0) {α : ℝ} (hα : α ≠ 0)
    (wb : Prop) : TwoListConclusion d hd wb (elu α) :=
  twoList_of_notResonantFor hd hout h0 (fun _ hy => analyticAt_elu α hy)
    (Or.inr (not_polyOn_Iio_elu hα)) (notResonantFor_elu hα wb)

/-- **Corollary `app-s-cor:twolist`, `e^z` without biases.** -/
theorem twoList_exp_withoutBiases (hd : ∀ ℓ, 0 < d ℓ) (hout : d 2 = 1) (h0 : 2 ≤ d 0) :
    TwoListConclusion d hd False Real.exp :=
  twoList_of_notResonantFor hd hout h0 (fun _ _ => analyticAt_rexp)
    (Or.inr not_polyOn_Iio_exp) notResonantFor_exp

/-! ### Real-analytic activations -/

/-- **`app-thm:known` (1) / `app-s-cor:twolist`, without biases**: `σ` real-analytic and not a
polynomial. -/
theorem twoList_withoutBiases_of_analytic (hd : ∀ ℓ, 0 < d ℓ) (hout : d 2 = 1) (h0 : 2 ≤ d 0)
    {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ) (hP : ¬ AnalyticStatement.IsPoly σ) :
    TwoListConclusion d hd False σ :=
  twoList_of_notResonantFor hd hout h0 (fun y _ => hσ y (mem_univ y))
    (Or.inl (not_polyOn_Ioi hσ hP))
    (notResonantFor_false fun h => hP ((Dilation.resonant_iff_isPoly hσ).mp h))

/-- **`app-thm:known` (1) / `app-s-cor:twolist`, with biases**: `σ` real-analytic and not of the
form `p(z) + c e^{λ z}` (`p` a polynomial, `c = 0` allowed). -/
theorem twoList_withBiases_of_analytic (hd : ∀ ℓ, 0 < d ℓ) (hout : d 2 = 1) (h0 : 2 ≤ d 0)
    {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hE : ¬ ∃ (p : ℝ[X]) (c l : ℝ), σ = fun z => p.eval z + c * Real.exp (l * z)) :
    TwoListConclusion d hd True σ := by
  have hP : ¬ AnalyticStatement.IsPoly σ := by
    rintro ⟨p, rfl⟩
    exact hE ⟨p, 0, 0, by simp⟩
  exact twoList_of_notResonantFor hd hout h0 (fun y _ => hσ y (mem_univ y))
    (Or.inl (not_polyOn_Ioi hσ hP))
    (notResonantFor_true fun h => hE ((Dilation.resonantBiases_iff hσ).mp h))

/-- If `1, σ, σ'` are independent over the polynomials (`Dilation.Indep3`), a real-analytic `σ`
is not resonant with biases; in particular it is not of the form `p(z) + c e^{λ z}`. -/
theorem notResonantFor_of_indep3 {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (h : Dilation.Indep3 σ) (wb : Prop) : NotResonantFor wb σ := by
  intro A B Γ q _ hq
  have hg := Dilation.resonance_global hσ hq
  have hP := h ![-q, C A, C B * X + C Γ] (Eventually.of_forall fun z => by
    simp only [Fin.sum_univ_three, Dilation.f3, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, eval_neg, eval_C, eval_add,
      eval_mul, eval_X]
    linarith [hg z])
  have h1 := congrFun hP 1
  have h2 := congrFun hP 2
  simp only [Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    Pi.zero_apply] at h1 h2
  have e0 := congrArg (eval 0) h2
  have e1 := congrArg (eval 1) h2
  simp only [eval_add, eval_mul, eval_C, eval_X, eval_zero] at e0 e1
  exact ⟨C_eq_zero.mp h1, by linarith, by linarith⟩

/-- `app-s-cor:twolist` for an analytic `σ` with `Dilation.Indep3 σ`, with or without biases. -/
theorem twoList_of_indep3 (hd : ∀ ℓ, 0 < d ℓ) (hout : d 2 = 1) (h0 : 2 ≤ d 0)
    {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ) (h : Dilation.Indep3 σ) (wb : Prop) :
    TwoListConclusion d hd wb σ :=
  twoList_of_notResonantFor hd hout h0 (fun y _ => hσ y (mem_univ y))
    (Or.inl (not_polyOn_Ioi hσ (not_isPoly_of_notResonantFor (notResonantFor_of_indep3 hσ h wb))))
    (notResonantFor_of_indep3 hσ h wb)

/-! ### The list of the corollary -/

/-- **`app-s-cor:twolist`, `tanh`.** -/
theorem twoList_tanh (hd : ∀ ℓ, 0 < d ℓ) (hout : d 2 = 1) (h0 : 2 ≤ d 0) (wb : Prop) :
    TwoListConclusion d hd wb Real.tanh :=
  twoList_of_indep3 hd hout h0 Dilation.analyticOnNhd_tanh Dilation.indep3_tanh wb

/-- **`app-s-cor:twolist`, the sigmoid.** -/
theorem twoList_sigmoid (hd : ∀ ℓ, 0 < d ℓ) (hout : d 2 = 1) (h0 : 2 ≤ d 0) (wb : Prop) :
    TwoListConclusion d hd wb Real.sigmoid :=
  twoList_of_indep3 hd hout h0 _root_.analyticOnNhd_sigmoid Dilation.indep3_sigmoid wb

/-- **`app-s-cor:twolist`, softplus `log(1 + e^z)`.** -/
theorem twoList_softplus (hd : ∀ ℓ, 0 < d ℓ) (hout : d 2 = 1) (h0 : 2 ≤ d 0) (wb : Prop) :
    TwoListConclusion d hd wb Dilation.softplus :=
  twoList_of_indep3 hd hout h0 Dilation.analyticOnNhd_softplus Dilation.indep3_softplus wb

/-- **`app-s-cor:twolist`, GELU `z Φ(z)`.** -/
theorem twoList_gelu (hd : ∀ ℓ, 0 < d ℓ) (hout : d 2 = 1) (h0 : 2 ≤ d 0) (wb : Prop) :
    TwoListConclusion d hd wb Dilation.gelu :=
  twoList_of_indep3 hd hout h0 Dilation.analyticOnNhd_gelu Dilation.indep3_gelu wb

/-- **`app-s-cor:twolist`, SiLU `z / (1 + e^{-z})`.** -/
theorem twoList_silu (hd : ∀ ℓ, 0 < d ℓ) (hout : d 2 = 1) (h0 : 2 ≤ d 0) (wb : Prop) :
    TwoListConclusion d hd wb Dilation.silu :=
  twoList_of_indep3 hd hout h0 (Dilation.analyticOnNhd_swish 1) Dilation.indep3_silu wb

/-- **`app-s-cor:twolist`, Mish `z tanh(log(1 + e^z))`.** -/
theorem twoList_mish (hd : ∀ ℓ, 0 < d ℓ) (hout : d 2 = 1) (h0 : 2 ≤ d 0) (wb : Prop) :
    TwoListConclusion d hd wb Dilation.mish :=
  twoList_of_indep3 hd hout h0 Dilation.analyticOnNhd_mish Dilation.indep3_mish wb

/-- **`app-s-cor:twolist`, `sin`.** -/
theorem twoList_sin (hd : ∀ ℓ, 0 < d ℓ) (hout : d 2 = 1) (h0 : 2 ≤ d 0) (wb : Prop) :
    TwoListConclusion d hd wb Real.sin :=
  twoList_of_indep3 hd hout h0 Real.analyticOnNhd_sin Dilation.indep3_sin wb

end TwoLayer

end ConservationLaws
