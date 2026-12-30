/-
Corollary `app-s-cor:list` (sections/appendix/c-no-laws.tex, Section `app-sec:kernel`): for
`tanh`, the sigmoid, `sin`, softplus `log(1 + e^z)`, SiLU `z / (1 + e^{-z})`, Swish
`z / (1 + e^{-βz})` with `β ≠ 0`, Mish `z tanh(log(1 + e^z))` and GELU `z Φ(z)`, the kernel
`N(θ)` vanishes for generic `θ`, on every directed acyclic graph, with any set of biased
vertices (in particular with and without biases), and every conservation law on a connected
open set is constant.

Each statement is Theorem `app-thm:kernel` (a) (`Graph.kernel_eq_bot_generic_of_indep3`,
`Graph.IsLaw.eq_of_indep3`) together with the independence of `1, σ, σ'` over the polynomials,
which is the content of the proof of the corollary (`Dilation.indep3_tanh`,
`Dilation.indep3_sigmoid`, `Dilation.indep3_sin`, `Dilation.indep3_softplus`,
`Dilation.indep3_silu`, `Dilation.indep3_swish`, `Dilation.indep3_mish`,
`Dilation.indep3_gelu`). No further hypothesis enters; in particular the statements for
`tanh` and the sigmoid do not use the result of Grohs and Troedler.

"Generic" means: there is a real-analytic function `g ≢ 0` on the parameter space with
`N(θ) = 0` wherever `g(θ) ≠ 0`.
-/
import ConservationLaws.Kernel.Analytic
import ConservationLaws.Dilation.Examples
import ConservationLaws.Dilation.KnownActivations
import ConservationLaws.Dilation.Mish
import ConservationLaws.Dilation.Gelu

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Graph

open scoped Classical
open ConservationLaws.Dilation

variable {V : Type*} [Fintype V] {G : Graph V}

/-! ### The kernel vanishes for generic parameters -/

/-- **Corollary `app-s-cor:list`, `tanh`.** -/
theorem kernel_eq_bot_generic_tanh :
    ∃ g : G.Param → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 → (G.family Real.tanh ∅).kernel θ = ⊥ :=
  kernel_eq_bot_generic_of_indep3 analyticOnNhd_tanh indep3_tanh

/-- **Corollary `app-s-cor:list`, the sigmoid.** -/
theorem kernel_eq_bot_generic_sigmoid :
    ∃ g : G.Param → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 → (G.family Real.sigmoid ∅).kernel θ = ⊥ :=
  kernel_eq_bot_generic_of_indep3 _root_.analyticOnNhd_sigmoid indep3_sigmoid

/-- **Corollary `app-s-cor:list`, `sin`.** -/
theorem kernel_eq_bot_generic_sin :
    ∃ g : G.Param → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 → (G.family Real.sin ∅).kernel θ = ⊥ :=
  kernel_eq_bot_generic_of_indep3 Real.analyticOnNhd_sin indep3_sin

/-- **Corollary `app-s-cor:list`, softplus `log(1 + e^z)`.** -/
theorem kernel_eq_bot_generic_softplus :
    ∃ g : G.Param → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 → (G.family softplus ∅).kernel θ = ⊥ :=
  kernel_eq_bot_generic_of_indep3 analyticOnNhd_softplus indep3_softplus

/-- **Corollary `app-s-cor:list`, Swish `z / (1 + e^{-βz})`, `β ≠ 0`.** -/
theorem kernel_eq_bot_generic_swish {β : ℝ} (hβ : β ≠ 0) :
    ∃ g : G.Param → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 → (G.family (swish β) ∅).kernel θ = ⊥ :=
  kernel_eq_bot_generic_of_indep3 (analyticOnNhd_swish β) (indep3_swish hβ)

/-- **Corollary `app-s-cor:list`, SiLU `z / (1 + e^{-z})`.** -/
theorem kernel_eq_bot_generic_silu :
    ∃ g : G.Param → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 → (G.family silu ∅).kernel θ = ⊥ :=
  kernel_eq_bot_generic_of_indep3 (analyticOnNhd_swish 1) indep3_silu

/-- **Corollary `app-s-cor:list`, Mish `z tanh(log(1 + e^z))`.** -/
theorem kernel_eq_bot_generic_mish :
    ∃ g : G.Param → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 → (G.family mish ∅).kernel θ = ⊥ :=
  kernel_eq_bot_generic_of_indep3 analyticOnNhd_mish indep3_mish

/-- **Corollary `app-s-cor:list`, GELU `z Φ(z)`.** -/
theorem kernel_eq_bot_generic_gelu :
    ∃ g : G.Param → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 → (G.family gelu ∅).kernel θ = ⊥ :=
  kernel_eq_bot_generic_of_indep3 analyticOnNhd_gelu indep3_gelu

/-! ### No nonconstant conservation law on a connected open set -/

section Laws

variable {U : Set G.Param} {H : G.Param → ℝ} {θ θ' : G.Param}

/-- **Corollary `app-s-cor:list`, `tanh`: no nonconstant conservation law.** -/
theorem IsLaw.eq_tanh (hH : (G.family Real.tanh ∅).IsLaw U H) (hU : IsPreconnected U)
    (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' :=
  IsLaw.eq_of_indep3 analyticOnNhd_tanh indep3_tanh hH hU hθ hθ'

/-- **Corollary `app-s-cor:list`, the sigmoid: no nonconstant conservation law.** -/
theorem IsLaw.eq_sigmoid (hH : (G.family Real.sigmoid ∅).IsLaw U H) (hU : IsPreconnected U)
    (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' :=
  IsLaw.eq_of_indep3 _root_.analyticOnNhd_sigmoid indep3_sigmoid hH hU hθ hθ'

/-- **Corollary `app-s-cor:list`, `sin`: no nonconstant conservation law.** -/
theorem IsLaw.eq_sin (hH : (G.family Real.sin ∅).IsLaw U H) (hU : IsPreconnected U)
    (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' :=
  IsLaw.eq_of_indep3 Real.analyticOnNhd_sin indep3_sin hH hU hθ hθ'

/-- **Corollary `app-s-cor:list`, softplus: no nonconstant conservation law.** -/
theorem IsLaw.eq_softplus (hH : (G.family softplus ∅).IsLaw U H) (hU : IsPreconnected U)
    (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' :=
  IsLaw.eq_of_indep3 analyticOnNhd_softplus indep3_softplus hH hU hθ hθ'

/-- **Corollary `app-s-cor:list`, Swish with `β ≠ 0`: no nonconstant conservation law.** -/
theorem IsLaw.eq_swish {β : ℝ} (hβ : β ≠ 0) (hH : (G.family (swish β) ∅).IsLaw U H)
    (hU : IsPreconnected U) (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' :=
  IsLaw.eq_of_indep3 (analyticOnNhd_swish β) (indep3_swish hβ) hH hU hθ hθ'

/-- **Corollary `app-s-cor:list`, SiLU: no nonconstant conservation law.** -/
theorem IsLaw.eq_silu (hH : (G.family silu ∅).IsLaw U H) (hU : IsPreconnected U)
    (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' :=
  IsLaw.eq_of_indep3 (analyticOnNhd_swish 1) indep3_silu hH hU hθ hθ'

/-- **Corollary `app-s-cor:list`, Mish: no nonconstant conservation law.** -/
theorem IsLaw.eq_mish (hH : (G.family mish ∅).IsLaw U H) (hU : IsPreconnected U)
    (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' :=
  IsLaw.eq_of_indep3 analyticOnNhd_mish indep3_mish hH hU hθ hθ'

/-- **Corollary `app-s-cor:list`, GELU: no nonconstant conservation law.** -/
theorem IsLaw.eq_gelu (hH : (G.family gelu ∅).IsLaw U H) (hU : IsPreconnected U)
    (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' :=
  IsLaw.eq_of_indep3 analyticOnNhd_gelu indep3_gelu hH hU hθ hθ'

end Laws

end Graph

end ConservationLaws
