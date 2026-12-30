/-
Challenge: Corollary app-s-cor:list on every directed acyclic graph, with any set of biased
vertices: for tanh, the sigmoid, sin, softplus, SiLU, Swish (β ≠ 0), Mish and GELU (definitions
copied below), N(θ) = 0 for generic θ and every conservation law on a connected set is constant.
Solutions: ConservationLaws.Graph.kernel_eq_bot_generic_tanh, …, IsLaw.eq_gelu
(ConservationLaws/Kernel/List.lean).
-/
import ComparatorChallenges.Defs.Network
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

namespace ConservationLaws

namespace Dilation

open scoped Topology

open Polynomial Filter Real

/-- Swish with parameter `β`: `z / (1 + e^{-βz}) = z · sigmoid(βz)`. -/
noncomputable def swish (β : ℝ) (z : ℝ) : ℝ := z * Real.sigmoid (β * z)

/-- SiLU `z / (1 + e^{-z})`, Swish with `β = 1`. -/
noncomputable def silu : ℝ → ℝ := swish 1

/-- Softplus `log(1 + e^z)`. -/
noncomputable def softplus (z : ℝ) : ℝ := Real.log (1 + Real.exp z)

end Dilation

end ConservationLaws

namespace ConservationLaws

namespace Dilation

open scoped Topology

open Polynomial Filter Real

/-- Mish, `z · tanh(log(1 + e^z))`. -/
noncomputable def mish (z : ℝ) : ℝ := z * Real.tanh (Real.log (1 + Real.exp z))

end Dilation

end ConservationLaws

namespace ConservationLaws

namespace Dilation

open scoped Topology

open Polynomial Filter Real MeasureTheory

/-- The density of the standard normal law, `φ(z) = e^{-z²/2}/√(2π)`. -/
noncomputable def normPDF (z : ℝ) : ℝ := Real.exp (-(z ^ 2 / 2)) / Real.sqrt (2 * π)

/-- The distribution function of the standard normal law, `Φ(z) = ∫_{-∞}^z φ`. -/
noncomputable def normCDF (z : ℝ) : ℝ := ∫ t in Set.Iic z, normPDF t

/-- GELU, `z Φ(z)`. -/
noncomputable def gelu (z : ℝ) : ℝ := z * normCDF z

end Dilation

end ConservationLaws

namespace ConservationLaws

namespace Graph

open scoped Classical

open ConservationLaws.Dilation

variable {V : Type*} [Fintype V] {G : Graph V}

/-- **Corollary `app-s-cor:list`, `tanh`.** -/
theorem kernel_eq_bot_generic_tanh :
    ∃ g : G.Param → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 → (G.family Real.tanh ∅).kernel θ = ⊥ := sorry

/-- **Corollary `app-s-cor:list`, the sigmoid.** -/
theorem kernel_eq_bot_generic_sigmoid :
    ∃ g : G.Param → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 → (G.family Real.sigmoid ∅).kernel θ = ⊥ := sorry

/-- **Corollary `app-s-cor:list`, `sin`.** -/
theorem kernel_eq_bot_generic_sin :
    ∃ g : G.Param → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 → (G.family Real.sin ∅).kernel θ = ⊥ := sorry

/-- **Corollary `app-s-cor:list`, softplus `log(1 + e^z)`.** -/
theorem kernel_eq_bot_generic_softplus :
    ∃ g : G.Param → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 → (G.family softplus ∅).kernel θ = ⊥ := sorry

/-- **Corollary `app-s-cor:list`, Swish `z / (1 + e^{-βz})`, `β ≠ 0`.** -/
theorem kernel_eq_bot_generic_swish {β : ℝ} (hβ : β ≠ 0) :
    ∃ g : G.Param → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 → (G.family (swish β) ∅).kernel θ = ⊥ := sorry

/-- **Corollary `app-s-cor:list`, SiLU `z / (1 + e^{-z})`.** -/
theorem kernel_eq_bot_generic_silu :
    ∃ g : G.Param → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 → (G.family silu ∅).kernel θ = ⊥ := sorry

/-- **Corollary `app-s-cor:list`, Mish `z tanh(log(1 + e^z))`.** -/
theorem kernel_eq_bot_generic_mish :
    ∃ g : G.Param → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 → (G.family mish ∅).kernel θ = ⊥ := sorry

/-- **Corollary `app-s-cor:list`, GELU `z Φ(z)`.** -/
theorem kernel_eq_bot_generic_gelu :
    ∃ g : G.Param → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 → (G.family gelu ∅).kernel θ = ⊥ := sorry

section Laws

variable {U : Set G.Param} {H : G.Param → ℝ} {θ θ' : G.Param}

/-- **Corollary `app-s-cor:list`, `tanh`: no nonconstant conservation law.** -/
theorem IsLaw.eq_tanh (hH : (G.family Real.tanh ∅).IsLaw U H) (hU : IsPreconnected U)
    (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' := sorry

/-- **Corollary `app-s-cor:list`, the sigmoid: no nonconstant conservation law.** -/
theorem IsLaw.eq_sigmoid (hH : (G.family Real.sigmoid ∅).IsLaw U H) (hU : IsPreconnected U)
    (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' := sorry

/-- **Corollary `app-s-cor:list`, `sin`: no nonconstant conservation law.** -/
theorem IsLaw.eq_sin (hH : (G.family Real.sin ∅).IsLaw U H) (hU : IsPreconnected U)
    (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' := sorry

/-- **Corollary `app-s-cor:list`, softplus: no nonconstant conservation law.** -/
theorem IsLaw.eq_softplus (hH : (G.family softplus ∅).IsLaw U H) (hU : IsPreconnected U)
    (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' := sorry

/-- **Corollary `app-s-cor:list`, Swish with `β ≠ 0`: no nonconstant conservation law.** -/
theorem IsLaw.eq_swish {β : ℝ} (hβ : β ≠ 0) (hH : (G.family (swish β) ∅).IsLaw U H)
    (hU : IsPreconnected U) (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' := sorry

/-- **Corollary `app-s-cor:list`, SiLU: no nonconstant conservation law.** -/
theorem IsLaw.eq_silu (hH : (G.family silu ∅).IsLaw U H) (hU : IsPreconnected U)
    (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' := sorry

/-- **Corollary `app-s-cor:list`, Mish: no nonconstant conservation law.** -/
theorem IsLaw.eq_mish (hH : (G.family mish ∅).IsLaw U H) (hU : IsPreconnected U)
    (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' := sorry

/-- **Corollary `app-s-cor:list`, GELU: no nonconstant conservation law.** -/
theorem IsLaw.eq_gelu (hH : (G.family gelu ∅).IsLaw U H) (hU : IsPreconnected U)
    (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' := sorry

end Laws

end Graph

end ConservationLaws
