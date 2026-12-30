/-
Challenge: Theorem app-thm:known (2) (= Corollary app-s-cor:list): for softplus, SiLU, Swish
(β ≠ 0), Mish and GELU (definitions copied below), in every architecture with h ≥ 2, with or
without biases, the tangent kernel N(θ) vanishes off the zero set of a nonzero real-analytic
function, and every conservation law on a connected set is constant (KnownTwo, copied below).
Solutions: ConservationLaws.DeepKernel.known_two_softplus, known_two_silu, known_two_swish,
known_two_mish, known_two_gelu_holds (ConservationLaws/DeepKernel/Known.lean).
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

open Set Dilation

open scoped Classical

namespace DeepKernel

variable {h : ℕ} {d : Fin (h + 1) → ℕ}

/-- The conclusion of Corollary `app-s-cor:list` for an activation `σ` and an architecture:
`N(θ) = 0` off the zero set of an analytic function `g ≢ 0`, and every conservation law on a
connected set is constant. -/
def KnownTwo (σ : ℝ → ℝ) (d : Fin (h + 1) → ℕ) (wb : Prop) : Prop :=
  (∃ g : (layered d wb).Param → ℝ, AnalyticOnNhd ℝ g univ ∧ (∃ θ, g θ ≠ 0) ∧
    ∀ θ, g θ ≠ 0 → ((layered d wb).family σ ∅).kernel θ = ⊥) ∧
  ∀ (U : Set (layered d wb).Param) (H : (layered d wb).Param → ℝ), IsPreconnected U →
    ((layered d wb).family σ ∅).IsLaw U H → ∀ θ ∈ U, ∀ θ' ∈ U, H θ = H θ'

/-- **`app-thm:known` (2), softplus** (`app-s-cor:list`). -/
theorem known_two_softplus (wb : Prop) (hh : 2 ≤ h) (hd : ∀ ℓ, 0 < d ℓ) :
    KnownTwo softplus d wb := sorry

/-- **`app-thm:known` (2), Swish** `z ς(βz)`, `β ≠ 0` (`app-s-cor:list`). -/
theorem known_two_swish {β : ℝ} (hβ : β ≠ 0) (wb : Prop) (hh : 2 ≤ h) (hd : ∀ ℓ, 0 < d ℓ) :
    KnownTwo (swish β) d wb := sorry

/-- **`app-thm:known` (2), SiLU** (`app-s-cor:list`). -/
theorem known_two_silu (wb : Prop) (hh : 2 ≤ h) (hd : ∀ ℓ, 0 < d ℓ) :
    KnownTwo silu d wb := sorry

/-- **`app-thm:known` (2), Mish** (`app-s-cor:list`). -/
theorem known_two_mish (wb : Prop) (hh : 2 ≤ h) (hd : ∀ ℓ, 0 < d ℓ) :
    KnownTwo mish d wb := sorry

/-- **`app-thm:known` (2), GELU** (`app-s-cor:list`), without hypothesis. -/
theorem known_two_gelu_holds (wb : Prop) (hh : 2 ≤ h) (hd : ∀ ℓ, 0 < d ℓ) :
    KnownTwo gelu d wb := sorry

end DeepKernel

end ConservationLaws
