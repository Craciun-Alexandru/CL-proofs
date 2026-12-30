/-
Challenge: Proposition prop:drift and Lemma arch-lem:shared on a directed acyclic graph. The
defect of σ for (p, q, r) is Δ(z) = (p z + q) σ'(z) - r σ(z) (defect). For a hidden neuron v,
the forward pass in which the activation σ(u_v) is replaced by σ(u_v) + ε wherever it is used
is preShift, and the total derivative of a function g of the outputs with respect to the
activation of v is ∂g/∂a_v = d/dε g(u_o(ε))_o at ε = 0 (gPartial; actPartial for one output).
(1) Lemma arch-lem:shared: for v biased or q = 0, at an admissible input and for g
differentiable at the output, ⟨ζ_v(θ), ∇_θ g(f_θ(x))⟩ = (∂g/∂a_v) Δ(u_v); σ is only asked to be
differentiable off the set K. (2) Equation eq:drift: along θ'(t) = -∇L(θ(t)), with
L = ∑_j ℓ_j(f_θ(x_j)) (loss), d/dt Λ_v(θ(t)) = -∑_j δ_v(x_j) Δ(u_v(x_j)) with δ_v = ∂ℓ_j/∂a_v,
and if |Δ| ≤ M, |Λ_v(θ(T)) - Λ_v(θ(0))| ≤ M ∫_0^T ∑_j |δ_v(x_j)| dt. (3) For (p, q, r) =
(1, 0, 1): the defect of softplus σ_β(z) = β⁻¹ log(1 + e^{βz}) (softplusβ) is -β⁻¹ H(s), s the
sigmoid of βz and H the binary entropy, and lies in [-(log 2)/β, 0); the defect of GELU is
z² φ(z) ∈ [0, √(2/π) e^{-1}], with equality at z = √2; the defect of SiLU is z² s (1 - s) ∈
[0, 11/25]; the defect of β⁻¹ σ(βz) is β⁻¹ Δ(βz) (for a general triple, with q replaced by βq).
The activations are copied below.
Solutions: ConservationLaws.Drift.inner_zeta_gradient_comp, inner_zeta_field_eq
(ConservationLaws/Drift/Shared.lean), hasDerivAt_Lambda_flow, abs_Lambda_flow_sub_le
(ConservationLaws/Drift/Flow.lean), defect_softplusβ, defect_softplusβ_eq_neg_binEntropy,
defect_softplusβ_mem, abs_defect_softplusβ_le, defect_softplusβ_zero
(ConservationLaws/Drift/Softplus.lean), defect_rescale, defect_rescale_one, defect_gelu,
defect_gelu_mem, defect_gelu_sqrt_two, defect_silu, defect_silu_mem
(ConservationLaws/Drift/Defects.lean).
-/
import ComparatorChallenges.Defs.Balance
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

namespace ConservationLaws

namespace Dilation

open scoped Topology

open Polynomial Filter Real

/-- Swish with parameter `β`: `z / (1 + e^{-βz}) = z · sigmoid(βz)`. -/
noncomputable def swish (β : ℝ) (z : ℝ) : ℝ := z * Real.sigmoid (β * z)

/-- SiLU `z / (1 + e^{-z})`, Swish with `β = 1`. -/
noncomputable def silu : ℝ → ℝ := swish 1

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

namespace Drift

open scoped RealInnerProductSpace Gradient Topology Classical

open Finset Graph

variable {V : Type*} [Fintype V] {G : Graph V}

/-- **The defect** `Δ(z) = (p z + q) σ'(z) - r σ(z)` of the activation `σ` for the triple
`(p, q, r)`. Property (H) with `(p, q, r)` is the vanishing of the defect. -/
noncomputable def defect (σ : ℝ → ℝ) (p q r : ℝ) (z : ℝ) : ℝ :=
  (p * z + q) * deriv σ z - r * σ z

variable (G) in
/-- **The perturbed forward pass**: the pre-activations of the network in which the activation
of the vertex `v` is replaced by `σ(u_v) + ε` in the pre-activations of its successors. -/
noncomputable def preShift (σ : ℝ → ℝ) (θ : G.Param) (x : G.Input → ℝ) (v : V) (ε : ℝ) :
    V → ℝ :=
  G.acyclic.fix fun t rec =>
    (∑ a, if h : G.adj a t then
        weight θ a t * ((if ha : G.IsInput a then x ⟨a, ha⟩ else σ (rec a h))
          + if a = v then ε else 0) else 0)
      + bias θ t

variable (G) in
/-- **The total derivative of the pre-activation `u_o` with respect to the activation of `v`**:
`∂u_o/∂a_v = d/dε u_o(ε) |_{ε = 0}` for the perturbed forward pass. For an output `o` this is
`∂f^o/∂a_v`. -/
noncomputable def actPartial (σ : ℝ → ℝ) (θ : G.Param) (x : G.Input → ℝ) (v o : V) : ℝ :=
  deriv (fun ε => preShift G σ θ x v ε o) 0

variable (G) in
/-- **The total derivative of a function `g` of the outputs with respect to the activation of
`v`**: `∂g/∂a_v = d/dε g(u_o(ε))_o |_{ε = 0}` for the perturbed forward pass. -/
noncomputable def gPartial (σ : ℝ → ℝ) (θ : G.Param) (x : G.Input → ℝ) (v : V)
    (g : (G.Output → ℝ) → ℝ) : ℝ :=
  deriv (fun ε => g fun o : G.Output => preShift G σ θ x v ε o) 0

/-- **Lemma `arch-lem:shared`, one output.** Let `v` be a hidden neuron which is biased, or let
`q = 0`. At an admissible input `x`, for every output `o`,
`⟨ζ_v(θ), ∇_θ f^o_θ(x)⟩ = (∂f^o/∂a_v) Δ(u_v)`. -/
theorem inner_zeta_field_eq {σ : ℝ → ℝ} (p q r : ℝ) {K : Set ℝ}
    (hK : ∀ z, z ∉ K → DifferentiableAt ℝ σ z) {v : V} (hv : G.IsHidden v)
    (hbias : G.biased v ∨ q = 0) {θ : G.Param} {x : G.Input → ℝ}
    (hx : x ∈ G.admissible σ K θ) (o : G.Output) :
    ⟪zeta p q r v θ, (G.family σ K).field θ x o⟫
      = actPartial G σ θ x v o * defect σ p q r (G.pre σ θ x v) := sorry

/-- **Lemma `arch-lem:shared`** (on a directed acyclic graph). Let `v` be a hidden neuron which
is biased, or let `q = 0`, let `x` be an admissible input and `g` a function of the outputs,
differentiable at `f_θ(x)`. Then
`⟨ζ_v(θ), ∇_θ g(f_θ(x))⟩ = (∂g/∂a_v) Δ(u_v)`, where `∂g/∂a_v` is the total derivative of `g`
with respect to the activation of `v` (`gPartial`) and `Δ(z) = (p z + q) σ'(z) - r σ(z)`. -/
theorem inner_zeta_gradient_comp {σ : ℝ → ℝ} (p q r : ℝ) {K : Set ℝ}
    (hK : ∀ z, z ∉ K → DifferentiableAt ℝ σ z) {v : V} (hv : G.IsHidden v)
    (hbias : G.biased v ∨ q = 0) {θ : G.Param} {x : G.Input → ℝ}
    (hx : x ∈ G.admissible σ K θ) {g : (G.Output → ℝ) → ℝ}
    (hg : DifferentiableAt ℝ g fun o : G.Output => G.pre σ θ x o) :
    ⟪zeta p q r v θ, ∇ (fun θ' : G.Param => g fun o : G.Output => G.pre σ θ' x o) θ⟫
      = gPartial G σ θ x v g * defect σ p q r (G.pre σ θ x v) := sorry

end Drift

end ConservationLaws

namespace ConservationLaws

namespace Drift

open scoped RealInnerProductSpace Gradient Topology Classical

open Finset Graph Set MeasureTheory

variable {V : Type*} [Fintype V] {G : Graph V}

variable (G) in
/-- **The loss** `L(θ) = ∑_j ℓ_j(f_θ(x_j))` of a finite data set `x_1, …, x_N` with loss
functions `ℓ_j` of the output vector. -/
noncomputable def loss (σ : ℝ → ℝ) {N : ℕ} (xs : Fin N → G.Input → ℝ)
    (ℓ : Fin N → (G.Output → ℝ) → ℝ) (θ : G.Param) : ℝ :=
  ∑ j, ℓ j fun o : G.Output => G.pre σ θ (xs j) o

/-- **Proposition `prop:drift`, equation `eq:drift`.** Let `v` be a hidden neuron which is
biased, or let `q = 0`, and let `θ(·)` be a curve with `θ'(t) = -∇L(θ(t))`. If the data points
are admissible at `θ(t)` and the loss functions are differentiable at the outputs, then
`d/dt Λ_v(θ(t)) = -∑_j δ_v(x_j) Δ(u_v(x_j))`, everything at `θ(t)`. -/
theorem hasDerivAt_Lambda_flow {σ : ℝ → ℝ} (p q r : ℝ) {K : Set ℝ}
    (hK : ∀ z, z ∉ K → DifferentiableAt ℝ σ z) {v : V} (hv : G.IsHidden v)
    (hbias : G.biased v ∨ q = 0) {N : ℕ} {xs : Fin N → G.Input → ℝ}
    {ℓ : Fin N → (G.Output → ℝ) → ℝ} {θ : ℝ → G.Param} {t : ℝ}
    (hflow : HasDerivAt θ (-∇ (loss G σ xs ℓ) (θ t)) t)
    (hx : ∀ j, xs j ∈ G.admissible σ K (θ t))
    (hℓ : ∀ j, DifferentiableAt ℝ (ℓ j) fun o : G.Output => G.pre σ (θ t) (xs j) o) :
    HasDerivAt (fun s => Lambda p q r v (θ s))
      (-∑ j, gPartial G σ (θ t) (xs j) v (ℓ j) * defect σ p q r (G.pre σ (θ t) (xs j) v)) t := sorry

/-- **Proposition `prop:drift`, the integrated bound.** Let `v` be a hidden neuron which is
biased, or let `q = 0`, let `|Δ| ≤ M` on `ℝ`, and let `θ(·)` be a curve with
`θ'(t) = -∇L(θ(t))` on `[0, T]` along which the data points stay admissible and the loss
functions differentiable at the outputs. If `t ↦ ∑_j |δ_v(x_j)|` is integrable on `[0, T]`, then
`|Λ_v(θ(T)) - Λ_v(θ(0))| ≤ M ∫_0^T ∑_j |δ_v(x_j)| dt`. -/
theorem abs_Lambda_flow_sub_le {σ : ℝ → ℝ} (p q r : ℝ) {K : Set ℝ}
    (hK : ∀ z, z ∉ K → DifferentiableAt ℝ σ z) {v : V} (hv : G.IsHidden v)
    (hbias : G.biased v ∨ q = 0) {N : ℕ} {xs : Fin N → G.Input → ℝ}
    {ℓ : Fin N → (G.Output → ℝ) → ℝ} {θ : ℝ → G.Param} {T M : ℝ} (hT : 0 ≤ T)
    (hflow : ∀ t ∈ Icc 0 T, HasDerivAt θ (-∇ (loss G σ xs ℓ) (θ t)) t)
    (hx : ∀ t ∈ Icc 0 T, ∀ j, xs j ∈ G.admissible σ K (θ t))
    (hℓ : ∀ t ∈ Icc 0 T, ∀ j,
      DifferentiableAt ℝ (ℓ j) fun o : G.Output => G.pre σ (θ t) (xs j) o)
    (hM : ∀ z, |defect σ p q r z| ≤ M)
    (hint : IntegrableOn (fun t => ∑ j, |gPartial G σ (θ t) (xs j) v (ℓ j)|) (Icc 0 T)) :
    |Lambda p q r v (θ T) - Lambda p q r v (θ 0)|
      ≤ M * ∫ t in (0 : ℝ)..T, ∑ j, |gPartial G σ (θ t) (xs j) v (ℓ j)| := sorry

end Drift

end ConservationLaws

namespace ConservationLaws

namespace Drift

open Real

/-- **Softplus with sharpness `β`**: `σ_β(z) = β⁻¹ log(1 + e^{βz})`. -/
noncomputable def softplusβ (β z : ℝ) : ℝ := Real.log (1 + Real.exp (β * z)) / β

/-- **The defect of softplus** for the triple `(1, 0, 1)`:
`Δ(z) = β⁻¹ (s log s + (1 - s) log(1 - s))` with `s = 1/(1 + e^{-βz})`. -/
theorem defect_softplusβ {β : ℝ} (hβ : β ≠ 0) (z : ℝ) :
    defect (softplusβ β) 1 0 1 z
      = (sigmoid (β * z) * Real.log (sigmoid (β * z))
          + (1 - sigmoid (β * z)) * Real.log (1 - sigmoid (β * z))) / β := sorry

/-- The defect of softplus is `-β⁻¹ H(s)`, `H` the binary entropy and `s = 1/(1 + e^{-βz})`. -/
theorem defect_softplusβ_eq_neg_binEntropy {β : ℝ} (hβ : β ≠ 0) (z : ℝ) :
    defect (softplusβ β) 1 0 1 z = -binEntropy (sigmoid (β * z)) / β := sorry

/-- **Proposition `prop:drift`, the bound for softplus**: `-(log 2)/β ≤ Δ(z) < 0`. -/
theorem defect_softplusβ_mem {β : ℝ} (hβ : 0 < β) (z : ℝ) :
    -(Real.log 2 / β) ≤ defect (softplusβ β) 1 0 1 z ∧ defect (softplusβ β) 1 0 1 z < 0 := sorry

/-- **Proposition `prop:drift`, the bound for softplus**: `|Δ(z)| ≤ (log 2)/β`. -/
theorem abs_defect_softplusβ_le {β : ℝ} (hβ : 0 < β) (z : ℝ) :
    |defect (softplusβ β) 1 0 1 z| ≤ Real.log 2 / β := sorry

/-- The bound is attained at `z = 0`: `Δ(0) = -(log 2)/β`. -/
theorem defect_softplusβ_zero {β : ℝ} (hβ : β ≠ 0) :
    defect (softplusβ β) 1 0 1 0 = -(Real.log 2 / β) := sorry

end Drift

end ConservationLaws

namespace ConservationLaws

namespace Drift

open Real

/-- **The defect of a rescaled activation**: for `β ≠ 0` and `σ` differentiable at `βz`, the
defect of `z ↦ β⁻¹ σ(βz)` for `(p, q, r)` at `z` is `β⁻¹` times the defect of `σ` for
`(p, β q, r)` at `βz`. -/
theorem defect_rescale {σ : ℝ → ℝ} {β : ℝ} (hβ : β ≠ 0) (p q r : ℝ) {z : ℝ}
    (hσ : DifferentiableAt ℝ σ (β * z)) :
    defect (fun z => σ (β * z) / β) p q r z = defect σ p (β * q) r (β * z) / β := sorry

/-- For the triple `(1, 0, 1)`: the defect of `β⁻¹ σ(βz)` is `β⁻¹ Δ(βz)`. -/
theorem defect_rescale_one {σ : ℝ → ℝ} {β : ℝ} (hβ : β ≠ 0) {z : ℝ}
    (hσ : DifferentiableAt ℝ σ (β * z)) :
    defect (fun z => σ (β * z) / β) 1 0 1 z = defect σ 1 0 1 (β * z) / β := sorry

/-- **The defect of GELU** `z Φ(z)` for `(1, 0, 1)` is `z² φ(z)`. -/
theorem defect_gelu (z : ℝ) : defect Dilation.gelu 1 0 1 z = z ^ 2 * Dilation.normPDF z := sorry

/-- **The maximum of the defect of GELU**: `0 ≤ z² φ(z) ≤ √(2/π) e^{-1}`. -/
theorem defect_gelu_mem (z : ℝ) :
    0 ≤ defect Dilation.gelu 1 0 1 z
      ∧ defect Dilation.gelu 1 0 1 z ≤ Real.sqrt (2 / π) * Real.exp (-1) := sorry

/-- The maximum of the defect of GELU is attained at `z = √2`. -/
theorem defect_gelu_sqrt_two :
    defect Dilation.gelu 1 0 1 (Real.sqrt 2) = Real.sqrt (2 / π) * Real.exp (-1) := sorry

/-- **The defect of SiLU** `z s(z)`, `s(z) = 1/(1 + e^{-z})`, for `(1, 0, 1)` is
`z² s (1 - s)`. -/
theorem defect_silu (z : ℝ) :
    defect Dilation.silu 1 0 1 z = z ^ 2 * (sigmoid z * (1 - sigmoid z)) := sorry

/-- **The bound for the defect of SiLU**: `0 ≤ z² s (1 - s) ≤ 0.44`. (The maximum lies
between `0.439` and `0.44`: `Appendix.SiluMax.exists_max_defect_silu`.) -/
theorem defect_silu_mem (z : ℝ) :
    0 ≤ defect Dilation.silu 1 0 1 z ∧ defect Dilation.silu 1 0 1 z ≤ 11 / 25 := sorry

end Drift

end ConservationLaws
