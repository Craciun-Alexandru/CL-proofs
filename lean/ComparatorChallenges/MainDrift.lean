/-
Challenge: Proposition prop:drift of the main text, in the paper's form, for a hidden neuron v
of the fully connected network (d_0, …, d_h), with q = 0 if there are no biases. The defect is
Δ(z) = (p z + q) σ'(z) - r σ(z) (defect), δ_v(x_j) the derivative of ℓ(f_θ(x_j), y_j) with
respect to the activation of v (gPartial, defined by the perturbed forward pass preShift), and
L(θ) = ∑_j ℓ(f_θ(x_j), y_j) (loss), all copied below. For σ of class C¹ and ℓ(·, y) of class
C¹, along θ'(t) = -∇L(θ(t)): d/dt Λ_v(θ(t)) = -∑_j δ_v(x_j) Δ(u_v(x_j)). For softplus
σ(z) = β⁻¹ log(1 + e^{βz}) (softplusβ, copied below), β > 0, and (p, q, r) = (1, 0, 1):
|Δ| ≤ (log 2)/β and |Λ_v(θ(T)) - Λ_v(θ(0))| ≤ (log 2)/β ∫_0^T ∑_j |δ_v(x_j)| dt.
Solutions: ConservationLaws.MainText.DriftLaw.drift, drift_softplus
(ConservationLaws/MainText/Drift.lean).
-/
import ComparatorChallenges.Defs.Balance
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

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

end Drift

end ConservationLaws

namespace ConservationLaws

namespace Drift

open Real

/-- **Softplus with sharpness `β`**: `σ_β(z) = β⁻¹ log(1 + e^{βz})`. -/
noncomputable def softplusβ (β z : ℝ) : ℝ := Real.log (1 + Real.exp (β * z)) / β

end Drift

end ConservationLaws

namespace ConservationLaws

namespace MainText

namespace DriftLaw

open Graph Drift

open scoped RealInnerProductSpace Gradient Topology Classical

open Set MeasureTheory

variable {V : Type*} [Fintype V] {G : Graph V}

variable {hl : ℕ} {d : Fin (hl + 1) → ℕ} {wb : Prop}

/-- **Proposition `prop:drift`, equation `eq:drift`.** Let `σ` be `C¹`, let `v` be a hidden
neuron of the fully connected network, let `p, q, r` be real numbers with `q = 0` if there are
no biases, and let the loss `L(θ) = ∑_j ℓ(f_θ(x_j), y_j)` have `ℓ(·, y)` of class `C¹`. If the
curve `θ` satisfies `θ'(t) = -∇L(θ(t))` at `t` (within any set `s`, e.g. `s = [0, T]` for a
one-sided derivative at an end point), then at `t`
`d/dt Λ_v(θ(t)) = -∑_j δ_v(x_j) Δ(u_v(x_j))`, all quantities at `θ(t)`. -/
theorem drift {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ) (p q r : ℝ) {v : LayeredVertex d}
    (hv : (layered d wb).IsHidden v) (hq : wb ∨ q = 0) {𝒴 : Type*} {N : ℕ}
    (xs : Fin N → (layered d wb).Input → ℝ) (ys : Fin N → 𝒴)
    {ℓ : ((layered d wb).Output → ℝ) → 𝒴 → ℝ} (hℓ : ∀ y, ContDiff ℝ 1 fun z => ℓ z y)
    {θ : ℝ → (layered d wb).Param} {s : Set ℝ} {t : ℝ}
    (hflow : HasDerivWithinAt θ
      (-∇ (loss (layered d wb) σ xs fun j z => ℓ z (ys j)) (θ t)) s t) :
    HasDerivWithinAt (fun t => Lambda p q r v (θ t))
      (-∑ j, gPartial (layered d wb) σ (θ t) (xs j) v (fun z => ℓ z (ys j))
        * defect σ p q r ((layered d wb).pre σ (θ t) (xs j) v)) s t := sorry

/-- **Proposition `prop:drift`, softplus.** For `σ(z) = β⁻¹ log(1 + e^{βz})` with `β > 0` and
the triple `(p, q, r) = (1, 0, 1)`: `|Δ| ≤ (log 2)/β`, and for a hidden neuron `v` and a
curve with `θ'(t) = -∇L(θ(t))` on `[0, T]` (one-sided derivatives at `0` and `T`),
`|Λ_v(θ(T)) - Λ_v(θ(0))| ≤ (log 2)/β ∫_0^T ∑_j |δ_v(x_j)| dt`. -/
theorem drift_softplus {β : ℝ} (hβ : 0 < β) {v : LayeredVertex d}
    (hv : (layered d wb).IsHidden v) {𝒴 : Type*} {N : ℕ}
    (xs : Fin N → (layered d wb).Input → ℝ) (ys : Fin N → 𝒴)
    {ℓ : ((layered d wb).Output → ℝ) → 𝒴 → ℝ} (hℓ : ∀ y, ContDiff ℝ 1 fun z => ℓ z y)
    {θ : ℝ → (layered d wb).Param} {T : ℝ} (hT : 0 ≤ T)
    (hflow : ∀ t ∈ Icc 0 T, HasDerivWithinAt θ
      (-∇ (loss (layered d wb) (softplusβ β) xs fun j z => ℓ z (ys j)) (θ t)) (Icc 0 T) t) :
    (∀ z, |defect (softplusβ β) 1 0 1 z| ≤ Real.log 2 / β) ∧
    |Lambda 1 0 1 v (θ T) - Lambda 1 0 1 v (θ 0)|
      ≤ Real.log 2 / β * ∫ t in (0 : ℝ)..T,
          ∑ j, |gPartial (layered d wb) (softplusβ β) (θ t) (xs j) v (fun z => ℓ z (ys j))| := sorry

end DriftLaw

end MainText

end ConservationLaws
