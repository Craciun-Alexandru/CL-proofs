/-
Challenge: conservation laws and gradient flows (app-sec:setting, subsec:setting) and Lemma
app-s-lem:kernel (b). The loss of a finite data set is L(θ) = Σ_j ℓ(f_θ(x_j), y_j) (loss), a
flow is a curve in U along which all training inputs are admissible and θ' = -P(θ) ∇L(θ) holds
within an interval I (IsFlow), and H is constant along flows if H ∘ γ is constant on I for all
data sets, losses differentiable in the prediction, order-connected I and flows γ on I
(ConstAlongFlows); a family is regular (IsRegular, copied below) if the admissible parameters of
an input form an open set on which f_θ(x) is differentiable with continuous gradient. For a
regular family whose functions are differentiable at the admissible inputs and H ∈ C¹(U), U
open: H is constant along the flows of P iff Pᵀ ∇H ∈ N on U; H is a law iff it is constant along
the gradient flows (P = 1); if P is continuous with P(θ) bijective on U and N = 0 on a set dense
in U, H constant along the flows of P is locally constant. The same for networks on a graph with
σ continuous and C¹ off a finite kink set.
Solutions: ConservationLaws.Appendix.FlowLaw.constAlongFlows_iff, isLaw_iff_constAlongFlows,
eventually_eq_of_constAlongFlows, Graph.isLaw_iff_constAlongFlows,
Graph.eventually_eq_of_constAlongFlows (ConservationLaws/Appendix/FlowLaw.lean).
-/
import ComparatorChallenges.Defs.Network
import ComparatorChallenges.Defs.PropertyH
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Order.Interval.Set.OrdConnected

namespace ConservationLaws

open scoped RealInnerProductSpace Gradient Topology

open Set Filter

namespace Family

variable {E X ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

variable (F : Family E X ι)

variable {F}

section finite

variable [FiniteDimensional ℝ E]

open Module

/-- The regularity which the paper uses for networks in the proof of
Lemma `app-s-lem:kernel` (c): for every input `x` the set of parameters `θ` with `x ∈ 𝒳_θ`
is open, and `θ ↦ X^i_x(θ)` is continuous on it. -/
structure IsRegular (F : Family E X ι) : Prop where
  isOpen_dom : ∀ x, IsOpen {θ | x ∈ F.dom θ}
  continuousOn_field : ∀ x i, ContinuousOn (fun θ => F.field θ x i) {θ | x ∈ F.dom θ}

end finite

end Family

end ConservationLaws

namespace ConservationLaws

namespace Appendix

namespace FlowLaw

open scoped RealInnerProductSpace Gradient Topology

open Set Filter

variable {E X ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype ι]

/-- **The loss** `L(θ) = ∑_j ℓ(f_θ(x_j), y_j)` of a finite data set. -/
noncomputable def loss (F : Family E X ι) {N : ℕ} (xs : Fin N → X) (ys : Fin N → ι → ℝ)
    (ℓ : (ι → ℝ) → (ι → ℝ) → ℝ) (θ : E) : ℝ :=
  ∑ j, ℓ (F.f θ (xs j)) (ys j)

/-- `γ` is a **solution of the flow** `θ' = -P(θ) ∇L(θ)` in `U` on the interval `I`, along which
all training inputs are admissible. At the end points of `I` the derivative is one-sided. -/
def IsFlow (F : Family E X ι) (P : E → E →L[ℝ] E) (U : Set E) {N : ℕ} (xs : Fin N → X)
    (ys : Fin N → ι → ℝ) (ℓ : (ι → ℝ) → (ι → ℝ) → ℝ) (I : Set ℝ) (γ : ℝ → E) : Prop :=
  ∀ t ∈ I, γ t ∈ U ∧ (∀ j, xs j ∈ F.dom (γ t)) ∧
    HasDerivWithinAt γ (-(P (γ t) (∇ (loss F xs ys ℓ) (γ t)))) I t

/-- `H` is **constant along every solution** of `θ' = -P(θ) ∇L(θ)` in `U`, for all finite data
sets, all labels and all losses `ℓ(ŷ, y)` differentiable in `ŷ`. -/
def ConstAlongFlows (F : Family E X ι) (P : E → E →L[ℝ] E) (U : Set E) (H : E → ℝ) : Prop :=
  ∀ (N : ℕ) (xs : Fin N → X) (ys : Fin N → ι → ℝ) (ℓ : (ι → ℝ) → (ι → ℝ) → ℝ),
    (∀ y, Differentiable ℝ fun ŷ => ℓ ŷ y) →
    ∀ (I : Set ℝ) (γ : ℝ → E), I.OrdConnected → IsFlow F P U xs ys ℓ I γ →
      ∀ s ∈ I, ∀ t ∈ I, H (γ s) = H (γ t)

variable {F : Family E X ι}

/-- **The functions constant along all flows** `θ' = -P(θ) ∇L(θ)`. For a regular family, a
continuous `P`, an open set `U` and `H ∈ C¹(U)`: `H` is constant along every solution in `U`, for
all finite data sets and all differentiable losses, if and only if `P(θ)ᵀ ∇H(θ) ∈ N(θ)` for all
`θ ∈ U`. -/
theorem constAlongFlows_iff (hreg : F.IsRegular)
    (hdiff : ∀ θ, ∀ x ∈ F.dom θ, ∀ i, DifferentiableAt ℝ (fun θ' => F.f θ' x i) θ)
    {P : E → E →L[ℝ] E} (hP : Continuous P) {U : Set E} (hU : IsOpen U) {H : E → ℝ}
    (hH : ContDiffOn ℝ 1 H U) :
    ConstAlongFlows F P U H ↔
      ∀ θ ∈ U, ContinuousLinearMap.adjoint (P θ) (∇ H θ) ∈ F.kernel θ := sorry

/-- **A conservation law is a function constant along every gradient flow** (`app-sec:setting`,
`subsec:setting`). For a regular family, an open set `U` and `H ∈ C¹(U)`: `H` is a conservation
law on `U` if and only if it is constant along every solution of `θ' = -∇L(θ)` in `U`, for all
finite data sets and all losses `ℓ(ŷ, y)` differentiable in `ŷ`. -/
theorem isLaw_iff_constAlongFlows (hreg : F.IsRegular)
    (hdiff : ∀ θ, ∀ x ∈ F.dom θ, ∀ i, DifferentiableAt ℝ (fun θ' => F.f θ' x i) θ)
    {U : Set E} (hU : IsOpen U) {H : E → ℝ} (hH : ContDiffOn ℝ 1 H U) :
    F.IsLaw U H ↔ ConstAlongFlows F (fun _ => ContinuousLinearMap.id ℝ E) U H := sorry

/-- **Lemma `app-s-lem:kernel` (b).** For a regular family, let `P` be continuous with `P(θ)`
invertible for `θ ∈ U`, and let `N(θ) = 0` for all `θ` in a subset `S` of `U` which is dense in
`U`. Then every `H ∈ C¹(U)` which is constant along every solution of `θ' = -P(θ) ∇L(θ)` in `U`,
for all finite data sets and differentiable losses, is locally constant on `U`. -/
theorem eventually_eq_of_constAlongFlows (hreg : F.IsRegular)
    (hdiff : ∀ θ, ∀ x ∈ F.dom θ, ∀ i, DifferentiableAt ℝ (fun θ' => F.f θ' x i) θ)
    {P : E → E →L[ℝ] E} (hP : Continuous P) {U S : Set E} (hU : IsOpen U)
    (hPinv : ∀ θ ∈ U, Function.Bijective (P θ)) {H : E → ℝ} (hH : ContDiffOn ℝ 1 H U)
    (hc : ConstAlongFlows F P U H) (hS : U ⊆ closure S)
    (hN : ∀ θ ∈ S, θ ∈ U → F.kernel θ = ⊥) {θ : E} (hθ : θ ∈ U) :
    ∀ᶠ θ' in 𝓝 θ, H θ' = H θ := sorry

end FlowLaw

end Appendix

namespace Graph

open Appendix.FlowLaw

open scoped Classical Topology

variable {V : Type*} [Fintype V] {G : Graph V}

/-- **A conservation law of a network is a function constant along every gradient flow**
(`app-sec:setting`, `subsec:setting`). For an activation `σ` which is continuous and `C¹` off
the finite set `K` of kinks, an open set `U` and `H ∈ C¹(U)`: `H` is a conservation law on `U` if
and only if it is constant along every solution of `θ' = -∇L(θ)` in `U` along which the
training inputs are admissible, for all finite data sets and all losses `ℓ(ŷ, y)`
differentiable in `ŷ`. -/
theorem isLaw_iff_constAlongFlows {σ : ℝ → ℝ} {K : Set ℝ} (hσ : IsActivation σ K)
    {U : Set G.Param} (hU : IsOpen U) {H : G.Param → ℝ} (hH : ContDiffOn ℝ 1 H U) :
    (G.family σ K).IsLaw U H ↔
      ConstAlongFlows (G.family σ K) (fun _ => ContinuousLinearMap.id ℝ G.Param) U H := sorry

/-- **Lemma `app-s-lem:kernel` (b) for networks.** Let `σ` be continuous and `C¹` off the finite
set `K`, let `P` be continuous with `P(θ)` invertible on `U`, and let `N(θ) = 0` on a subset of
`U` dense in `U`. Then every `H ∈ C¹(U)` constant along every solution of
`θ' = -P(θ) ∇L(θ)` in `U`, for all finite data sets and differentiable losses, is locally
constant on `U`. -/
theorem eventually_eq_of_constAlongFlows {σ : ℝ → ℝ} {K : Set ℝ} (hσ : IsActivation σ K)
    {P : G.Param → G.Param →L[ℝ] G.Param} (hP : Continuous P) {U S : Set G.Param}
    (hU : IsOpen U) (hPinv : ∀ θ ∈ U, Function.Bijective (P θ)) {H : G.Param → ℝ}
    (hH : ContDiffOn ℝ 1 H U) (hc : ConstAlongFlows (G.family σ K) P U H)
    (hS : U ⊆ closure S) (hN : ∀ θ ∈ S, θ ∈ U → (G.family σ K).kernel θ = ⊥) {θ : G.Param}
    (hθ : θ ∈ U) : ∀ᶠ θ' in 𝓝 θ, H θ' = H θ := sorry

end Graph

end ConservationLaws
