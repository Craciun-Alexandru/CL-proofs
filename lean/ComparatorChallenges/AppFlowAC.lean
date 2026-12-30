/-
Challenge: conservation laws along absolutely continuous trajectories (app-sec:setting, after
Definition app-def:law) and the first paragraph of the introduction. The loss of a finite data
set is L(θ) = Σ_j ℓ(f_θ(x_j), y_j) (loss); an absolutely continuous solution of the gradient
flow in U on [a, b] is a curve, absolutely continuous on [a, b] and with values in U there, such
that for almost every t ∈ [a, b] all training inputs are admissible at γ(t) and
γ'(t) = -∇L(γ(t)) (IsACFlow); H is constant along these solutions if H ∘ γ is constant on [a, b]
for all data sets, labels, losses differentiable in the prediction and solutions γ
(ConstAlongACFlows). For a regular family (IsRegular, copied below) whose functions are
differentiable at the admissible inputs, and for a network on a graph with σ continuous and C¹
off a finite kink set, U open and H ∈ C¹(U): H is a law on U iff it is constant along these
solutions. For σ positively homogeneous of degree r (IsPosHomogeneous, copied below), kink set
{0}, and a hidden neuron v: Λ_v for (1, 0, r) is constant along these solutions in the whole
parameter space.
Solutions: ConservationLaws.Appendix.FlowAC.isLaw_iff_constAlongACFlows,
isLaw_iff_constAlongACFlows_graph, Lambda_const_of_posHomogeneous
(ConservationLaws/Appendix/FlowAC.lean).
-/
import ComparatorChallenges.Defs.Balance
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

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

open Filter Topology

/-- `f : ℝ → ℝ` is **positively homogeneous of degree `r`**: `f (t * z) = t ^ r * f z` for all
`t > 0` and all `z`. -/
def IsPosHomogeneous (f : ℝ → ℝ) (r : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ z, f (t * z) = t ^ r * f z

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

variable {F : Family E X ι}

end FlowLaw

end Appendix

end ConservationLaws

namespace ConservationLaws

namespace Appendix

namespace FlowAC

open scoped RealInnerProductSpace Gradient Topology NNReal

open Set Filter MeasureTheory FlowLaw

variable {E X ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype ι]

/-- `γ` is an **absolutely continuous solution of the gradient flow** `θ' = -∇L(θ)` in `U` on
`[a, b]`: it is absolutely continuous on `[a, b]` and stays in `U`, and for almost every
`t ∈ [a, b]` the training inputs are admissible at `γ(t)` and `γ'(t) = -∇L(γ(t))`. -/
def IsACFlow (F : Family E X ι) (U : Set E) {N : ℕ} (xs : Fin N → X) (ys : Fin N → ι → ℝ)
    (ℓ : (ι → ℝ) → (ι → ℝ) → ℝ) (a b : ℝ) (γ : ℝ → E) : Prop :=
  AbsolutelyContinuousOnInterval γ a b ∧ (∀ t ∈ uIcc a b, γ t ∈ U) ∧
    ∀ᵐ t, t ∈ uIcc a b → (∀ j, xs j ∈ F.dom (γ t)) ∧
      HasDerivAt γ (-(∇ (loss F xs ys ℓ) (γ t))) t

/-- `H` is **constant along every absolutely continuous solution** of the gradient flow in `U`,
for all finite data sets, all labels and all losses `ℓ(ŷ, y)` differentiable in `ŷ`. -/
def ConstAlongACFlows (F : Family E X ι) (U : Set E) (H : E → ℝ) : Prop :=
  ∀ (N : ℕ) (xs : Fin N → X) (ys : Fin N → ι → ℝ) (ℓ : (ι → ℝ) → (ι → ℝ) → ℝ),
    (∀ y, Differentiable ℝ fun ŷ => ℓ ŷ y) →
    ∀ (a b : ℝ) (γ : ℝ → E), IsACFlow F U xs ys ℓ a b γ →
      ∀ s ∈ uIcc a b, ∀ t ∈ uIcc a b, H (γ s) = H (γ t)

variable {F : Family E X ι}

/-- **Conservation laws are the functions constant along all absolutely continuous gradient
flows** (`app-sec:setting`). For a regular family, an open set `U` and `H ∈ C¹(U)`: `H` is a
conservation law on `U` if and only if it is constant along every absolutely continuous curve in
`U` along which, for almost every time, the training inputs are admissible and `γ' = -∇L(γ)`,
for all finite data sets and all losses differentiable in `ŷ`. -/
theorem isLaw_iff_constAlongACFlows (hreg : F.IsRegular)
    (hdiff : ∀ θ, ∀ x ∈ F.dom θ, ∀ i, DifferentiableAt ℝ (fun θ' => F.f θ' x i) θ)
    {U : Set E} (hU : IsOpen U) {H : E → ℝ} (hH : ContDiffOn ℝ 1 H U) :
    F.IsLaw U H ↔ ConstAlongACFlows F U H := sorry

section Networks

open Graph

open scoped Classical

variable {V : Type*} [Fintype V] {G : Graph V}

/-- **A conservation law of a network is a function constant along every absolutely continuous
gradient flow** (`app-sec:setting`). For an activation `σ` which is continuous and `C¹` off the
finite set `K` of kinks, an open set `U` and `H ∈ C¹(U)`: `H` is a conservation law on `U` if and
only if it is constant along every absolutely continuous curve in `U` along which, for almost
every time, the training inputs are admissible and `γ' = -∇L(γ)`, for all finite data sets and
all losses `ℓ(ŷ, y)` differentiable in `ŷ`. -/
theorem isLaw_iff_constAlongACFlows_graph {σ : ℝ → ℝ} {K : Set ℝ} (hσ : IsActivation σ K)
    {U : Set G.Param} (hU : IsOpen U) {H : G.Param → ℝ} (hH : ContDiffOn ℝ 1 H U) :
    (G.family σ K).IsLaw U H ↔ ConstAlongACFlows (G.family σ K) U H := sorry

/-- **The neuron laws of a positively homogeneous activation along trajectories that avoid kinks
almost everywhere in time** (the introduction). Let `σ` be positively homogeneous of degree `r`,
`σ(t z) = t^r σ(z)` for `t > 0`, so that its only kink is `0`, and let `v` be a hidden neuron.
Then `Λ_v = ½ (‖w_v‖² + b_v²) - r/2 ‖a_v‖²` is constant along every absolutely continuous curve
along which, for almost every time, no hidden pre-activation at a training input vanishes and
`γ' = -∇L(γ)`, for all finite data sets and all losses differentiable in `ŷ`. -/
theorem Lambda_const_of_posHomogeneous {σ : ℝ → ℝ} {r : ℝ} (hσ : IsPosHomogeneous σ r)
    {v : V} (hv : G.IsHidden v) :
    ConstAlongACFlows (G.family σ {0}) Set.univ (Lambda 1 0 r v) := sorry

end Networks

end FlowAC

end Appendix

end ConservationLaws
