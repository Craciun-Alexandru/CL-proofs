/-
Challenge: Lemma arch-lem:shared for the abstract unit of arch-sec:shared, the laws under
property (H) (the sentence after the lemma) and the drift formula eq:drift for networks with such
a unit. The abstract unit (UnitNet; it and the other definitions of the unit are in
Defs/SharedUnit.lean) is used at the places 0, …, n - 1; pre θ α s is its pre-activation u(s)
and out θ α the outputs, both functions of the parameter θ and of the activations α of the unit
at its places, differentiable, and u(s) depends only on the activations at the earlier places.
The forward pass perturbed by δ has the activations α_s = σ(u(s)) + δ_s (iter, act), the
outputs are f_θ = out θ (act θ 0) (f), and the total derivative of g with respect to the
activation at the place s is the derivative at ε = 0 of g at the outputs of the pass perturbed
by ε at s (unitPartial). The conditions on the unit (IsUnit): along ζ_in at fixed activations
u(s) moves by p u(s) + q and the outputs do not move; moving θ along ζ_out and the activations
by r α changes nothing. For σ differentiable and g differentiable at f_θ:
⟨ζ_in(θ) + ζ_out(θ), ∇_θ g(f_θ)⟩ = Σ_s (∂g/∂α_s) Δ(u(s)), with the defect
Δ(z) = (p z + q) σ'(z) - r σ(z) (defect, copied below). A network with a unit is a family of unit
networks N x, one for each input x, with the same directions (unitFamily, copied below). If σ has
property (H) for (p, q, r) and Λ is C¹ with ∇Λ = ζ_in + ζ_out, Λ is a law on the whole parameter
space. For the loss L(θ) = Σ_j ℓ_j(f_θ(x_j)) (loss, copied below) and a curve with
θ'(t) = -∇L(θ(t)): d/dt Λ(θ(t)) = -Σ_j Σ_s (∂ℓ_j/∂α_s)(x_j) Δ(u_s(x_j)).
Solutions: ConservationLaws.Appendix.SharedUnit.UnitNet.inner_zeta_gradient_comp
(ConservationLaws/Appendix/SharedUnit.lean), ConservationLaws.Appendix.SharedUnit.isLaw_of_propertyH,
hasDerivAt_Lambda_flow (ConservationLaws/Appendix/SharedUnitLaw.lean).
-/
import ComparatorChallenges.Defs.Network
import ComparatorChallenges.Defs.PropertyH
import ComparatorChallenges.Defs.SharedUnit

namespace ConservationLaws

namespace Drift

open scoped RealInnerProductSpace Gradient Topology Classical

open Finset Graph

variable {V : Type*} [Fintype V] {G : Graph V}

/-- **The defect** `Δ(z) = (p z + q) σ'(z) - r σ(z)` of the activation `σ` for the triple
`(p, q, r)`. Property (H) with `(p, q, r)` is the vanishing of the defect. -/
noncomputable def defect (σ : ℝ → ℝ) (p q r : ℝ) (z : ℝ) : ℝ :=
  (p * z + q) * deriv σ z - r * σ z

end Drift

end ConservationLaws

namespace ConservationLaws

namespace Appendix

namespace SharedUnit

open scoped RealInnerProductSpace Gradient Topology

open Finset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {n : ℕ} {ι : Type*}

namespace UnitNet

variable (N : UnitNet E n ι) (σ : ℝ → ℝ)

variable [Fintype ι]

/-- **Lemma `arch-lem:shared`** for the abstract unit. Let `σ` be differentiable, let the unit
satisfy the conditions `IsUnit` for `(p, q, r)`, and let `g` be a function of the outputs which is
differentiable at the outputs `f_θ`. Then
`⟨ζ_in(θ) + ζ_out(θ), ∇_θ g(f_θ)⟩ = ∑_s (∂g/∂α_s) Δ(u(s))`, the sum over the places of the unit,
where `∂g/∂α_s` is the total derivative of `g` with respect to the activation of the unit at the
place `s` and `Δ(z) = (p z + q) σ'(z) - r σ(z)`. -/
theorem inner_zeta_gradient_comp (hσ : Differentiable ℝ σ) {p q r : ℝ} {ζin ζout : E → E}
    (hu : IsUnit N p q r ζin ζout) (θ : E) {g : (ι → ℝ) → ℝ}
    (hg : DifferentiableAt ℝ g fun i => N.f σ θ i) :
    ⟪ζin θ + ζout θ, ∇ (fun θ' => g fun i => N.f σ θ' i) θ⟫
      = ∑ s, N.unitPartial σ θ s g * Drift.defect σ p q r (N.pre θ (N.act σ θ 0) s) := sorry

end UnitNet

end SharedUnit

end Appendix

end ConservationLaws

namespace ConservationLaws

namespace Appendix

namespace SharedUnit

open scoped RealInnerProductSpace Gradient Topology

open Finset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {n : ℕ} {X ι : Type*} [Fintype ι]

/-- **The network with a unit** as a parametrized family: the outputs `f_θ(x)` of the unit
networks `N x`, at all inputs. -/
noncomputable def unitFamily (σ : ℝ → ℝ) (N : X → UnitNet E n ι) : Family E X ι where
  f θ x i := (N x).f σ θ i
  dom _ := Set.univ

/-- **The laws of a network with a unit under property (H)** (the sentence after Lemma
`arch-lem:shared`). Let `σ` be differentiable with property (H) for `(p, q, r)`, let the unit
satisfy `IsUnit` for `(p, q, r)` at every input, and let `Λ` be a `C¹` function with
`∇Λ = ζ_in + ζ_out`. Then `Λ` is a conservation law on the whole parameter space. -/
theorem isLaw_of_propertyH {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) {p q r : ℝ}
    (hH : PropertyH σ p q r) {N : X → UnitNet E n ι} {ζin ζout : E → E}
    (hu : ∀ x, IsUnit (N x) p q r ζin ζout) {Λ : E → ℝ} (hΛ : ContDiff ℝ 1 Λ)
    (hgrad : ∀ θ, ∇ Λ θ = ζin θ + ζout θ) : (unitFamily σ N).IsLaw Set.univ Λ := sorry

/-- **The loss** `L(θ) = ∑_j ℓ_j(f_θ(x_j))` of a finite data set. -/
noncomputable def loss (σ : ℝ → ℝ) (N : X → UnitNet E n ι) {m : ℕ} (xs : Fin m → X)
    (ℓ : Fin m → (ι → ℝ) → ℝ) (θ : E) : ℝ :=
  ∑ j, ℓ j fun i => (N (xs j)).f σ θ i

/-- **Proposition `prop:drift`, equation `eq:drift`, for a network with a unit.** Let `σ` be
differentiable, let the unit satisfy `IsUnit` for `(p, q, r)` at every input, let `Λ` have the
gradient `ζ_in + ζ_out`, and let `θ(·)` be a curve with `θ'(t) = -∇L(θ(t))`, the loss functions
being differentiable at the outputs. Then
`d/dt Λ(θ(t)) = -∑_j ∑_s δ_s(x_j) Δ(u_s(x_j))`, everything at `θ(t)`. -/
theorem hasDerivAt_Lambda_flow {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) {p q r : ℝ}
    {N : X → UnitNet E n ι} {ζin ζout : E → E} (hu : ∀ x, IsUnit (N x) p q r ζin ζout)
    {Λ : E → ℝ} (hΛ : ∀ θ, HasGradientAt Λ (ζin θ + ζout θ) θ)
    {m : ℕ} (xs : Fin m → X) {ℓ : Fin m → (ι → ℝ) → ℝ} {θ : ℝ → E} {t : ℝ}
    (hflow : HasDerivAt θ (-∇ (loss σ N xs ℓ) (θ t)) t)
    (hℓ : ∀ j, DifferentiableAt ℝ (ℓ j) fun i => (N (xs j)).f σ (θ t) i) :
    HasDerivAt (fun s => Λ (θ s))
      (-∑ j, ∑ s, (N (xs j)).unitPartial σ (θ t) s (ℓ j)
          * Drift.defect σ p q r ((N (xs j)).pre (θ t) ((N (xs j)).act σ (θ t) 0) s)) t := sorry

end SharedUnit

end Appendix

end ConservationLaws
