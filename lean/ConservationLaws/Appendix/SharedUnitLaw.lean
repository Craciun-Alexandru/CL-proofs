/-
Units with shared weights: the neuron laws under property (H), and the drift formula.
Paper: Appendix J (`appendix/j-architectures.tex`), the sentence after Lemma `arch-lem:shared`
("If `σ` has property (H) with the triple `(p, q, r)`, then `Δ = 0`, and `Λ_v` is a conservation
law for every network with units of this kind") and the proof of Proposition `prop:drift`
(equation `eq:drift`).

A *network with a unit* is a family of unit networks `N x` (`SharedUnit.UnitNet`), one for each
input `x`, with the same directions `ζ_in`, `ζ_out` (`SharedUnit.IsUnit`); its outputs are
`f_θ(x) = (N x).f σ θ` (`unitFamily`).

* `SharedUnit.isLaw_of_propertyH`: under property (H), every `C¹` function `Λ` with
  `∇Λ = ζ_in + ζ_out` is a conservation law on the whole parameter space.
* `SharedUnit.inner_zeta_gradient_loss` and `SharedUnit.hasDerivAt_Lambda_flow`: for the loss
  `L(θ) = ∑_j ℓ_j(f_θ(x_j))`, `⟨ζ, ∇L⟩ = ∑_j ∑_s δ_s(x_j) Δ(u_s(x_j))`, and along the gradient flow
  `d/dt Λ(θ(t)) = -∑_j ∑_s δ_s(x_j) Δ(u_s(x_j))`, with `δ_s(x_j) = ∂ℓ_j/∂α_s` the total derivative
  of `ℓ_j` with respect to the activation of the unit at the place `s`.
-/
import ConservationLaws.Appendix.SharedUnit

set_option linter.unusedSectionVars false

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

theorem differentiableAt_f {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (N : UnitNet E n ι)
    (θ : E) : DifferentiableAt ℝ (fun θ' : E => fun i => N.f σ θ' i) θ :=
  differentiableAt_pi.2 fun i => (N.out_diff i _).comp θ (differentiableAt_id.prodMk
    (differentiableAt_pi.2 fun s => N.differentiableAt_act σ hσ 0 n s θ))

/-- **The laws of a network with a unit under property (H)** (the sentence after Lemma
`arch-lem:shared`). Let `σ` be differentiable with property (H) for `(p, q, r)`, let the unit
satisfy `IsUnit` for `(p, q, r)` at every input, and let `Λ` be a `C¹` function with
`∇Λ = ζ_in + ζ_out`. Then `Λ` is a conservation law on the whole parameter space. -/
theorem isLaw_of_propertyH {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) {p q r : ℝ}
    (hH : PropertyH σ p q r) {N : X → UnitNet E n ι} {ζin ζout : E → E}
    (hu : ∀ x, IsUnit (N x) p q r ζin ζout) {Λ : E → ℝ} (hΛ : ContDiff ℝ 1 Λ)
    (hgrad : ∀ θ, ∇ Λ θ = ζin θ + ζout θ) : (unitFamily σ N).IsLaw Set.univ Λ where
  isOpen := isOpen_univ
  contDiffOn := hΛ.contDiffOn
  orth θ _ x _ i := by
    rw [hgrad]
    have hg : DifferentiableAt ℝ (fun y : ι → ℝ => y i) fun i => (N x).f σ θ i :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).differentiableAt
    have h := (N x).inner_zeta_gradient_comp σ hσ (hu x) θ hg
    have e : (fun θ' => (fun y : ι → ℝ => y i) fun i => (N x).f σ θ' i)
        = fun θ' => (unitFamily σ N).f θ' x i := rfl
    rw [e] at h
    rw [Family.field, h]
    exact Finset.sum_eq_zero fun s _ => by
      rw [Drift.defect_eq_zero hH (hσ _), mul_zero]

/-- **The loss** `L(θ) = ∑_j ℓ_j(f_θ(x_j))` of a finite data set. -/
noncomputable def loss (σ : ℝ → ℝ) (N : X → UnitNet E n ι) {m : ℕ} (xs : Fin m → X)
    (ℓ : Fin m → (ι → ℝ) → ℝ) (θ : E) : ℝ :=
  ∑ j, ℓ j fun i => (N (xs j)).f σ θ i

/-- **Lemma `arch-lem:shared` for the loss**:
`⟨ζ_in + ζ_out, ∇L(θ)⟩ = ∑_j ∑_s δ_s(x_j) Δ(u_s(x_j))`, with `δ_s(x_j) = ∂ℓ_j/∂α_s`. -/
theorem inner_zeta_gradient_loss {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) {p q r : ℝ}
    {N : X → UnitNet E n ι} {ζin ζout : E → E} (hu : ∀ x, IsUnit (N x) p q r ζin ζout)
    {m : ℕ} (xs : Fin m → X) {ℓ : Fin m → (ι → ℝ) → ℝ} (θ : E)
    (hℓ : ∀ j, DifferentiableAt ℝ (ℓ j) fun i => (N (xs j)).f σ θ i) :
    ⟪ζin θ + ζout θ, ∇ (loss σ N xs ℓ) θ⟫
      = ∑ j, ∑ s, (N (xs j)).unitPartial σ θ s (ℓ j)
          * Drift.defect σ p q r ((N (xs j)).pre θ ((N (xs j)).act σ θ 0) s) := by
  have hd : ∀ j, DifferentiableAt ℝ (fun θ' => ℓ j fun i => (N (xs j)).f σ θ' i) θ :=
    fun j => (hℓ j).comp θ (differentiableAt_f hσ (N (xs j)) θ)
  have hdL : DifferentiableAt ℝ (loss σ N xs ℓ) θ := by
    unfold loss
    exact DifferentiableAt.fun_sum fun j _ => hd j
  have hline : HasDerivAt (fun τ : ℝ => loss σ N xs ℓ (θ + τ • (ζin θ + ζout θ)))
      (∑ j, ⟪ζin θ + ζout θ, ∇ (fun θ' => ℓ j fun i => (N (xs j)).f σ θ' i) θ⟫) 0 := by
    unfold loss
    exact HasDerivAt.fun_sum fun j _ => hasDerivAt_line_of_differentiableAt (hd j)
  rw [inner_gradient_eq_of_hasDerivAt_line hdL hline]
  exact Finset.sum_congr rfl fun j _ =>
    (N (xs j)).inner_zeta_gradient_comp σ hσ (hu (xs j)) θ (hℓ j)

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
          * Drift.defect σ p q r ((N (xs j)).pre (θ t) ((N (xs j)).act σ (θ t) 0) s)) t := by
  have h1 := hasGradientAt_iff_hasFDerivAt.mp (hΛ (θ t))
  refine (h1.comp_hasDerivAt t hflow).congr_deriv ?_
  rw [InnerProductSpace.toDual_apply_apply, inner_neg_right,
    inner_zeta_gradient_loss hσ hu xs (θ t) hℓ]

end SharedUnit

end Appendix

end ConservationLaws
