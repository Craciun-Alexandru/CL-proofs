/-
The drift of `Λ_v` along gradient flow, on a directed acyclic graph.
Paper: Proposition `prop:drift`, equation `eq:drift` and the integrated bound.

For a finite data set `x_1, …, x_N` and loss functions `ℓ_j` of the output vector, the loss is
`L(θ) = ∑_j ℓ_j(f_θ(x_j))`. Along a curve with `θ'(t) = -∇L(θ(t))`,

  `d/dt Λ_v(θ(t)) = -∑_j δ_v(x_j) Δ(u_v(x_j))`,

where `δ_v(x_j) = ∂ℓ_j/∂a_v` is the total derivative of `ℓ_j(f_θ(x_j))` with respect to the
activation of `v` (`gPartial`; by `gPartial_eq`, `δ_v(x_j) = ∑_o ∂ℓ_j/∂f^o ∂f^o/∂a_v`), and all
quantities are taken at `θ(t)`. If `|Δ| ≤ M`, then
`|Λ_v(θ(T)) - Λ_v(θ(0))| ≤ M ∫_0^T ∑_j |δ_v(x_j)| dt`.
-/
import ConservationLaws.Drift.Shared
import ConservationLaws.ForMathlib.IntegralDerivBound

set_option linter.unusedSectionVars false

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

/-- **Lemma `arch-lem:shared` for the loss**: `⟨ζ_v(θ), ∇L(θ)⟩ = ∑_j δ_v(x_j) Δ(u_v(x_j))`. -/
theorem inner_zeta_gradient_loss {σ : ℝ → ℝ} (p q r : ℝ) {K : Set ℝ}
    (hK : ∀ z, z ∉ K → DifferentiableAt ℝ σ z) {v : V} (hv : G.IsHidden v)
    (hbias : G.biased v ∨ q = 0) {N : ℕ} {xs : Fin N → G.Input → ℝ}
    {ℓ : Fin N → (G.Output → ℝ) → ℝ} {θ : G.Param} (hx : ∀ j, xs j ∈ G.admissible σ K θ)
    (hℓ : ∀ j, DifferentiableAt ℝ (ℓ j) fun o : G.Output => G.pre σ θ (xs j) o) :
    ⟪zeta p q r v θ, ∇ (loss G σ xs ℓ) θ⟫
      = ∑ j, gPartial G σ θ (xs j) v (ℓ j) * defect σ p q r (G.pre σ θ (xs j) v) := by
  have hd : DifferentiableAt ℝ (loss G σ xs ℓ) θ := by
    unfold loss
    refine DifferentiableAt.fun_sum fun j _ => ?_
    exact (hℓ j).comp θ (differentiableAt_pi.mpr fun o => differentiableAt_pre hK (hx j) (o : V))
  have hline : HasDerivAt (fun τ : ℝ => loss G σ xs ℓ (θ + τ • zeta p q r v θ))
      (∑ j, gPartial G σ θ (xs j) v (ℓ j) * defect σ p q r (G.pre σ θ (xs j) v)) 0 := by
    unfold loss
    exact HasDerivAt.fun_sum fun j _ => hasDerivAt_comp_line p q r hK hv hbias (hx j) (hℓ j)
  exact inner_gradient_eq_of_hasDerivAt_line hd hline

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
      (-∑ j, gPartial G σ (θ t) (xs j) v (ℓ j) * defect σ p q r (G.pre σ (θ t) (xs j) v)) t := by
  have h1 : HasFDerivAt (Lambda (G := G) p q r v)
      (InnerProductSpace.toDual ℝ G.Param (zeta p q r v (θ t))) (θ t) :=
    hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_Lambda p q r v (θ t))
  have h2 := h1.comp_hasDerivAt t hflow
  have h3 : InnerProductSpace.toDual ℝ G.Param (zeta p q r v (θ t)) (-∇ (loss G σ xs ℓ) (θ t))
      = -∑ j, gPartial G σ (θ t) (xs j) v (ℓ j)
          * defect σ p q r (G.pre σ (θ t) (xs j) v) := by
    rw [InnerProductSpace.toDual_apply_apply, inner_neg_right,
      inner_zeta_gradient_loss p q r hK hv hbias hx hℓ]
  exact h2.congr_deriv h3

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
      ≤ M * ∫ t in (0 : ℝ)..T, ∑ j, |gPartial G σ (θ t) (xs j) v (ℓ j)| := by
  have hd : ∀ t ∈ Icc 0 T, HasDerivAt (fun s => Lambda p q r v (θ s))
      (-∑ j, gPartial G σ (θ t) (xs j) v (ℓ j) * defect σ p q r (G.pre σ (θ t) (xs j) v)) t :=
    fun t ht => hasDerivAt_Lambda_flow p q r hK hv hbias (hflow t ht) (hx t ht) (hℓ t ht)
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.abs_sub_le_integral_of_abs_deriv_le
    (f := fun s => Lambda p q r v (θ s))
    (φ := fun t => M * ∑ j, |gPartial G σ (θ t) (xs j) v (ℓ j)|) hT
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t (Ioo_subset_Icc_self ht)) (hint.const_mul M) ?_
  intro t _
  rw [abs_neg, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, mul_comm M]
  exact mul_le_mul_of_nonneg_left (hM _) (abs_nonneg _)

end Drift

end ConservationLaws
