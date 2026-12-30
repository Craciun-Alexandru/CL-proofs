/-
The rescaling direction of one hidden neuron does not change the network.
Paper: the core computation in the proof of Proposition `thm:H`
("One law per hidden neuron", sections/results.tex; Appendix B).

For a neuron with incoming weights `w`, bias `b` and outgoing weight `c`, the balance is
  Λ(w, b, c) = p/2 (‖w‖² + b²) + q b - r/2 c²,
and its gradient is `(p w, p b + q, -r c)`. The theorem below says that the derivative of
the neuron's output `c σ(⟨w, x⟩ + b)` in this direction vanishes for every input `x`,
i.e. `⟨∇Λ, ∇_θ f_θ(x)⟩ = 0`.
-/
import ConservationLaws.PropertyH
import ConservationLaws.Euclidean
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp

namespace ConservationLaws

open Finset
open scoped RealInnerProductSpace Gradient

/-- Output of one hidden neuron on the input `x`: `c σ(⟨w, x⟩ + b)`. -/
def neuron (σ : ℝ → ℝ) {d : ℕ} (w : Fin d → ℝ) (b c : ℝ) (x : Fin d → ℝ) : ℝ :=
  c * σ (∑ i, w i * x i + b)

/-- The balance of one hidden neuron (Proposition `thm:H`, with one outgoing weight). -/
noncomputable def balance (p q r : ℝ) {d : ℕ} (w : Fin d → ℝ) (b c : ℝ) : ℝ :=
  p / 2 * (∑ i, w i ^ 2 + b ^ 2) + q * b - r / 2 * c ^ 2

/-- **Infinitesimal rescaling invariance.** If `σ` has property (H), then moving the
parameters of a neuron in the direction `(p w, p b + q, -r c)` does not change its output
to first order, at every input `x` whose pre-activation is not a kink of `σ`. -/
theorem neuron_hasDerivAt_rescaling {σ : ℝ → ℝ} {p q r : ℝ} (hσ : PropertyH σ p q r)
    {d : ℕ} (w x : Fin d → ℝ) (b c : ℝ)
    (hd : DifferentiableAt ℝ σ (∑ i, w i * x i + b)) :
    HasDerivAt
      (fun τ : ℝ =>
        neuron σ (fun i => w i + τ * (p * w i)) (b + τ * (p * b + q)) (c + τ * (-(r * c))) x)
      0 0 := by
  have hu : ∃ u : ℝ, u = ∑ i, w i * x i + b := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ := hu
  rw [← hu] at hd
  -- the pre-activation along the path is affine in τ
  have hpre : ∀ τ : ℝ,
      ∑ i, (w i + τ * (p * w i)) * x i + (b + τ * (p * b + q)) = u + τ * (p * u + q) := by
    intro τ
    have hsum : ∑ i, (w i + τ * (p * w i)) * x i = (1 + τ * p) * ∑ i, w i * x i := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by ring
    rw [hsum, hu]
    ring
  have hfun : (fun τ : ℝ =>
        neuron σ (fun i => w i + τ * (p * w i)) (b + τ * (p * b + q)) (c + τ * (-(r * c))) x)
      = fun τ : ℝ => (c + τ * (-(r * c))) * σ (u + τ * (p * u + q)) := by
    funext τ
    simp only [neuron, hpre]
  rw [hfun]
  have h1 : HasDerivAt (fun τ : ℝ => c + τ * (-(r * c))) (-(r * c)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (-(r * c))).const_add c
  have h2 : HasDerivAt (fun τ : ℝ => u + τ * (p * u + q)) (p * u + q) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (p * u + q)).const_add u
  have h3 : HasDerivAt (fun τ : ℝ => σ (u + τ * (p * u + q))) (deriv σ u * (p * u + q)) 0 :=
    hd.hasDerivAt.comp_of_eq 0 h2 (by simp)
  have key : -(r * c) * σ (u + 0 * (p * u + q))
      + (c + 0 * (-(r * c))) * (deriv σ u * (p * u + q)) = 0 := by
    have e := hσ.eqn u hd
    simp only [zero_mul, add_zero]
    linear_combination c * e
  exact (h1.mul h3).congr_deriv key

/-! ### The same statement as a pairing of gradients

The parameters `(w, b, c)` of one neuron form the Euclidean space `ℝ^{d+2}`, indexed by
`Fin d ⊕ Fin 2`: `Sum.inl i` is `w i`, `Sum.inr 0` is `b` and `Sum.inr 1` is `c`. -/

/-- Parameter space `ℝ^{d+2}` of one neuron. -/
abbrev NeuronParam (d : ℕ) : Type := EuclideanSpace ℝ (Fin d ⊕ Fin 2)

/-- The output of the neuron as a function of the parameter `θ = (w, b, c)`. -/
def neuronΘ (σ : ℝ → ℝ) {d : ℕ} (x : Fin d → ℝ) (θ : NeuronParam d) : ℝ :=
  neuron σ (fun i => θ (Sum.inl i)) (θ (Sum.inr 0)) (θ (Sum.inr 1)) x

/-- The balance as a function of the parameter `θ = (w, b, c)`. -/
noncomputable def balanceΘ (p q r : ℝ) {d : ℕ} (θ : NeuronParam d) : ℝ :=
  balance p q r (fun i => θ (Sum.inl i)) (θ (Sum.inr 0)) (θ (Sum.inr 1))

/-- The vector `ζ = (p w, p b + q, -r c)` (equation `app-eq:zeta` for one neuron with one
outgoing weight). -/
noncomputable def rescalingField (p q r : ℝ) {d : ℕ} (θ : NeuronParam d) : NeuronParam d :=
  WithLp.toLp 2 (Sum.elim (fun i => p * θ (Sum.inl i))
    ![p * θ (Sum.inr 0) + q, -(r * θ (Sum.inr 1))])

/-- `∇Λ = ζ` for one neuron (Proposition `thm:H` / Theorem `app-thm:H` (ii), first claim): the gradient of
the balance is `(p w, p b + q, -r c)`. -/
theorem hasGradientAt_balanceΘ (p q r : ℝ) {d : ℕ} (θ : NeuronParam d) :
    HasGradientAt (balanceΘ p q r) (rescalingField p q r θ) θ := by
  have hc : ∀ j : Fin d ⊕ Fin 2, HasFDerivAt (fun θ : NeuronParam d => θ j)
      (EuclideanSpace.proj j : NeuronParam d →L[ℝ] ℝ) θ := fun j => hasFDerivAt_coord j θ
  have hw : HasFDerivAt (fun θ : NeuronParam d => ∑ i : Fin d, θ (Sum.inl i) ^ 2) _ θ :=
    HasFDerivAt.fun_sum fun i _ => (hc (Sum.inl i)).pow 2
  have h := ((((hw.add ((hc (Sum.inr 0)).pow 2)).const_mul (p / 2)).add
    ((hc (Sum.inr 0)).const_mul q)).sub (((hc (Sum.inr 1)).pow 2).const_mul (r / 2)))
  rw [hasGradientAt_iff_hasFDerivAt]
  refine h.congr_fderiv ?_
  ext ξ
  simp [rescalingField, PiLp.inner_apply, Fintype.sum_sum_type, Fin.sum_univ_two, mul_sum]
  have : ∑ i : Fin d, p / 2 * (2 * θ (Sum.inl i) * ξ (Sum.inl i))
      = ∑ i : Fin d, ξ (Sum.inl i) * (p * θ (Sum.inl i)) :=
    sum_congr rfl fun i _ => by ring
  rw [this]
  ring

/-- The neuron output is differentiable in the parameter when `σ` is differentiable at the
pre-activation. -/
theorem differentiableAt_neuronΘ {σ : ℝ → ℝ} {d : ℕ} (x : Fin d → ℝ) (θ : NeuronParam d)
    (hd : DifferentiableAt ℝ σ (∑ i, θ (Sum.inl i) * x i + θ (Sum.inr 0))) :
    DifferentiableAt ℝ (neuronΘ σ x) θ := by
  have hc : ∀ j : Fin d ⊕ Fin 2, DifferentiableAt ℝ (fun θ : NeuronParam d => θ j) θ :=
    fun j => differentiableAt_coord j θ
  have hpre : DifferentiableAt ℝ
      (fun θ : NeuronParam d => ∑ i, θ (Sum.inl i) * x i + θ (Sum.inr 0)) θ :=
    (DifferentiableAt.fun_sum fun i _ => (hc (Sum.inl i)).mul_const (x i)).add (hc (Sum.inr 0))
  exact (hc (Sum.inr 1)).mul (hd.comp θ hpre)

/-- **One neuron: the balance is conserved** (the core of Proposition `thm:H` / Theorem `app-thm:H`, for
one hidden neuron with one outgoing weight). If `σ` has property (H), then
`⟨∇Λ(θ), ∇_θ f_θ(x)⟩ = 0`, where `Λ` is the balance and `f_θ(x) = c σ(⟨w, x⟩ + b)`, at every
input `x` at which the pre-activation is a point of differentiability of `σ`. -/
theorem inner_gradient_balanceΘ_gradient_neuronΘ {σ : ℝ → ℝ} {p q r : ℝ}
    (hσ : PropertyH σ p q r) {d : ℕ} (x : Fin d → ℝ) (θ : NeuronParam d)
    (hd : DifferentiableAt ℝ σ (∑ i, θ (Sum.inl i) * x i + θ (Sum.inr 0))) :
    ⟪∇ (balanceΘ p q r) θ, ∇ (neuronΘ σ x) θ⟫ = 0 := by
  rw [(hasGradientAt_balanceΘ p q r θ).gradient]
  refine inner_gradient_eq_of_hasDerivAt_line (differentiableAt_neuronΘ x θ hd) ?_
  have h := neuron_hasDerivAt_rescaling hσ (fun i => θ (Sum.inl i)) x (θ (Sum.inr 0))
    (θ (Sum.inr 1)) hd
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ => ?_)
  simp [neuronΘ, rescalingField]


end ConservationLaws
