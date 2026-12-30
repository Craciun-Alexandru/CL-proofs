/-
The defect of the scaling field of a neuron.
Paper: equation `pt-defect` (sections/appendix/e-polynomial.tex, Section `pt-sec`).

For a hidden neuron `v` of a network on a graph and the vector `ζ_v(θ)` with the weights
`(p, q, r)` (`Graph.zeta`), the derivative of an output in the direction `ζ_v(θ)` is

  `⟨ζ_v(θ), ∇_θ f^o_θ(x)⟩ = (∑_t w_{vt} g_t) ((p u_v + q) σ'(u_v) - r σ(u_v))`,

where `g = G.back σ θ x o` is the backward pass and `∑_t w_{vt} g_t` is the derivative of the
output with respect to the activation `a_v`. For a function `σ` with property (H) the second factor
vanishes and this is `Graph.inner_zeta_field`. For a polynomial `σ`, `p = 1`, `q = 0` and the
second factor is `Δ(u_v)` with `Δ(z) = z σ'(z) - r σ(z)`, which is equation `pt-defect`.

The proof uses the gradient formula (`Graph.weight_field`, `Graph.bias_field`) and the backward
recursion `g_v = σ'(u_v) ∑_t w_{vt} g_t`.
-/
import ConservationLaws.Backprop
import ConservationLaws.NeuronLawDAG
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.Polynomial

set_option linter.unusedSectionVars false

namespace Polynomial

open Polynomial

/-- The coefficients of `Δ = X σ' - r σ` are `(j - r) σ_j`. In particular, if `σ` has degree `r`
and `p < r` is the second largest exponent with `σ_p ≠ 0`, then `Δ` has degree `p` and the
leading coefficient `(p - r) σ_p` (Section `pt-sec`). -/
theorem coeff_X_mul_derivative_sub {R : Type*} [CommRing R] (σ : R[X]) (r : R) (j : ℕ) :
    (X * derivative σ - C r * σ).coeff j = ((j : R) - r) * σ.coeff j := by
  rw [coeff_sub, coeff_C_mul]
  rcases j with _ | j
  · simp
  · rw [coeff_X_mul, coeff_derivative]
    push_cast
    ring

end Polynomial

namespace ConservationLaws

open scoped RealInnerProductSpace Gradient Classical
open Finset

namespace Graph

variable {V : Type*} [Fintype V] {G : Graph V}

/-- One term of the inner product of `ζ_v(θ)` with the gradient at an edge `a → t`. -/
theorem weight_zeta_mul_weight_field {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (p q r : ℝ) (v : V)
    (θ : G.Param) (x : G.Input → ℝ) (o : G.Output) (a t : V) :
    weight (zeta p q r v θ) a t * weight ((G.family σ ∅).field θ x o) a t
      = (if t = v then p * (weight θ a t * G.act σ θ x a) * G.back σ θ x o t else 0)
        + (if a = v then -(r * G.act σ θ x a * (weight θ a t * G.back σ θ x o t)) else 0) := by
  rw [weight_zeta, weight_field hσ]
  by_cases hat : G.adj a t
  · simp only [hat, ↓reduceIte]
    split_ifs <;> ring
  · simp only [hat, ↓reduceIte, weight_of_not_adj θ hat]
    split_ifs <;> ring

/-- **The defect of the scaling field of a neuron** (the identity behind equation `pt-defect`).
Let `σ` be differentiable, let `v` be a hidden neuron which is biased, or let `q = 0`. Then for
every input `x` and output `o`
`⟨ζ_v(θ), ∇_θ f^o_θ(x)⟩ = (∑_t w_{vt} g_t) ((p u_v + q) σ'(u_v) - r σ(u_v))`. -/
theorem inner_zeta_field_eq {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (p q r : ℝ) {v : V}
    (hv : G.IsHidden v) (hbias : G.biased v ∨ q = 0) (θ : G.Param) (x : G.Input → ℝ)
    (o : G.Output) :
    ⟪zeta p q r v θ, (G.family σ ∅).field θ x o⟫
      = (∑ t, weight θ v t * G.back σ θ x o t)
        * ((p * G.pre σ θ x v + q) * deriv σ (G.pre σ θ x v) - r * σ (G.pre σ θ x v)) := by
  have hne : v ≠ (o : V) := by
    rintro rfl
    obtain ⟨t, ht⟩ := hv.2
    exact o.2.2 t ht
  have hvin : ¬ G.IsInput v := fun h => hv.1.elim fun a ha => h a ha
  set u := G.pre σ θ x v with hu
  have hgv : G.back σ θ x o v = deriv σ u * ∑ t, weight θ v t * G.back σ θ x o t :=
    back_eq σ θ x hne
  have hact : G.act σ θ x v = σ u := act_of_not_isInput σ θ x hvin
  -- the edges
  have e1 : ∑ a, ∑ t, weight (zeta p q r v θ) a t * weight ((G.family σ ∅).field θ x o) a t
      = p * (∑ a, weight θ a v * G.act σ θ x a) * G.back σ θ x o v
        - r * σ u * ∑ t, weight θ v t * G.back σ θ x o t := by
    simp only [weight_zeta_mul_weight_field hσ, sum_add_distrib]
    rw [sub_eq_add_neg]
    congr 1
    · simp only [Finset.sum_ite_eq', mem_univ, ↓reduceIte, mul_sum, sum_mul]
    · rw [Finset.sum_eq_single v (fun a _ ha => by simp [ha]) (fun h => absurd (mem_univ _) h)]
      simp only [↓reduceIte, hact]
      rw [mul_sum, ← sum_neg_distrib]
  -- the bias
  have e2 : ∑ w, bias (zeta p q r v θ) w * bias ((G.family σ ∅).field θ x o) w
      = (p * bias θ v + q) * G.back σ θ x o v := by
    rw [Finset.sum_eq_single v (fun w _ hw => by simp [bias_zeta, hw])
      (fun h => absurd (mem_univ _) h)]
    rw [bias_zeta, bias_field hσ]
    by_cases hb : G.biased v
    · simp only [hb, ↓reduceIte]
    · rcases hbias with h | hq
      · exact absurd h hb
      · simp only [hb, ↓reduceIte, hq, bias_of_not_biased θ hb]; ring
  rw [inner_eq, e1, e2, hgv]
  have hpre : u = ∑ a, weight θ a v * G.act σ θ x a + bias θ v := pre_eq σ θ x v
  rw [show ∑ a, weight θ a v * G.act σ θ x a = u - bias θ v by rw [hpre]; ring]
  ring

/-- The same identity for the gradient of the function `Λ_v` (`∇Λ_v = ζ_v`). -/
theorem inner_gradient_Lambda_field {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (p q r : ℝ) {v : V}
    (hv : G.IsHidden v) (hbias : G.biased v ∨ q = 0) (θ : G.Param) (x : G.Input → ℝ)
    (o : G.Output) :
    ⟪∇ (Lambda p q r v) θ, (G.family σ ∅).field θ x o⟫
      = (∑ t, weight θ v t * G.back σ θ x o t)
        * ((p * G.pre σ θ x v + q) * deriv σ (G.pre σ θ x v) - r * σ (G.pre σ θ x v)) := by
  rw [gradient_Lambda]
  exact inner_zeta_field_eq hσ p q r hv hbias θ x o

open Polynomial

/-- **Equation `pt-defect`.** For a polynomial activation `σ = P` and `ζ_v = ζ_v(1, 0, r)`, the
gradient of `Λ_v = ½ ∑_a w_{av}² - r/2 ∑_t w_{vt}²` (plus `½ b_v²` if `v` is biased) satisfies
`⟨∇Λ_v, ∇_θ f^o_θ(x)⟩ = (∑_t w_{vt} g_t) Δ(u_v)` with `Δ = X P' - r P`. Here `∑_t w_{vt} g_t` is
the derivative of the output with respect to the activation of `v`. -/
theorem inner_zeta_field_poly (P : ℝ[X]) (r : ℝ) {v : V} (hv : G.IsHidden v) (θ : G.Param)
    (x : G.Input → ℝ) (o : G.Output) :
    ⟪zeta 1 0 r v θ, (G.family (fun z => P.eval z) ∅).field θ x o⟫
      = (∑ t, weight θ v t * G.back (fun z => P.eval z) θ x o t)
        * (X * derivative P - C r * P).eval (G.pre (fun z => P.eval z) θ x v) := by
  rw [inner_zeta_field_eq P.differentiable 1 0 r hv (Or.inr rfl)]
  simp only [Polynomial.deriv, eval_sub, eval_mul, eval_X, eval_C]
  ring

/-- **Equation `pt-defect`** for the gradient of `Λ_v`. -/
theorem inner_gradient_Lambda_field_poly (P : ℝ[X]) (r : ℝ) {v : V} (hv : G.IsHidden v)
    (θ : G.Param) (x : G.Input → ℝ) (o : G.Output) :
    ⟪∇ (Lambda 1 0 r v) θ, (G.family (fun z => P.eval z) ∅).field θ x o⟫
      = (∑ t, weight θ v t * G.back (fun z => P.eval z) θ x o t)
        * (X * derivative P - C r * P).eval (G.pre (fun z => P.eval z) θ x v) := by
  rw [gradient_Lambda]
  exact inner_zeta_field_poly P r hv θ x o

end Graph

end ConservationLaws
