/-
Challenge: Theorem thm:kernel (fully connected networks) and the sentence after Theorem
app-thm:kernel (laws). thm:kernel: σ real-analytic, the fully connected network (d_0, …, d_h);
(i) if 1, σ, σ' are linearly independent over the rational functions (IndepRatFun, copied
below), with and without biases, N(θ) = 0 off the zero set of a real-analytic function which is
not identically zero, and every law on a preconnected set is constant; (ii) for σ = c e^{γ z},
c, γ ≠ 0, generically N(θ) is spanned by the S vectors ζ_v for (0, 1, γ) and has dimension S
with biases, N(θ) = 0 without biases, and without biases every law on a preconnected set is
constant. Laws: for σ = c e^{γ z} on a DAG with biases the S laws Λ_v are laws on the whole
parameter space and complete near every parameter (CompleteNear), without biases every law on
a preconnected set is constant; for σ = c_± |z - z_0|^r, r > 0 not an integer, with biases or
with z_0 = 0 and two antecedents for every hidden neuron, the Λ_v for (1, -z_0, r) are laws on
the whole parameter space, independent at every point of the set U (powerU, copied below) and
complete near every point of U; for σ rational (IsRationalFun, copied below), analytic and not a
polynomial, every law of a layered network with h ≥ 1 and positive widths on a preconnected set
is constant.
Solutions: ConservationLaws.Appendix.KernelFC.tangent_kernel
(ConservationLaws/Appendix/KernelFC.lean), ConservationLaws.Appendix.KernelLaws.exp_laws,
power_laws, rat_laws (ConservationLaws/Appendix/KernelLaws.lean).
-/
import ComparatorChallenges.Defs.Balance
import ComparatorChallenges.Defs.MainText
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

namespace ConservationLaws

namespace MainText

open Polynomial Filter Set

open scoped Topology

/-- **`1, σ, σ'` are linearly independent over the rational functions**: if rational functions
`P_0/Q_0, P_1/Q_1, P_2/Q_2` (with `Q_i ≠ 0`) satisfy
`P_0/Q_0 + (P_1/Q_1) σ + (P_2/Q_2) σ' = 0` at every real `z` at which no `Q_i` vanishes, then
`P_0 = P_1 = P_2 = 0`. -/
def IndepRatFun (σ : ℝ → ℝ) : Prop :=
  ∀ P Q : Fin 3 → ℝ[X], (∀ i, Q i ≠ 0) →
    (∀ z : ℝ, (∀ i, (Q i).eval z ≠ 0) →
      (P 0).eval z / (Q 0).eval z + (P 1).eval z / (Q 1).eval z * σ z
        + (P 2).eval z / (Q 2).eval z * deriv σ z = 0) →
    ∀ i, P i = 0

end MainText

end ConservationLaws

namespace ConservationLaws

namespace MainText

open Polynomial Set

/-- **`σ` is a rational function**: `σ(z) = P(z)/Q(z)` with polynomials `P` and `Q ≠ 0` at every
real `z` at which `Q` does not vanish. -/
def IsRationalFun (σ : ℝ → ℝ) : Prop :=
  ∃ P Q : ℝ[X], Q ≠ 0 ∧ ∀ z : ℝ, Q.eval z ≠ 0 → σ z = P.eval z / Q.eval z

end MainText

end ConservationLaws

namespace ConservationLaws

namespace Graph

open scoped Topology Classical

open Finset Filter

variable {V : Type*} [Fintype V] {G : Graph V}

variable (G) in
/-- The set `U` of Theorem `app-thm:kernel`(c): the parameters for which some input puts every
hidden pre-activation strictly on a side of `z₀` on which `σ = c_± |z - z₀|^r` does not vanish
identically. -/
def powerU (cp cm z0 r : ℝ) : Set G.Param :=
  {θ | ∃ x : G.Input → ℝ, ∀ v, G.IsHidden v →
    (z0 < G.pre (powerAbout cp cm z0 r) θ x v ∧ cp ≠ 0) ∨
      (G.pre (powerAbout cp cm z0 r) θ x v < z0 ∧ cm ≠ 0)}

end Graph

end ConservationLaws

namespace ConservationLaws.Appendix.KernelFC

open Set Module

open scoped Classical

/-- **Theorem `thm:kernel`** (Tangent kernel). Let `σ` be real-analytic and let
`d = (d_0, …, d_h)` be a fully connected architecture. A generic parameter is one off the zero
set of a real-analytic function `g ≢ 0` on the parameter space.
(i) If `1, σ, σ'` are linearly independent over the rational functions, then, with and without
biases, `N(θ) = 0` at a generic parameter, and every conservation law on a connected open set is
constant.
(ii) If `σ(z) = c e^{γ z}` with `c, γ ≠ 0`, then at a generic parameter `N(θ)` is spanned by the
`S` vectors `ζ_v(θ)`, `v` hidden, with biases (and has dimension `S`), and `N(θ) = 0` without
biases; without biases every conservation law on a connected open set is constant. -/
theorem tangent_kernel {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ) {h : ℕ}
    (d : Fin (h + 1) → ℕ) :
    (MainText.IndepRatFun σ →
      ∀ wb : Prop,
        (∃ g : (layered d wb).Param → ℝ, AnalyticOnNhd ℝ g univ ∧ (∃ θ, g θ ≠ 0) ∧
          ∀ θ, g θ ≠ 0 → ((layered d wb).family σ ∅).kernel θ = ⊥) ∧
        ∀ (U : Set (layered d wb).Param) (H : (layered d wb).Param → ℝ),
          IsPreconnected U → ((layered d wb).family σ ∅).IsLaw U H →
            ∀ θ ∈ U, ∀ θ' ∈ U, H θ = H θ') ∧
    (∀ c γ : ℝ, c ≠ 0 → γ ≠ 0 → σ = (fun z => c * Real.exp (γ * z)) →
      (∃ g : (layered d True).Param → ℝ, AnalyticOnNhd ℝ g univ ∧ (∃ θ, g θ ≠ 0) ∧
        ∀ θ, g θ ≠ 0 →
          ((layered d True).family σ ∅).kernel θ
              = Submodule.span ℝ
                  (range fun v : (layered d True).Hidden => Graph.zeta 0 1 γ v.1 θ) ∧
            finrank ℝ (((layered d True).family σ ∅).kernel θ)
              = Fintype.card (layered d True).Hidden) ∧
      (∃ g : (layered d False).Param → ℝ, AnalyticOnNhd ℝ g univ ∧ (∃ θ, g θ ≠ 0) ∧
        ∀ θ, g θ ≠ 0 → ((layered d False).family σ ∅).kernel θ = ⊥) ∧
      ∀ (U : Set (layered d False).Param) (H : (layered d False).Param → ℝ),
        IsPreconnected U → ((layered d False).family σ ∅).IsLaw U H →
          ∀ θ ∈ U, ∀ θ' ∈ U, H θ = H θ') := sorry

end ConservationLaws.Appendix.KernelFC

namespace ConservationLaws.Appendix.KernelLaws

open Set

open scoped Classical Gradient

variable {V : Type*} [Fintype V] {G : Graph V}

/-- **Theorem `app-thm:kernel` (b), laws.** Let `σ(z) = c e^{γ z}` with `c, γ ≠ 0`, on a directed
acyclic graph. With biases the `S` neuron laws `Λ_v` are conservation laws on the whole parameter
space and are complete near every parameter. Without biases every conservation law on a
connected open set is constant. -/
theorem exp_laws {c γ : ℝ} (hc : c ≠ 0) (hγ : γ ≠ 0) :
    (G.WithBiases →
      (∀ v : G.Hidden,
        (G.family (fun z => c * Real.exp (γ * z)) ∅).IsLaw univ (Graph.Lambda 0 1 γ v.1)) ∧
      ∀ θ₀ : G.Param, MainText.CompleteNear (G.family (fun z => c * Real.exp (γ * z)) ∅)
        (fun v : G.Hidden => Graph.Lambda 0 1 γ v.1) θ₀) ∧
    (G.WithoutBiases →
      ∀ (U : Set G.Param) (H : G.Param → ℝ), IsPreconnected U →
        (G.family (fun z => c * Real.exp (γ * z)) ∅).IsLaw U H →
          ∀ θ ∈ U, ∀ θ' ∈ U, H θ = H θ') := sorry

/-- **Theorem `app-thm:kernel` (c), laws.** Let `σ = c_± |z - z₀|^r` be of class (P) with a degree
`r > 0` that is not an integer, on a directed acyclic graph with biases, or with `z₀ = 0` and at
least two antecedents for every hidden neuron. Then the `S` neuron laws
`Λ_v = ½(‖w_{·v}‖² + (b_v - z₀)²) - r/2 ‖w_{v·}‖²` (written with `(p, q, r) = (1, -z₀, r)`) are
conservation laws on the whole parameter space, their gradients are linearly independent at
every point of `U`, and they are complete near every point of `U`. -/
theorem power_laws {cp cm z0 r : ℝ} (hr0 : 0 < r) (hr : ∀ n : ℤ, r ≠ n)
    (hG : G.WithBiases ∨
      (z0 = 0 ∧ ∀ v, G.IsHidden v → ∃ b₁ b₂, b₁ ≠ b₂ ∧ G.adj b₁ v ∧ G.adj b₂ v)) :
    (∀ v : G.Hidden,
      (G.family (powerAbout cp cm z0 r) {z0}).IsLaw univ (Graph.Lambda 1 (-z0) r v.1)) ∧
    (∀ θ ∈ G.powerU cp cm z0 r,
      LinearIndependent ℝ fun v : G.Hidden => ∇ (Graph.Lambda 1 (-z0) r v.1) θ) ∧
    ∀ θ₀ ∈ G.powerU cp cm z0 r,
      MainText.CompleteNear (G.family (powerAbout cp cm z0 r) {z0})
        (fun v : G.Hidden => Graph.Lambda 1 (-z0) r v.1) θ₀ := sorry

/-- **Theorem `app-thm:kernel` (d), laws.** Let `σ` be rational, analytic on `ℝ`, and not a
polynomial. For every layered network `(d_0, …, d_h)` with `h ≥ 1` and positive widths, with and
without biases, every conservation law on a connected open set is constant. -/
theorem rat_laws {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ) (hrat : MainText.IsRationalFun σ)
    (hp : ¬ ∃ P : Polynomial ℝ, σ = fun z => P.eval z) {h : ℕ} (hh : 0 < h)
    (d : Fin (h + 1) → ℕ) (hd : ∀ ℓ, 0 < d ℓ) (wb : Prop)
    (U : Set (layered d wb).Param) (H : (layered d wb).Param → ℝ) (hconn : IsPreconnected U)
    (hL : ((layered d wb).family σ ∅).IsLaw U H) :
    ∀ θ ∈ U, ∀ θ' ∈ U, H θ = H θ' := sorry

end ConservationLaws.Appendix.KernelLaws
