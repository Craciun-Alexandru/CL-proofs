/-
Challenge: Proposition prop:glue (c) of the main text, in the paper's form, for a fully
connected last block. Let the front h(α, x) be real analytic in (α, x) and not constant in x for
some α, followed by the fully connected network (d_0, …, d_h) with positive widths, with or
without biases, with σ real analytic and 1, σ, σ' linearly independent over the rational
functions (IndepRatFun, copied below). Every law H of the composition (compFamily, copied below)
on U takes the same value at two parameters with the same α, the same weights out of the inputs
and the same biases of the first layer, if both lie in one convex subset of U, and so on a
neighbourhood of every point of U; and H is a law of the truncated network x ↦ B h(α, x) + b
(truncFamily, copied below) on U.
Solution: ConservationLaws.MainText.Glue.glue_tail (ConservationLaws/MainText/GlueTail.lean).
-/
import ComparatorChallenges.Defs.Network
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Convex.Basic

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

namespace Blocks

open Graph

open scoped Topology Classical

open Finset

variable {V : Type*} [Fintype V] (G : Graph V)

/-- A vertex of the *first layer*: it has an input antecedent. -/
def IsFirst (v : V) : Prop := ∃ a, G.adj a v ∧ G.IsInput a

variable {G} {r : ℕ} {hr : 0 < r}

/-- The input part `∑_{a input} w_{av} y_a` of the pre-activation of `v`. -/
noncomputable def inPart (η : G.Param) (y : G.Input → ℝ) (v : V) : ℝ :=
  ∑ a : G.Input, weight η a.1 v * y a

end Blocks

end ConservationLaws

namespace ConservationLaws

namespace Blocks

open Graph

open scoped RealInnerProductSpace Gradient Topology Classical

open Set

variable {V : Type*} [Fintype V] {G : Graph V} {ιA : Type*} [Fintype ιA]

variable (G ιA) in
/-- The parameter space `θ = (α, η)` of the composition. -/
abbrev CParam : Type _ := EuclideanSpace ℝ (ιA ⊕ G.Index)

/-- The front part `α` of a parameter, as a linear map. -/
noncomputable def cAlphaₗ : CParam G ιA →ₗ[ℝ] EuclideanSpace ℝ ιA where
  toFun θ := WithLp.toLp 2 fun i => θ (Sum.inl i)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- The tail part `η` of a parameter, as a linear map. -/
noncomputable def cEtaₗ : CParam G ιA →ₗ[ℝ] G.Param where
  toFun θ := WithLp.toLp 2 fun i => θ (Sum.inr i)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- The front part `α` of a parameter. -/
noncomputable def cAlpha : CParam G ιA →L[ℝ] EuclideanSpace ℝ ιA :=
  LinearMap.toContinuousLinearMap cAlphaₗ

/-- The tail part `η` of a parameter. -/
noncomputable def cEta : CParam G ιA →L[ℝ] G.Param := LinearMap.toContinuousLinearMap cEtaₗ

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable (G) in
/-- **The composition** `x ↦ G_η(h(α, x))` of the front `h` and the network `G`, with all
inputs admissible (the activation has no kinks). -/
noncomputable def compFamily (σ : ℝ → ℝ) (h : EuclideanSpace ℝ ιA → X → G.Input → ℝ) :
    Family (CParam G ιA) X G.Output where
  f θ x o := G.pre σ (cEta θ) (h (cAlpha θ) x) o
  dom _ := univ

variable (G) in
/-- **The truncated network** `x ↦ B h(α, x) + b`: the pre-activations of the first layer of
`G`, `∑_{a input} w_{av} h_a(α, x) + b_v`, for the vertices `v` with an input antecedent. -/
noncomputable def truncFamily (h : EuclideanSpace ℝ ιA → X → G.Input → ℝ) :
    Family (CParam G ιA) X {v // IsFirst G v} where
  f θ x v := inPart (cEta θ) (h (cAlpha θ) x) v.1 + bias (cEta θ) v.1
  dom _ := univ

end Blocks

end ConservationLaws

namespace ConservationLaws

namespace MainText

namespace Glue

open Graph Blocks

open scoped RealInnerProductSpace Gradient Topology Classical

open Set

variable {V : Type*} [Fintype V] {G : Graph V} {ιA : Type*} [Fintype ιA]

/-- **Proposition `prop:glue` (c).** Let the last block `F_L` be the fully connected network of
architecture `(d_0, …, d_h)` with positive widths, with or without biases, whose activation `σ`
is real analytic with `1, σ, σ'` linearly independent over the rational functions. Let the
composition `h(α, x)` of the other blocks be real analytic in `(α, x)` and, for some `α`, not
constant in `x`. Let `H` be a conservation law of `f = F_L ∘ h` on an open set `U`. Then
* `H` depends locally only on `θ_1, …, θ_{L-1}` and on the first linear layer of `F_L`: on every
  convex subset of `U`, and in particular on a neighbourhood of every point of `U`, `H` takes
  the same value at two parameters with the same front parameter `α`, the same weights out of
  the inputs and the same biases of the first layer;
* `H` is a conservation law of the truncated network `x ↦ B h(α, x) + b` on `U`. -/
theorem glue_tail {hl : ℕ} {d : Fin (hl + 1) → ℕ} (hd : ∀ ℓ, 0 < d ℓ) {wb : Prop}
    {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ) (hind : IndepRatFun σ)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {h : EuclideanSpace ℝ ιA → X → (layered d wb).Input → ℝ}
    (hh : ∀ a, AnalyticOnNhd ℝ (fun p : EuclideanSpace ℝ ιA × X => h p.1 p.2 a) univ)
    (hnc : ∃ α x x', h α x ≠ h α x')
    {U : Set (CParam (layered d wb) ιA)} {H : CParam (layered d wb) ιA → ℝ}
    (hH : (compFamily (layered d wb) σ h).IsLaw U H) :
    (∀ S ⊆ U, Convex ℝ S → ∀ θ ∈ S, ∀ θ' ∈ S, cAlpha θ = cAlpha θ' →
      (∀ a v, (layered d wb).IsInput a → weight (cEta θ) a v = weight (cEta θ') a v) →
      (∀ v, IsFirst (layered d wb) v → bias (cEta θ) v = bias (cEta θ') v) → H θ = H θ') ∧
    (∀ θ₀ ∈ U, ∃ W ∈ 𝓝 θ₀, W ⊆ U ∧ ∀ θ ∈ W, ∀ θ' ∈ W, cAlpha θ = cAlpha θ' →
      (∀ a v, (layered d wb).IsInput a → weight (cEta θ) a v = weight (cEta θ') a v) →
      (∀ v, IsFirst (layered d wb) v → bias (cEta θ) v = bias (cEta θ') v) → H θ = H θ') ∧
    (truncFamily (layered d wb) h).IsLaw U H := sorry

end Glue

end MainText

end ConservationLaws
