/-
Challenge: Lemma an-dil and Lemma na-lem:sep in the generality of the paper. an-dil: for
functions f_1, …, f_n analytic on a preconnected set J ∋ 0 without nontrivial polynomial
relation on J, an open preconnected subset B of a real normed space, g analytic and not
constant on B, a finite-dimensional space V of functions analytic on B, and an open preconnected
I ∋ 0 with s g(B) ⊆ J for s ∈ I: for all s ∈ I outside a discrete subset of I (codiscreteWithin
I), a relation Σ v_i f_i(s g) = 0 on B with v_i ∈ V forces v_i = 0 on B. na-lem:sep: for σ
analytic on ℝ and not rational (IsRationalFun, copied below), and B, g, V as before, for all
s ∈ ℝ outside a discrete set, a relation α σ(s g) + β σ'(s g) + η = 0 on B with α, β, η ∈ V
gives (a) α = β = η = 0 if 1, σ, σ' have no nontrivial polynomial relation; (b) α = 0 if σ' is
rational; (c) β = -α R(s g) and η = -α Q(s g) where these are defined, if R σ' = σ - Q with
R = R_1/R_2, R_1, R_2 ≠ 0, and Q = Q_1/Q_2, Q_2 ≠ 0. (Mathlib.Analysis.InnerProductSpace.Basic is
imported only so that the instance of a normed space on ℝ is found by the same path as in the
library.)
Solutions: ConservationLaws.Appendix.DilGeneral.dilation (ConservationLaws/Appendix/DilGeneral.lean),
ConservationLaws.Appendix.DilSep.separation (ConservationLaws/Appendix/DilSep.lean).
-/
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Topology.DiscreteSubset
import Mathlib.Analysis.Normed.Module.Basic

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

namespace Appendix

namespace DilGeneral

open scoped Topology

open Finset Polynomial Filter Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section

variable {n : ℕ} {J I : Set ℝ} {f : Fin n → ℝ → ℝ} {B : Set E} {g : E → ℝ}
  {V : Submodule ℝ (E → ℝ)} [Module.Finite ℝ V]

/-- **Lemma `an-dil` (Dilation).** Let `J` be an interval containing zero, and let
`f_1, …, f_n` be real-analytic functions on `J` that are linearly independent over `ℝ(z)`. Let
`B` be open and connected, let `g` be a nonconstant analytic function on `B`, and let `V` be a
finite-dimensional space of analytic functions on `B`. Let `I` be an open interval containing
zero with `s g(x) ∈ J` for all `s ∈ I` and `x ∈ B`. Then, for all `s ∈ I` outside a discrete
subset of `I`, a relation `∑ v_i f_i(s g) = 0` on `B` with `v_i ∈ V` implies `v_i = 0` on `B`.

Intervals are the connected subsets of `ℝ`. The interval `J` need not be open. "Outside a
discrete subset of `I`" is the filter `codiscreteWithin I`: the exceptional scales have no
accumulation point in `I`. -/
theorem dilation (hJc : IsPreconnected J) (hJ0 : (0 : ℝ) ∈ J)
    (hf : ∀ i, AnalyticOnNhd ℝ (f i) J)
    (hind : ∀ P : Fin n → ℝ[X], (∀ z ∈ J, ∑ i, (P i).eval z * f i z = 0) → P = 0)
    (hBo : IsOpen B) (hBc : IsPreconnected B) (hg : AnalyticOnNhd ℝ g B)
    (hgc : ¬ ∃ c : ℝ, ∀ x ∈ B, g x = c) (hV : ∀ v ∈ V, AnalyticOnNhd ℝ v B)
    (hIo : IsOpen I) (hIc : IsPreconnected I) (hI0 : (0 : ℝ) ∈ I)
    (hIJ : ∀ s ∈ I, ∀ x ∈ B, s * g x ∈ J) :
    ∀ᶠ s in codiscreteWithin I, ∀ v : Fin n → E → ℝ, (∀ i, v i ∈ V) →
      (∀ x ∈ B, ∑ i, v i x * f i (s * g x) = 0) → ∀ i, ∀ x ∈ B, v i x = 0 := sorry

end

end DilGeneral

end Appendix

end ConservationLaws

namespace ConservationLaws

namespace Appendix

namespace DilSep

open scoped Topology

open Finset Polynomial Filter Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {σ : ℝ → ℝ} {B : Set E} {g : E → ℝ} {V : Submodule ℝ (E → ℝ)} [Module.Finite ℝ V]

/-- **Lemma `na-lem:sep` (Separation).** Let `σ` be real-analytic on `ℝ` and not rational, and let
`B`, `g`, `V` be as in Lemma `an-dil`. Then, for all `s ∈ ℝ` outside a discrete set, a relation
`α σ(s g) + β σ'(s g) + η = 0` on `B` with `α, β, η ∈ V` has the following consequences.
(a) If `1, σ, σ'` are linearly independent over `ℝ(z)`, then `α = β = η = 0`.
(b) If `σ'` is rational, then `α = 0`.
(c) In case `na-eq:R`, with `R = R₁/R₂` and `Q = Q₁/Q₂`, `β = -α R(s g)` and `η = -α Q(s g)`
where these are defined. -/
theorem separation (hσ : AnalyticOnNhd ℝ σ Set.univ) (hrat : ¬ MainText.IsRationalFun σ)
    (R₁ R₂ Q₁ Q₂ : ℝ[X])
    (hBo : IsOpen B) (hBc : IsPreconnected B) (hg : AnalyticOnNhd ℝ g B)
    (hgc : ¬ ∃ c : ℝ, ∀ x ∈ B, g x = c) (hV : ∀ v ∈ V, AnalyticOnNhd ℝ v B) :
    ∀ᶠ s in codiscrete ℝ, ∀ α ∈ V, ∀ β ∈ V, ∀ η ∈ V,
      (∀ x ∈ B, α x * σ (s * g x) + β x * deriv σ (s * g x) + η x = 0) →
      ((∀ P₀ P₁ P₂ : ℝ[X],
          (∀ z, P₀.eval z + P₁.eval z * σ z + P₂.eval z * deriv σ z = 0) →
            P₀ = 0 ∧ P₁ = 0 ∧ P₂ = 0) →
        ∀ x ∈ B, α x = 0 ∧ β x = 0 ∧ η x = 0) ∧
      (MainText.IsRationalFun (deriv σ) → ∀ x ∈ B, α x = 0) ∧
      (R₁ ≠ 0 → R₂ ≠ 0 → Q₂ ≠ 0 →
        (∀ z, R₂.eval z ≠ 0 → Q₂.eval z ≠ 0 →
          R₁.eval z / R₂.eval z * deriv σ z = σ z - Q₁.eval z / Q₂.eval z) →
        (∀ x ∈ B, R₂.eval (s * g x) ≠ 0 →
          β x = -α x * (R₁.eval (s * g x) / R₂.eval (s * g x))) ∧
        (∀ x ∈ B, Q₂.eval (s * g x) ≠ 0 →
          η x = -α x * (Q₁.eval (s * g x) / Q₂.eval (s * g x)))) := sorry

end DilSep

end Appendix

end ConservationLaws
