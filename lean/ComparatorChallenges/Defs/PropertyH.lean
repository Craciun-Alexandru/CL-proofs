/-
Trusted definitions: property (H), activations with finitely many kinks, powers about a point.
(Mathlib.Analysis.InnerProductSpace.Basic is imported only so that the instance of a normed
space on ℝ is found by the same path as in the library.)
Sources: ConservationLaws/PropertyH.lean, ConservationLaws/ClassH.lean.
Copied verbatim from the library by tools/extract_challenge.py; only Mathlib is imported.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.Basic

namespace ConservationLaws

/-- **Property (H)** (Definition `def:H`): `(p z + q) σ'(z) = r σ(z)` with
`(p, q) ≠ (0, 0)` and `r ≠ 0`, at every point where `σ` is differentiable.
The paper asks for the equation outside the finite set of kinks of `σ`; here it is
asked wherever `σ` is differentiable. -/
structure PropertyH (σ : ℝ → ℝ) (p q r : ℝ) : Prop where
  pq_ne : p ≠ 0 ∨ q ≠ 0
  r_ne : r ≠ 0
  eqn : ∀ z : ℝ, DifferentiableAt ℝ σ z → (p * z + q) * deriv σ z = r * σ z

/-- **Property (H₀)**: property (H) with `q = 0` (Euler's equation). -/
abbrev PropertyH₀ (σ : ℝ → ℝ) (p r : ℝ) : Prop := PropertyH σ p 0 r

end ConservationLaws

namespace ConservationLaws

open Set Filter Topology

/-- The standing assumption of the paper on an activation (`subsec:setting`, `app-def:H`):
`σ` is continuous, and `C¹` outside of the finite set `K` of its *kinks*. The set `K` is part
of the data; it may contain points at which `σ` is in fact differentiable. -/
structure IsActivation (σ : ℝ → ℝ) (K : Set ℝ) : Prop where
  finite : K.Finite
  continuous : Continuous σ
  contDiffOn : ContDiffOn ℝ 1 σ Kᶜ

/-- **Property (H), literally as in the paper** (Definition `def:H` / `app-def:H`): the
equation `(p z + q) σ'(z) = r σ(z)` holds for all `z` which are not in the set `K` of kinks. -/
structure PropertyHOff (K : Set ℝ) (σ : ℝ → ℝ) (p q r : ℝ) : Prop where
  pq_ne : p ≠ 0 ∨ q ≠ 0
  r_ne : r ≠ 0
  eqn : ∀ z : ℝ, z ∉ K → (p * z + q) * deriv σ z = r * σ z

/-- A **power about a point** (class (P) of Proposition `app-prop:classH`):
`c₊ (z - z₀)^r` for `z ≥ z₀` and `c₋ (z₀ - z)^r` for `z ≤ z₀`. The exponent `r` is real. -/
noncomputable def powerAbout (cp cm z₀ r : ℝ) : ℝ → ℝ := fun z =>
  if z₀ ≤ z then cp * (z - z₀) ^ r else cm * (z₀ - z) ^ r

end ConservationLaws
