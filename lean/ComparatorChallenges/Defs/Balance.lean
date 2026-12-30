/-
Trusted definitions: the balance Λ_v of a hidden neuron and the vector ζ_v (its gradient;
ζ_v does not occur in the challenge statements, it is copied so that the auxiliary constants of
the two definitions get the same names as in the library).
Source: ConservationLaws/NeuronLawDAG.lean.
Copied verbatim from the library by tools/extract_challenge.py; only Mathlib is imported.
-/
import ComparatorChallenges.Defs.Network
import ComparatorChallenges.Defs.PropertyH

namespace ConservationLaws

open scoped RealInnerProductSpace Gradient Topology Classical

open Finset

namespace Graph

variable {V : Type*} [Fintype V] {G : Graph V}

/-- **The vector `ζ_v(θ)`** (equation `app-eq:zeta`, on a graph): `p w_{av}` at the edges
`a → v`, `p b_v + q` at the bias of `v` (if `v` is biased), `-r w_{vt}` at the edges `v → t`,
and zero elsewhere. -/
noncomputable def zeta (p q r : ℝ) (v : V) (θ : G.Param) : G.Param :=
  WithLp.toLp 2 fun i => match i with
    | Sum.inl e => (if e.1.2 = v then p * θ (Sum.inl e) else 0)
        + (if e.1.1 = v then -(r * θ (Sum.inl e)) else 0)
    | Sum.inr u => if u.1 = v then p * θ (Sum.inr u) + q else 0

/-- **The function `Λ_v`** (equations `app-eq:Lambda-general`, `dag-eq:Lambda`):
`Λ_v(θ) = p/2 (∑_{a → v} w_{av}² + b_v²) + q b_v - r/2 ∑_{v → t} w_{vt}²`.
If `v` carries no bias, the terms in `b_v` are absent (`bias θ v = 0`). -/
noncomputable def Lambda (p q r : ℝ) (v : V) (θ : G.Param) : ℝ :=
  p / 2 * (∑ a, weight θ a v ^ 2 + bias θ v ^ 2) + q * bias θ v
    - r / 2 * ∑ t, weight θ v t ^ 2

end Graph

end ConservationLaws
