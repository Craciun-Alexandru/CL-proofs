/-
Trusted definition: the parameter of a network with prescribed weights and biases.
Source: ConservationLaws/SubNetwork.lean.
Copied verbatim from the library by tools/extract_challenge.py; only Mathlib is imported.
-/
import ComparatorChallenges.Defs.Network

namespace ConservationLaws

open scoped Classical

open Finset

namespace Graph

variable {V : Type*} [Fintype V] {G : Graph V}

/-- The parameter with the weights `w a v` and the biases `b v`. -/
noncomputable def paramOf (w : V → V → ℝ) (b : V → ℝ) : G.Param :=
  WithLp.toLp 2 fun i => match i with
    | Sum.inl e => w e.1.1 e.1.2
    | Sum.inr u => b u.1

end Graph

end ConservationLaws
