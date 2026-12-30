/-
Trusted definition: the graph of Example dag-ex:three (2).
Source: ConservationLaws/DagExTwo.lean.
Copied verbatim from the library by tools/extract_challenge.py; only Mathlib is imported.
-/
import ComparatorChallenges.Defs.Network

namespace ConservationLaws

open scoped Classical

open Module

/-- The edges of the graph of Example `dag-ex:three` (2). -/
def exTwoAdj (a b : Fin 8) : Prop :=
  (a, b) ∈ ([(0, 2), (1, 2), (0, 3), (1, 3), (2, 4), (3, 4), (2, 5), (4, 5), (3, 6), (4, 6),
    (5, 7), (6, 7)] : List (Fin 8 × Fin 8))

instance : DecidableRel exTwoAdj := fun a b => by unfold exTwoAdj; infer_instance

/-- The graph of Example `dag-ex:three` (2), without biases. -/
def exTwo : Graph (Fin 8) where
  adj := exTwoAdj
  acyclic := Subrelation.wf (r := (· < ·))
    (fun {a b} h => (by decide : ∀ a b : Fin 8, exTwoAdj a b → a < b) a b h) wellFounded_lt
  biased := fun _ => False
  biased_not_input := fun _ h => h.elim

end ConservationLaws
