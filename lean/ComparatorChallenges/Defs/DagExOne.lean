/-
Trusted definition: the graph of Example dag-ex:three (1).
Source: ConservationLaws/DagExamples.lean.
Copied verbatim from the library by tools/extract_challenge.py; only Mathlib is imported.
-/
import ComparatorChallenges.Defs.Network

namespace ConservationLaws

open scoped Classical

open Module

/-- The edges of the graph of Example `dag-ex:three` (1). -/
def exampleOneAdj (a b : Fin 8) : Prop :=
  (a, b) ∈ ([(0, 2), (1, 2), (0, 3), (1, 3), (2, 4), (2, 5), (2, 6), (3, 6), (4, 7), (5, 7),
    (6, 7)] : List (Fin 8 × Fin 8))

instance : DecidableRel exampleOneAdj := fun a b => by
  unfold exampleOneAdj; infer_instance

/-- The graph of Example `dag-ex:three` (1), without biases. -/
def exampleOne : Graph (Fin 8) where
  adj := exampleOneAdj
  acyclic := Subrelation.wf (r := (· < ·))
    (fun {a b} h => (by decide : ∀ a b : Fin 8, exampleOneAdj a b → a < b) a b h) wellFounded_lt
  biased := fun _ => False
  biased_not_input := fun _ h => h.elim

end ConservationLaws
