/-
Example `dag-ex:three` (1) of the paper (sections/appendix/h-dag.tex): a graph in which every
depth has at least two neurons and which has a private module of value `1`.

Vertices `0, 1` are the inputs `x_1, x_2`; `2, …, 6` are the hidden neurons `v_1, …, v_5`; `7`
is the output. `v_1, v_2` have the antecedents `{x_1, x_2}`; `v_3, v_4` have the single
antecedent `v_1`; `v_5` has the antecedents `{v_1, v_2}`; the output has the antecedents
`{v_3, v_4, v_5}`. The paper states `D = 11`, `S = 5` and `K = 5 < D - S = 6`. Checked here:
`D = 11`, `S = 5`, `{v_3, v_4}` is a private module of value `1` with entry `v_1` and exit the
output, `m(G) ≥ 1`, and `K(θ) ≤ 5` at every parameter. (`K = 5` for `r = 2, 3`: `DagExOne.lean`.)
-/
import ConservationLaws.DagRank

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

namespace exampleOne

theorem withoutBiases : exampleOne.WithoutBiases := fun _ h => h

/-- `D = 11`. -/
theorem card_edge : Fintype.card exampleOne.Edge = 11 := by
  have h : Fintype.card {e : Fin 8 × Fin 8 // exampleOneAdj e.1 e.2} = 11 := by decide
  convert h
  exact Iff.rfl

/-- `S = 5`. -/
theorem card_hidden : Fintype.card exampleOne.Hidden = 5 := by
  have h : Fintype.card
      {v : Fin 8 // (∃ a, exampleOneAdj a v) ∧ ∃ t, exampleOneAdj v t} = 5 := by decide
  convert h
  exact Iff.rfl

/-- The neurons `v_3, v_4` form a private module of value `1` with entry `v_1` and exit the
output. -/
theorem isPrivateModule :
    exampleOne.IsPrivateModule {4, 5} 2 7 ∧ exampleOne.val {4, 5} = 1 := by
  convert Graph.isPrivateModule_pair (G := exampleOne) (b₁ := 4) (b₂ := 5) (u := 2) (t := 7)
    (by decide)
    (by decide : exampleOneAdj 2 4) (by decide : exampleOneAdj 2 5)
    (by decide : exampleOneAdj 4 7) (by decide : exampleOneAdj 5 7)
    (by decide : ∀ a, exampleOneAdj a 4 → a = 2) (by decide : ∀ a, exampleOneAdj a 5 → a = 2)
    (by decide : ∀ c, exampleOneAdj 4 c → c = 7) (by decide : ∀ c, exampleOneAdj 5 c → c = 7)

/-- `m(G) ≥ 1`. -/
theorem one_le_moduleNumber : 1 ≤ exampleOne.moduleNumber := by
  have h := isPrivateModule.1.val_le_moduleNumber
  rwa [isPrivateModule.2] at h

/-- **`K(θ) ≤ 5 < 6 = D - S`** for the graph of Example `dag-ex:three` (1), for `σ(z) = z^r`,
`r ≥ 1`, at every parameter. -/
theorem lieRank_le (r : ℕ) (hr : r ≠ 0) (θ : exampleOne.Param) :
    (exampleOne.family (fun z => z ^ r) ∅).lieRank θ ≤ 5 := by
  have h := Graph.lieRank_le_card_edge_sub hr withoutBiases θ
  have h1 := one_le_moduleNumber
  rw [card_edge, card_hidden] at h
  omega

end exampleOne

end ConservationLaws
