/-
Trusted definitions: private modules of a graph, their value, the number m(G).
Source: ConservationLaws/PrivateModule.lean.
Copied verbatim from the library by tools/extract_challenge.py; only Mathlib is imported.
-/
import ComparatorChallenges.Defs.Network
import Mathlib.Logic.Relation

namespace ConservationLaws

open scoped Classical

open Finset

namespace Graph

variable {V : Type*} [Fintype V] (G : Graph V)

/-- `G.PathThrough B a c n`: there is a directed path from `a` to `c` with exactly `n` inner
vertices, and all inner vertices lie in `B`. -/
inductive PathThrough (B : Finset V) : V → V → ℕ → Prop
  | edge {a c : V} : G.adj a c → PathThrough B a c 0
  | cons {a b c : V} {n : ℕ} : G.adj a b → b ∈ B → PathThrough B b c n → PathThrough B a c (n + 1)

variable {G}

variable (G)

/-- **Private module** (Definition `dag-def:module`): a nonempty set `B` of
hidden neurons with an entry `u ∉ B` and an exit `t ∉ B` such that every antecedent of a
neuron of `B` lies in `B ∪ {u}`, every successor in `B ∪ {t}`, and all directed paths from `u`
to `t` through `B` (with at least one inner vertex, all inner vertices in `B`) have the same
number of inner vertices. -/
structure IsPrivateModule (B : Finset V) (u t : V) : Prop where
  nonempty : B.Nonempty
  hidden : ∀ b ∈ B, G.IsHidden b
  entry_notMem : u ∉ B
  exit_notMem : t ∉ B
  /-- (i), antecedents -/
  ant : ∀ b ∈ B, ∀ a, G.adj a b → a ∈ B ∨ a = u
  /-- (i), successors -/
  suc : ∀ b ∈ B, ∀ c, G.adj b c → c ∈ B ∨ c = t
  /-- (ii) -/
  paths : ∀ n n', 1 ≤ n → 1 ≤ n' → G.PathThrough B u t n → G.PathThrough B u t n' → n = n'

/-- `E(B)`: the set of the edges with at least one end in `B`, as pairs of vertices. -/
noncomputable def moduleEdges (B : Finset V) : Finset (V × V) :=
  univ.filter fun e => G.adj e.1 e.2 ∧ (e.1 ∈ B ∨ e.2 ∈ B)

/-- **The value** `val(B) = |E(B)| - |B| - 1` of a module (Definition `dag-def:module`). As a
natural number; `IsPrivateModule.card_add_one_add_val` shows that nothing is truncated. -/
noncomputable def val (B : Finset V) : ℕ := (G.moduleEdges B).card - B.card - 1

variable {G}

variable (G)

/-- A family of private modules which pairwise share no edge (and hence no neuron). A module is
a triple `(B, u, t)`. -/
def IsModuleFamily (F : Finset (Finset V × V × V)) : Prop :=
  (∀ M ∈ F, G.IsPrivateModule M.1 M.2.1 M.2.2) ∧
    ∀ M ∈ F, ∀ M' ∈ F, M ≠ M' → Disjoint (G.moduleEdges M.1) (G.moduleEdges M'.1)

/-- **The number `m(G)`**: the largest value of `∑_i val(B_i)` over all families of private
modules which pairwise share no neuron and no edge (`sec:dag`, after Definition
`dag-def:module`). -/
noncomputable def moduleNumber : ℕ :=
  (univ.filter fun F : Finset (Finset V × V × V) => G.IsModuleFamily F).sup
    fun F => ∑ M ∈ F, G.val M.1

variable {G}

end Graph

end ConservationLaws
