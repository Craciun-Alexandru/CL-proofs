/-
Trusted definitions: networks on a finite directed acyclic graph, the forward pass, the
network as a family, and the fully connected architecture (d_0, …, d_h).
Sources: ConservationLaws/Network.lean, ConservationLaws/Layered.lean.
Copied verbatim from the library by tools/extract_challenge.py; only Mathlib is imported.
-/
import ComparatorChallenges.Defs.Family
import Mathlib.Order.WellFounded

namespace ConservationLaws

open scoped RealInnerProductSpace Gradient Topology Classical

open Finset

/-- A finite directed acyclic graph without multiple edges, with a set of biased vertices
(`dag-sec:setting`). `adj a v` means that there is an edge `a → v`, i.e. `a ∈ ant(v)` and
`v ∈ suc(a)`. -/
structure Graph (V : Type*) where
  /-- `adj a v`: there is an edge from `a` to `v`. -/
  adj : V → V → Prop
  /-- The graph has no directed cycle. -/
  acyclic : WellFounded adj
  /-- The vertices which carry a bias. -/
  biased : V → Prop
  /-- Inputs carry no bias. -/
  biased_not_input : ∀ v, biased v → ∃ a, adj a v

namespace Graph

variable {V : Type*} (G : Graph V)

/-- An input is a vertex without incoming edge. -/
def IsInput (v : V) : Prop := ∀ a, ¬ G.adj a v

/-- A hidden neuron is a vertex with an incoming and an outgoing edge. -/
def IsHidden (v : V) : Prop := (∃ a, G.adj a v) ∧ ∃ t, G.adj v t

/-- An output is a vertex with an incoming edge and without outgoing edge. -/
def IsOutput (v : V) : Prop := (∃ a, G.adj a v) ∧ ∀ t, ¬ G.adj v t

/-- *With biases*: the biased vertices are the hidden neurons and the outputs. -/
def WithBiases : Prop := ∀ v, G.biased v ↔ ∃ a, G.adj a v

/-- *Without biases*: no vertex is biased. -/
def WithoutBiases : Prop := ∀ v, ¬ G.biased v

/-- The inputs, as a type. An input of the network is a function on this type. -/
abbrev Input : Type _ := {v : V // G.IsInput v}

/-- The outputs, as a type. -/
abbrev Output : Type _ := {v : V // G.IsOutput v}

/-- The hidden neurons, as a type. Its cardinality is the number `S` of the paper. -/
abbrev Hidden : Type _ := {v : V // G.IsHidden v}

/-- The edges, as a type. -/
abbrev Edge : Type _ := {e : V × V // G.adj e.1 e.2}

/-- The biased vertices, as a type. -/
abbrev Bias : Type _ := {v : V // G.biased v}

/-- The index set of the parameters: edges and biased vertices. Its cardinality is the
number `D` of parameters. -/
abbrev Index : Type _ := G.Edge ⊕ G.Bias

variable [Fintype V]

/-- The parameter space `ℝ^D`. -/
abbrev Param : Type _ := EuclideanSpace ℝ G.Index

variable {G}

/-- The weight `w_{av}` of the edge `a → v`; zero if there is no such edge. -/
noncomputable def weight (θ : G.Param) (a v : V) : ℝ :=
  if h : G.adj a v then θ (Sum.inl ⟨(a, v), h⟩) else 0

/-- The bias `b_v`; zero if `v` carries no bias. -/
noncomputable def bias (θ : G.Param) (v : V) : ℝ :=
  if h : G.biased v then θ (Sum.inr ⟨v, h⟩) else 0

variable (G)

/-- The pre-activation `u_v` (equation `dag-eq:dag`):
`u_v = ∑_{a ∈ ant(v)} w_{av} a_a + b_v`, where `a_a = x_a` for an input `a` and
`a_a = σ(u_a)` otherwise. Defined by recursion along the edges. For an input `v` the value is
`0` and has no meaning. -/
noncomputable def pre (σ : ℝ → ℝ) (θ : G.Param) (x : G.Input → ℝ) : V → ℝ :=
  G.acyclic.fix fun v rec =>
    (∑ a, if h : G.adj a v then
        weight θ a v * (if ha : G.IsInput a then x ⟨a, ha⟩ else σ (rec a h)) else 0)
      + bias θ v

/-- The activation `a_v` (equation `dag-eq:dag`): `x_v` for an input and `σ(u_v)` for the
other vertices. (For an output it is not used.) -/
noncomputable def act (σ : ℝ → ℝ) (θ : G.Param) (x : G.Input → ℝ) (v : V) : ℝ :=
  if hv : G.IsInput v then x ⟨v, hv⟩ else σ (G.pre σ θ x v)

variable {G}

variable (G)

/-- The set `𝒳_θ` of the inputs at which no pre-activation of a hidden neuron lies in the set
`K` of kinks of the activation (`app-sec:setting`). -/
def admissible (σ : ℝ → ℝ) (K : Set ℝ) (θ : G.Param) : Set (G.Input → ℝ) :=
  {x | ∀ v, G.IsHidden v → G.pre σ θ x v ∉ K}

/-- **The network as a parametrized family** (`dag-sec:setting`): `f^o_θ(x) = u_o` for the
outputs `o`, with the admissible inputs `𝒳_θ`. The conservation laws of the network and the
kernel `N(θ)` are those of this family (`Family.IsLaw`, `Family.kernel`). -/
noncomputable def family (σ : ℝ → ℝ) (K : Set ℝ) : Family G.Param (G.Input → ℝ) G.Output where
  f := fun θ x o => G.pre σ θ x o
  dom := G.admissible σ K

variable {G}

end Graph

end ConservationLaws

namespace ConservationLaws

open scoped Classical

open Finset

/-- The vertices of the architecture `d = (d_0, …, d_h)`: `⟨ℓ, k⟩` is the neuron `k` of the
layer `ℓ`. -/
abbrev LayeredVertex {h : ℕ} (d : Fin (h + 1) → ℕ) : Type := Σ ℓ : Fin (h + 1), Fin (d ℓ)

/-- **The fully connected architecture** `d = (d_0, …, d_h)` as a graph: the edges are all
pairs of vertices in consecutive layers. If `withBias` holds, every vertex which is not an
input carries a bias (*with biases*); otherwise no vertex does (*without biases*). -/
def layered {h : ℕ} (d : Fin (h + 1) → ℕ) (withBias : Prop) : Graph (LayeredVertex d) where
  adj := fun a v => a.1.val + 1 = v.1.val
  acyclic := by
    refine Subrelation.wf (r := InvImage (· < ·) fun v : LayeredVertex d => v.1.val) ?_
      (InvImage.wf _ Nat.lt_wfRel.wf)
    intro a v hav
    have hav' : a.1.val + 1 = v.1.val := hav
    show a.1.val < v.1.val
    omega
  biased := fun v => withBias ∧ ∃ a : LayeredVertex d, a.1.val + 1 = v.1.val
  biased_not_input := fun _ hv => hv.2

end ConservationLaws
