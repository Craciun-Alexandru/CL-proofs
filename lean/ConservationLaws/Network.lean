/-
Networks on a finite directed acyclic graph.
Paper: Section `dag-sec:setting` (sections/appendix/h-dag.tex), `subsec:dag` and
`subsec:setting` (sections/results.tex), `app-sec:setting` (sections/appendix/a-setting.tex).

## Representation (design decision D2)

A graph is a relation `adj` on a finite vertex type `V` (`adj a v` means that there is an
edge `a → v`; a relation has no multiple edges). Acyclicity is the well-foundedness of `adj`.
On a finite type this is the same as the absence of directed cycles, and it is exactly what
is needed to define the forward pass by recursion and to argue "along a topological order":
no order of the vertices has to be chosen. The inputs are the vertices without incoming
edge, the outputs the vertices with an incoming and without an outgoing edge, and the hidden
neurons the vertices with both.

The parameter space is `EuclideanSpace ℝ (Edge ⊕ Bias)`: one coordinate for every edge and
one for every vertex which carries a bias. The set of biased vertices is part of the graph
(`biased`), so that networks *with biases* (every vertex which is not an input is biased) and
*without biases* (no vertex is biased) are two instances of one definition, and derivatives
with respect to the parameters are derivatives on a Euclidean space. The functions `weight`
and `bias` read a parameter as a function on all pairs of vertices, respectively on all
vertices, with the value `0` where there is no edge or no bias; they are linear in `θ`.

The fully connected architecture `(d_0, …, d_h)` is the graph on `Σ ℓ, Fin (d ℓ)` with an
edge from every vertex of layer `ℓ` to every vertex of layer `ℓ + 1` (`Layered.lean`).
-/
import ConservationLaws.Abstract
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Order.WellFounded

set_option linter.unusedSectionVars false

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

theorem irrefl (v : V) : ¬ G.adj v v := fun h => G.acyclic.asymmetric v v h h

theorem not_isInput_of_adj {a v : V} (h : G.adj a v) : ¬ G.IsInput v := fun hv => hv a h

theorem isHidden_of_adj_of_not_isInput {a t : V} (h : G.adj a t) (ha : ¬ G.IsInput a) :
    G.IsHidden a := by
  unfold IsInput at ha
  rw [not_forall] at ha
  obtain ⟨b, hb⟩ := ha
  exact ⟨⟨b, not_not.mp hb⟩, t, h⟩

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

theorem weight_of_not_adj (θ : G.Param) {a v : V} (h : ¬ G.adj a v) : weight θ a v = 0 := by
  simp [weight, h]

theorem bias_of_not_biased (θ : G.Param) {v : V} (h : ¬ G.biased v) : bias θ v = 0 := by
  simp [bias, h]

@[simp] theorem weight_add (θ ξ : G.Param) (a v : V) :
    weight (θ + ξ) a v = weight θ a v + weight ξ a v := by
  unfold weight; split_ifs <;> simp

@[simp] theorem weight_smul (c : ℝ) (θ : G.Param) (a v : V) :
    weight (c • θ) a v = c * weight θ a v := by
  unfold weight; split_ifs <;> simp

@[simp] theorem bias_add (θ ξ : G.Param) (v : V) : bias (θ + ξ) v = bias θ v + bias ξ v := by
  unfold bias; split_ifs <;> simp

@[simp] theorem bias_smul (c : ℝ) (θ : G.Param) (v : V) : bias (c • θ) v = c * bias θ v := by
  unfold bias; split_ifs <;> simp

@[simp] theorem weight_zero (a v : V) : weight (0 : G.Param) a v = 0 := by
  unfold weight; split_ifs <;> simp

@[simp] theorem bias_zero (v : V) : bias (0 : G.Param) v = 0 := by
  unfold bias; split_ifs <;> simp

theorem weight_sum {κ : Type*} (s : Finset κ) (f : κ → G.Param) (a v : V) :
    weight (∑ k ∈ s, f k) a v = ∑ k ∈ s, weight (f k) a v := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, weight_add, ih]

theorem bias_sum {κ : Type*} (s : Finset κ) (f : κ → G.Param) (v : V) :
    bias (∑ k ∈ s, f k) v = ∑ k ∈ s, bias (f k) v := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, bias_add, ih]

theorem differentiableAt_weight (a v : V) (θ : G.Param) :
    DifferentiableAt ℝ (fun θ : G.Param => weight θ a v) θ := by
  unfold weight
  split_ifs with h
  · exact differentiableAt_coord _ θ
  · exact differentiableAt_const _

theorem differentiableAt_bias (v : V) (θ : G.Param) :
    DifferentiableAt ℝ (fun θ : G.Param => bias θ v) θ := by
  unfold bias
  split_ifs with h
  · exact differentiableAt_coord _ θ
  · exact differentiableAt_const _

/-- A parameter is determined by its weights and biases. -/
theorem ext_weight_bias {θ ξ : G.Param} (hw : ∀ a v, weight θ a v = weight ξ a v)
    (hb : ∀ v, bias θ v = bias ξ v) : θ = ξ := by
  ext i
  rcases i with ⟨⟨a, v⟩, h⟩ | ⟨v, h⟩
  · have := hw a v
    simpa [weight, show G.adj a v from h] using this
  · have := hb v
    simpa [bias, show G.biased v from h] using this

/-- The Euclidean inner product of two parameters, in terms of weights and biases. -/
theorem inner_eq (ζ ξ : G.Param) :
    ⟪ζ, ξ⟫ = ∑ a, ∑ v, weight ζ a v * weight ξ a v + ∑ v, bias ζ v * bias ξ v := by
  rw [PiLp.inner_apply, Fintype.sum_sum_type]
  congr 1
  · have h1 : ∑ e : G.Edge, ⟪ζ (Sum.inl e), ξ (Sum.inl e)⟫
        = ∑ e : G.Edge, (fun p : V × V => weight ζ p.1 p.2 * weight ξ p.1 p.2) e.1 := by
      refine Finset.sum_congr rfl fun e _ => ?_
      obtain ⟨⟨a, v⟩, h⟩ := e
      have h' : G.adj a v := h
      simp [weight, h', mul_comm]
    rw [h1, ← Finset.sum_subtype (Finset.univ.filter fun p : V × V => G.adj p.1 p.2)
      (fun p => by simp) (fun p : V × V => weight ζ p.1 p.2 * weight ξ p.1 p.2),
      Finset.sum_filter, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs with h
    · rfl
    · rw [weight_of_not_adj ζ h, zero_mul]
  · have h1 : ∑ u : G.Bias, ⟪ζ (Sum.inr u), ξ (Sum.inr u)⟫
        = ∑ u : G.Bias, (fun v : V => bias ζ v * bias ξ v) u.1 := by
      refine Finset.sum_congr rfl fun u _ => ?_
      obtain ⟨v, h⟩ := u
      simp [bias, h, mul_comm]
    rw [h1, ← Finset.sum_subtype (Finset.univ.filter fun v : V => G.biased v)
      (fun p => by simp) (fun v : V => bias ζ v * bias ξ v), Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs with h
    · rfl
    · rw [bias_of_not_biased ζ h, zero_mul]

/-! ### The forward pass -/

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

theorem act_of_isInput (σ : ℝ → ℝ) (θ : G.Param) (x : G.Input → ℝ) {v : V}
    (hv : G.IsInput v) : G.act σ θ x v = x ⟨v, hv⟩ := by
  simp [act, hv]

theorem act_of_not_isInput (σ : ℝ → ℝ) (θ : G.Param) (x : G.Input → ℝ) {v : V}
    (hv : ¬ G.IsInput v) : G.act σ θ x v = σ (G.pre σ θ x v) := by
  simp [act, hv]

/-- The defining equation of the forward pass, with the sum over the antecedents. -/
theorem pre_eq_sum_ite (σ : ℝ → ℝ) (θ : G.Param) (x : G.Input → ℝ) (v : V) :
    G.pre σ θ x v
      = (∑ a, if G.adj a v then weight θ a v * G.act σ θ x a else 0) + bias θ v := by
  rw [pre, WellFounded.fix_eq]
  rfl

/-- **The forward pass** (equation `dag-eq:dag`): `u_v = ∑_a w_{av} a_a + b_v`. The sum is over
all vertices; `w_{av} = 0` if `a` is not an antecedent of `v`. -/
theorem pre_eq (σ : ℝ → ℝ) (θ : G.Param) (x : G.Input → ℝ) (v : V) :
    G.pre σ θ x v = ∑ a, weight θ a v * G.act σ θ x a + bias θ v := by
  rw [pre_eq_sum_ite]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs with h
  · rfl
  · rw [weight_of_not_adj θ h, zero_mul]

/-! ### The network as a parametrized family -/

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

/-- At an admissible input, every pre-activation is differentiable in the parameter. Here
`K` is any set outside of which `σ` is differentiable. -/
theorem differentiableAt_pre {σ : ℝ → ℝ} {K : Set ℝ}
    (hK : ∀ z, z ∉ K → DifferentiableAt ℝ σ z) {θ : G.Param} {x : G.Input → ℝ}
    (hx : x ∈ G.admissible σ K θ) (v : V) :
    DifferentiableAt ℝ (fun θ' : G.Param => G.pre σ θ' x v) θ := by
  induction v using G.acyclic.induction with
  | _ v ih =>
    have hfun : (fun θ' : G.Param => G.pre σ θ' x v) = fun θ' =>
        (∑ a, if G.adj a v then weight θ' a v * G.act σ θ' x a else 0) + bias θ' v :=
      funext fun θ' => pre_eq_sum_ite σ θ' x v
    rw [hfun]
    refine DifferentiableAt.add (DifferentiableAt.fun_sum fun a _ => ?_)
      (differentiableAt_bias v θ)
    by_cases h : G.adj a v
    · simp only [h, ↓reduceIte]
      refine (differentiableAt_weight a v θ).mul ?_
      by_cases ha : G.IsInput a
      · simp only [act_of_isInput σ _ x ha]
        exact differentiableAt_const _
      · simp only [act_of_not_isInput σ _ x ha]
        exact (hK _ (hx a (G.isHidden_of_adj_of_not_isInput h ha))).comp θ (ih a h)
    · simp only [h, ↓reduceIte]
      exact differentiableAt_const _

end Graph

end ConservationLaws
