/-
The fully connected (layered) architecture as a special case of a network on a graph.
Paper: `subsec:setting` (sections/results.tex), `app-sec:setting`
(sections/appendix/a-setting.tex), and the sentence "A multilayer perceptron is the case in
which the vertices are arranged in layers and the edges are all pairs of vertices in
consecutive layers" of `dag-sec:setting`.

An architecture `d = (d_0, …, d_h)` is a function `d : Fin (h + 1) → ℕ`. The vertices are the
pairs `⟨ℓ, k⟩` with `ℓ : Fin (h + 1)` and `k : Fin (d ℓ)`; there is an edge from every vertex
of layer `ℓ` to every vertex of layer `ℓ + 1`. The entry `W_ℓ[k, j]` of the paper is
`weight θ ⟨ℓ - 1, j⟩ ⟨ℓ, k⟩`, and `b_{ℓ,k}` is `bias θ ⟨ℓ, k⟩`.
-/
import ConservationLaws.Network
import Mathlib.Data.Matrix.Mul

set_option linter.unusedSectionVars false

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

namespace layered

variable {h : ℕ} {d : Fin (h + 1) → ℕ} {withBias : Prop}

theorem adj_iff {a v : LayeredVertex d} :
    (layered d withBias).adj a v ↔ a.1.val + 1 = v.1.val := Iff.rfl

theorem withBiases (d : Fin (h + 1) → ℕ) : (layered d True).WithBiases := fun _ =>
  ⟨fun hv => hv.2, fun hv => ⟨trivial, hv⟩⟩

theorem withoutBiases (d : Fin (h + 1) → ℕ) : (layered d False).WithoutBiases := fun _ hv =>
  hv.1

/-- With positive widths, the inputs are the vertices of layer `0`. -/
theorem isInput_iff (hd : ∀ ℓ, 0 < d ℓ) (v : LayeredVertex d) :
    (layered d withBias).IsInput v ↔ v.1.val = 0 := by
  constructor
  · intro hv
    by_contra hne
    have hlt : v.1.val - 1 < h + 1 := by have := v.1.isLt; omega
    exact hv ⟨⟨v.1.val - 1, hlt⟩, ⟨0, hd _⟩⟩ (by show v.1.val - 1 + 1 = v.1.val; omega)
  · intro hv a ha
    have ha' : a.1.val + 1 = v.1.val := ha
    omega

/-- With positive widths, the hidden neurons are the vertices of the layers `1, …, h - 1`. -/
theorem isHidden_iff (hd : ∀ ℓ, 0 < d ℓ) (v : LayeredVertex d) :
    (layered d withBias).IsHidden v ↔ 0 < v.1.val ∧ v.1.val < h := by
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨t, ht⟩⟩
    have ha' : a.1.val + 1 = v.1.val := ha
    have ht' : v.1.val + 1 = t.1.val := ht
    have := t.1.isLt
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨⟨⟨⟨v.1.val - 1, by omega⟩, ⟨0, hd _⟩⟩, ?_⟩, ⟨⟨⟨v.1.val + 1, by omega⟩, ⟨0, hd _⟩⟩, ?_⟩⟩
    · show v.1.val - 1 + 1 = v.1.val; omega
    · show v.1.val + 1 = v.1.val + 1; rfl

/-- With positive widths and `h ≥ 1`, the outputs are the vertices of layer `h`. -/
theorem isOutput_iff (hd : ∀ ℓ, 0 < d ℓ) (hh : 0 < h) (v : LayeredVertex d) :
    (layered d withBias).IsOutput v ↔ v.1.val = h := by
  constructor
  · rintro ⟨⟨a, ha⟩, hv⟩
    by_contra hne
    have := v.1.isLt
    exact hv ⟨⟨v.1.val + 1, by omega⟩, ⟨0, hd _⟩⟩ (by show v.1.val + 1 = v.1.val + 1; rfl)
  · intro hv
    refine ⟨⟨⟨⟨v.1.val - 1, by omega⟩, ⟨0, hd _⟩⟩, ?_⟩, ?_⟩
    · show v.1.val - 1 + 1 = v.1.val; omega
    · intro t ht
      have ht' : v.1.val + 1 = t.1.val := ht
      have := t.1.isLt
      omega

/-- **The layered recursion** `u^ℓ = W_ℓ a^{ℓ-1} + b_ℓ` (equation `app-s-eq:net`), in
components: the forward pass of the graph `layered d` at the neuron `k` of the layer `ℓ` is
`u^ℓ_k = ∑_j W_ℓ[k, j] a^{ℓ-1}_j + b_{ℓ,k}`, the sum being over the layer `ℓ' = ℓ - 1`. -/
theorem pre_eq_layer (σ : ℝ → ℝ) (θ : (layered d withBias).Param)
    (x : (layered d withBias).Input → ℝ) {ℓ' ℓ : Fin (h + 1)} (hℓ : ℓ'.val + 1 = ℓ.val)
    (k : Fin (d ℓ)) :
    (layered d withBias).pre σ θ x ⟨ℓ, k⟩
      = ∑ j : Fin (d ℓ'), Graph.weight θ ⟨ℓ', j⟩ ⟨ℓ, k⟩ * (layered d withBias).act σ θ x ⟨ℓ', j⟩
        + Graph.bias θ ⟨ℓ, k⟩ := by
  rw [Graph.pre_eq, Fintype.sum_sigma]
  congr 1
  refine Finset.sum_eq_single ℓ' (fun m _ hm => ?_) (fun hm => absurd (Finset.mem_univ _) hm)
  refine Finset.sum_eq_zero fun j _ => ?_
  have hnadj : ¬ (layered d withBias).adj ⟨m, j⟩ ⟨ℓ, k⟩ := by
    intro hadj
    have hadj' : m.val + 1 = ℓ.val := hadj
    exact hm (Fin.ext (by omega))
  rw [Graph.weight_of_not_adj θ hnadj, zero_mul]

/-- The matrix `W_ℓ` of the weights between the layers `ℓ'` and `ℓ` (meaningful for
`ℓ = ℓ' + 1`): `W_ℓ[k, j]` is the weight of the edge from `⟨ℓ', j⟩` to `⟨ℓ, k⟩`. -/
noncomputable def weightMatrix (θ : (layered d withBias).Param) (ℓ' ℓ : Fin (h + 1)) :
    Matrix (Fin (d ℓ)) (Fin (d ℓ')) ℝ :=
  Matrix.of fun k j => Graph.weight θ ⟨ℓ', j⟩ ⟨ℓ, k⟩

/-- **The layered recursion in matrix form** (equation `app-s-eq:net`):
`u^ℓ = W_ℓ a^{ℓ-1} + b_ℓ`. -/
theorem pre_eq_mulVec (σ : ℝ → ℝ) (θ : (layered d withBias).Param)
    (x : (layered d withBias).Input → ℝ) {ℓ' ℓ : Fin (h + 1)} (hℓ : ℓ'.val + 1 = ℓ.val) :
    (fun k : Fin (d ℓ) => (layered d withBias).pre σ θ x ⟨ℓ, k⟩)
      = (weightMatrix θ ℓ' ℓ).mulVec (fun j => (layered d withBias).act σ θ x ⟨ℓ', j⟩)
        + fun k => Graph.bias θ ⟨ℓ, k⟩ := by
  funext k
  rw [pre_eq_layer σ θ x hℓ k]
  simp [weightMatrix, Matrix.mulVec, dotProduct]

/-- `a^0 = x`: the activations of layer `0` are the inputs. -/
theorem act_layer_zero (hd : ∀ ℓ, 0 < d ℓ) (σ : ℝ → ℝ) (θ : (layered d withBias).Param)
    (x : (layered d withBias).Input → ℝ) (v : LayeredVertex d) (hv : v.1.val = 0) :
    (layered d withBias).act σ θ x v = x ⟨v, (isInput_iff hd v).mpr hv⟩ :=
  Graph.act_of_isInput σ θ x _

/-- `a^ℓ = σ(u^ℓ)` for `ℓ ≥ 1`. -/
theorem act_layer_pos (hd : ∀ ℓ, 0 < d ℓ) (σ : ℝ → ℝ) (θ : (layered d withBias).Param)
    (x : (layered d withBias).Input → ℝ) (v : LayeredVertex d) (hv : 0 < v.1.val) :
    (layered d withBias).act σ θ x v = σ ((layered d withBias).pre σ θ x v) :=
  Graph.act_of_not_isInput σ θ x fun hin => by
    have := (isInput_iff hd v).mp hin
    omega

end layered

end ConservationLaws
