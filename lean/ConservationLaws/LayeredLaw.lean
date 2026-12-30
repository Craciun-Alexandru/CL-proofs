/-
Proposition `thm:H` / Theorem `app-thm:H` for the fully connected architecture `d = (d_0, …, d_h)`, as a
corollary of the statements on a graph (`NeuronLawDAG.lean`).

The hidden neuron `(ℓ, k)` of the paper is the vertex `⟨ℓ, k⟩` with `0 < ℓ < h`. In the
notation of `Layered.lean`, `W_ℓ[k, j] = weight θ ⟨ℓ - 1, j⟩ ⟨ℓ, k⟩` and
`W_{ℓ+1}[i, k] = weight θ ⟨ℓ, k⟩ ⟨ℓ + 1, i⟩`.
-/
import ConservationLaws.Layered
import ConservationLaws.NeuronLawDAG

set_option linter.unusedSectionVars false

namespace ConservationLaws

open scoped RealInnerProductSpace Gradient Classical
open Finset

namespace layered

variable {h : ℕ} {d : Fin (h + 1) → ℕ} {withBias : Prop}

/-- A sum over all vertices of a function which vanishes outside of the layer `m` is a sum
over the layer `m`. -/
theorem sum_eq_sum_layer (m : Fin (h + 1)) (f : LayeredVertex d → ℝ)
    (hf : ∀ a : LayeredVertex d, a.1 ≠ m → f a = 0) :
    ∑ a, f a = ∑ j : Fin (d m), f ⟨m, j⟩ := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_eq_single m (fun m' _ hm' => ?_) (fun hm => absurd (Finset.mem_univ _) hm)
  exact Finset.sum_eq_zero fun j _ => hf ⟨m', j⟩ hm'

/-- **The law `Λ_{ℓ,k}` in the notation of the paper** (Proposition `thm:H`, equation
`app-eq:Lambda-general`):
`Λ_{ℓ,k}(θ) = p/2 (‖W_ℓ[k, :]‖² + b_{ℓ,k}²) + q b_{ℓ,k} - r/2 ‖W_{ℓ+1}[:, k]‖²`,
with `ℓ' = ℓ - 1` and `ℓ'' = ℓ + 1`. -/
theorem Lambda_eq (p q r : ℝ) (θ : (layered d withBias).Param) {ℓ' ℓ ℓ'' : Fin (h + 1)}
    (h1 : ℓ'.val + 1 = ℓ.val) (h2 : ℓ.val + 1 = ℓ''.val) (k : Fin (d ℓ)) :
    Graph.Lambda p q r (⟨ℓ, k⟩ : LayeredVertex d) θ
      = p / 2 * (∑ j : Fin (d ℓ'), Graph.weight θ ⟨ℓ', j⟩ ⟨ℓ, k⟩ ^ 2
            + Graph.bias θ ⟨ℓ, k⟩ ^ 2)
          + q * Graph.bias θ ⟨ℓ, k⟩
          - r / 2 * ∑ i : Fin (d ℓ''), Graph.weight θ ⟨ℓ, k⟩ ⟨ℓ'', i⟩ ^ 2 := by
  unfold Graph.Lambda
  rw [sum_eq_sum_layer ℓ' (fun a => Graph.weight θ a ⟨ℓ, k⟩ ^ 2),
    sum_eq_sum_layer ℓ'' (fun t => Graph.weight θ ⟨ℓ, k⟩ t ^ 2)]
  · intro t ht
    have hnadj : ¬ (layered d withBias).adj ⟨ℓ, k⟩ t := by
      intro hadj
      have hadj' : ℓ.val + 1 = t.1.val := hadj
      exact ht (Fin.ext (by omega))
    simp only [Graph.weight_of_not_adj θ hnadj]
    ring
  · intro a ha
    have hnadj : ¬ (layered d withBias).adj a ⟨ℓ, k⟩ := by
      intro hadj
      have hadj' : a.1.val + 1 = ℓ.val := hadj
      exact ha (Fin.ext (by omega))
    simp only [Graph.weight_of_not_adj θ hnadj]
    ring

/-- **Proposition `thm:H` / Theorem `app-thm:H` (ii), with biases.** Let `σ` have property (H) and let
`d` be an architecture with positive widths. For every hidden neuron `(ℓ, k)`, `0 < ℓ < h`,
the function `Λ_{ℓ,k}` is a conservation law on `ℝ^D` of the network with biases. -/
theorem isLaw_Lambda_withBiases {σ : ℝ → ℝ} {p q r : ℝ} (hσ : PropertyH σ p q r) {K : Set ℝ}
    (hK : ∀ z, z ∉ K → DifferentiableAt ℝ σ z) (hd : ∀ ℓ, 0 < d ℓ) (v : LayeredVertex d)
    (hv : 0 < v.1.val ∧ v.1.val < h) :
    ((layered d True).family σ K).IsLaw Set.univ (Graph.Lambda p q r v) :=
  Graph.isLaw_Lambda_of_withBiases hσ hK (withBiases d) ((isHidden_iff hd v).mpr hv)

/-- **Proposition `thm:H` / Theorem `app-thm:H` (ii), without biases.** Let `σ` have property (H₀) and
let `d` be an architecture with positive widths. For every hidden neuron `(ℓ, k)`,
`0 < ℓ < h`, the function `Λ_{ℓ,k}` with `q = 0` is a conservation law on `ℝ^D` of the
network without biases. -/
theorem isLaw_Lambda_withoutBiases {σ : ℝ → ℝ} {p r : ℝ} (hσ : PropertyH₀ σ p r) {K : Set ℝ}
    (hK : ∀ z, z ∉ K → DifferentiableAt ℝ σ z) (hd : ∀ ℓ, 0 < d ℓ) (v : LayeredVertex d)
    (hv : 0 < v.1.val ∧ v.1.val < h) :
    ((layered d False).family σ K).IsLaw Set.univ (Graph.Lambda p 0 r v) :=
  Graph.isLaw_Lambda_of_propertyH₀ hσ hK ((isHidden_iff hd v).mpr hv)

/-- **Proposition `thm:H` / Theorem `app-thm:H` (iii), with biases.** The `S` laws `Λ_{ℓ,k}` are
independent at every `θ` at which `(p W_ℓ[k, :], p b_{ℓ,k} + q) ≠ 0` for all hidden
neurons. -/
theorem linearIndependent_gradient_Lambda_withBiases (p q r : ℝ) (hd : ∀ ℓ, 0 < d ℓ)
    (θ : (layered d True).Param)
    (hnd : ∀ v : LayeredVertex d, 0 < v.1.val → v.1.val < h →
      (∃ a : LayeredVertex d, a.1.val + 1 = v.1.val ∧ p * Graph.weight θ a v ≠ 0)
        ∨ p * Graph.bias θ v + q ≠ 0) :
    LinearIndependent ℝ fun v : (layered d True).Hidden => ∇ (Graph.Lambda p q r v.1) θ := by
  refine Graph.linearIndependent_gradient_Lambda p q r θ fun v hv => ?_
  have hv' := (isHidden_iff hd v).mp hv
  exact (hnd v hv'.1 hv'.2).imp id fun hb => ⟨(withBiases d v).mpr hv.1, hb⟩

/-- **Proposition `thm:H` / Theorem `app-thm:H` (iii), without biases.** The `S` laws `Λ_{ℓ,k}` (with
`q = 0`) are independent at every `θ` at which `p W_ℓ[k, :] ≠ 0` for all hidden neurons. -/
theorem linearIndependent_gradient_Lambda_withoutBiases (p r : ℝ) (hd : ∀ ℓ, 0 < d ℓ)
    (θ : (layered d False).Param)
    (hnd : ∀ v : LayeredVertex d, 0 < v.1.val → v.1.val < h →
      ∃ a : LayeredVertex d, a.1.val + 1 = v.1.val ∧ p * Graph.weight θ a v ≠ 0) :
    LinearIndependent ℝ fun v : (layered d False).Hidden => ∇ (Graph.Lambda p 0 r v.1) θ := by
  refine Graph.linearIndependent_gradient_Lambda p 0 r θ fun v hv => ?_
  have hv' := (isHidden_iff hd v).mp hv
  exact Or.inl (hnd v hv'.1 hv'.2)

/-- The number `S = d_1 + ⋯ + d_{h-1}` of hidden neurons is the number of hidden vertices of
the graph `layered d`. -/
theorem card_hidden (hd : ∀ ℓ, 0 < d ℓ) :
    Fintype.card (layered d withBias).Hidden
      = ∑ ℓ : Fin (h + 1), if 0 < ℓ.val ∧ ℓ.val < h then d ℓ else 0 := by
  have h1 : Fintype.card (layered d withBias).Hidden
      = (Finset.univ.filter fun v : LayeredVertex d => 0 < v.1.val ∧ v.1.val < h).card := by
    rw [Fintype.card_subtype]
    congr 1
    ext v
    simp [isHidden_iff hd v]
  rw [h1, Finset.card_filter, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  split_ifs <;> simp

end layered

end ConservationLaws
