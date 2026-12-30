/-
Lemma `app-s-lem:sub` (a) (Appendix A) for fully connected networks: if `N(θ) = 0` for the
network `layered d True` with biases at a parameter `θ = (W, 0)`, then `N(W) = 0` for the network
`layered d False` without biases.

The two graphs have the same edges, so a parameter `W` of the network without biases is a vector
of edge weights, and `(W, 0)` is the parameter of the network with biases with these weights and
zero biases (`zeroBiases`). The forward passes agree (`pre_zeroBiases`), so the network without
biases is the family `W ↦ f_{(W, 0)}` (`family_eq_comap`), and part (b) of the lemma applies to the
injective linear map `W ↦ (W, 0)`.
-/
import ConservationLaws.NetworkRegularity
import ConservationLaws.Layered

namespace ConservationLaws.Appendix.SubLayered

open Set
open scoped Classical

variable {h : ℕ} {d : Fin (h + 1) → ℕ}

/-- The parameter `(W, 0)` of the network with biases: the weights of `W` and zero biases. -/
noncomputable def zeroBiases (W : (layered d False).Param) : (layered d True).Param :=
  WithLp.toLp 2 fun i => match i with
    | Sum.inl e => W (Sum.inl e)
    | Sum.inr _ => 0

theorem weight_zeroBiases (W : (layered d False).Param) (a v : LayeredVertex d) :
    Graph.weight (zeroBiases W) a v = Graph.weight W a v := by
  unfold Graph.weight
  by_cases hav : (layered d True).adj a v
  · have h' : (layered d False).adj a v := hav
    simp only [hav, h', ↓reduceDIte, zeroBiases]
    rfl
  · have h' : ¬ (layered d False).adj a v := hav
    simp [hav, h']

theorem bias_zeroBiases (W : (layered d False).Param) (v : LayeredVertex d) :
    Graph.bias (zeroBiases W) v = 0 := by
  unfold Graph.bias
  split_ifs <;> simp [zeroBiases]

/-- `W ↦ (W, 0)` as a continuous linear map. -/
noncomputable def zeroBiasesL : (layered d False).Param →L[ℝ] (layered d True).Param :=
  LinearMap.toContinuousLinearMap
    { toFun := zeroBiases
      map_add' := fun W W' => by
        refine Graph.ext_weight_bias (fun a v => ?_) (fun v => ?_)
        · simp [weight_zeroBiases]
        · simp [bias_zeroBiases]
      map_smul' := fun c W => by
        refine Graph.ext_weight_bias (fun a v => ?_) (fun v => ?_)
        · simp [weight_zeroBiases]
        · simp [bias_zeroBiases] }

theorem zeroBiases_injective : Function.Injective (zeroBiases (d := d)) := by
  intro W W' hW
  refine Graph.ext_weight_bias (fun a v => ?_) (fun v => ?_)
  · rw [← weight_zeroBiases, ← weight_zeroBiases, hW]
  · rw [Graph.bias_of_not_biased W (fun hb => hb.1), Graph.bias_of_not_biased W' (fun hb => hb.1)]

/-- The forward pass of the network without biases at `W` is the forward pass of the network
with biases at `(W, 0)`. -/
theorem pre_zeroBiases (σ : ℝ → ℝ) (W : (layered d False).Param)
    (x : (layered d False).Input → ℝ) (v : LayeredVertex d) :
    (layered d False).pre σ W x v = (layered d True).pre σ (zeroBiases W) x v := by
  induction v using (layered d True).acyclic.induction with
  | _ v ih =>
    have e1 := Graph.pre_eq_sum_ite (G := layered d False) σ W x v
    have e2 := Graph.pre_eq_sum_ite (G := layered d True) σ (zeroBiases W) x v
    rw [e2]
    refine e1.trans ?_
    rw [bias_zeroBiases, Graph.bias_of_not_biased W (fun hb => hb.1)]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hav : (layered d True).adj a v
    · have h' : (layered d False).adj a v := hav
      simp only [hav, h', ↓reduceIte, weight_zeroBiases]
      congr 1
      by_cases ha : (layered d True).IsInput a
      · exact (Graph.act_of_isInput (G := layered d False) σ W x ha).trans
          (Graph.act_of_isInput (G := layered d True) σ _ x ha).symm
      · exact (Graph.act_of_not_isInput (G := layered d False) σ W x ha).trans
          ((congrArg σ (ih a hav)).trans
            (Graph.act_of_not_isInput (G := layered d True) σ _ x ha).symm)
    · have h' : ¬ (layered d False).adj a v := hav
      simp only [hav, h', ↓reduceIte]

/-- The network without biases is the family `W ↦ f_{(W, 0)}` of the network with biases. -/
theorem family_eq_comap (σ : ℝ → ℝ) (K : Set ℝ) :
    (layered d False).family σ K = ((layered d True).family σ K).comap zeroBiases := by
  unfold Graph.family Family.comap
  congr 1
  · funext W x o
    exact pre_zeroBiases σ W x o
  · funext W
    ext x
    simp only [Graph.admissible, mem_ofPred_eq]
    refine forall_congr' fun v => ?_
    rw [pre_zeroBiases σ W x v]
    rfl

/-- **Lemma `app-s-lem:sub` (a)** for fully connected networks. Let `σ` be differentiable outside
of a set `K`. If `N(θ) = 0` for the network `d = (d_0, …, d_h)` with biases at a parameter
`θ = (W, 0)`, then `N(W) = 0` for the network without biases. -/
theorem kernel_eq_bot_of_zeroBiases {σ : ℝ → ℝ} {K : Set ℝ}
    (hK : ∀ z, z ∉ K → DifferentiableAt ℝ σ z) (W : (layered d False).Param)
    (h0 : ((layered d True).family σ K).kernel (zeroBiases W) = ⊥) :
    ((layered d False).family σ K).kernel W = ⊥ := by
  rw [family_eq_comap]
  have hΦ : HasFDerivAt zeroBiases (zeroBiasesL (d := d)) W := zeroBiasesL.hasFDerivAt
  refine ((layered d True).family σ K).kernel_comap_eq_bot hΦ.differentiableAt ?_ ?_ h0
  · rw [hΦ.fderiv]
    exact zeroBiases_injective
  · intro x hx o
    exact Graph.differentiableAt_pre hK hx (o : LayeredVertex d)

end ConservationLaws.Appendix.SubLayered
