/-
**Reparametrizations of layered networks and the kernel `N(θ)`** (Lemma `app-s-lem:sub`,
sections/appendix/a-setting.tex; used for Corollary `app-s-cor:tanh`,
sections/appendix/c-no-laws.tex).

* `Graph.paramOf_add`, `Graph.paramOf_smul`: `paramOf` is linear in the weights and biases.
* `layered.kernel_eq_bot_of_reparam`: Lemma `app-s-lem:sub` (b) for layered networks: if an
  injective linear map `Φ` from the parameters of a network with activation `σ` to those of a
  network with activation `τ` (on the same layered graph, with or without biases) satisfies
  `f^σ_θ = f^τ_{Φ θ}` for all `θ`, and `N^τ(Φ θ) = 0`, then `N^σ(θ) = 0`.
* `layered.toBiased`: the map `(W, b) ↦ (W, b)` from a network with or without biases into the
  network with biases (without biases: `W ↦ (W, 0)`); `layered.kernel_eq_bot_of_toBiased` is
  Lemma `app-s-lem:sub` (a) for the graph `layered d False`.
-/
import ConservationLaws.NetworkRegularity
import ConservationLaws.SubNetwork
import ConservationLaws.Layered

set_option linter.unusedSectionVars false

namespace ConservationLaws

open scoped Classical
open Set

namespace Graph

variable {V : Type*} [Fintype V] {G : Graph V}

theorem paramOf_add (w w' : V → V → ℝ) (b b' : V → ℝ) :
    paramOf (G := G) (fun a v => w a v + w' a v) (fun v => b v + b' v)
      = paramOf w b + paramOf w' b' := by
  refine ext_weight_bias (fun a v => ?_) (fun v => ?_)
  · simp only [weight_add, weight_paramOf]; split_ifs <;> simp
  · simp only [bias_add, bias_paramOf]; split_ifs <;> simp

theorem paramOf_smul (c : ℝ) (w : V → V → ℝ) (b : V → ℝ) :
    paramOf (G := G) (fun a v => c * w a v) (fun v => c * b v) = c • paramOf w b := by
  refine ext_weight_bias (fun a v => ?_) (fun v => ?_)
  · simp only [weight_smul, weight_paramOf]; split_ifs <;> simp
  · simp only [bias_smul, bias_paramOf]; split_ifs <;> simp

end Graph

namespace layered

variable {h : ℕ} {d : Fin (h + 1) → ℕ}

/-- The admissible inputs for `K = ∅` are all inputs. -/
theorem admissible_empty {wb : Prop} (σ : ℝ → ℝ) (θ : (layered d wb).Param) :
    (layered d wb).admissible σ ∅ θ = univ :=
  eq_univ_of_forall fun _ _ _ => notMem_empty _

/-- **Lemma `app-s-lem:sub` (b) for layered networks.** Let `Φ` be an injective continuous
linear map from the parameters of `layered d wb` to those of `layered d wb'` such that the
outputs of the network with activation `σ` at `θ` are those of the network with activation `τ`
at `Φ θ`, for all `θ` and all inputs. If `τ` is differentiable and `N^τ(Φ θ) = 0`, then
`N^σ(θ) = 0`. -/
theorem kernel_eq_bot_of_reparam {wb wb' : Prop} {σ τ : ℝ → ℝ} (hτ : Differentiable ℝ τ)
    (Φ : (layered d wb).Param →L[ℝ] (layered d wb').Param) (hΦ : Function.Injective Φ)
    (hpre : ∀ θ x (o : (layered d wb).Output),
      (layered d wb).pre σ θ x o = (layered d wb').pre τ (Φ θ) x o)
    {θ : (layered d wb).Param} (h0 : ((layered d wb').family τ ∅).kernel (Φ θ) = ⊥) :
    ((layered d wb).family σ ∅).kernel θ = ⊥ := by
  have hfam : (layered d wb).family σ ∅ = ((layered d wb').family τ ∅).comap Φ := by
    unfold Graph.family Family.comap
    congr 1
    funext θ x o
    exact hpre θ x o
  rw [hfam]
  refine ((layered d wb').family τ ∅).kernel_comap_eq_bot Φ.differentiableAt ?_ ?_ h0
  · rw [Φ.fderiv]; exact hΦ
  · intro x _ o
    exact Graph.differentiableAt_pre' hτ _ x (o : LayeredVertex d)

/-! ### Networks with or without biases inside the network with biases -/

/-- The parameter of the network with biases with the same weights and biases as `θ` (without
biases: `(W, 0)`). -/
noncomputable def toBiasedFun {wb : Prop} (θ : (layered d wb).Param) : (layered d True).Param :=
  Graph.paramOf (fun a v => Graph.weight θ a v) (fun v => Graph.bias θ v)

theorem weight_toBiasedFun {wb : Prop} (θ : (layered d wb).Param) (a v : LayeredVertex d) :
    Graph.weight (toBiasedFun θ) a v = Graph.weight θ a v := by
  rw [toBiasedFun, Graph.weight_paramOf]
  split_ifs with h
  · rfl
  · exact (Graph.weight_of_not_adj θ h).symm

theorem bias_toBiasedFun {wb : Prop} (θ : (layered d wb).Param) (v : LayeredVertex d) :
    Graph.bias (toBiasedFun θ) v = Graph.bias θ v := by
  rw [toBiasedFun, Graph.bias_paramOf]
  split_ifs with h
  · rfl
  · refine (Graph.bias_of_not_biased θ fun hb => h ⟨trivial, hb.2⟩).symm

/-- `θ ↦ toBiasedFun θ` as a continuous linear map. -/
noncomputable def toBiased {wb : Prop} : (layered d wb).Param →L[ℝ] (layered d True).Param :=
  LinearMap.toContinuousLinearMap
    { toFun := toBiasedFun
      map_add' := fun θ ξ => by
        refine Graph.ext_weight_bias (fun a v => ?_) (fun v => ?_)
        · simp [weight_toBiasedFun]
        · simp [bias_toBiasedFun]
      map_smul' := fun c θ => by
        refine Graph.ext_weight_bias (fun a v => ?_) (fun v => ?_)
        · simp [weight_toBiasedFun]
        · simp [bias_toBiasedFun] }

@[simp] theorem toBiased_apply {wb : Prop} (θ : (layered d wb).Param) :
    toBiased θ = toBiasedFun θ := rfl

theorem toBiased_injective {wb : Prop} : Function.Injective (toBiased (d := d) (wb := wb)) := by
  intro θ ξ e
  refine Graph.ext_weight_bias (fun a v => ?_) (fun v => ?_)
  · rw [← weight_toBiasedFun θ, ← weight_toBiasedFun ξ]
    exact congrArg (fun p => Graph.weight p a v) e
  · rw [← bias_toBiasedFun θ, ← bias_toBiasedFun ξ]
    exact congrArg (fun p => Graph.bias p v) e

/-- The forward pass at `θ` is the forward pass of the network with biases at `toBiased θ`. -/
theorem pre_toBiased {wb : Prop} (σ : ℝ → ℝ) (θ : (layered d wb).Param)
    (x : (layered d wb).Input → ℝ) (v : LayeredVertex d) :
    (layered d wb).pre σ θ x v = (layered d True).pre σ (toBiased θ) x v := by
  induction v using (layered d wb).acyclic.induction with
  | _ v ih =>
    refine (Graph.pre_eq σ θ x v).trans (Eq.trans ?_
      (Graph.pre_eq (G := layered d True) σ (toBiased θ) x v).symm)
    rw [toBiased_apply, bias_toBiasedFun]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [weight_toBiasedFun]
    by_cases hadj : (layered d wb).adj a v
    · congr 1
      by_cases ha : (layered d wb).IsInput a
      · exact (Graph.act_of_isInput σ θ x ha).trans
          (Graph.act_of_isInput (G := layered d True) σ _ x ha).symm
      · rw [Graph.act_of_not_isInput σ θ x ha,
          Graph.act_of_not_isInput (G := layered d True) σ _ x ha, ih a hadj]
        rfl
    · rw [Graph.weight_of_not_adj θ hadj, zero_mul, zero_mul]

/-- **Lemma `app-s-lem:sub` (a) for layered networks.** If `N(toBiased θ) = 0` for the network
with biases (for `wb = False`: at the parameter `(W, 0)`), then `N(θ) = 0`. -/
theorem kernel_eq_bot_of_toBiased {wb : Prop} {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ)
    {θ : (layered d wb).Param} (h0 : ((layered d True).family σ ∅).kernel (toBiased θ) = ⊥) :
    ((layered d wb).family σ ∅).kernel θ = ⊥ :=
  kernel_eq_bot_of_reparam hσ toBiased toBiased_injective
    (fun θ x o => pre_toBiased σ θ x o) h0

end layered

end ConservationLaws
