/-
**Theorem `app-s-thm:deep`** (sections/appendix/c-no-laws.tex), in the form of the paper.

* `reflect`: the sign change `W_ℓ ↦ -W_ℓ`, `b_ℓ ↦ -b_ℓ` for the layers `ℓ < h`, which turns the
  network with activation `σ` into the network with activation `z ↦ σ(-z)` (same outputs).
* `deepKernelAt_of_neg`: `DeepKernelAt σ` if `z ↦ σ(-z)` has a regular tail.
* `deep_one`, `deep_two`: Theorem `app-s-thm:deep` (i) and (ii), for any architecture with
  `h ≥ 2`, with or without biases.
-/
import ConservationLaws.DeepKernel.Main
import ConservationLaws.NetworkRegularity

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace DeepKernel

open Filter Finset Set

open scoped Classical

variable {h : ℕ} {d : Fin (h + 1) → ℕ}

local notation "𝓖" => layered d True

/-- The sign of the reflection: `-1` on the layers `ℓ < h`, `1` on the output layer. -/
def sgn (v : LayeredVertex d) : ℝ := if v.1.val < h then -1 else 1

theorem sgn_mul_sgn (v : LayeredVertex d) : sgn v * sgn v = 1 := by
  unfold sgn; split_ifs <;> norm_num

/-- The reflection, as a function. -/
noncomputable def reflectFun (θ : (𝓖).Param) : (𝓖).Param :=
  Graph.paramOf (fun a v => sgn v * Graph.weight θ a v) fun v => sgn v * Graph.bias θ v

theorem weight_reflectFun (θ : (𝓖).Param) (a v : LayeredVertex d) :
    Graph.weight (reflectFun θ) a v = sgn v * Graph.weight θ a v := by
  rw [reflectFun, Graph.weight_paramOf]
  split_ifs with hadj
  · rfl
  · rw [Graph.weight_of_not_adj θ hadj, mul_zero]

theorem bias_reflectFun (θ : (𝓖).Param) (v : LayeredVertex d) :
    Graph.bias (reflectFun θ) v = sgn v * Graph.bias θ v := by
  rw [reflectFun, Graph.bias_paramOf]
  split_ifs with hb
  · rfl
  · rw [Graph.bias_of_not_biased θ hb, mul_zero]

/-- **The reflection** `W_ℓ ↦ -W_ℓ`, `b_ℓ ↦ -b_ℓ` for `ℓ < h`, as a continuous linear map. -/
noncomputable def reflect : (𝓖).Param →L[ℝ] (𝓖).Param :=
  LinearMap.toContinuousLinearMap
    { toFun := reflectFun
      map_add' := fun θ ξ => by
        refine Graph.ext_weight_bias (fun a v => ?_) (fun v => ?_)
        · simp [weight_reflectFun, mul_add]
        · simp [bias_reflectFun, mul_add]
      map_smul' := fun c θ => by
        refine Graph.ext_weight_bias (fun a v => ?_) (fun v => ?_)
        · simp [weight_reflectFun]; ring
        · simp [bias_reflectFun]; ring }

theorem reflect_apply (θ : (𝓖).Param) : reflect θ = reflectFun θ := rfl

theorem reflect_reflect (θ : (𝓖).Param) : reflect (reflect θ) = θ := by
  refine Graph.ext_weight_bias (fun a v => ?_) (fun v => ?_)
  · rw [reflect_apply, reflect_apply, weight_reflectFun, weight_reflectFun, ← mul_assoc,
      sgn_mul_sgn, one_mul]
  · rw [reflect_apply, reflect_apply, bias_reflectFun, bias_reflectFun, ← mul_assoc,
      sgn_mul_sgn, one_mul]

theorem reflect_injective : Function.Injective (reflect (d := d)) := fun θ ξ e => by
  rw [← reflect_reflect θ, e, reflect_reflect]

/-- **The reflected network**: the pre-activations of the network with activation `z ↦ σ(-z)`
at `reflect θ` are `sgn v` times those of the network with activation `σ` at `θ`. -/
theorem pre_reflect (σ : ℝ → ℝ) (θ : (𝓖).Param) (x : (𝓖).Input → ℝ) (v : LayeredVertex d) :
    (𝓖).pre (fun z => σ (-z)) (reflect θ) x v = sgn v * (𝓖).pre σ θ x v := by
  induction v using (𝓖).acyclic.induction with
  | _ v ih =>
    rw [Graph.pre_eq, Graph.pre_eq σ θ x v, mul_add, Finset.mul_sum, reflect_apply,
      bias_reflectFun]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [weight_reflectFun]
    by_cases hadj : (𝓖).adj a v
    · rw [mul_assoc]
      congr 2
      by_cases ha : (𝓖).IsInput a
      · rw [Graph.act_of_isInput _ _ x ha, Graph.act_of_isInput _ _ x ha]
      · rw [Graph.act_of_not_isInput _ _ x ha, Graph.act_of_not_isInput _ _ x ha, ← reflect_apply,
          ih a hadj]
        have hav : a.1.val + 1 = v.1.val := hadj
        have : sgn a = -1 := by unfold sgn; rw [if_pos (by omega)]
        rw [this]; ring_nf
    · rw [Graph.weight_of_not_adj θ hadj]; ring

/-- **Reduction to a regular tail of `z ↦ σ(-z)`**: if `z ↦ σ(-z)` has a regular tail, then
`DeepKernelAt σ`. -/
theorem deepKernelAt_of_neg {σ : ℝ → ℝ} (hσ : HasRegularTail fun z => σ (-z)) :
    TanhKernel.DeepKernelAt σ := by
  intro h d hh hd
  obtain ⟨A, B, κ, p, a, b, hT⟩ := hσ
  obtain ⟨W, hW⟩ := deepKernelAt_of_hasRegularTail ⟨A, B, κ, p, a, b, hT⟩ h d hh hd
  have hτ : Differentiable ℝ fun z => σ (-z) := hT.contDiff.differentiable one_ne_zero
  -- the parameter `reflect (W, 0)` of the network with activation `σ`
  set θ := reflect (layered.toBiased W) with hθ
  have h0 : ((layered d True).family σ ∅).kernel θ = ⊥ := by
    refine layered.kernel_eq_bot_of_reparam hτ reflect reflect_injective (fun θ' x o => ?_)
      (by rw [hθ, reflect_reflect]; exact hW)
    have ho : (o : LayeredVertex d).1.val = h := (layered.isOutput_iff hd (by omega) _).mp o.2
    rw [pre_reflect]
    unfold sgn; rw [if_neg (by omega), one_mul]
  refine ⟨Graph.paramOf (fun a v => Graph.weight θ a v) fun _ => 0, ?_⟩
  convert h0 using 2
  refine Graph.ext_weight_bias (fun a v => ?_) (fun v => ?_)
  · rw [layered.toBiased_apply, layered.weight_toBiasedFun, Graph.weight_paramOf]
    split_ifs with hadj
    · rfl
    · exact (Graph.weight_of_not_adj θ hadj).symm
  · rw [layered.toBiased_apply, layered.bias_toBiasedFun, Graph.bias_paramOf, hθ, reflect_apply,
      bias_reflectFun, layered.toBiased_apply, layered.bias_toBiasedFun,
      Graph.bias_of_not_biased W fun hb => hb.1, mul_zero]
    split_ifs <;> rfl

/-- `σ` or `z ↦ σ(-z)` has a regular tail: then `σ` is `C¹` and `DeepKernelAt σ` holds. -/
theorem contDiff_and_deepKernelAt {σ : ℝ → ℝ}
    (hσ : HasRegularTail σ ∨ HasRegularTail fun z => σ (-z)) :
    ContDiff ℝ 1 σ ∧ TanhKernel.DeepKernelAt σ := by
  rcases hσ with ⟨A, B, κ, p, a, b, hT⟩ | ⟨A, B, κ, p, a, b, hT⟩
  · exact ⟨hT.contDiff, deepKernelAt_of_hasRegularTail ⟨A, B, κ, p, a, b, hT⟩⟩
  · refine ⟨?_, deepKernelAt_of_neg ⟨A, B, κ, p, a, b, hT⟩⟩
    have := hT.contDiff.comp (contDiff_neg (𝕜 := ℝ))
    simpa [Function.comp_def] using this

/-- From `DeepKernelAt σ`: a parameter of the network with or without biases with `N(θ) = 0`. -/
theorem exists_kernel_eq_bot {σ : ℝ → ℝ} (hdiff : Differentiable ℝ σ)
    (hdeep : TanhKernel.DeepKernelAt σ) (wb : Prop) (hh : 2 ≤ h) (hd : ∀ ℓ, 0 < d ℓ) :
    ∃ θ : (layered d wb).Param, ((layered d wb).family σ ∅).kernel θ = ⊥ := by
  obtain ⟨W, hW⟩ := hdeep h d hh hd
  let θ₀ : (layered d wb).Param := Graph.paramOf (fun a v => Graph.weight W a v) (fun _ => 0)
  have hθ₀ : layered.toBiased θ₀ = layered.toBiased W := by
    refine Graph.ext_weight_bias (fun a v => ?_) (fun v => ?_)
    · simp only [layered.toBiased_apply, layered.weight_toBiasedFun, θ₀, Graph.weight_paramOf]
      split_ifs with hadj
      · rfl
      · exact (Graph.weight_of_not_adj W hadj).symm
    · simp only [layered.toBiased_apply, layered.bias_toBiasedFun, θ₀, Graph.bias_paramOf]
      rw [Graph.bias_of_not_biased W fun hb => hb.1]
      split_ifs <;> rfl
  exact ⟨θ₀, layered.kernel_eq_bot_of_toBiased hdiff (by rw [hθ₀]; exact hW)⟩

/-- **Theorem `app-s-thm:deep` (i).** Let `σ` or `z ↦ σ(-z)` have a regular tail, and let
`d = (d_0, …, d_h)` with `h ≥ 2`, with or without biases. There is a nonempty open set `𝒪` of
parameters with `N(θ) = 0` for every `θ ∈ 𝒪` (the paper: almost every), and every conservation
law on a connected open subset of `𝒪` is constant. -/
theorem deep_one {σ : ℝ → ℝ} (hσ : HasRegularTail σ ∨ HasRegularTail fun z => σ (-z))
    (wb : Prop) (hh : 2 ≤ h) (hd : ∀ ℓ, 0 < d ℓ) :
    ∃ O : Set (layered d wb).Param, IsOpen O ∧ O.Nonempty ∧
      (∀ θ ∈ O, ((layered d wb).family σ ∅).kernel θ = ⊥) ∧
      ∀ (U : Set (layered d wb).Param) (H : (layered d wb).Param → ℝ), U ⊆ O →
        IsPreconnected U → ((layered d wb).family σ ∅).IsLaw U H →
        ∀ θ ∈ U, ∀ θ' ∈ U, H θ = H θ' := by
  obtain ⟨hC, hdeep⟩ := contDiff_and_deepKernelAt hσ
  obtain ⟨θ₀, h0⟩ := exists_kernel_eq_bot (hC.differentiable one_ne_zero) hdeep wb hh hd
  have hact : IsActivation σ ∅ := ⟨finite_empty, hC.continuous, hC.contDiffOn⟩
  refine ⟨{θ | ((layered d wb).family σ ∅).kernel θ = ⊥},
    (layered d wb).isOpen_kernel_eq_bot hact, ⟨θ₀, h0⟩, fun θ hθ => hθ,
    fun U H hUO hconn hH θ hθ θ' hθ' => ?_⟩
  exact hH.eq_of_kernel_eq_bot hconn subset_closure (fun θ _ hθ => hUO hθ) hθ hθ'

/-- **Theorem `app-s-thm:deep` (ii).** If moreover `σ` is real-analytic, then `N(θ) = 0` outside
of the zero set of an analytic function `g ≢ 0` (a proper analytic subset), and there is no
nonconstant conservation law on any connected open set. -/
theorem deep_two {σ : ℝ → ℝ} (hσ : HasRegularTail σ ∨ HasRegularTail fun z => σ (-z))
    (han : AnalyticOnNhd ℝ σ univ) (wb : Prop) (hh : 2 ≤ h) (hd : ∀ ℓ, 0 < d ℓ) :
    (∃ g : (layered d wb).Param → ℝ, AnalyticOnNhd ℝ g univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 → ((layered d wb).family σ ∅).kernel θ = ⊥) ∧
    ∀ (U : Set (layered d wb).Param) (H : (layered d wb).Param → ℝ), IsPreconnected U →
      ((layered d wb).family σ ∅).IsLaw U H → ∀ θ ∈ U, ∀ θ' ∈ U, H θ = H θ' := by
  obtain ⟨hC, hdeep⟩ := contDiff_and_deepKernelAt hσ
  obtain ⟨θ₀, h0⟩ := exists_kernel_eq_bot (hC.differentiable one_ne_zero) hdeep wb hh hd
  obtain ⟨g, hg, hg0, hgk⟩ := (layered d wb).exists_analytic_kernel_eq_bot han h0
  exact ⟨⟨g, hg, ⟨θ₀, hg0⟩, hgk⟩, fun U H hconn hH θ hθ θ' hθ' =>
    Graph.IsLaw.eq_of_kernel_eq_bot_of_analytic han h0 hH hconn hθ hθ'⟩

end DeepKernel

end ConservationLaws
