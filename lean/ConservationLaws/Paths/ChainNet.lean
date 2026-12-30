/-
The scalar chain `(1, 1, …, 1)` without biases as a network, for an arbitrary differentiable
activation: the pre-activations are the sequence `chainU` and their derivatives in a parameter
direction are the sequence `chainDU` (`Paths/Normal.lean`). Generalizes `OnePower.pre_vx` and
`OnePower.fderiv_vx` (`OnePowerChain.lean`), which are for polynomial activations.
-/
import ConservationLaws.OnePowerChain
import ConservationLaws.Paths.Normal

namespace ConservationLaws

namespace Paths

open OnePower

variable {h : ℕ} {d : Fin (h + 1) → ℕ}

theorem pre_eq_chainU (hd1 : ∀ ℓ, d ℓ = 1) (σ : ℝ → ℝ) (θ : (layered d False).Param)
    (x : (layered d False).Input → ℝ) : ∀ k (hk : k < h),
    (layered d False).pre σ θ x (vx hd1 (k + 1) hk) = chainU σ (wseq hd1 θ) (x0 hd1 x) k := by
  intro k
  induction k with
  | zero =>
    intro hk
    rw [Graph.pre_eq, Graph.bias_of_not_biased θ (not_biased _), add_zero,
      sum_eq_vx hd1 hk _ (fun b hb => by rw [Graph.weight_of_not_adj θ hb, zero_mul]),
      Graph.act_of_isInput _ θ x ((layered.isInput_iff (hpos hd1) _).mpr rfl), chainU]
    simp [wseq, hk, x0]
  | succ k ih =>
    intro hk
    rw [Graph.pre_eq, Graph.bias_of_not_biased θ (not_biased _), add_zero,
      sum_eq_vx hd1 hk _ (fun b hb => by rw [Graph.weight_of_not_adj θ hb, zero_mul]),
      Graph.act_of_not_isInput _ θ x (not_isInput_vx hd1 k (by omega)), ih (by omega), chainU]
    simp [wseq, hk]

theorem fderiv_eq_chainDU (hd1 : ∀ ℓ, d ℓ = 1) {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ)
    (θ ξ : (layered d False).Param) (x : (layered d False).Input → ℝ) : ∀ k (hk : k < h),
    fderiv ℝ (fun θ' : (layered d False).Param =>
        (layered d False).pre σ θ' x (vx hd1 (k + 1) hk)) θ ξ
      = chainDU σ (wseq hd1 θ) (wdseq hd1 ξ) (x0 hd1 x) k := by
  intro k
  induction k with
  | zero =>
    intro hk
    rw [Graph.fderiv_pre_eq hσ, Graph.bias_of_not_biased ξ (not_biased _), add_zero,
      sum_eq_vx hd1 hk _ (fun b hb => by
        rw [Graph.weight_of_not_adj ξ hb, Graph.weight_of_not_adj θ hb, zero_mul, zero_mul,
          add_zero]),
      ite_eq_left ((layered.isInput_iff (hpos hd1) _).mpr rfl),
      Graph.act_of_isInput _ θ x ((layered.isInput_iff (hpos hd1) _).mpr rfl), chainDU]
    simp [wdseq, hk, x0]
  | succ k ih =>
    intro hk
    rw [Graph.fderiv_pre_eq hσ, Graph.bias_of_not_biased ξ (not_biased _), add_zero,
      sum_eq_vx hd1 hk _ (fun b hb => by
        rw [Graph.weight_of_not_adj ξ hb, Graph.weight_of_not_adj θ hb, zero_mul, zero_mul,
          add_zero]),
      ite_eq_right (not_isInput_vx hd1 k (by omega)),
      Graph.act_of_not_isInput _ θ x (not_isInput_vx hd1 k (by omega)), ih (by omega),
      pre_eq_chainU hd1 σ θ x k (by omega), chainDU]
    simp [wseq, wdseq, hk]
    ring

end Paths

end ConservationLaws
