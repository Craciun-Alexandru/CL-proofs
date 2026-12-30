/-
**Theorem `app-s-thm:two` (i), kernel part** (sections/appendix/c-no-laws.tex): for the two-layer
network `f_θ(x) = ∑_k a_k σ(w_k^T x + c_k) + c_0` (the graph `layered d wb` with
`d = (d_0, m, 1)`), `N(θ) = 0` if all `a_k ≠ 0`, all `w_k ≠ 0`, the `w_k` pairwise non-parallel,
`σ` analytic on `ℝ \ {0}`, not a polynomial on one half-line, and not resonant (without biases),
respectively not resonant with biases (with biases).

* `Graph.dpre_eq_of_admissible`: the forward recursion of the variation at an admissible input
  (`σ` only differentiable off the kink set).
* `TwoLayer.kernel_eq_bot`: the theorem, with non-resonance in the form `NotResonantFor wb σ`;
  `kernel_eq_bot_withBiases`, `kernel_eq_bot_withoutBiases` with `Dilation.ResonantBiases`,
  `Dilation.Resonant`.
-/
import ConservationLaws.TwoLayer.Core3
import ConservationLaws.Peel
import ConservationLaws.Dilation.Resonance

set_option linter.unusedSectionVars false

namespace ConservationLaws

open scoped RealInnerProductSpace Gradient Topology Classical
open Finset Polynomial Set

namespace Graph

variable {V : Type*} [Fintype V] {G : Graph V}

/-- **The variation at an admissible input**: `\dot u_v = ∑_{a → v} (ξ_{av} a_a + w_{av} σ'(u_a)
\dot u_a) + ξ_{b_v}` (with `\dot a_a = 0` for inputs), for `σ` differentiable off `K`. -/
theorem dpre_eq_of_admissible {σ : ℝ → ℝ} {K : Set ℝ}
    (hK : ∀ z, z ∉ K → DifferentiableAt ℝ σ z) {θ : G.Param} {x : G.Input → ℝ}
    (hx : x ∈ G.admissible σ K θ) (v : V) (ξ : G.Param) :
    G.dpre σ θ x ξ v
      = ∑ a, (if G.adj a v then weight ξ a v * G.act σ θ x a + weight θ a v *
          (if G.IsInput a then 0 else deriv σ (G.pre σ θ x a) * G.dpre σ θ x ξ a) else 0)
        + bias ξ v := by
  let A : V → G.Param →L[ℝ] ℝ := fun a => if G.IsInput a then 0
    else deriv σ (G.pre σ θ x a) • fderiv ℝ (fun θ' : G.Param => G.pre σ θ' x a) θ
  have hact : ∀ a, G.adj a v → HasFDerivAt (fun θ' : G.Param => G.act σ θ' x a) (A a) θ := by
    intro a hav
    by_cases ha : G.IsInput a
    · simp only [A, ha, ↓reduceIte, act_of_isInput σ _ x ha]
      exact hasFDerivAt_const _ _
    · simp only [A, ha, ↓reduceIte, act_of_not_isInput σ _ x ha]
      exact (hK _ (hx a (G.isHidden_of_adj_of_not_isInput hav ha))).hasDerivAt.comp_hasFDerivAt
        θ (differentiableAt_pre hK hx a).hasFDerivAt
  have hterm : ∀ a, HasFDerivAt
      (fun θ' : G.Param => if G.adj a v then weight θ' a v * G.act σ θ' x a else 0)
      (if G.adj a v then weight θ a v • A a + G.act σ θ x a • weightL a v else 0) θ := by
    intro a
    by_cases h : G.adj a v
    · simp only [h, ↓reduceIte]
      exact (hasFDerivAt_weight a v θ).mul (hact a h)
    · simp only [h, ↓reduceIte]
      exact hasFDerivAt_const _ _
  have hfun : (fun θ' : G.Param => G.pre σ θ' x v) = fun θ' =>
      ∑ a, (if G.adj a v then weight θ' a v * G.act σ θ' x a else 0) + bias θ' v :=
    funext fun θ' => pre_eq_sum_ite σ θ' x v
  have hd : HasFDerivAt (fun θ' : G.Param =>
      ∑ a, (if G.adj a v then weight θ' a v * G.act σ θ' x a else 0) + bias θ' v)
      ((∑ a, if G.adj a v then weight θ a v • A a + G.act σ θ x a • weightL a v else 0)
        + biasL v) θ :=
    (HasFDerivAt.fun_sum (u := Finset.univ) fun a _ => hterm a).add (hasFDerivAt_bias v θ)
  unfold dpre
  rw [hfun, hd.fderiv]
  simp only [add_apply, _root_.sum_apply, biasL_apply]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : G.adj a v
  · by_cases ha : G.IsInput a
    · simp [h, ha, A, weightL_apply]; ring
    · simp [h, ha, A, weightL_apply, dpre]; ring
  · simp [h]

end Graph

end ConservationLaws
