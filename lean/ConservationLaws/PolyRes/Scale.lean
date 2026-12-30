/-
Tools for Proposition `app-s-prop:nolawres` (sections/appendix/c-no-laws.tex):

* `Graph.nscale v α β θ`: the parameter with the weights into `v` multiplied by `α` and the
  weights out of `v` multiplied by `β` (biases unchanged), and its effect on the functions
  `Λ_u` (`Graph.Lambda_nscale_self`, `Graph.Lambda_nscale_of_ne`).
* `Graph.LocallyFunOfBalances`: "`H` is, near every point of `U`, a `C¹` function of the
  balances `Λ_v`, `v` hidden" (the hypothesis of `app-s-prop:nolawres`).
* `Graph.inner_gradient_of_comp`: if `H = Ψ(Λ)` near `θ`, then
  `⟨∇H(θ), ζ⟩ = ∑_v ∂_vΨ(Λ(θ)) ⟨∇Λ_v(θ), ζ⟩`.
-/
import ConservationLaws.NeuronLawDAG
import ConservationLaws.Euclidean

set_option linter.unusedSectionVars false

namespace ConservationLaws

open scoped RealInnerProductSpace Gradient Topology Classical
open Finset Set Filter

namespace Graph

variable {V : Type*} [Fintype V] {G : Graph V}

/-- **Rescaling one neuron**: the weights of the edges into `v` are multiplied by `α`, those of
the edges out of `v` by `β`; the biases are unchanged. -/
noncomputable def nscale (v : V) (α β : ℝ) (θ : G.Param) : G.Param :=
  WithLp.toLp 2 fun i => match i with
    | Sum.inl e => (if e.1.2 = v then α else 1) * (if e.1.1 = v then β else 1) * θ (Sum.inl e)
    | Sum.inr u => θ (Sum.inr u)

theorem weight_nscale (v : V) (α β : ℝ) (θ : G.Param) (a t : V) :
    weight (nscale v α β θ) a t
      = (if t = v then α else 1) * (if a = v then β else 1) * weight θ a t := by
  unfold weight
  split_ifs <;> simp_all [nscale]

theorem bias_nscale (v : V) (α β : ℝ) (θ : G.Param) (u : V) :
    bias (nscale v α β θ) u = bias θ u := by
  unfold bias
  split_ifs <;> simp_all [nscale]

theorem nscale_one_one (v : V) (θ : G.Param) : nscale v 1 1 θ = θ :=
  ext_weight_bias (fun a t => by rw [weight_nscale]; simp) (fun u => bias_nscale v 1 1 θ u)

theorem continuous_nscale (v : V) (θ : G.Param) :
    Continuous fun p : ℝ × ℝ => nscale v p.1 p.2 θ := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  rcases i with e | u
  · simp only
    split_ifs <;> fun_prop
  · exact continuous_const

theorem weight_self (θ : G.Param) (v : V) : weight θ v v = 0 :=
  weight_of_not_adj θ (G.irrefl v)

/-- `Λ_v` after rescaling the neuron `v`: the incoming part is multiplied by `α²`, the outgoing
part by `β²`. -/
theorem Lambda_nscale_self (p q r : ℝ) (v : V) (α β : ℝ) (θ : G.Param) :
    Lambda p q r v (nscale v α β θ)
      = p / 2 * (α ^ 2 * ∑ a, weight θ a v ^ 2 + bias θ v ^ 2) + q * bias θ v
        - r / 2 * (β ^ 2 * ∑ t, weight θ v t ^ 2) := by
  have hin : ∑ a, weight (nscale v α β θ) a v ^ 2 = α ^ 2 * ∑ a, weight θ a v ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [weight_nscale]
    by_cases ha : a = v
    · subst ha; simp [weight_self]
    · simp [ha]; ring
  have hout : ∑ t, weight (nscale v α β θ) v t ^ 2 = β ^ 2 * ∑ t, weight θ v t ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [weight_nscale]
    by_cases ht : t = v
    · subst ht; simp [weight_self]
    · simp [ht]; ring
  unfold Lambda
  rw [bias_nscale, hin, hout]

/-- `Λ_u` does not change when a neuron `v ≠ u` not adjacent to `u` is rescaled. -/
theorem Lambda_nscale_of_ne (p q r : ℝ) {u v : V} (huv : u ≠ v) (h1 : ¬ G.adj u v)
    (h2 : ¬ G.adj v u) (α β : ℝ) (θ : G.Param) :
    Lambda p q r u (nscale v α β θ) = Lambda p q r u θ := by
  have hin : ∑ a, weight (nscale v α β θ) a u ^ 2 = ∑ a, weight θ a u ^ 2 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [weight_nscale]
    by_cases ha : a = v
    · subst ha; simp [weight_of_not_adj θ h2]
    · simp [ha, huv]
  have hout : ∑ t, weight (nscale v α β θ) u t ^ 2 = ∑ t, weight θ u t ^ 2 := by
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [weight_nscale]
    by_cases ht : t = v
    · subst ht; simp [weight_of_not_adj θ h1]
    · simp [ht, huv]
  unfold Lambda
  rw [bias_nscale, hin, hout]

/-- The vector of the balances `Λ_v`, `v` hidden. -/
noncomputable def balVec (G : Graph V) (p q r : ℝ) (θ : G.Param) : G.Hidden → ℝ :=
  fun v => Lambda p q r v.1 θ

/-- **"`H` is locally a function of the balances on `U`"** (hypothesis of Proposition
`app-s-prop:nolawres`): near every point of `U`, `H = Ψ(Λ_v, v hidden)` with `Ψ` of class `C¹` on
an open set containing the values. -/
def LocallyFunOfBalances (G : Graph V) (p q r : ℝ) (U : Set G.Param) (H : G.Param → ℝ) :
    Prop :=
  ∀ θ₀ ∈ U, ∃ N ∈ 𝓝 θ₀, ∃ W : Set (G.Hidden → ℝ), IsOpen W ∧ ∃ Ψ : (G.Hidden → ℝ) → ℝ,
    ContDiffOn ℝ 1 Ψ W ∧ ∀ θ ∈ N, G.balVec p q r θ ∈ W ∧ H θ = Ψ (G.balVec p q r θ)

theorem hasFDerivAt_balVec (p q r : ℝ) (θ : G.Param) :
    HasFDerivAt (G.balVec p q r)
      (ContinuousLinearMap.pi fun v : G.Hidden => fderiv ℝ (Lambda p q r v.1) θ) θ := by
  refine hasFDerivAt_pi.2 fun v => ?_
  exact ((contDiff_Lambda (G := G) p q r v.1 (n := 1)).differentiable one_ne_zero θ).hasFDerivAt

/-- **The gradient of a function of the balances**: if `H = Ψ ∘ Λ` near `θ` and `Ψ` is
differentiable at `Λ(θ)`, then `⟨∇H(θ), ζ⟩ = ∑_v ∂_vΨ(Λ(θ)) ⟨ζ_v(θ), ζ⟩`. -/
theorem inner_gradient_of_comp (p q r : ℝ) {H : G.Param → ℝ} {Ψ : (G.Hidden → ℝ) → ℝ}
    {θ : G.Param} (hH : H =ᶠ[𝓝 θ] fun θ' => Ψ (G.balVec p q r θ'))
    (hΨ : DifferentiableAt ℝ Ψ (G.balVec p q r θ)) (ζ : G.Param) :
    ⟪∇ H θ, ζ⟫ = ∑ v : G.Hidden,
      fderiv ℝ Ψ (G.balVec p q r θ) (Pi.single v 1) * ⟪zeta p q r v.1 θ, ζ⟫ := by
  have hd : HasFDerivAt H ((fderiv ℝ Ψ (G.balVec p q r θ)).comp
      (ContinuousLinearMap.pi fun v : G.Hidden => fderiv ℝ (Lambda p q r v.1) θ)) θ :=
    (hΨ.hasFDerivAt.comp θ (hasFDerivAt_balVec p q r θ)).congr_of_eventuallyEq hH
  rw [real_inner_comm, inner_gradient_eq_fderiv, hd.fderiv, ContinuousLinearMap.comp_apply]
  have key := (fderiv ℝ Ψ (G.balVec p q r θ)).toLinearMap.pi_apply_eq_sum_univ
    ((ContinuousLinearMap.pi fun v : G.Hidden => fderiv ℝ (Lambda p q r v.1) θ) ζ)
  simp only [ContinuousLinearMap.coe_coe] at key
  rw [key]
  refine Finset.sum_congr rfl fun v _ => ?_
  have h1 : (fun j : G.Hidden => if v = j then (1 : ℝ) else 0) = Pi.single v 1 := by
    ext j; simp [Pi.single_apply, eq_comm]
  have h2 : fderiv ℝ (Lambda p q r v.1) θ ζ = ⟪zeta p q r v.1 θ, ζ⟫ := by
    rw [← gradient_Lambda, real_inner_comm, inner_gradient_eq_fderiv]
  simp only [ContinuousLinearMap.pi_apply, smul_eq_mul, h1, h2]
  ring

end Graph

end ConservationLaws
