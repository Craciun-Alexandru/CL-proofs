/-
The left side of equation `pt-iso`: locality, rescalings of the higher layers, analyticity.
Paper: Appendix E (sections/appendix/e-polynomial.tex), Subsection `pt-sec`, proof of Lemma
`pt-insert`, paragraph "Next we change `τ` …".

Notation as in `ConservationLaws.Poly.InsertLemma`: `σ̂ = σ_r z^r`, the network
`(1, d_1, …, d_{h-1}, 1)` without biases at the input `1`, `o` the output vertex, and
`isoSum s p o ℓ c θ = ∑_{v in layer ℓ} c_v Ŝ_v û_v^p`.

* `layered.isoSum_congr`: `∑_k c_k Ŝ_k û_k^p` depends only on the weights `τ` into the layers
  above `ℓ` and on the pre-activations `û` of the layer `ℓ` (the paper writes it as
  `∑_k t_k ∂G_τ/∂a_k(u^r) u_k^p`).
* `layered.rescale r η θ`: the weight `w_{ab}` is multiplied by `exp(η_b - r η_a)`. For `η = 0` on
  the layers `≤ ℓ` this multiplies the row of a neuron `b` above `ℓ` by `ρ_b = exp(η_b)` and its
  column by `ρ_b^{-r}`. `layered.isoSum_rescale`: then `∑_k c_k Ŝ_k û_k^p` is multiplied by
  `exp(η_o)` (the rescalings of the paper: `G_τ` does not change under the rescaling of a neuron
  above `ℓ` and is multiplied by `ρ` if `W_h` is multiplied by `ρ`).
* `layered.analyticOnNhd_isoSum`: `θ ↦ ∑_k c_k Ŝ_k û_k^p` is analytic, and
  `layered.isoSum_eq_zero_of_eventually`: if it vanishes near one parameter, it vanishes
  everywhere.
-/
import ConservationLaws.Poly.InsertLemma

set_option linter.unusedSectionVars false

namespace ConservationLaws

open Filter Topology Set
open scoped Classical RealInnerProductSpace Gradient

namespace Graph

variable {V : Type*} [Fintype V] {G : Graph V}

/-- For an activation `σ` such that `σ` and `σ'` are analytic, every backward value `g_v` is an
analytic function of the parameter. -/
theorem analyticAt_back {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hσ' : AnalyticOnNhd ℝ (deriv σ) univ) (x : G.Input → ℝ) (o v : V) (θ : G.Param) :
    AnalyticAt ℝ (fun θ' : G.Param => G.back σ θ' x o v) θ := by
  induction v using G.wf_flip.induction with
  | _ v ih =>
    have hfun : (fun θ' : G.Param => G.back σ θ' x o v) = fun θ' => if v = o then 1
        else deriv σ (G.pre σ θ' x v)
          * ∑ t, if G.adj v t then weight θ' v t * G.back σ θ' x o t else 0 :=
      funext fun θ' => back_eq_ite σ θ' x o v
    rw [hfun]
    split_ifs
    · exact analyticAt_const
    · refine AnalyticAt.fun_mul ((hσ' _ (mem_univ _)).comp (analyticAt_pre hσ x v θ))
        (Finset.analyticAt_fun_sum _ fun t _ => ?_)
      split_ifs with ht
      · refine AnalyticAt.fun_mul ?_ (ih t ht)
        rw [weight_eq_weightL]
        exact (weightL (G := G) v t).analyticAt θ
      · exact analyticAt_const

end Graph

namespace layered

variable {h : ℕ} {d : Fin (h + 1) → ℕ}

/-! ### Locality -/

section locality

variable (hpos : ∀ ℓ, 0 < d ℓ) (σ : ℝ → ℝ) (x : (layered d False).Input → ℝ) {ℓ : ℕ}
  {θ θ' : (layered d False).Param}

include hpos in
/-- If two parameters have the same weights into the layers above `ℓ ≥ 1` and the same
pre-activations in the layer `ℓ`, they have the same pre-activations in all layers `≥ ℓ`. -/
theorem pre_congr_high (hℓ : 1 ≤ ℓ)
    (hw : ∀ a b : LayeredVertex d, ℓ < b.1.val → Graph.weight θ a b = Graph.weight θ' a b)
    (hu : ∀ v : LayeredVertex d, v.1.val = ℓ →
      (layered d False).pre σ θ x v = (layered d False).pre σ θ' x v) :
    ∀ v : LayeredVertex d, ℓ ≤ v.1.val →
      (layered d False).pre σ θ x v = (layered d False).pre σ θ' x v := by
  intro v
  induction v using (layered d False).acyclic.induction with
  | _ v ih =>
    intro hv
    rcases eq_or_lt_of_le hv with hv | hv
    · exact hu v hv.symm
    rw [pre_eq_sum, pre_eq_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hav : (layered d False).adj a v
    · have hav' : a.1.val + 1 = v.1.val := hav
      rw [hw a v hv, act_layer_pos hpos _ _ _ a (by omega), act_layer_pos hpos _ _ _ a (by omega),
        ih a hav (by omega)]
    · rw [Graph.weight_of_not_adj θ hav, Graph.weight_of_not_adj θ' hav, zero_mul, zero_mul]

include hpos in
/-- Under the same hypotheses the backward values `g_t` agree in the layers above `ℓ`. -/
theorem back_congr_high (hℓ : 1 ≤ ℓ)
    (hw : ∀ a b : LayeredVertex d, ℓ < b.1.val → Graph.weight θ a b = Graph.weight θ' a b)
    (hu : ∀ v : LayeredVertex d, v.1.val = ℓ →
      (layered d False).pre σ θ x v = (layered d False).pre σ θ' x v) (o : LayeredVertex d) :
    ∀ t : LayeredVertex d, ℓ < t.1.val →
      (layered d False).back σ θ x o t = (layered d False).back σ θ' x o t := by
  intro t
  induction t using (layered d False).wf_flip.induction with
  | _ t ih =>
    intro ht
    rw [Graph.back_eq_ite, Graph.back_eq_ite]
    split_ifs with hto
    · rfl
    · rw [pre_congr_high hpos σ x hℓ hw hu t (by omega)]
      congr 1
      refine Finset.sum_congr rfl fun t' _ => ?_
      split_ifs with htt'
      · have : t.1.val + 1 = t'.1.val := htt'
        rw [hw t t' (by omega), ih t' htt' (by omega)]
      · rfl

end locality

/-- **`∑_k c_k Ŝ_k û_k^p` depends only on `τ` and `û`**: two parameters with the same weights
into the layers above `ℓ ≥ 1` and the same pre-activations `û` in the layer `ℓ` have the same
left side of `pt-iso`. -/
theorem isoSum_congr (hpos : ∀ ℓ, 0 < d ℓ) (s : _root_.Polynomial ℝ) (p : ℕ) (o : LayeredVertex d)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (c : LayeredVertex d → ℝ) {θ θ' : (layered d False).Param}
    (hw : ∀ a b : LayeredVertex d, ℓ < b.1.val → Graph.weight θ a b = Graph.weight θ' a b)
    (hu : ∀ v : LayeredVertex d, v.1.val = ℓ →
      (layered d False).pre (leadAct s) θ (inp 1) v
        = (layered d False).pre (leadAct s) θ' (inp 1) v) :
    isoSum s p o ℓ c θ = isoSum s p o ℓ c θ' := by
  unfold isoSum
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs with hv
  · rw [hu v hv]
    congr 2
    unfold backSum
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases hvt : (layered d False).adj v t
    · have : v.1.val + 1 = t.1.val := hvt
      rw [hw v t (by omega), back_congr_high hpos _ _ hℓ hw hu o t (by omega)]
    · rw [Graph.weight_of_not_adj θ hvt, Graph.weight_of_not_adj θ' hvt, zero_mul, zero_mul]
  · rw [zero_mul, zero_mul]

/-! ### Rescalings -/

/-- The rescaling of the parameter by `η`: the weight `w_{ab}` is multiplied by
`exp(η_b - r η_a)`. -/
noncomputable def rescale (r : ℝ) (η : LayeredVertex d → ℝ) (θ : (layered d False).Param) :
    (layered d False).Param :=
  Graph.paramOf (fun a b => Real.exp (η b - r * η a) * Graph.weight θ a b) fun _ => 0

theorem weight_rescale (r : ℝ) (η : LayeredVertex d → ℝ) (θ : (layered d False).Param)
    (a b : LayeredVertex d) :
    Graph.weight (rescale r η θ) a b = Real.exp (η b - r * η a) * Graph.weight θ a b := by
  rw [rescale, Graph.weight_paramOf]
  split_ifs with hab
  · rfl
  · rw [Graph.weight_of_not_adj θ hab, mul_zero]

theorem rescale_zero (r : ℝ) (θ : (layered d False).Param) : rescale r 0 θ = θ := by
  refine Graph.ext_weight_bias (fun a b => ?_) fun v => ?_
  · rw [weight_rescale]; simp
  · have hb : ¬ (layered d False).biased v := fun h => h.1
    rw [Graph.bias_of_not_biased _ hb, Graph.bias_of_not_biased _ hb]

section rescale

variable (hpos : ∀ ℓ, 0 < d ℓ) (s : _root_.Polynomial ℝ) (η : LayeredVertex d → ℝ)
  (hη : ∀ a : LayeredVertex d, a.1.val = 0 → η a = 0) (θ : (layered d False).Param)

include hpos hη in
/-- Under the rescaling `η` (with `η = 0` on the input layer) the pre-activation `û_v` for
`σ̂ = σ_r z^r` is multiplied by `exp(η_v)`. -/
theorem pre_rescale :
    ∀ v : LayeredVertex d, (layered d False).pre (leadAct s) (rescale s.natDegree η θ) (inp 1) v
      = Real.exp (η v) * (layered d False).pre (leadAct s) θ (inp 1) v := by
  intro v
  induction v using (layered d False).acyclic.induction with
  | _ v ih =>
    rw [pre_eq_sum, pre_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [weight_rescale]
    by_cases hav : (layered d False).adj a v
    · by_cases ha : a.1.val = 0
      · rw [act_inp_of_layer_zero hpos _ _ 1 ha, act_inp_of_layer_zero hpos _ _ 1 ha, hη a ha]
        ring_nf
      · rw [act_layer_pos hpos _ _ _ a (by omega), act_layer_pos hpos _ _ _ a (by omega),
          ih a hav, leadAct, leadAct, mul_pow]
        have e : Real.exp (η v - s.natDegree * η a) * Real.exp (η a) ^ s.natDegree
            = Real.exp (η v) := by
          rw [← Real.exp_natCast_mul, ← Real.exp_add]; ring_nf
        linear_combination (Graph.weight θ a v * s.leadingCoeff
          * (layered d False).pre (leadAct s) θ (inp 1) a ^ s.natDegree) * e
    · rw [Graph.weight_of_not_adj θ hav]; ring

include hpos hη in
/-- Under the rescaling `η` the backward value `ĝ_t` is multiplied by `exp(η_o - η_t)`. -/
theorem back_rescale (hr : 1 ≤ s.natDegree) (o : LayeredVertex d) :
    ∀ t : LayeredVertex d, (layered d False).back (leadAct s) (rescale s.natDegree η θ) (inp 1) o t
      = Real.exp (η o - η t) * (layered d False).back (leadAct s) θ (inp 1) o t := by
  intro t
  induction t using (layered d False).wf_flip.induction with
  | _ t ih =>
    rw [Graph.back_eq_ite, Graph.back_eq_ite]
    split_ifs with hto
    · subst hto; simp
    · have hterm : ∀ t' : LayeredVertex d,
          (if (layered d False).adj t t' then Graph.weight (rescale s.natDegree η θ) t t'
            * (layered d False).back (leadAct s) (rescale s.natDegree η θ) (inp 1) o t' else 0)
          = Real.exp (η o - s.natDegree * η t) * (if (layered d False).adj t t' then
            Graph.weight θ t t' * (layered d False).back (leadAct s) θ (inp 1) o t' else 0) := by
        intro t'
        split_ifs with htt'
        · rw [weight_rescale, ih t' htt']
          have e : Real.exp (η t' - s.natDegree * η t) * Real.exp (η o - η t')
              = Real.exp (η o - s.natDegree * η t) := by
            rw [← Real.exp_add]; ring_nf
          linear_combination (Graph.weight θ t t'
            * (layered d False).back (leadAct s) θ (inp 1) o t') * e
        · rw [mul_zero]
      rw [Finset.sum_congr rfl fun t' _ => hterm t', ← Finset.mul_sum, pre_rescale hpos s η hη θ,
        deriv_leadAct, deriv_leadAct, mul_pow]
      have e : Real.exp (η t) ^ (s.natDegree - 1) * Real.exp (η o - s.natDegree * η t)
          = Real.exp (η o - η t) := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add, Nat.cast_sub hr]
        push_cast; ring_nf
      linear_combination (s.leadingCoeff * s.natDegree
        * (layered d False).pre (leadAct s) θ (inp 1) t ^ (s.natDegree - 1)
        * ∑ t', if (layered d False).adj t t' then
            Graph.weight θ t t' * (layered d False).back (leadAct s) θ (inp 1) o t' else 0) * e

include hpos hη in
/-- Under the rescaling `η` the derivative `Ŝ_v` of the output with respect to the activation of
`v` is multiplied by `exp(η_o - r η_v)`. -/
theorem backSum_rescale (hr : 1 ≤ s.natDegree) (o v : LayeredVertex d) :
    backSum (leadAct s) (rescale s.natDegree η θ) 1 o v
      = Real.exp (η o - s.natDegree * η v) * backSum (leadAct s) θ 1 o v := by
  unfold backSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [weight_rescale, back_rescale hpos s η hη θ hr o t]
  have e : Real.exp (η t - s.natDegree * η v) * Real.exp (η o - η t)
      = Real.exp (η o - s.natDegree * η v) := by
    rw [← Real.exp_add]; ring_nf
  linear_combination (Graph.weight θ v t
    * (layered d False).back (leadAct s) θ (inp 1) o t) * e

include hpos hη in
/-- **The rescalings of the paper**: if `η = 0` on the layers `0` and `ℓ`, the rescaling `η`
multiplies `∑_k c_k Ŝ_k û_k^p` by `exp(η_o)`. -/
theorem isoSum_rescale (hr : 1 ≤ s.natDegree) (p : ℕ) (o : LayeredVertex d) (ℓ : ℕ)
    (hηℓ : ∀ v : LayeredVertex d, v.1.val = ℓ → η v = 0) (c : LayeredVertex d → ℝ) :
    isoSum s p o ℓ c (rescale s.natDegree η θ) = Real.exp (η o) * isoSum s p o ℓ c θ := by
  unfold isoSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs with hv
  · rw [backSum_rescale hpos s η hη θ hr o v, pre_rescale hpos s η hη θ v, hηℓ v hv]
    simp only [mul_zero, sub_zero, Real.exp_zero, one_mul]
    ring
  · ring

end rescale

/-! ### Analyticity -/

theorem analyticOnNhd_leadAct (s : _root_.Polynomial ℝ) : AnalyticOnNhd ℝ (leadAct s) univ :=
  fun _ _ => analyticAt_const.mul (analyticAt_id.pow _)

theorem analyticOnNhd_deriv_leadAct (s : _root_.Polynomial ℝ) :
    AnalyticOnNhd ℝ (deriv (leadAct s)) univ := by
  rw [show deriv (leadAct s) = fun z => s.leadingCoeff * s.natDegree * z ^ (s.natDegree - 1) from
    funext (deriv_leadAct s)]
  exact fun _ _ => analyticAt_const.mul (analyticAt_id.pow _)

/-- `θ ↦ ∑_k c_k Ŝ_k û_k^p` is analytic. -/
theorem analyticOnNhd_isoSum (s : _root_.Polynomial ℝ) (p : ℕ) (o : LayeredVertex d) (ℓ : ℕ)
    (c : LayeredVertex d → ℝ) : AnalyticOnNhd ℝ (isoSum s p o ℓ c) univ := by
  intro θ _
  unfold isoSum backSum
  refine Finset.analyticAt_fun_sum _ fun v _ => analyticAt_const.fun_mul ?_
  refine AnalyticAt.fun_mul (Finset.analyticAt_fun_sum _ fun t _ => ?_)
    ((Graph.analyticAt_pre (analyticOnNhd_leadAct s) _ v θ).fun_pow p)
  refine AnalyticAt.fun_mul ?_
    (Graph.analyticAt_back (analyticOnNhd_leadAct s) (analyticOnNhd_deriv_leadAct s) _ o t θ)
  rw [Graph.weight_eq_weightL]
  exact (Graph.weightL v t).analyticAt θ

/-- If `∑_k c_k Ŝ_k û_k^p` vanishes near one parameter, it vanishes at every parameter. -/
theorem isoSum_eq_zero_of_eventually (s : _root_.Polynomial ℝ) (p : ℕ) (o : LayeredVertex d)
    (ℓ : ℕ) (c : LayeredVertex d → ℝ) {θ₀ : (layered d False).Param}
    (h0 : ∀ᶠ θ in 𝓝 θ₀, isoSum s p o ℓ c θ = 0) (θ : (layered d False).Param) :
    isoSum s p o ℓ c θ = 0 :=
  (analyticOnNhd_isoSum s p o ℓ c).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (mem_univ θ₀) h0 (mem_univ θ)

end layered

end ConservationLaws
