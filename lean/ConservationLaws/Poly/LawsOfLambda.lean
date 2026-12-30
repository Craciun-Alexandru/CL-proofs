/-
Laws of a polynomial network without biases as functions of the balances of the homogeneous
layers.
Paper: Appendix E (sections/appendix/e-polynomial.tex), Subsection `pt-sec`, "The leading part"
(the first step of the plan: "If `d_1, …, d_{h-2} ≥ 2`, then by Proposition `app-m-prop:main`
every law near a generic parameter is a function of the `Λ_{ℓ,k}`"); Appendix D, `app-sec:cases`.

Let `σ = s` have degree `r ≥ 2`, let `p < r` be the second largest exponent with `σ_p ≠ 0`, and
consider the network `(1, d_1, …, d_{h-1}, 1)` without biases, `h ≥ 2`, `d_1, …, d_{h-2} ≥ 2`.
For a hidden neuron of a layer `ℓ ≥ 2` let `Λ_{ℓ,k} = ½‖W_ℓ[k,:]‖² - (r/2)‖W_{ℓ+1}[:,k]‖²`.

* `Unified.eval_readoutBal_towerS`: under the identification `paramEquivS` of the parameter
  spaces, the balances of the network of case (S) are the functions `Λ_{ℓ,k}` of the real network,
  for the neurons of the layers `2, …, h - 1`.
* `Unified.coeffFamily`: the coefficient fields of case (S), `j < r e`, as a family of gradient
  fields on the parameters of the real network. The `Λ_{ℓ,k}` with `ℓ ≥ 2` are laws of these
  fields (they are not laws of the real network, equation `pt-defect`), and every law of the real
  network is a law of these fields (equation `pt-top`).
* `Unified.exists_eq_comp_balS`: at a generic parameter the rank of these fields is
  `D - S'` (Proposition `app-m-prop:main`, case (S)), hence (Theorem `app-thm:MGP`) every `C¹`
  law of the real network is near this parameter a `C¹` function of the `S'` balances.
* `layered.exists_eq_comp_Lambda_of_poly`: the same statement for an architecture
  `d = (d_0, …, d_h)`, in terms of the functions `Λ_v = Λ_{ℓ,k}`, `2 ≤ ℓ ≤ h - 1`.
* `layered.gradient_eq_sum_zeta_of_poly`: in the form used in Lemma `pt-insert`: near the
  generic parameter, `∇H(θ) = ∑ t_v(θ) ζ_v(θ)` over the hidden neurons of the layers `ℓ ≥ 2`, with
  coefficients `t_v(θ) = T_v(Λ(θ))` given by continuous functions `T_v` of the values of the
  `Λ_{ℓ,k}`.
-/
import ConservationLaws.Unified.BridgeS
import ConservationLaws.LawCountBasis
import ConservationLaws.Generic
import ConservationLaws.Lift.Select
import ConservationLaws.Unified.GenericPoints

set_option linter.unusedSectionVars false

namespace ConservationLaws

open MvPolynomial Module Set Filter
open scoped Classical RealInnerProductSpace Gradient ContDiff Topology

/-- The hidden neurons of the layers `2, …, h - 1` of an architecture `d = (d_0, …, d_h)`: the
neurons which carry a function `Λ_{ℓ,k}` in Subsection `pt-sec`. -/
abbrev UpperHidden {h : ℕ} (d : Fin (h + 1) → ℕ) : Type :=
  {v : LayeredVertex d // 2 ≤ v.1.val ∧ v.1.val < h}

namespace layered

variable {h : ℕ} {d : Fin (h + 1) → ℕ} {wb : Prop}

/-- The sum of the squares of the weights into a neuron of the layer `ℓ = ℓ' + 1`. -/
theorem sum_weight_sq_into (θ : (layered d wb).Param) {ℓ' ℓ : Fin (h + 1)}
    (hℓ : ℓ'.val + 1 = ℓ.val) (k : Fin (d ℓ)) :
    ∑ a, Graph.weight θ a ⟨ℓ, k⟩ ^ 2 = ∑ j : Fin (d ℓ'), Graph.weight θ ⟨ℓ', j⟩ ⟨ℓ, k⟩ ^ 2 := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_eq_single ℓ' (fun m _ hm => ?_) (fun hm => absurd (Finset.mem_univ _) hm)
  refine Finset.sum_eq_zero fun j _ => ?_
  have hnadj : ¬ (layered d wb).adj ⟨m, j⟩ ⟨ℓ, k⟩ := by
    intro hadj
    have hadj' : m.val + 1 = ℓ.val := hadj
    exact hm (Fin.ext (by omega))
  rw [Graph.weight_of_not_adj θ hnadj]
  ring

/-- The sum of the squares of the weights out of a neuron of the layer `ℓ`, `ℓ + 1 = ℓ''`. -/
theorem sum_weight_sq_out (θ : (layered d wb).Param) {ℓ ℓ'' : Fin (h + 1)}
    (hℓ : ℓ.val + 1 = ℓ''.val) (k : Fin (d ℓ)) :
    ∑ t, Graph.weight θ ⟨ℓ, k⟩ t ^ 2 = ∑ j : Fin (d ℓ''), Graph.weight θ ⟨ℓ, k⟩ ⟨ℓ'', j⟩ ^ 2 := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_eq_single ℓ'' (fun m _ hm => ?_) (fun hm => absurd (Finset.mem_univ _) hm)
  refine Finset.sum_eq_zero fun j _ => ?_
  have hnadj : ¬ (layered d wb).adj ⟨ℓ, k⟩ ⟨m, j⟩ := by
    intro hadj
    have hadj' : ℓ.val + 1 = m.val := hadj
    exact hm (Fin.ext (by omega))
  rw [Graph.weight_of_not_adj θ hnadj]
  ring

end layered

namespace Graph

variable {V : Type*} [Fintype V] {G : Graph V}

/-- **The gradient of a function of the `Λ_v`**: if `H = Ψ ∘ (Λ_{v_i})_i` near `θ` with `Ψ` of
class `C¹` on an open set, then `∇H(θ) = ∑_i ∂_iΨ(Λ(θ)) ζ_{v_i}(θ)`. -/
theorem gradient_eq_sum_zeta_of_eq_comp {ι : Type*} [Fintype ι] [DecidableEq ι] (vs : ι → V) (r : ℝ)
    {W : Set (ι → ℝ)} (hW : IsOpen W) {Ψ : (ι → ℝ) → ℝ} (hΨ : ContDiffOn ℝ 1 Ψ W)
    {H : G.Param → ℝ} {θ : G.Param} {V' : Set G.Param} (hV' : V' ∈ 𝓝 θ)
    (hVW : ∀ θ' ∈ V', (fun i => Lambda 1 0 r (vs i) θ') ∈ W ∧
      H θ' = Ψ fun i => Lambda 1 0 r (vs i) θ') :
    ∇ H θ = ∑ i, fderiv ℝ Ψ (fun i => Lambda 1 0 r (vs i) θ) (Pi.single i 1) •
      zeta 1 0 r (vs i) θ := by
  set Λv : G.Param → ι → ℝ := fun θ' i => Lambda 1 0 r (vs i) θ' with hΛv
  have hΛ : HasFDerivAt Λv (ContinuousLinearMap.pi fun i =>
      (InnerProductSpace.toDual ℝ G.Param (zeta 1 0 r (vs i) θ) : G.Param →L[ℝ] ℝ)) θ :=
    hasFDerivAt_pi.2 fun i => (hasGradientAt_Lambda 1 0 r (vs i) θ).hasFDerivAt
  have hθW : Λv θ ∈ W := (hVW θ (mem_of_mem_nhds hV')).1
  have hΨd : HasFDerivAt Ψ (fderiv ℝ Ψ (Λv θ)) (Λv θ) :=
    (((hΨ.differentiableOn one_ne_zero) _ hθW).differentiableAt (hW.mem_nhds hθW)).hasFDerivAt
  have heq : H =ᶠ[𝓝 θ] Ψ ∘ Λv := by
    filter_upwards [hV'] with θ' h
    exact (hVW θ' h).2
  have hH := (hΨd.comp θ hΛ).congr_of_eventuallyEq heq
  refine ext_inner_right ℝ fun ξ => ?_
  rw [inner_gradient_left, hH.fderiv, sum_inner]
  have hvec : (ContinuousLinearMap.pi fun i =>
      (InnerProductSpace.toDual ℝ G.Param (zeta 1 0 r (vs i) θ) : G.Param →L[ℝ] ℝ)) ξ
      = ∑ i, ⟪zeta 1 0 r (vs i) θ, ξ⟫ • (Pi.single i 1 : ι → ℝ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [ContinuousLinearMap.comp_apply, hvec, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, inner_smul_left, smul_eq_mul, RCLike.conj_to_real, mul_comm]

end Graph

namespace Unified

variable {E : ℕ → ℕ} {L : ℕ}

/-! ### The balances of case (S) are the functions `Λ_{ℓ,k}` of the real network -/

theorem eval_C_mul_sum_X_sq {σ β : Type*} [Fintype β] (g : σ → ℝ) (c : ℝ) (f : β → σ) :
    eval g (C c * ∑ i, X (f i) ^ 2) = c * ∑ i, g (f i) ^ 2 := by
  simp

/-- `Λ_v` for a neuron of the graph without biases, in terms of the weights. -/
theorem Lambda_towerGraph (r : ℝ) (η : (towerGraph E (L + 1)).Param)
    (v : LayeredVertex (layerWidths E (L + 1))) :
    Graph.Lambda 1 0 r v η
      = 1 / 2 * ∑ a, Graph.weight η a v ^ 2 - r / 2 * ∑ t, Graph.weight η v t ^ 2 := by
  rw [Graph.Lambda, Graph.bias_of_not_biased η (fun h => h.1)]
  ring

/-- **The balances below the last layer and the halves `ρ_t`** of the network of case (S), read
on the parameter of the real network: the balance of a neuron of the layer `ℓ ≥ 2` is `Λ_v`, and
`ρ_t` is half the squared norm of the row of the neuron `t` of the last layer. -/
theorem eval_lower_rho_towerS (h0 : E 0 = 1) (s : Polynomial ℝ) :
    ∀ (ℓ : ℕ) (hℓ : ℓ < L + 1),
      (∀ ν : (towerS s (hiddenWidths E) ℓ).κ, ∃ v : LayeredVertex (layerWidths E (L + 1)),
        2 ≤ v.1.val ∧ v.1.val ≤ ℓ + 1 ∧ ∀ η : (towerGraph E (L + 1)).Param,
          eval (wtsS h0 η ℓ hℓ) ((towerS s (hiddenWidths E) ℓ).lower ν)
            = Graph.Lambda 1 0 (s.natDegree : ℝ) v η) ∧
      ∀ t : (towerS s (hiddenWidths E) ℓ).τ, 1 ≤ ℓ ∧ ∀ η : (towerGraph E (L + 1)).Param,
        eval (wtsS h0 η ℓ hℓ) ((towerS s (hiddenWidths E) ℓ).rho t)
          = 1 / 2 * ∑ a, Graph.weight η a
              (⟨⟨ℓ + 1, by omega⟩, (towerS s (hiddenWidths E) ℓ).nb t⟩ :
                LayeredVertex (layerWidths E (L + 1))) ^ 2
  | 0, _ => ⟨fun ν => (show Empty from ν).elim, fun t => (show Empty from t).elim⟩
  | ℓ + 1, hℓ => by
    obtain ⟨ihl, ihr⟩ := eval_lower_rho_towerS h0 s ℓ (by omega)
    refine ⟨fun ν => ?_, fun t => ⟨by omega, fun η => ?_⟩⟩
    · rcases ν with ν | t
      · obtain ⟨v, hv2, hvl, hv⟩ := ihl ν
        refine ⟨v, hv2, by omega, fun η => ?_⟩
        show eval _ (((towerS s (hiddenWidths E) ℓ).layer s.natDegree
          (hiddenWidths E (ℓ + 1))).lower (Sum.inl ν)) = _
        rw [FeatSys.layer_lower_inl]
        erw [eval_rename]
        exact hv η
      · obtain ⟨h1, ht⟩ := ihr t
        refine ⟨⟨⟨ℓ + 1, by omega⟩, (towerS s (hiddenWidths E) ℓ).nb t⟩, by simp; omega,
          by simp, fun η => ?_⟩
        show eval _ (((towerS s (hiddenWidths E) ℓ).layer s.natDegree
          (hiddenWidths E (ℓ + 1))).lower (Sum.inr t)) = _
        rw [FeatSys.layer_lower_inr, map_sub]
        erw [eval_rename, ht η]
        rw [Lambda_towerGraph,
          layered.sum_weight_sq_out (ℓ'' := ⟨ℓ + 1 + 1, by omega⟩) η rfl]
        erw [eval_C_mul_sum_X_sq]
        rfl
    · show eval _ (((towerS s (hiddenWidths E) ℓ).layer s.natDegree
          (hiddenWidths E (ℓ + 1))).rho t) = _
      erw [FeatSys.layer_rho, eval_C_mul_sum_X_sq]
      rw [layered.sum_weight_sq_into (ℓ' := ⟨ℓ + 1, by omega⟩) η rfl]
      rfl

/-- **The balances of case (S) are the `Λ_{ℓ,k}` of the real network**: for every balance `b` of
the network of case (S) with one linear output there is a neuron `v` of a layer
`2 ≤ ℓ ≤ L + 1` of the real network such that the balance `b`, read on the parameter of the real
network through `paramEquivS`, is `Λ_v`. -/
theorem eval_readoutBal_towerS (h0 : E 0 = 1) (h1 : E (L + 2) = 1) (s : Polynomial ℝ)
    (b : (towerS s (hiddenWidths E) L).κ ⊕ (towerS s (hiddenWidths E) L).τ) :
    ∃ v : LayeredVertex (layerWidths E (L + 1)), 2 ≤ v.1.val ∧ v.1.val ≤ L + 1 ∧
      ∀ θ, eval θ ((towerS s (hiddenWidths E) L).readoutBal s.natDegree b)
        = Graph.Lambda 1 0 (s.natDegree : ℝ) v (paramEquivS h0 h1 θ) := by
  obtain ⟨ihl, ihr⟩ := eval_lower_rho_towerS (L := L) h0 s L (by omega)
  have hθ : ∀ θ, θ ∘ Sum.inl = wtsS h0 (paramEquivS h0 h1 θ) L (by omega) := fun θ => by
    rw [wtsS_eq_symm h0 h1, ContinuousLinearEquiv.symm_apply_apply]
  rcases b with ν | t
  · obtain ⟨v, hv2, hvl, hv⟩ := ihl ν
    refine ⟨v, hv2, hvl, fun θ => ?_⟩
    rw [FeatSys.readoutBal, eval_rename, hθ, hv]
  · obtain ⟨hL, ht⟩ := ihr t
    refine ⟨⟨⟨L + 1, by omega⟩, (towerS s (hiddenWidths E) L).nb t⟩, by simp; omega, by simp,
      fun θ => ?_⟩
    rw [FeatSys.readoutBal, map_sub, eval_rename, hθ, ht, Lambda_towerGraph,
      layered.sum_weight_sq_out (ℓ'' := ⟨L + 1 + 1, by omega⟩) _ rfl]
    have hj : ∀ j : Fin (E (L + 1 + 1)), j = ⟨0, by rw [h1]; omega⟩ :=
      fun j => Fin.ext (by have := j.isLt; simp only [h1] at this ⊢; omega)
    rw [Finset.sum_eq_single (⟨0, by rw [h1]; omega⟩ : Fin (E (L + 1 + 1)))
      (fun j _ hj' => absurd (hj j) hj') (fun h => absurd (Finset.mem_univ _) h)]
    have e := weight_out_eq_symmS h0 h1 (paramEquivS h0 h1 θ) ((towerS s (hiddenWidths E) L).nb t)
    rw [ContinuousLinearEquiv.symm_apply_apply] at e
    simp only [map_mul, map_pow, eval_C, eval_X]
    rw [← e]
    rfl

/-! ### The coefficient fields of case (S) as a family on the parameters of the real network -/

section family

variable (h0 : E 0 = 1) (h1 : E (L + 2) = 1) (s : Polynomial ℝ) (N : ℕ)

/-- **The coefficient fields of case (S)** on the parameters of the real network: the functions
`η ↦ (f̂_θ)_j`, `j < N`, with `θ = paramEquivS⁻¹ η`, as a family in the sense of `Family`. -/
noncomputable def coeffFamily : Family (towerGraph E (L + 1)).Param Unit (Fin N) where
  f η _ j := eval ((paramEquivS h0 h1).symm η) (((towerS s (hiddenWidths E) L).readout ()).coeff j)
  dom _ := univ

variable {h0 h1 s N}

theorem coeffFamily_field (η : (towerGraph E (L + 1)).Param) (j : Fin N) :
    (coeffFamily h0 h1 s N).field η () j
      = paramEquivS h0 h1 (coeffFam N (towerS s (hiddenWidths E) L).readout ((), j)
          ((paramEquivS h0 h1).symm η)) := by
  obtain ⟨θ, rfl⟩ := (paramEquivS h0 h1).surjective η
  rw [ContinuousLinearEquiv.symm_apply_apply]
  exact gradient_eval_symm _ (inner_paramEquivS h0 h1) _ θ

theorem analyticOnNhd_coeffFamily_field (x : Unit) (j : Fin N) :
    AnalyticOnNhd ℝ (fun η => (coeffFamily h0 h1 s N).field η x j) univ := by
  have e : (fun η => (coeffFamily h0 h1 s N).field η x j)
      = (paramEquivS h0 h1).toContinuousLinearMap ∘
          (coeffFam N (towerS s (hiddenWidths E) L).readout ((), j)) ∘
            (paramEquivS h0 h1).symm.toContinuousLinearMap := by
    funext η
    exact coeffFamily_field η j
  rw [e]
  exact ((paramEquivS h0 h1).toContinuousLinearMap.analyticOnNhd univ).comp
    (((MvPolynomial.analyticOnNhd_polyEval _).comp
      ((paramEquivS h0 h1).symm.toContinuousLinearMap.analyticOnNhd univ) (fun _ _ => mem_univ _)))
    (fun _ _ => mem_univ _)

theorem contDiff_coeffFamily_field (x : Unit) (j : Fin N) :
    ContDiff ℝ ∞ fun η => (coeffFamily h0 h1 s N).field η x j :=
  (analyticOnNhd_coeffFamily_field x j).contDiff

/-- The rank of the family is the rank of the coefficient fields of case (S). -/
theorem lieRank_coeffFamily (θ : towerIdxS (hiddenWidths E) L ⊕ Fin (hiddenWidths E L) → ℝ) :
    (coeffFamily h0 h1 s N).lieRank (paramEquivS h0 h1 θ)
      = lieDim (coeffFam N (towerS s (hiddenWidths E) L).readout) θ := by
  rw [Family.lieRank_eq]
  have e := lieDim_eq_of_equiv (paramEquivS h0 h1) 0
    (B := coeffFam N (towerS s (hiddenWidths E) L).readout)
    (B' := (coeffFamily h0 h1 s N).gens) (fun k => contDiff_polyEval _)
    (fun k => contDiff_coeffFamily_field k.1 k.2)
    (fun k p => by
      rw [add_zero]
      show _ = (coeffFamily h0 h1 s N).field _ k.1 k.2
      rw [coeffFamily_field, ContinuousLinearEquiv.symm_apply_apply])
    θ
  rwa [add_zero] at e

/-- The pairing of two transported gradients. -/
theorem inner_paramEquivS_paramEquivS (θ ξ : towerIdxS (hiddenWidths E) L ⊕ Fin (hiddenWidths E L) → ℝ) :
    ⟪paramEquivS h0 h1 θ, paramEquivS h0 h1 ξ⟫ = ∑ i, θ i * ξ i := by
  rw [inner_paramEquivS, ContinuousLinearEquiv.symm_apply_apply]

/-- The balance `b` of case (S), as a function on the parameters of the real network. -/
noncomputable def balS (h0 : E 0 = 1) (h1 : E (L + 2) = 1) (s : Polynomial ℝ)
    (b : (towerS s (hiddenWidths E) L).κ ⊕ (towerS s (hiddenWidths E) L).τ)
    (η : (towerGraph E (L + 1)).Param) : ℝ :=
  eval ((paramEquivS h0 h1).symm η) ((towerS s (hiddenWidths E) L).readoutBal s.natDegree b)

theorem gradient_balS (b : (towerS s (hiddenWidths E) L).κ ⊕ (towerS s (hiddenWidths E) L).τ)
    (η : (towerGraph E (L + 1)).Param) :
    ∇ (balS h0 h1 s b) η = paramEquivS h0 h1
      (grad ((towerS s (hiddenWidths E) L).readoutBal s.natDegree b) ((paramEquivS h0 h1).symm η)) := by
  obtain ⟨θ, rfl⟩ := (paramEquivS h0 h1).surjective η
  rw [ContinuousLinearEquiv.symm_apply_apply]
  exact gradient_eval_symm (paramEquivS h0 h1) (inner_paramEquivS h0 h1)
    ((towerS s (hiddenWidths E) L).readoutBal s.natDegree b) θ

theorem contDiff_balS (b : (towerS s (hiddenWidths E) L).κ ⊕ (towerS s (hiddenWidths E) L).τ) :
    ContDiff ℝ ∞ (balS h0 h1 s b) :=
  (MvPolynomial.analyticOnNhd_eval _ |>.comp
    ((paramEquivS h0 h1).symm.toContinuousLinearMap.analyticOnNhd univ) (fun _ _ => mem_univ _)).contDiff

/-- The networks of case (S) satisfy the invariants `Laws`. -/
theorem towerS_laws (d : ℕ → ℕ) : ∀ ℓ, (towerS s d ℓ).Laws s.natDegree
  | 0 => seedSys_laws _
  | ℓ + 1 => (towerS_laws d ℓ).layer _

/-- **The balances of case (S) are laws of the coefficient fields.** -/
theorem inner_gradient_balS_field
    (b : (towerS s (hiddenWidths E) L).κ ⊕ (towerS s (hiddenWidths E) L).τ)
    (η : (towerGraph E (L + 1)).Param) (j : Fin N) :
    ⟪∇ (balS h0 h1 s b) η, (coeffFamily h0 h1 s N).field η () j⟫ = 0 := by
  rw [gradient_balS, coeffFamily_field, inner_paramEquivS_paramEquivS]
  have := evalFDeriv_coeffFam N (towerS s (hiddenWidths E) L).readout
    ((towerS s (hiddenWidths E) L).readoutBal s.natDegree b) ((), j) ((paramEquivS h0 h1).symm η)
  rw [(towerS_laws _ L).readoutBal b () j, map_zero, evalFDeriv_apply] at this
  rw [← this]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

end family

/-! ### Every law is a function of the balances near a generic parameter -/

/-- **Every law of the real network is near a generic parameter a function of the balances of
case (S)** (Subsection `pt-sec`, "The leading part", with Proposition `app-m-prop:main` in case
(S) and Theorem `app-thm:MGP`). For the architecture `(1, E 1, …, E (L + 1), 1)` without biases,
`σ = s` of degree `r ≥ 2` with the second largest exponent `p` and `E 1, …, E L ≥ 2`, there is a
real-analytic `g ≢ 0` such that near every parameter `θ₀` with `g(θ₀) ≠ 0` every `C¹` law of the
real network on an open set containing `θ₀` is a `C¹` function of the `S'` balances `balS b`. -/
theorem exists_eq_comp_balS (h0 : E 0 = 1) (h1 : E (L + 2) = 1)
    (hpos : ∀ ℓ, 0 < layerWidths E (L + 1) ℓ) {s : Polynomial ℝ} {p : ℕ}
    (hr : 2 ≤ s.natDegree) (hp : p < s.natDegree) (hsp : s.coeff p ≠ 0)
    (hgap : ∀ i, p < i → i < s.natDegree → s.coeff i = 0) (hd : ∀ i < L, 2 ≤ E (i + 1)) :
    ∃ g : (towerGraph E (L + 1)).Param → ℝ, AnalyticOnNhd ℝ g univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ₀, g θ₀ ≠ 0 → ∀ U : Set (towerGraph E (L + 1)).Param, IsOpen U → θ₀ ∈ U →
      ∀ H : (towerGraph E (L + 1)).Param → ℝ, ContDiffOn ℝ 1 H U →
        (∀ θ ∈ U, ∀ x o,
          ⟪∇ H θ, ((towerGraph E (L + 1)).family (fun z => s.eval z) ∅).field θ x o⟫ = 0) →
        ∃ V ∈ 𝓝 θ₀, ∃ W : Set ((towerS s (hiddenWidths E) L).κ ⊕ (towerS s (hiddenWidths E) L).τ
            → ℝ), IsOpen W ∧ ∃ Ψ : (_ → ℝ) → ℝ, ContDiffOn ℝ 1 Ψ W ∧
          ∀ θ ∈ V, (fun b => balS h0 h1 s b θ) ∈ W ∧ H θ = Ψ fun b => balS h0 h1 s b θ := by
  have hr0 : s.natDegree ≠ 0 := by omega
  have hN : (s.natDegree - 1) * (s.natDegree - p) < s.natDegree * (s.natDegree - p) :=
    Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  -- independence of the balances somewhere, and injectivity of `nb`
  have hli0 : (∃ θ, (towerS s (hiddenWidths E) L).LowerIndep θ) ∧
      Function.Injective (towerS s (hiddenWidths E) L).nb := by
    cases L with
    | zero => exact ⟨⟨0, seedSys_lowerIndep _⟩, seedSys_nb_injective⟩
    | succ ℓ =>
      have hg := towerS_good (d := hiddenWidths E) hr hp hsp hgap hN ℓ fun i hi => hd i (by omega)
      exact ⟨⟨_, hg.lowerIndep.choose_spec.layer hg.nb_injective hr0 (V := fun _ => 1)
        fun _ => ⟨⟨0, hpos ⟨ℓ + 2, by omega⟩⟩, one_ne_zero⟩⟩, fun _ _ h => h⟩
  obtain ⟨⟨θl, hθl⟩, hnb⟩ := hli0
  set N := s.natDegree * (s.natDegree - p) with hNdef
  set Φ := paramEquivS h0 h1 with hΦ
  set F := coeffFamily h0 h1 s N with hF
  have hl : 1 ≤ hiddenWidths E L := hpos ⟨L + 1, by omega⟩
  obtain ⟨θ₁, hθ₁⟩ := towerS_complete (d := hiddenWidths E) hr hp hsp hgap hN L hd hl
  obtain ⟨g1, hg1, hg1θ, hg1le⟩ := exists_analytic_le_lieDim (B := F.gens)
    (fun k => analyticOnNhd_coeffFamily_field k.1 k.2) (Φ θ₁)
  obtain ⟨P, hP0, hP⟩ := hθl.exists_poly
  set Q : MvPolynomial (towerIdxS (hiddenWidths E) L ⊕ Fin (hiddenWidths E L)) ℝ :=
    rename Sum.inl P * ∏ k, X (Sum.inr k) with hQ
  have hQ0 : Q ≠ 0 :=
    mul_ne_zero ((map_ne_zero_iff _ (rename_injective _ Sum.inl_injective)).2 hP0)
      (Finset.prod_ne_zero_iff.2 fun k _ => X_ne_zero _)
  refine ⟨fun η => g1 η * eval (Φ.symm η) Q,
    hg1.mul (AnalyticOnNhd.eval_continuousLinearMap Φ.symm.toContinuousLinearMap Q), ?_, ?_⟩
  · -- a parameter where `g ≠ 0`
    have ho : IsOpen {θ | g1 (Φ θ) ≠ 0} :=
      isOpen_ne_fun (hg1.continuous.comp Φ.continuous) continuous_const
    obtain ⟨θ₂, hθ₂1, hθ₂Q⟩ :=
      (dense_setOf_eval_ne_zero hQ0).inter_open_nonempty _ ho ⟨θ₁, hg1θ⟩
    exact ⟨Φ θ₂, mul_ne_zero hθ₂1 (by rwa [ContinuousLinearEquiv.symm_apply_apply])⟩
  intro θ₀ hθ₀ U hU hθ₀U H hHc hHorth
  -- at a parameter with `g ≠ 0`: the rank is `D - S'` and the balances are independent
  have hcardD : finrank ℝ (towerGraph E (L + 1)).Param
      = Fintype.card (towerIdxS (hiddenWidths E) L) + hiddenWidths E L :=
    finrank_param_towerGraphS h0 h1
  have hgood : ∀ η, g1 η * eval (Φ.symm η) Q ≠ 0 →
      F.lieRank η + Fintype.card ((towerS s (hiddenWidths E) L).κ ⊕ (towerS s (hiddenWidths E) L).τ) = finrank ℝ (towerGraph E (L + 1)).Param ∧
        LinearIndependent ℝ fun b => ∇ (balS h0 h1 s b) η := by
    intro η hη
    have hQη := right_ne_zero_of_mul hη
    simp only [hQ, map_mul, map_prod, eval_rename, eval_X] at hQη
    have hPη := left_ne_zero_of_mul hQη
    have hwη := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hQη)
    have hli := hP _ hPη
    have e : Sum.elim (Φ.symm η ∘ Sum.inl) (Φ.symm η ∘ Sum.inr) = Φ.symm η :=
      Sum.elim_comp_inl_inr _
    have hup := FeatSys.lieDim_add_card_le (N := N) (towerS_laws _ L) hr0 hnb hli
      (w := Φ.symm η ∘ Sum.inr) fun t => hwη _ (Finset.mem_univ _)
    rw [e] at hup
    have hη' : η = Φ (Φ.symm η) := (ContinuousLinearEquiv.apply_symm_apply Φ η).symm
    have hrk : F.lieRank η = lieDim (coeffFam N (towerS s (hiddenWidths E) L).readout) (Φ.symm η) := by
      rw [hη', lieRank_coeffFamily, ContinuousLinearEquiv.symm_apply_apply]
    have hrk1 : lieDim F.gens (Φ θ₁) = lieDim (coeffFam N (towerS s (hiddenWidths E) L).readout) θ₁ := by
      rw [← Family.lieRank_eq, lieRank_coeffFamily]
    have hrk2 : lieDim F.gens η = lieDim (coeffFam N (towerS s (hiddenWidths E) L).readout) (Φ.symm η) := by
      rw [← Family.lieRank_eq, hrk]
    have hlow : lieDim (coeffFam N (towerS s (hiddenWidths E) L).readout) θ₁
        ≤ lieDim (coeffFam N (towerS s (hiddenWidths E) L).readout) (Φ.symm η) := by
      rw [← hrk1, ← hrk2]; exact hg1le η (left_ne_zero_of_mul hη)
    refine ⟨?_, ?_⟩
    · rw [hrk, hcardD, Fintype.card_sum]
      have : Fintype.card (towerIdxS (hiddenWidths E) L) + hiddenWidths E L ≤
          lieDim (coeffFam N (towerS s (hiddenWidths E) L).readout) θ₁ + Fintype.card (towerS s (hiddenWidths E) L).κ + Fintype.card (towerS s (hiddenWidths E) L).τ := hθ₁
      omega
    · have hind := (FeatSys.LowerIndep.readoutBal hli hnb hr0 (w := Φ.symm η ∘ Sum.inr)
        fun t => hwη _ (Finset.mem_univ _))
      rw [e] at hind
      have := hind.map' Φ.toLinearEquiv.toLinearMap (LinearEquiv.ker _)
      convert this using 1
      funext b
      exact gradient_balS b η
  obtain ⟨hK0, hli0⟩ := hgood θ₀ hθ₀
  have hO : {η | g1 η * eval (Φ.symm η) Q ≠ 0} ∈ 𝓝 θ₀ :=
    (isOpen_ne_fun (hg1.continuous.mul
      ((AnalyticOnNhd.eval_continuousLinearMap Φ.symm.toContinuousLinearMap Q).continuous))
      continuous_const).mem_nhds hθ₀
  have hK : ∀ᶠ θ in 𝓝 θ₀, F.lieRank θ = F.lieRank θ₀ := by
    filter_upwards [hO] with θ hθ
    have := (hgood θ hθ).1
    omega
  -- the laws of the real network are laws of the coefficient fields
  have hsr : s.coeff s.natDegree ≠ 0 := coeff_natDegree_ne_zero_of_lt hp
  have hGorth : ∀ θ ∈ U, ∀ x i, ⟪∇ H θ, F.field θ x i⟫ = 0 := by
    intro θ hθ x i
    obtain ⟨M, xs, a, hk⟩ := coeffFam_towerS_eq_sum h0 h1 hpos hsr (le_of_gap hp hgap) le_rfl i
    rw [coeffFamily_field, hk, ContinuousLinearEquiv.apply_symm_apply, inner_sum]
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [inner_smul_right, hHorth θ hθ, mul_zero]
  exact Family.exists_eq_comp_of_laws (F := F) (fun x i => contDiff_coeffFamily_field x i) hK hU
    hθ₀U (δ := fun b => balS h0 h1 s b) (fun b => ((contDiff_balS b).of_le (by exact_mod_cast le_top)).contDiffOn)
    (fun b θ _ x i => inner_gradient_balS_field b θ i) hli0 hK0 hHc hGorth

/-- **Every law of the real network is near a generic parameter a function of the `Λ_{ℓ,k}`,
`2 ≤ ℓ ≤ L + 1`** (Subsection `pt-sec`, "The leading part"), for the architecture
`(1, E 1, …, E (L + 1), 1)`. -/
theorem exists_eq_comp_Lambda_towerGraph (h0 : E 0 = 1) (h1 : E (L + 2) = 1)
    (hpos : ∀ ℓ, 0 < layerWidths E (L + 1) ℓ) {s : Polynomial ℝ} {p : ℕ}
    (hr : 2 ≤ s.natDegree) (hp : p < s.natDegree) (hsp : s.coeff p ≠ 0)
    (hgap : ∀ i, p < i → i < s.natDegree → s.coeff i = 0) (hd : ∀ i < L, 2 ≤ E (i + 1)) :
    ∃ g : (towerGraph E (L + 1)).Param → ℝ, AnalyticOnNhd ℝ g univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ₀, g θ₀ ≠ 0 → ∀ U : Set (towerGraph E (L + 1)).Param, IsOpen U → θ₀ ∈ U →
      ∀ H : (towerGraph E (L + 1)).Param → ℝ, ContDiffOn ℝ 1 H U →
        (∀ θ ∈ U, ∀ x o,
          ⟪∇ H θ, ((towerGraph E (L + 1)).family (fun z => s.eval z) ∅).field θ x o⟫ = 0) →
        ∃ V ∈ 𝓝 θ₀, ∃ W : Set (UpperHidden (layerWidths E (L + 1)) → ℝ), IsOpen W ∧
          ∃ Ψ : (UpperHidden (layerWidths E (L + 1)) → ℝ) → ℝ, ContDiffOn ℝ 1 Ψ W ∧
          ∀ θ ∈ V, (fun v : UpperHidden (layerWidths E (L + 1)) =>
              Graph.Lambda 1 0 (s.natDegree : ℝ) v.1 θ) ∈ W ∧
            H θ = Ψ fun v => Graph.Lambda 1 0 (s.natDegree : ℝ) v.1 θ := by
  obtain ⟨g, hg, hg0, hmain⟩ := exists_eq_comp_balS h0 h1 hpos hr hp hsp hgap hd
  refine ⟨g, hg, hg0, fun θ₀ hθ₀ U hU hθ₀U H hHc hHorth => ?_⟩
  obtain ⟨V, hV, W, hW, Ψ, hΨ, hVW⟩ := hmain θ₀ hθ₀ U hU hθ₀U H hHc hHorth
  -- the neuron of each balance
  have hb : ∀ b, ∃ v : UpperHidden (layerWidths E (L + 1)), ∀ η,
      balS h0 h1 s b η = Graph.Lambda 1 0 (s.natDegree : ℝ) v.1 η := by
    intro b
    obtain ⟨v, hv2, hvl, hv⟩ := eval_readoutBal_towerS h0 h1 s b
    refine ⟨⟨v, hv2, by omega⟩, fun η => ?_⟩
    have := hv ((paramEquivS h0 h1).symm η)
    rwa [ContinuousLinearEquiv.apply_symm_apply] at this
  choose vb hvb using hb
  let ρ : (UpperHidden (layerWidths E (L + 1)) → ℝ) →L[ℝ]
      ((towerS s (hiddenWidths E) L).κ ⊕ (towerS s (hiddenWidths E) L).τ → ℝ) :=
    ContinuousLinearMap.pi fun b => ContinuousLinearMap.proj (vb b)
  refine ⟨V, hV, ρ ⁻¹' W, hW.preimage ρ.continuous, Ψ ∘ ρ,
    hΨ.comp ρ.contDiff.contDiffOn (fun _ h => h), fun θ hθ => ?_⟩
  have e : ρ (fun v : UpperHidden (layerWidths E (L + 1)) =>
      Graph.Lambda 1 0 (s.natDegree : ℝ) v.1 θ) = fun b => balS h0 h1 s b θ :=
    funext fun b => (hvb b θ).symm
  refine ⟨?_, ?_⟩
  · show ρ _ ∈ W
    rw [e]; exact (hVW θ hθ).1
  · show H θ = Ψ (ρ _)
    rw [e]; exact (hVW θ hθ).2

end Unified

namespace layered

variable {h : ℕ}

/-- **Every law of the real network is near a generic parameter a function of the `Λ_{ℓ,k}`**
(Subsection `pt-sec`, "The leading part": "If `d_1, …, d_{h-2} ≥ 2`, then by Proposition
`app-m-prop:main` every law near a generic parameter is a function of the `Λ_{ℓ,k}`"). Let
`d = (d_0, …, d_h)`, `h ≥ 2`, with positive widths, `d_0 = d_h = 1` and `d_ℓ ≥ 2` for
`1 ≤ ℓ ≤ h - 2`, without biases, and let `σ = s` have degree `r ≥ 2` with the second largest
exponent `p` (`σ_p ≠ 0`, `σ_i = 0` for `p < i < r`). There is a real-analytic `g ≢ 0` on the
parameter space such that near every `θ₀` with `g(θ₀) ≠ 0` every `C¹` law on an open set
containing `θ₀` is a `C¹` function of the `Λ_v = ½‖W_ℓ[k,:]‖² - (r/2)‖W_{ℓ+1}[:,k]‖²` of the
hidden neurons `v = (ℓ, k)` with `2 ≤ ℓ ≤ h - 1`. -/
theorem exists_eq_comp_Lambda_of_poly (hh : 2 ≤ h) (d : Fin (h + 1) → ℕ)
    (hfirst : d 0 = 1) (hlast : d (Fin.last h) = 1) (hpos : ∀ ℓ, 0 < d ℓ)
    (hd : ∀ ℓ : Fin (h + 1), 1 ≤ (ℓ : ℕ) → (ℓ : ℕ) + 2 ≤ h → 2 ≤ d ℓ)
    {s : Polynomial ℝ} {p : ℕ} (hr : 2 ≤ s.natDegree) (hp : p < s.natDegree)
    (hsp : s.coeff p ≠ 0) (hgap : ∀ i, p < i → i < s.natDegree → s.coeff i = 0) :
    ∃ g : (layered d False).Param → ℝ, AnalyticOnNhd ℝ g univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ₀, g θ₀ ≠ 0 → ∀ U : Set (layered d False).Param, IsOpen U → θ₀ ∈ U →
      ∀ H : (layered d False).Param → ℝ, ContDiffOn ℝ 1 H U →
        (∀ θ ∈ U, ∀ x o,
          ⟪∇ H θ, ((layered d False).family (fun z => s.eval z) ∅).field θ x o⟫ = 0) →
        ∃ V ∈ 𝓝 θ₀, ∃ W : Set (UpperHidden d → ℝ), IsOpen W ∧
          ∃ Ψ : (UpperHidden d → ℝ) → ℝ, ContDiffOn ℝ 1 Ψ W ∧
          ∀ θ ∈ V, (fun v : UpperHidden d => Graph.Lambda 1 0 (s.natDegree : ℝ) v.1 θ) ∈ W ∧
            H θ = Ψ fun v => Graph.Lambda 1 0 (s.natDegree : ℝ) v.1 θ := by
  obtain ⟨L, rfl⟩ : ∃ L, h = L + 1 + 1 := ⟨h - 2, by omega⟩
  set E : ℕ → ℕ := fun i => if hi : i < L + 1 + 1 + 1 then d ⟨i, hi⟩ else 1 with hE
  have hEi : ∀ i (hi : i < L + 1 + 1 + 1), E i = d ⟨i, hi⟩ := fun i hi => by
    show (if hi : i < L + 1 + 1 + 1 then d ⟨i, hi⟩ else 1) = _
    rw [dite_eq_left_of_eq_true (eq_true hi)]
  have e : d = Unified.layerWidths E (L + 1) := funext fun ℓ => (hEi ℓ ℓ.isLt).symm
  have h0 : E 0 = 1 := (hEi 0 (by omega)).trans hfirst
  have h1 : E (L + 2) = 1 := (hEi (L + 2) (by omega)).trans hlast
  have hpos' : ∀ ℓ, 0 < Unified.layerWidths E (L + 1) ℓ := fun ℓ => by rw [← e]; exact hpos ℓ
  have hd' : ∀ i < L, 2 ≤ E (i + 1) := fun i hi => by
    rw [hEi (i + 1) (by omega)]
    exact hd _ (by simp) (by simp; omega)
  have key : ∀ d' : Fin (L + 1 + 1 + 1) → ℕ, d' = Unified.layerWidths E (L + 1) →
      ∃ g : (layered d' False).Param → ℝ, AnalyticOnNhd ℝ g univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ₀, g θ₀ ≠ 0 → ∀ U : Set (layered d' False).Param, IsOpen U → θ₀ ∈ U →
      ∀ H : (layered d' False).Param → ℝ, ContDiffOn ℝ 1 H U →
        (∀ θ ∈ U, ∀ x o,
          ⟪∇ H θ, ((layered d' False).family (fun z => s.eval z) ∅).field θ x o⟫ = 0) →
        ∃ V ∈ 𝓝 θ₀, ∃ W : Set (UpperHidden d' → ℝ), IsOpen W ∧
          ∃ Ψ : (UpperHidden d' → ℝ) → ℝ, ContDiffOn ℝ 1 Ψ W ∧
          ∀ θ ∈ V, (fun v : UpperHidden d' => Graph.Lambda 1 0 (s.natDegree : ℝ) v.1 θ) ∈ W ∧
            H θ = Ψ fun v => Graph.Lambda 1 0 (s.natDegree : ℝ) v.1 θ := by
    rintro _ rfl
    exact Unified.exists_eq_comp_Lambda_towerGraph h0 h1 hpos' hr hp hsp hgap hd'
  exact key d e

/-- **The gradient of a law near a generic parameter** (Subsection `pt-sec`, "No inner layer of
width one": "So `∇H = ∑ t_{ℓ,k} ζ_{ℓ,k}` with coefficients `t_{ℓ,k}` which are functions of the
`Λ_{i,j}`"). Under the hypotheses of `exists_eq_comp_Lambda_of_poly`, near every `θ₀` with
`g(θ₀) ≠ 0` there are an open set `V ∋ θ₀`, an open set `W` and functions `T_v`, continuous on
`W`, such that for `θ ∈ V` the values `Λ(θ) = (Λ_v(θ))_v` lie in `W` and
`∇H(θ) = ∑_v T_v(Λ(θ)) ζ_v(θ)`, the sum over the hidden neurons of the layers `2, …, h - 1`. -/
theorem gradient_eq_sum_zeta_of_poly (hh : 2 ≤ h) (d : Fin (h + 1) → ℕ)
    (hfirst : d 0 = 1) (hlast : d (Fin.last h) = 1) (hpos : ∀ ℓ, 0 < d ℓ)
    (hd : ∀ ℓ : Fin (h + 1), 1 ≤ (ℓ : ℕ) → (ℓ : ℕ) + 2 ≤ h → 2 ≤ d ℓ)
    {s : Polynomial ℝ} {p : ℕ} (hr : 2 ≤ s.natDegree) (hp : p < s.natDegree)
    (hsp : s.coeff p ≠ 0) (hgap : ∀ i, p < i → i < s.natDegree → s.coeff i = 0) :
    ∃ g : (layered d False).Param → ℝ, AnalyticOnNhd ℝ g univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ₀, g θ₀ ≠ 0 → ∀ U : Set (layered d False).Param, IsOpen U → θ₀ ∈ U →
      ∀ H : (layered d False).Param → ℝ, ContDiffOn ℝ 1 H U →
        (∀ θ ∈ U, ∀ x o,
          ⟪∇ H θ, ((layered d False).family (fun z => s.eval z) ∅).field θ x o⟫ = 0) →
        ∃ V : Set (layered d False).Param, IsOpen V ∧ θ₀ ∈ V ∧ V ⊆ U ∧
          ∃ W : Set (UpperHidden d → ℝ), IsOpen W ∧
          ∃ T : UpperHidden d → (UpperHidden d → ℝ) → ℝ, (∀ v, ContinuousOn (T v) W) ∧
          ∀ θ ∈ V, (fun v : UpperHidden d => Graph.Lambda 1 0 (s.natDegree : ℝ) v.1 θ) ∈ W ∧
            ∇ H θ = ∑ v : UpperHidden d,
              T v (fun v => Graph.Lambda 1 0 (s.natDegree : ℝ) v.1 θ) •
                Graph.zeta 1 0 (s.natDegree : ℝ) v.1 θ := by
  obtain ⟨g, hg, hg0, hmain⟩ := exists_eq_comp_Lambda_of_poly hh d hfirst hlast hpos hd hr hp hsp hgap
  refine ⟨g, hg, hg0, fun θ₀ hθ₀ U hU hθ₀U H hHc hHorth => ?_⟩
  obtain ⟨V, hV, W, hW, Ψ, hΨ, hVW⟩ := hmain θ₀ hθ₀ U hU hθ₀U H hHc hHorth
  obtain ⟨V₀, hV₀V, hV₀o, hθ₀V₀⟩ := mem_nhds_iff.1 (Filter.inter_mem hV (hU.mem_nhds hθ₀U))
  refine ⟨V₀, hV₀o, hθ₀V₀, fun θ hθ => (hV₀V hθ).2, W, hW,
    fun v w => fderiv ℝ Ψ w (Pi.single v 1), fun v => ?_, fun θ hθ => ⟨(hVW θ (hV₀V hθ).1).1, ?_⟩⟩
  · exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single v 1)).continuous.comp_continuousOn
      (hΨ.continuousOn_fderiv_of_isOpen hW le_rfl))
  · exact Graph.gradient_eq_sum_zeta_of_eq_comp (fun v : UpperHidden d => v.1) _ hW hΨ
      (Filter.mem_of_superset (hV₀o.mem_nhds hθ) fun θ' h => (hV₀V h).1)
      fun θ' h => hVW θ' h

end layered

end ConservationLaws
