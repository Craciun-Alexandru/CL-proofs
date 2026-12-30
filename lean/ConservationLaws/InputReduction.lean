/-
Reduction of the input dimension to two: Proposition `app-prop:input`
(sections/appendix/d-monomial.tex).

Paper: if `K = D - S` holds for the architecture `(2, d_1, …, d_{h-1}, 1)`, then it holds for
`(d_0, d_1, …, d_{h-1}, 1)` with `d_0 ≥ 2`. The proof restricts the network to two of its
inputs: for an input `x` supported on two coordinates the field `X_x` is the field of the
network with these two inputs, extended by zeros (`app-eq:pairs`), and the kernels of the
differentials of the balances of these sub-networks span the kernel for the whole network
(`app-eq:sumpairs`).

Here the first part is proved on an arbitrary graph, for a sub-network which forgets some
inputs (`Graph.map_ext_lieEval_le`), and the second part for a family of such sub-networks
which share one input (`Graph.orth_zeta_le_lieEval`). Only the pairs of inputs `(1, j)` are
used, not all pairs `(i, j)`.
-/
import ConservationLaws.Scaling
import ConservationLaws.Generic
import ConservationLaws.DagRank
import ConservationLaws.Layered

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace ConservationLaws

open scoped Classical RealInnerProductSpace Gradient Topology ContDiff
open Finset Module

namespace Graph

variable {V V' : Type*} [Fintype V] [Fintype V'] {G : Graph V} {G' : Graph V'}

theorem weight_sub (ξ ζ : G.Param) (a v : V) :
    weight (ξ - ζ) a v = weight ξ a v - weight ζ a v := by
  rw [← weightL_apply, map_sub, weightL_apply, weightL_apply]

/-! ### Extension by zero and restriction -/

/-- The weights of the extension by zero of a parameter of a sub-network. -/
noncomputable def extW (ι : V' → V) (η : G'.Param) (a v : V) : ℝ :=
  ∑ a', ∑ v', if ι a' = a ∧ ι v' = v then weight η a' v' else 0

/-- Extension by zero of a parameter of a sub-network. -/
noncomputable def ext (ι : V' → V) (η : G'.Param) : G.Param :=
  paramOf (extW ι η) (fun _ => 0)

theorem extW_apply {ι : V' → V} (hι : Function.Injective ι) (η : G'.Param) (a' v' : V') :
    extW ι η (ι a') (ι v') = weight η a' v' := by
  unfold extW
  rw [Finset.sum_eq_single a', Finset.sum_eq_single v']
  · simp
  · intro b _ hb; simp [hι.eq_iff, hb]
  · simp
  · intro b _ hb; simp [hι.eq_iff, hb]
  · simp

theorem extW_of_notMem_left {ι : V' → V} (η : G'.Param) {a : V} (ha : a ∉ Set.range ι) (v : V) :
    extW ι η a v = 0 := by
  unfold extW
  refine Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun v' _ => ?_
  rw [if_neg]
  rintro ⟨h, -⟩
  exact ha ⟨a', h⟩

theorem extW_of_notMem_right {ι : V' → V} (η : G'.Param) (a : V) {v : V}
    (hv : v ∉ Set.range ι) : extW ι η a v = 0 := by
  unfold extW
  refine Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun v' _ => ?_
  rw [if_neg]
  rintro ⟨-, h⟩
  exact hv ⟨v', h⟩

theorem weight_ext {ι : V' → V} (hι : Function.Injective ι)
    (hadj : ∀ a v, G'.adj a v ↔ G.adj (ι a) (ι v)) (η : G'.Param) (a' v' : V') :
    weight (ext (G := G) ι η) (ι a') (ι v') = weight η a' v' := by
  rw [ext, weight_paramOf, extW_apply hι]
  by_cases h : G'.adj a' v'
  · simp [(hadj a' v').mp h]
  · simp [fun h' => h ((hadj a' v').mpr h'), weight_of_not_adj η h]

theorem weight_ext_of_notMem_left {ι : V' → V} (η : G'.Param) {a : V} (ha : a ∉ Set.range ι)
    (v : V) : weight (ext (G := G) ι η) a v = 0 := by
  rw [ext, weight_paramOf, extW_of_notMem_left η ha]; simp

theorem weight_ext_of_notMem_right {ι : V' → V} (η : G'.Param) (a : V) {v : V}
    (hv : v ∉ Set.range ι) : weight (ext (G := G) ι η) a v = 0 := by
  rw [ext, weight_paramOf, extW_of_notMem_right η a hv]; simp

theorem bias_ext (ι : V' → V) (η : G'.Param) (v : V) : bias (ext (G := G) ι η) v = 0 := by
  rw [ext, bias_paramOf]; simp

theorem bias_restr (ι : V' → V) (θ : G.Param) (v : V') : bias (restr (G' := G') ι θ) v = 0 := by
  rw [restr, bias_paramOf]; simp

/-- Extension by zero as a continuous linear map. -/
noncomputable def extL (ι : V' → V) : G'.Param →L[ℝ] G.Param :=
  LinearMap.toContinuousLinearMap
    { toFun := ext ι
      map_add' := fun η ξ => ext_weight_bias (fun a v => by
        simp only [ext, weight_paramOf, weight_add, extW]
        split_ifs
        · rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a' _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v' _ => ?_
          split_ifs <;> simp
        · simp) (fun v => by simp [bias_ext])
      map_smul' := fun c η => ext_weight_bias (fun a v => by
        simp only [ext, weight_paramOf, weight_smul, extW, RingHom.id_apply]
        split_ifs
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a' _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v' _ => ?_
          split_ifs <;> simp
        · simp) (fun v => by simp [bias_ext]) }

@[simp] theorem extL_apply (ι : V' → V) (η : G'.Param) : extL (G := G) ι η = ext ι η := rfl

/-- Restriction to a sub-network as a continuous linear map. -/
noncomputable def restrL (ι : V' → V) : G.Param →L[ℝ] G'.Param :=
  LinearMap.toContinuousLinearMap
    { toFun := restr ι
      map_add' := fun η ξ => ext_weight_bias (fun a v => by
        simp only [restr, weight_paramOf, weight_add]
        split_ifs <;> simp) (fun v => by simp [bias_restr])
      map_smul' := fun c η => ext_weight_bias (fun a v => by
        simp only [restr, weight_paramOf, weight_smul, RingHom.id_apply]
        split_ifs <;> simp) (fun v => by simp [bias_restr]) }

@[simp] theorem restrL_apply (ι : V' → V) (θ : G.Param) : restrL (G' := G') ι θ = restr ι θ :=
  rfl

theorem restr_ext {ι : V' → V} (hι : Function.Injective ι)
    (hadj : ∀ a v, G'.adj a v ↔ G.adj (ι a) (ι v)) (hnb' : ∀ v, ¬ G'.biased v) (η : G'.Param) :
    restr ι (ext (G := G) ι η) = η :=
  ext_weight_bias (fun a v => by rw [weight_restr hadj, weight_ext hι hadj])
    (fun v => by rw [bias_restr, bias_of_not_biased _ (hnb' v)])

/-- Extension by zero and restriction are adjoint. -/
theorem inner_ext {ι : V' → V} (hι : Function.Injective ι)
    (hadj : ∀ a v, G'.adj a v ↔ G.adj (ι a) (ι v)) (η : G'.Param) (ξ : G.Param) :
    ⟪ext (G := G) ι η, ξ⟫ = ⟪η, restr ι ξ⟫ := by
  rw [inner_eq, inner_eq]
  have hb1 : ∑ v, bias (ext (G := G) ι η) v * bias ξ v = 0 :=
    Finset.sum_eq_zero fun v _ => by rw [bias_ext, zero_mul]
  have hb2 : ∑ v, bias η v * bias (restr (G' := G') ι ξ) v = 0 :=
    Finset.sum_eq_zero fun v _ => by rw [bias_restr, mul_zero]
  rw [hb1, hb2]
  congr 1
  symm
  refine Fintype.sum_of_injective ι hι _ _ (fun a ha => ?_) (fun a' => ?_)
  · exact Finset.sum_eq_zero fun v _ => by rw [weight_ext_of_notMem_left η ha, zero_mul]
  · refine Fintype.sum_of_injective ι hι _ _ (fun v hv => ?_) (fun v' => ?_)
    · rw [weight_ext_of_notMem_right η _ hv, zero_mul]
    · rw [weight_ext hι hadj, weight_restr hadj]

/-! ### A sub-network which forgets some inputs -/

section forget

variable {ι : V' → V}

/-- The input of `G` which extends an input of the sub-network by zero. -/
noncomputable def xext (hinp : ∀ v, G'.IsInput v ↔ G.IsInput (ι v)) (x' : G'.Input → ℝ) :
    G.Input → ℝ := fun a =>
  if h : ∃ a', ι a' = a.1 then x' ⟨h.choose, (hinp _).mpr (by rw [h.choose_spec]; exact a.2)⟩ else 0

theorem xext_apply (hι : Function.Injective ι) (hinp : ∀ v, G'.IsInput v ↔ G.IsInput (ι v))
    (x' : G'.Input → ℝ) (v : V') (hv : G'.IsInput v) :
    xext hinp x' ⟨ι v, (hinp v).mp hv⟩ = x' ⟨v, hv⟩ := by
  have h : ∃ a', ι a' = ι v := ⟨v, rfl⟩
  unfold xext
  rw [dif_pos h]
  congr 1
  exact Subtype.ext (hι h.choose_spec)

theorem act_of_notMem (hinp : ∀ v, G'.IsInput v ↔ G.IsInput (ι v))
    (hcov : ∀ v, ¬ G.IsInput v → v ∈ Set.range ι) (σ : ℝ → ℝ) (θ : G.Param)
    (x' : G'.Input → ℝ) {a : V} (ha : a ∉ Set.range ι) :
    G.act σ θ (xext hinp x') a = 0 := by
  have hin : G.IsInput a := by by_contra h; exact ha (hcov a h)
  rw [act_of_isInput _ _ _ hin]
  unfold xext
  rw [dif_neg]
  rintro ⟨a', h⟩
  exact ha ⟨a', h⟩

theorem pre_forget (hι : Function.Injective ι) (hadj : ∀ a v, G'.adj a v ↔ G.adj (ι a) (ι v))
    (hinp : ∀ v, G'.IsInput v ↔ G.IsInput (ι v)) (hcov : ∀ v, ¬ G.IsInput v → v ∈ Set.range ι)
    (hnb : ∀ v, ¬ G.biased v) (hnb' : ∀ v, ¬ G'.biased v) (σ : ℝ → ℝ) (θ : G.Param)
    (x' : G'.Input → ℝ) (v : V') :
    G.pre σ θ (xext hinp x') (ι v) = G'.pre σ (restr ι θ) x' v := by
  induction v using G'.acyclic.induction with
  | _ v ih =>
    rw [pre_eq, pre_eq, bias_of_not_biased _ (hnb _), bias_of_not_biased _ (hnb' _)]
    congr 1
    symm
    refine Fintype.sum_of_injective ι hι _ _ (fun a ha => ?_) (fun a => ?_)
    · rw [act_of_notMem hinp hcov σ θ x' ha, mul_zero]
    · rw [weight_restr hadj]
      by_cases h : G'.adj a v
      · congr 1
        by_cases ha : G'.IsInput a
        · rw [act_of_isInput _ _ _ ha, act_of_isInput _ _ _ ((hinp a).mp ha),
            xext_apply hι hinp]
        · rw [act_of_not_isInput _ _ _ ha,
            act_of_not_isInput _ _ _ (fun h' => ha ((hinp a).mpr h')), ih a h]
      · rw [weight_of_not_adj θ (fun h' => h ((hadj a v).mpr h')), zero_mul, zero_mul]

theorem act_forget (hι : Function.Injective ι) (hadj : ∀ a v, G'.adj a v ↔ G.adj (ι a) (ι v))
    (hinp : ∀ v, G'.IsInput v ↔ G.IsInput (ι v)) (hcov : ∀ v, ¬ G.IsInput v → v ∈ Set.range ι)
    (hnb : ∀ v, ¬ G.biased v) (hnb' : ∀ v, ¬ G'.biased v) (σ : ℝ → ℝ) (θ : G.Param)
    (x' : G'.Input → ℝ) (v : V') :
    G.act σ θ (xext hinp x') (ι v) = G'.act σ (restr ι θ) x' v := by
  by_cases hv : G'.IsInput v
  · rw [act_of_isInput _ _ _ hv, act_of_isInput _ _ _ ((hinp v).mp hv), xext_apply hι hinp]
  · rw [act_of_not_isInput _ _ _ hv, act_of_not_isInput _ _ _ (fun h' => hv ((hinp v).mpr h')),
      pre_forget hι hadj hinp hcov hnb hnb']

theorem back_forget (hι : Function.Injective ι) (hadj : ∀ a v, G'.adj a v ↔ G.adj (ι a) (ι v))
    (hinp : ∀ v, G'.IsInput v ↔ G.IsInput (ι v)) (hcov : ∀ v, ¬ G.IsInput v → v ∈ Set.range ι)
    (hnb : ∀ v, ¬ G.biased v) (hnb' : ∀ v, ¬ G'.biased v) (σ : ℝ → ℝ) (θ : G.Param)
    (x' : G'.Input → ℝ) (o' v : V') :
    G.back σ θ (xext hinp x') (ι o') (ι v) = G'.back σ (restr ι θ) x' o' v := by
  induction v using G'.wf_flip.induction with
  | _ v ih =>
    by_cases hv : v = o'
    · subst hv; simp
    · have hv' : ι v ≠ ι o' := fun h => hv (hι h)
      rw [back_eq _ _ _ hv, back_eq _ _ _ hv', pre_forget hι hadj hinp hcov hnb hnb']
      congr 1
      symm
      refine Fintype.sum_of_injective ι hι _ _ (fun t ht => ?_) (fun t => ?_)
      · have hin : G.IsInput t := by by_contra h; exact ht (hcov t h)
        rw [weight_of_not_adj θ (hin _), zero_mul]
      · rw [weight_restr hadj]
        by_cases h : G'.adj v t
        · rw [ih t h]
        · rw [weight_of_not_adj θ (fun h' => h ((hadj v t).mpr h')), zero_mul, zero_mul]

theorem isOutput_of_forget (hadj : ∀ a v, G'.adj a v ↔ G.adj (ι a) (ι v))
    (hcov : ∀ v, ¬ G.IsInput v → v ∈ Set.range ι) {o' : V'} (ho : G'.IsOutput o') :
    G.IsOutput (ι o') := by
  obtain ⟨⟨a, ha⟩, h2⟩ := ho
  refine ⟨⟨ι a, (hadj a o').mp ha⟩, fun t ht => ?_⟩
  obtain ⟨t', rfl⟩ := hcov t (G.not_isInput_of_adj ht)
  exact h2 t' ((hadj o' t').mpr ht)

theorem isHidden_forget_iff (hadj : ∀ a v, G'.adj a v ↔ G.adj (ι a) (ι v))
    (hinp : ∀ v, G'.IsInput v ↔ G.IsInput (ι v)) (hcov : ∀ v, ¬ G.IsInput v → v ∈ Set.range ι)
    (v' : V') : G'.IsHidden v' ↔ G.IsHidden (ι v') := by
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨t, ht⟩⟩
    exact ⟨⟨ι a, (hadj a v').mp ha⟩, ⟨ι t, (hadj v' t).mp ht⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨t, ht⟩⟩
    have h1 : ¬ G'.IsInput v' := fun h => (hinp v').mp h a ha
    obtain ⟨t', rfl⟩ := hcov t (G.not_isInput_of_adj ht)
    refine ⟨?_, ⟨t', (hadj v' t').mpr ht⟩⟩
    by_contra hne
    exact h1 fun a' ha' => hne ⟨a', ha'⟩

/-- **Equation `app-eq:pairs`, for the generators.** For an input which vanishes on the
forgotten inputs, the gradient field of the network is the gradient field of the sub-network,
evaluated at the restricted parameter and extended by zero. -/
theorem field_forget (hι : Function.Injective ι) (hadj : ∀ a v, G'.adj a v ↔ G.adj (ι a) (ι v))
    (hinp : ∀ v, G'.IsInput v ↔ G.IsInput (ι v)) (hcov : ∀ v, ¬ G.IsInput v → v ∈ Set.range ι)
    (hnb : ∀ v, ¬ G.biased v) (hnb' : ∀ v, ¬ G'.biased v) {σ : ℝ → ℝ}
    (hσ : Differentiable ℝ σ) (θ : G.Param) (x' : G'.Input → ℝ) (o' : G'.Output) :
    (G.family σ ∅).field θ (xext hinp x') ⟨ι o'.1, isOutput_of_forget hadj hcov o'.2⟩
      = ext ι ((G'.family σ ∅).field (restr ι θ) x' o') := by
  refine ext_weight_bias (fun a v => ?_) (fun v => ?_)
  · rw [weight_field hσ]
    by_cases ha : a ∈ Set.range ι
    · obtain ⟨a', rfl⟩ := ha
      by_cases hav : G.adj (ι a') v
      · obtain ⟨v', rfl⟩ := hcov v (G.not_isInput_of_adj hav)
        rw [weight_ext hι hadj, weight_field hσ, if_pos hav, if_pos ((hadj a' v').mpr hav),
          back_forget hι hadj hinp hcov hnb hnb', act_forget hι hadj hinp hcov hnb hnb']
      · rw [if_neg hav, weight_of_not_adj _ hav]
    · rw [weight_ext_of_notMem_left _ ha, act_of_notMem hinp hcov σ θ x' ha]
      simp
  · rw [bias_of_not_biased _ (hnb v), bias_of_not_biased _ (hnb v)]

/-- **Equation `app-eq:pairs`.** The Lie algebra of the sub-network at the restricted parameter,
extended by zero, is contained in the Lie algebra of the network. -/
theorem map_ext_lieEval_le (hι : Function.Injective ι)
    (hadj : ∀ a v, G'.adj a v ↔ G.adj (ι a) (ι v))
    (hinp : ∀ v, G'.IsInput v ↔ G.IsInput (ι v)) (hcov : ∀ v, ¬ G.IsInput v → v ∈ Set.range ι)
    (hnb : ∀ v, ¬ G.biased v) (hnb' : ∀ v, ¬ G'.biased v) {σ : ℝ → ℝ}
    (hσ : AnalyticOnNhd ℝ σ Set.univ) (θ : G.Param) :
    (lieEval (G'.family σ ∅).gens (restr ι θ)).map (extL (G := G) (G' := G') ι).toLinearMap
      ≤ lieEval (G.family σ ∅).gens θ := by
  have hσd : Differentiable ℝ σ := fun z => (hσ z (Set.mem_univ z)).differentiableAt
  set B : (G'.Input → ℝ) × G'.Output → G.Param → G.Param :=
    fun k θ => extL ι ((G'.family σ ∅).gens k (restrL ι θ)) with hB
  have hBgen : ∀ k, B k = (G.family σ ∅).gens
      (xext hinp k.1, ⟨ι k.2.1, isOutput_of_forget hadj hcov k.2.2⟩) := by
    intro k
    funext θ
    simp only [hB, Family.gens, extL_apply, restrL_apply]
    exact (field_forget hι hadj hinp hcov hnb hnb' hσd θ k.1 k.2).symm
  have hsm' : ∀ k, ContDiff ℝ ∞ ((G'.family σ ∅).gens k) :=
    fun k => G'.contDiff_field hσ k.1 k.2
  have hsm : ∀ k, ContDiff ℝ ∞ (B k) := fun k => by
    rw [hBgen]; exact G.contDiff_field hσ _ _
  set c : G.Param := θ - ext ι (restr (G' := G') ι θ) with hc
  have hrc : restr (G' := G') ι c = 0 := by
    have e2 := (restrL (G' := G') ι).map_sub θ (ext ι (restr (G' := G') ι θ))
    simp only [restrL_apply] at e2
    rw [hc, e2, restr_ext hι hadj hnb', sub_self]
  have h := map_lieEval_of_related (extL (G := G) (G' := G') ι) c
    (B := (G'.family σ ∅).gens) (B' := B) hsm' hsm (fun k p => by
      simp only [hB, extL_apply, restrL_apply]
      have : restr (G' := G') ι (ext ι p + c) = p := by
        have e := (restrL (G' := G') ι).map_add (ext ι p) c
        simp only [restrL_apply] at e
        rw [e, hrc, restr_ext hι hadj hnb', add_zero]
      rw [this]) (restr ι θ)
  rw [h]
  have hθ : extL (G := G) (G' := G') ι (restr ι θ) + c = θ := by
    rw [extL_apply, hc]; abel
  rw [hθ]
  exact lieEval_mono (fun k => by rw [hBgen]; exact LieSpan.gen _) θ

end forget

/-! ### The orthogonal complement of the vectors `ζ_v` -/

section orth

theorem inner_zeta (hnb : ∀ v, ¬ G.biased v) (p q r : ℝ) (v : V) (θ η : G.Param) :
    ⟪zeta p q r v θ, η⟫ = p * ∑ a, weight θ a v * weight η a v
      - r * ∑ t, weight θ v t * weight η v t := by
  rw [inner_eq]
  have hb : ∑ u, bias (zeta p q r v θ) u * bias η u = 0 :=
    Finset.sum_eq_zero fun u _ => by rw [bias_of_not_biased η (hnb u), mul_zero]
  rw [hb, add_zero]
  have h1 : ∀ a ∈ (Finset.univ : Finset V), ∑ t, weight (zeta p q r v θ) a t * weight η a t
      = p * (weight θ a v * weight η a v)
        + (if a = v then -(r * ∑ t, weight θ v t * weight η v t) else 0) := by
    intro a _
    have h2 : ∀ t ∈ (Finset.univ : Finset V), weight (zeta p q r v θ) a t * weight η a t
        = (if t = v then p * (weight θ a v * weight η a v) else 0)
          + (if a = v then -(r * (weight θ v t * weight η v t)) else 0) := by
      intro t _
      rw [weight_zeta]
      by_cases h : t = v <;> by_cases h' : a = v
      · subst h; subst h'; simp; ring
      · subst h; simp [h']; ring
      · subst h'; simp [h]; ring
      · simp [h, h']
    rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ v]
    simp only [Finset.mem_univ, if_true]
    congr 1
    by_cases h' : a = v
    · simp only [h', if_true]
      rw [Finset.sum_neg_distrib, Finset.mul_sum]
    · simp [h']
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ v,
    ← Finset.mul_sum]
  simp only [Finset.mem_univ, if_true]
  ring

/-- At a parameter at which `K = D - S` and the vectors `ζ_v` are independent, the evaluation
of the Lie algebra is the orthogonal complement of the `ζ_v`. -/
theorem mem_lieEval_of_orth {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) {p r : ℝ}
    (hH : PropertyH σ p 0 r) {θ : G.Param}
    (hnd : ∀ v, G.IsHidden v → ∃ a, G.adj a v ∧ p * weight θ a v ≠ 0)
    (hrank : finrank ℝ G.Param ≤ (G.family σ ∅).lieRank θ + Fintype.card G.Hidden)
    {η : G.Param} (hη : ∀ v : G.Hidden, ⟪zeta p 0 r v.1 θ, η⟫ = 0) :
    η ∈ (G.family σ ∅).lieEval θ := by
  have hK : ∀ z, z ∉ (∅ : Set ℝ) → DifferentiableAt ℝ σ z :=
    fun z _ => (hσ z (Set.mem_univ z)).differentiableAt
  set W : Submodule ℝ G.Param :=
    Submodule.span ℝ (Set.range fun v : G.Hidden => zeta p 0 r v.1 θ) with hW
  have hli := linearIndependent_zeta p 0 r θ (fun v hv => Or.inl (hnd v hv))
  have hle : (G.family σ ∅).lieEval θ ≤ Wᗮ := by
    refine Family.lieEval_le_orthogonal (fun w hw Y hY => ?_)
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨v, rfl⟩ := hw
      have := hY.inner_gradient_eq_zero (fun x o => G.contDiff_field hσ x o) isOpen_univ
        (H := Lambda p 0 r v.1) (contDiff_Lambda p 0 r v.1).contDiffOn
        (fun θ _ x o => by
          rw [gradient_Lambda]
          exact inner_zeta_field hH hK v.2 (Or.inr rfl) (fun _ _ => Set.notMem_empty _) o)
        θ (Set.mem_univ θ)
      rwa [gradient_Lambda] at this
    | zero => exact inner_zero_left _
    | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
    | smul c a _ ha => rw [inner_smul_left, ha, mul_zero]
  have hfin : finrank ℝ W = Fintype.card G.Hidden := finrank_span_eq_card hli
  have h2 := W.finrank_add_finrank_orthogonal
  have heq : (G.family σ ∅).lieEval θ = Wᗮ :=
    Submodule.eq_of_le_of_finrank_le hle (by unfold Family.lieRank at hrank; omega)
  rw [heq, Submodule.mem_orthogonal]
  intro u hu
  induction hu using Submodule.span_induction with
  | mem w hw => obtain ⟨v, rfl⟩ := hw; exact hη v
  | zero => exact inner_zero_left _
  | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
  | smul c a _ ha => rw [inner_smul_left, ha, mul_zero]

/-- Conversely, if the orthogonal complement of the `ζ_v` is contained in the evaluation of the
Lie algebra, then `K ≥ D - S`. -/
theorem le_lieRank_of_orth {σ : ℝ → ℝ} {p r : ℝ} {θ : G.Param}
    (h : ∀ ξ : G.Param, (∀ v : G.Hidden, ⟪zeta p 0 r v.1 θ, ξ⟫ = 0) →
      ξ ∈ (G.family σ ∅).lieEval θ) :
    finrank ℝ G.Param ≤ (G.family σ ∅).lieRank θ + Fintype.card G.Hidden := by
  set W : Submodule ℝ G.Param :=
    Submodule.span ℝ (Set.range fun v : G.Hidden => zeta p 0 r v.1 θ) with hW
  have hle : Wᗮ ≤ (G.family σ ∅).lieEval θ := fun ξ hξ =>
    h ξ fun v => (Submodule.mem_orthogonal _ _).mp hξ _ (Submodule.subset_span ⟨v, rfl⟩)
  have h1 := Submodule.finrank_mono hle
  have h2 := W.finrank_add_finrank_orthogonal
  have h3 : finrank ℝ W ≤ Fintype.card G.Hidden := by
    exact finrank_range_le_card (R := ℝ) (fun v : G.Hidden => zeta p 0 r v.1 θ)
  unfold Family.lieRank
  omega

end orth

/-! ### Sub-networks which share one input: equation `app-eq:sumpairs` -/

section pairs

variable {ι : V' → V}

theorem ext_restr_of_supp (hι : Function.Injective ι)
    (hadj : ∀ a v, G'.adj a v ↔ G.adj (ι a) (ι v))
    (hcov : ∀ v, ¬ G.IsInput v → v ∈ Set.range ι) (hnb : ∀ v, ¬ G.biased v) {ρ : G.Param}
    (hsupp : ∀ a v, a ∉ Set.range ι → weight ρ a v = 0) :
    ext ι (restr (G' := G') ι ρ) = ρ := by
  refine ext_weight_bias (fun a v => ?_) (fun v => ?_)
  · by_cases ha : a ∈ Set.range ι
    · obtain ⟨a', rfl⟩ := ha
      by_cases hv : v ∈ Set.range ι
      · obtain ⟨v', rfl⟩ := hv
        rw [weight_ext hι hadj, weight_restr hadj]
      · have hin : G.IsInput v := by by_contra h; exact hv (hcov v h)
        rw [weight_of_not_adj _ (hin _), weight_of_not_adj _ (hin _)]
    · rw [weight_ext_of_notMem_left _ ha, hsupp a v ha]
  · rw [bias_of_not_biased _ (hnb v), bias_of_not_biased _ (hnb v)]

theorem zeta_restr (hι : Function.Injective ι) (hadj : ∀ a v, G'.adj a v ↔ G.adj (ι a) (ι v))
    (hnb' : ∀ v, ¬ G'.biased v) (p q r : ℝ) (v' : V') (θ : G.Param) :
    zeta p q r v' (restr (G' := G') ι θ) = restr ι (zeta p q r (ι v') θ) := by
  refine ext_weight_bias (fun a t => ?_) (fun v => ?_)
  · rw [weight_restr hadj, weight_zeta, weight_zeta, weight_restr hadj]
    simp only [hι.eq_iff]
  · rw [bias_of_not_biased _ (hnb' v), bias_of_not_biased _ (hnb' v)]

/-- A vector which is supported on a sub-network of rank `D' - S'` and which is orthogonal to
the `ζ_v` lies in the evaluation of the Lie algebra. -/
theorem mem_lieEval_of_supp (hι : Function.Injective ι)
    (hadj : ∀ a v, G'.adj a v ↔ G.adj (ι a) (ι v))
    (hinp : ∀ v, G'.IsInput v ↔ G.IsInput (ι v)) (hcov : ∀ v, ¬ G.IsInput v → v ∈ Set.range ι)
    (hnb : ∀ v, ¬ G.biased v) (hnb' : ∀ v, ¬ G'.biased v) {σ : ℝ → ℝ}
    (hσ : AnalyticOnNhd ℝ σ Set.univ) {p r : ℝ} (hH : PropertyH σ p 0 r) (hp : p ≠ 0)
    {θ : G.Param} (hθ : ∀ a v, G.adj a v → weight θ a v ≠ 0)
    (hrank : finrank ℝ G'.Param
      ≤ (G'.family σ ∅).lieRank (restr ι θ) + Fintype.card G'.Hidden)
    {ρ : G.Param} (hsupp : ∀ a v, a ∉ Set.range ι → weight ρ a v = 0)
    (horth : ∀ v : G.Hidden, ⟪zeta p 0 r v.1 θ, ρ⟫ = 0) :
    ρ ∈ (G.family σ ∅).lieEval θ := by
  have h1 : restr (G' := G') ι ρ ∈ (G'.family σ ∅).lieEval (restr ι θ) := by
    refine mem_lieEval_of_orth hσ hH (fun v hv => ?_) hrank (fun v' => ?_)
    · obtain ⟨a, ha⟩ := hv.1
      refine ⟨a, ha, mul_ne_zero hp ?_⟩
      rw [weight_restr hadj]
      exact hθ _ _ ((hadj a v).mp ha)
    · rw [zeta_restr hι hadj hnb', real_inner_comm, ← inner_ext hι hadj,
        ext_restr_of_supp hι hadj hcov hnb hsupp, real_inner_comm]
      exact horth ⟨ι v'.1, (isHidden_forget_iff hadj hinp hcov v'.1).mp v'.2⟩
  rw [Family.lieEval_eq] at h1 ⊢
  have h2 := map_ext_lieEval_le hι hadj hinp hcov hnb hnb' hσ θ
  have h3 : ext ι (restr (G' := G') ι ρ) ∈ lieEval (G.family σ ∅).gens θ :=
    h2 (Submodule.mem_map.mpr ⟨_, h1, rfl⟩)
  rwa [ext_restr_of_supp hι hadj hcov hnb hsupp] at h3

/-- The correction of `ξ` in the column of the input `b`: it has the entries of `ξ` on the
edges out of `b`, and entries on the edges out of the input `i₀` which make it orthogonal to
the `ζ_v`. -/
noncomputable def corr (θ ξ : G.Param) (i₀ b : V) : G.Param :=
  paramOf (fun a v => if a = b then weight ξ b v
    else if a = i₀ then -(weight ξ b v * weight θ b v / weight θ i₀ v) else 0) (fun _ => 0)

theorem weight_corr (θ ξ : G.Param) (i₀ b a v : V) :
    weight (corr θ ξ i₀ b) a v = if a = b then weight ξ b v
      else if a = i₀ then -(weight ξ b v * weight θ b v / weight θ i₀ v) else 0 := by
  rw [corr, weight_paramOf]
  by_cases hav : G.adj a v
  · rw [if_pos hav]
  · rw [if_neg hav]
    by_cases hb : a = b
    · subst hb; simp [weight_of_not_adj ξ hav]
    · by_cases hi : a = i₀
      · subst hi; simp [hb, weight_of_not_adj θ hav]
      · simp [hb, hi]

theorem inner_zeta_corr (hnb : ∀ v, ¬ G.biased v) (p r : ℝ) (θ ξ : G.Param) {i₀ b : V}
    (hi₀ : G.IsInput i₀) (hb : G.IsInput b) (hbi : b ≠ i₀)
    (hfull : ∀ v, G.adj b v → G.adj i₀ v) (hθ : ∀ a v, G.adj a v → weight θ a v ≠ 0)
    {v : V} (hv : G.IsHidden v) : ⟪zeta p 0 r v θ, corr θ ξ i₀ b⟫ = 0 := by
  obtain ⟨a₀, ha₀⟩ := hv.1
  have hvb : v ≠ b := fun h => hb a₀ (h ▸ ha₀)
  have hvi : v ≠ i₀ := fun h => hi₀ a₀ (h ▸ ha₀)
  rw [inner_zeta hnb]
  have h2 : ∑ t, weight θ v t * weight (corr θ ξ i₀ b) v t = 0 :=
    Finset.sum_eq_zero fun t _ => by rw [weight_corr, if_neg hvb, if_neg hvi, mul_zero]
  have h1 : ∀ a ∈ (Finset.univ : Finset V), weight θ a v * weight (corr θ ξ i₀ b) a v
      = (if a = b then weight θ b v * weight ξ b v else 0)
        + (if a = i₀ then weight θ i₀ v * -(weight ξ b v * weight θ b v / weight θ i₀ v)
            else 0) := by
    intro a _
    rw [weight_corr]
    by_cases h : a = b
    · subst h; simp [hbi]
    · by_cases h' : a = i₀
      · subst h'; simp [h]
      · simp [h, h']
  rw [h2, Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ b,
    Finset.sum_ite_eq' Finset.univ i₀]
  simp only [Finset.mem_univ, if_true]
  by_cases hadj : G.adj i₀ v
  · have := hθ _ _ hadj
    field_simp
    ring
  · rw [weight_of_not_adj θ hadj, weight_of_not_adj θ (fun h => hadj (hfull v h))]
    simp

/-- **Equation `app-eq:sumpairs`.** Let the sub-networks `ι j` of `G` share the input `i₀`,
and let every other input of `G` be the input `ι j p₁` of exactly one of them. If `K = D' - S'`
holds for all the sub-networks at the restrictions of `θ`, and no weight of `θ` vanishes, then
the orthogonal complement of the `ζ_v(θ)` is contained in the evaluation of the Lie algebra of
`G` at `θ`. -/
theorem mem_lieEval_of_pairs {J : Type*} [Fintype J] (ι : J → V' → V)
    (hι : ∀ j, Function.Injective (ι j))
    (hadj : ∀ j a v, G'.adj a v ↔ G.adj (ι j a) (ι j v))
    (hinp : ∀ j v, G'.IsInput v ↔ G.IsInput (ι j v))
    (hcov : ∀ j v, ¬ G.IsInput v → v ∈ Set.range (ι j))
    (hnb : ∀ v, ¬ G.biased v) (hnb' : ∀ v, ¬ G'.biased v)
    {p₀ p₁ : V'} (hp₀ : G'.IsInput p₀) (hp₁ : G'.IsInput p₁) (hne : p₀ ≠ p₁) {i₀ : V}
    (hi₀ : ∀ j, ι j p₀ = i₀) (hinj : Function.Injective fun j => ι j p₁)
    (hall : ∀ a, G.IsInput a → a = i₀ ∨ ∃ j, a = ι j p₁)
    (hfull : ∀ a v, G.IsInput a → G.adj a v → G.adj i₀ v) (j₀ : J)
    {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) {p r : ℝ} (hH : PropertyH σ p 0 r)
    (hp : p ≠ 0) {θ : G.Param} (hθ : ∀ a v, G.adj a v → weight θ a v ≠ 0)
    (hrank : ∀ j, finrank ℝ G'.Param
      ≤ (G'.family σ ∅).lieRank (restr (ι j) θ) + Fintype.card G'.Hidden)
    {ξ : G.Param} (hξ : ∀ v : G.Hidden, ⟪zeta p 0 r v.1 θ, ξ⟫ = 0) :
    ξ ∈ (G.family σ ∅).lieEval θ := by
  have hi₀in : G.IsInput i₀ := by rw [← hi₀ j₀]; exact (hinp j₀ p₀).mp hp₀
  have hbin : ∀ j, G.IsInput (ι j p₁) := fun j => (hinp j p₁).mp hp₁
  have hbi : ∀ j, ι j p₁ ≠ i₀ := fun j h => hne ((hι j) ((hi₀ j).trans h.symm))
  have hcorr_orth : ∀ j (v : G.Hidden), ⟪zeta p 0 r v.1 θ, corr θ ξ i₀ (ι j p₁)⟫ = 0 :=
    fun j v => inner_zeta_corr hnb p r θ ξ hi₀in (hbin j) (hbi j)
      (fun t ht => hfull _ t (hbin j) ht) hθ v.2
  have hcorr : ∀ j, corr θ ξ i₀ (ι j p₁) ∈ (G.family σ ∅).lieEval θ := by
    intro j
    refine mem_lieEval_of_supp (hι j) (hadj j) (hinp j) (hcov j) hnb hnb' hσ hH hp hθ
      (hrank j) (fun a v ha => ?_) (hcorr_orth j)
    rw [weight_corr, if_neg (fun h => ha ⟨p₁, h.symm⟩),
      if_neg (fun h => ha ⟨p₀, (hi₀ j).trans h.symm⟩)]
  set S : G.Param := ∑ j ∈ Finset.univ.erase j₀, corr θ ξ i₀ (ι j p₁) with hS
  have hρ : ξ - S ∈ (G.family σ ∅).lieEval θ := by
    refine mem_lieEval_of_supp (hι j₀) (hadj j₀) (hinp j₀) (hcov j₀) hnb hnb' hσ hH hp hθ
      (hrank j₀) (fun a v ha => ?_) (fun v => ?_)
    · have hain : G.IsInput a := by by_contra h; exact ha (hcov j₀ a h)
      have hai : a ≠ i₀ := fun h => ha ⟨p₀, (hi₀ j₀).trans h.symm⟩
      obtain ⟨j, rfl⟩ := (hall a hain).resolve_left hai
      have hj : j ≠ j₀ := fun h => ha ⟨p₁, by rw [h]⟩
      rw [weight_sub, hS, weight_sum]
      have h1 : ∀ j' ∈ Finset.univ.erase j₀, weight (corr θ ξ i₀ (ι j' p₁)) (ι j p₁) v
          = if j' = j then weight ξ (ι j p₁) v else 0 := by
        intro j' _
        rw [weight_corr]
        by_cases h : j' = j
        · subst h; simp
        · rw [if_neg (fun h' => h (hinj h').symm), if_neg hai, if_neg h]
      rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq' (Finset.univ.erase j₀) j]
      simp [hj]
    · rw [inner_sub_right, hξ v, hS, inner_sum,
        Finset.sum_eq_zero fun j _ => hcorr_orth j v, sub_zero]
  have : ξ = (ξ - S) + S := by abel
  rw [this]
  exact Submodule.add_mem _ hρ (Submodule.sum_mem _ fun j _ => hcorr j)

/-- **Proposition `app-prop:input`, on a graph.** In the situation of `mem_lieEval_of_pairs`:
if `K = D' - S'` holds at some parameter of the sub-network `G'`, then `K = D - S` holds at
some parameter of `G`. -/
theorem exists_le_lieRank_of_pairs {J : Type*} [Fintype J] (ι : J → V' → V)
    (hι : ∀ j, Function.Injective (ι j))
    (hadj : ∀ j a v, G'.adj a v ↔ G.adj (ι j a) (ι j v))
    (hinp : ∀ j v, G'.IsInput v ↔ G.IsInput (ι j v))
    (hcov : ∀ j v, ¬ G.IsInput v → v ∈ Set.range (ι j))
    (hnb : ∀ v, ¬ G.biased v) (hnb' : ∀ v, ¬ G'.biased v)
    {p₀ p₁ : V'} (hp₀ : G'.IsInput p₀) (hp₁ : G'.IsInput p₁) (hne : p₀ ≠ p₁) {i₀ : V}
    (hi₀ : ∀ j, ι j p₀ = i₀) (hinj : Function.Injective fun j => ι j p₁)
    (hall : ∀ a, G.IsInput a → a = i₀ ∨ ∃ j, a = ι j p₁)
    (hfull : ∀ a v, G.IsInput a → G.adj a v → G.adj i₀ v) (j₀ : J)
    {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) {p r : ℝ} (hH : PropertyH σ p 0 r)
    (hp : p ≠ 0) (θ' : G'.Param)
    (hθ' : finrank ℝ G'.Param ≤ (G'.family σ ∅).lieRank θ' + Fintype.card G'.Hidden) :
    ∃ θ : G.Param,
      finrank ℝ G.Param ≤ (G.family σ ∅).lieRank θ + Fintype.card G.Hidden := by
  obtain ⟨g, hg, hg0, hgle⟩ := G'.exists_analytic_le_lieRank hσ θ'
  have hopen : ∀ j, IsOpen {θ : G.Param | g (restrL (G' := G') (ι j) θ) ≠ 0} := fun j =>
    isOpen_ne_fun (hg.continuous.comp (restrL (G' := G') (ι j)).continuous) continuous_const
  have hdense : ∀ j, Dense {θ : G.Param | g (restrL (G' := G') (ι j) θ) ≠ 0} := by
    intro j
    have ha : AnalyticOnNhd ℝ (fun θ : G.Param => g (restrL (G' := G') (ι j) θ)) Set.univ :=
      fun θ _ => (hg _ (Set.mem_univ _)).comp ((restrL (G' := G') (ι j)).analyticAt θ)
    refine Family.dense_ne_zero_of_analytic ha (θ₀ := ext (ι j) θ') ?_
    rw [restrL_apply, restr_ext (hι j) (hadj j) hnb']
    exact hg0
  have hd0 := dense_setOf_ne_zero (G := G) (κ := Empty) (fun j _ => j.elim)
    (fun j => j.elim) (fun j => j.elim)
  have hd1 : Dense (⋂ j, {θ : G.Param | g (restrL (G' := G') (ι j) θ) ≠ 0}) :=
    dense_iInter_of_isOpen hopen hdense
  obtain ⟨θ, hθ1, hθ0⟩ := (hd1.inter_of_isOpen_left hd0 (isOpen_iInter_of_finite hopen)).nonempty
  refine ⟨θ, le_lieRank_of_orth (p := p) (r := r) fun ξ hξ => ?_⟩
  refine mem_lieEval_of_pairs ι hι hadj hinp hcov hnb hnb' hp₀ hp₁ hne hi₀ hinj hall hfull j₀
    hσ hH hp (fun a v hav => weight_ne_zero_of_forall_ne_zero hθ0.1 hav) (fun j => ?_) hξ
  have := hgle _ (Set.mem_iInter.mp hθ1 j)
  rw [restrL_apply] at this
  omega

end pairs

end Graph

/-! ### The fully connected architectures -/

namespace layered

variable {h : ℕ}

theorem lv_ext {d : Fin (h + 1) → ℕ} {v w : LayeredVertex d} (h1 : v.1 = w.1)
    (h2 : v.2.val = w.2.val) : v = w := by
  obtain ⟨ℓ, k⟩ := v
  obtain ⟨ℓ', k'⟩ := w
  simp only at h1
  subst h1
  simp only at h2
  rw [Fin.ext h2]

theorem val_lt_two {d : Fin (h + 1) → ℕ} (v : LayeredVertex (Function.update d 0 2))
    (hv : v.1 = 0) : v.2.val < 2 := by
  obtain ⟨ℓ, k⟩ := v
  simp only at hv
  subst hv
  simpa using k.isLt

/-- The embedding of the architecture `(2, d_1, …, d_h)` into `(d_0, d_1, …, d_h)` which sends
the two inputs to the first input and to the input `j`. -/
def emb (d : Fin (h + 1) → ℕ) (j : Fin (d 0)) (v : LayeredVertex (Function.update d 0 2)) :
    LayeredVertex d :=
  if hℓ : v.1 = 0 then ⟨0, if v.2.val = 0 then ⟨0, j.pos⟩ else j⟩
  else ⟨v.1, ⟨v.2.val, lt_of_lt_of_eq v.2.isLt (Function.update_of_ne hℓ _ _)⟩⟩

theorem emb_fst (d : Fin (h + 1) → ℕ) (j : Fin (d 0))
    (v : LayeredVertex (Function.update d 0 2)) : (emb d j v).1 = v.1 := by
  by_cases hℓ : v.1 = 0
  · simp only [emb, dif_pos hℓ]; exact hℓ.symm
  · simp only [emb, dif_neg hℓ]

theorem emb_snd (d : Fin (h + 1) → ℕ) (j : Fin (d 0))
    (v : LayeredVertex (Function.update d 0 2)) :
    (emb d j v).2.val = if v.1 = 0 then (if v.2.val = 0 then 0 else j.val) else v.2.val := by
  by_cases hℓ : v.1 = 0
  · have e : emb d j v = ⟨0, if v.2.val = 0 then ⟨0, j.pos⟩ else j⟩ := by
      unfold emb; rw [dif_pos hℓ]
    rw [e, if_pos hℓ]
    show (if v.2.val = 0 then (⟨0, j.pos⟩ : Fin (d 0)) else j).val = _
    split_ifs <;> rfl
  · have e : emb d j v
        = ⟨v.1, ⟨v.2.val, lt_of_lt_of_eq v.2.isLt (Function.update_of_ne hℓ _ _)⟩⟩ := by
      unfold emb; rw [dif_neg hℓ]
    rw [e, if_neg hℓ]

/-- **Proposition `app-prop:input`** (reduction of the input dimension to two), for the
activation `σ(z) = z^r` without biases: if `K(θ') = D' - S'` holds at some parameter `θ'` of the
architecture `(2, d_1, …, d_h)`, then `K(θ) = D - S` holds at some parameter `θ` of the
architecture `(d_0, d_1, …, d_h)`, `d_0 ≥ 2`. (The inequality `K ≤ D - S` holds at every
parameter, `Graph.lieRank_add_card_hidden_le`.) -/
theorem exists_le_lieRank_of_two_inputs (d : Fin (h + 1) → ℕ) (hd : ∀ ℓ, 0 < d ℓ)
    (h2 : 2 ≤ d 0) {r : ℕ} (hr : r ≠ 0) (θ' : (layered (Function.update d 0 2) False).Param)
    (hθ' : finrank ℝ (layered (Function.update d 0 2) False).Param
      ≤ ((layered (Function.update d 0 2) False).family (fun z => z ^ r) ∅).lieRank θ'
        + Fintype.card (layered (Function.update d 0 2) False).Hidden) :
    ∃ θ : (layered d False).Param,
      finrank ℝ (layered d False).Param
        ≤ ((layered d False).family (fun z => z ^ r) ∅).lieRank θ
          + Fintype.card (layered d False).Hidden := by
  have hd' : ∀ ℓ, 0 < Function.update d 0 2 ℓ := by
    intro ℓ
    by_cases hℓ : ℓ = 0
    · subst hℓ; simp
    · rw [Function.update_of_ne hℓ]; exact hd ℓ
  set J : Type := {j : Fin (d 0) // j.val ≠ 0} with hJ
  have hinjE : ∀ j : J, Function.Injective (emb d j.1) := by
    intro j v w hvw
    have h1 : v.1 = w.1 := by
      have := congrArg (fun x : LayeredVertex d => x.1) hvw
      simpa [emb_fst] using this
    have h3 : (emb d j.1 v).2.val = (emb d j.1 w).2.val := by rw [hvw]
    rw [emb_snd, emb_snd] at h3
    refine lv_ext h1 ?_
    by_cases hv : v.1 = 0
    · have hw : w.1 = 0 := h1 ▸ hv
      have a1 := val_lt_two v hv
      have a2 := val_lt_two w hw
      have a3 := j.2
      simp only [hv, hw, if_true] at h3
      split_ifs at h3 <;> omega
    · have hw : ¬ w.1 = 0 := h1 ▸ hv
      simp only [hv, hw, if_false] at h3
      exact h3
  have hp0lt : 0 < Function.update d 0 2 0 := by simp
  have hp1lt : 1 < Function.update d 0 2 0 := by simp
  refine Graph.exists_le_lieRank_of_pairs (G := layered d False)
    (G' := layered (Function.update d 0 2) False) (J := J) (fun j => emb d j.1) hinjE
    (fun j a v => ?_) (fun j v => ?_) (fun j v hv => ?_) (withoutBiases d) (withoutBiases _)
    (p₀ := ⟨0, ⟨0, hp0lt⟩⟩) (p₁ := ⟨0, ⟨1, hp1lt⟩⟩) ?_ ?_ ?_ (i₀ := ⟨0, ⟨0, hd 0⟩⟩)
    (fun j => ?_) ?_ (fun a ha => ?_) (fun a v ha hav => ?_) ⟨⟨1, h2⟩, by simp⟩
    (fun z _ => analyticAt_id.pow r) (propertyH₀_monomial (n := r) hr) one_ne_zero θ' hθ'
  · show a.1.val + 1 = v.1.val ↔ (emb d j.1 a).1.val + 1 = (emb d j.1 v).1.val
    rw [emb_fst, emb_fst]
  · rw [isInput_iff hd', isInput_iff hd, emb_fst]
  · rw [isInput_iff hd] at hv
    have hv0 : v.1 ≠ 0 := fun h => hv (by rw [h]; rfl)
    refine ⟨⟨v.1, ⟨v.2.val, by rw [Function.update_of_ne hv0]; exact v.2.isLt⟩⟩, ?_⟩
    refine lv_ext (emb_fst _ _ _) ?_
    rw [emb_snd]
    simp [hv0]
  · rw [isInput_iff hd']; rfl
  · rw [isInput_iff hd']; rfl
  · intro h
    have := congrArg (fun x : LayeredVertex (Function.update d 0 2) => x.2.val) h
    simp at this
  · refine lv_ext (emb_fst _ _ _) ?_
    rw [emb_snd]
    simp
  · intro j j' hjj
    have h3 : (emb d j.1 ⟨0, ⟨1, hp1lt⟩⟩).2.val = (emb d j'.1 ⟨0, ⟨1, hp1lt⟩⟩).2.val :=
      congrArg (fun x : LayeredVertex d => x.2.val) hjj
    rw [emb_snd, emb_snd] at h3
    simp at h3
    exact Subtype.ext (Fin.ext h3)
  · rw [isInput_iff hd] at ha
    have ha0 : a.1 = 0 := Fin.ext ha
    by_cases hk : a.2.val = 0
    · exact Or.inl (lv_ext ha0 hk)
    · refine Or.inr ⟨⟨⟨a.2.val, by
        obtain ⟨ℓ, k⟩ := a
        simp only at ha0
        subst ha0
        exact k.isLt⟩, hk⟩, ?_⟩
      refine lv_ext (by rw [emb_fst]; exact ha0) ?_
      rw [emb_snd]
      simp
  · rw [isInput_iff hd] at ha
    show (0 : Fin (h + 1)).val + 1 = v.1.val
    have : a.1.val + 1 = v.1.val := hav
    simp only [Fin.val_zero]
    omega

end layered

end ConservationLaws
