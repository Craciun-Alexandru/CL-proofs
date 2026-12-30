/-
The reductions to one input and one output.

* Appendix `c2-analytic.tex`, last paragraph of "Statement and conventions": for the theorem
  on analytic activations it suffices to prove full Lie rank for scalar input and scalar
  output (`Graph.lieRank_eq_finrank_of_cover`, `layered.exists_fullRank_of_scalar`,
  `AnalyticStatement.withBiases_of_scalar`, `AnalyticStatement.withoutBiases_of_scalar`).
* Appendix `e-monomial-proof.tex`, proof of Theorem `app-m-thm:ext` (ii), paragraph "Reduction
  to one input and one output": with biases and property (H₀), `K = D - S` for the
  sub-networks with one input and one output implies `K = D - S`
  (`Graph.le_lieRank_of_cover_biased`, `layered.exists_le_lieRank_of_scalar`).

Both use Lemma `app-m-lem:glue` for a sub-network which keeps some of the inputs and some of the
outputs, on a graph with or without biases (`Graph.map_extB_lieEval_le`).
-/
import ConservationLaws.OutputExtension
import ConservationLaws.ScalingBias
import ConservationLaws.NoLaw

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace ConservationLaws

open scoped Classical RealInnerProductSpace Gradient Topology ContDiff
open Finset Module

/-- If every field `B' k`, composed with a retraction `R` and followed by its section `E`, is
one of the fields `B k₂`, then the Lie algebra of the `B'` at `R θ`, mapped by `E`, is contained
in the Lie algebra of the `B` at `θ`. -/
theorem map_lieEval_le_of_retract {P P' : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup P'] [NormedSpace ℝ P'] {I I' : Type*} {B : I → P → P}
    {B' : I' → P' → P'} (E : P' →L[ℝ] P) (R : P →L[ℝ] P') (hRE : ∀ η, R (E η) = η)
    (hB : ∀ k, ContDiff ℝ ∞ (B k)) (hB' : ∀ k, ContDiff ℝ ∞ (B' k))
    (hfield : ∀ k, ∃ k₂, ∀ θ, B k₂ θ = E (B' k (R θ))) (θ : P) :
    (lieEval B' (R θ)).map (E : P' →ₗ[ℝ] P) ≤ lieEval B θ := by
  choose κ hκ using hfield
  set C : I' → P → P := fun k θ => E (B' k (R θ)) with hC
  have hCgen : ∀ k, C k = B (κ k) := fun k => funext fun θ => (hκ k θ).symm
  have hsm : ∀ k, ContDiff ℝ ∞ (C k) := fun k => by rw [hCgen]; exact hB _
  set c : P := θ - E (R θ) with hc
  have hrc : R c = 0 := by rw [hc, map_sub, hRE, sub_self]
  have h := map_lieEval_of_related E c (B := B') (B' := C) hB' hsm (fun k p => by
    simp only [hC]
    rw [map_add, hRE, hrc, add_zero]) (R θ)
  rw [h]
  have hθ : E (R θ) + c = θ := by rw [hc]; abel
  rw [hθ]
  exact lieEval_mono (fun k => by rw [hCgen]; exact LieSpan.gen _) θ

namespace Graph

open Bi

variable {V V' : Type*} [Fintype V] [Fintype V'] {G : Graph V} {G' : Graph V'}

/-! ### Extension by zero, with biases -/

/-- Extension by zero of a parameter of a sub-network, with its biases. -/
noncomputable def extB (ι : V' → V) (η : G'.Param) : G.Param :=
  paramOf (extW ι η) (fun v => ∑ v', if ι v' = v then bias η v' else 0)

theorem weight_extB {ι : V' → V} (hι : Function.Injective ι)
    (hadj : ∀ a v, G'.adj a v ↔ G.adj (ι a) (ι v)) (η : G'.Param) (a' v' : V') :
    weight (extB (G := G) ι η) (ι a') (ι v') = weight η a' v' := by
  rw [extB, weight_paramOf, extW_apply hι]
  by_cases h : G'.adj a' v'
  · simp [(hadj a' v').mp h]
  · simp [fun h' => h ((hadj a' v').mpr h'), weight_of_not_adj η h]

theorem weight_extB_of_notMem_left {ι : V' → V} (η : G'.Param) {a : V}
    (ha : a ∉ Set.range ι) (v : V) : weight (extB (G := G) ι η) a v = 0 := by
  rw [extB, weight_paramOf, extW_of_notMem_left η ha]; simp

theorem weight_extB_of_notMem_right {ι : V' → V} (η : G'.Param) (a : V) {v : V}
    (hv : v ∉ Set.range ι) : weight (extB (G := G) ι η) a v = 0 := by
  rw [extB, weight_paramOf, extW_of_notMem_right η a hv]; simp

theorem bias_extB {ι : V' → V} (hι : Function.Injective ι)
    (hbi : ∀ v, G'.biased v ↔ G.biased (ι v)) (η : G'.Param) (v' : V') :
    bias (extB (G := G) ι η) (ι v') = bias η v' := by
  rw [extB, bias_paramOf]
  have hs : (∑ u', if ι u' = ι v' then bias η u' else 0) = bias η v' := by
    rw [Finset.sum_eq_single v']
    · simp
    · intro b _ hb; simp [hι.eq_iff, hb]
    · simp
  rw [hs]
  by_cases h : G.biased (ι v')
  · rw [if_pos h]
  · rw [if_neg h, bias_of_not_biased η (fun h' => h ((hbi v').mp h'))]

theorem bias_extB_of_notMem {ι : V' → V} (η : G'.Param) {v : V} (hv : v ∉ Set.range ι) :
    bias (extB (G := G) ι η) v = 0 := by
  rw [extB, bias_paramOf]
  have hs : (∑ u', if ι u' = v then bias η u' else 0) = 0 :=
    Finset.sum_eq_zero fun u' _ => if_neg fun h => hv ⟨u', h⟩
  rw [hs]; simp

/-- Extension by zero, with biases, as a continuous linear map. -/
noncomputable def extBL (ι : V' → V) : G'.Param →L[ℝ] G.Param :=
  LinearMap.toContinuousLinearMap
    { toFun := extB ι
      map_add' := fun η ξ => ext_weight_bias (fun a v => by
        simp only [extB, weight_paramOf, weight_add, extW]
        split_ifs
        · rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a' _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v' _ => ?_
          split_ifs <;> simp
        · simp) (fun v => by
        simp only [extB, bias_paramOf, bias_add]
        split_ifs
        · rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v' _ => ?_
          split_ifs <;> simp
        · simp)
      map_smul' := fun c η => ext_weight_bias (fun a v => by
        simp only [extB, weight_paramOf, weight_smul, extW, RingHom.id_apply]
        split_ifs
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a' _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v' _ => ?_
          split_ifs <;> simp
        · simp) (fun v => by
        simp only [extB, bias_paramOf, bias_smul, RingHom.id_apply]
        split_ifs
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v' _ => ?_
          split_ifs <;> simp
        · simp) }

@[simp] theorem extBL_apply (ι : V' → V) (η : G'.Param) : extBL (G := G) ι η = extB ι η := rfl

/-- Restriction to a sub-network, with biases, as a continuous linear map. -/
noncomputable def restrBL (ι : V' → V) : G.Param →L[ℝ] G'.Param :=
  LinearMap.toContinuousLinearMap
    { toFun := restrB ι
      map_add' := fun η ξ => ext_weight_bias (fun a v => by
        simp only [restrB, weight_paramOf, weight_add]
        split_ifs <;> simp) (fun v => by
        simp only [restrB, bias_paramOf, bias_add]
        split_ifs <;> simp)
      map_smul' := fun c η => ext_weight_bias (fun a v => by
        simp only [restrB, weight_paramOf, weight_smul, RingHom.id_apply]
        split_ifs <;> simp) (fun v => by
        simp only [restrB, bias_paramOf, bias_smul, RingHom.id_apply]
        split_ifs <;> simp) }

@[simp] theorem restrBL_apply (ι : V' → V) (θ : G.Param) :
    restrBL (G' := G') ι θ = restrB ι θ := rfl

theorem restrB_extB {ι : V' → V} (hι : Function.Injective ι)
    (hadj : ∀ a v, G'.adj a v ↔ G.adj (ι a) (ι v))
    (hbi : ∀ v, G'.biased v ↔ G.biased (ι v)) (η : G'.Param) :
    restrB ι (extB (G := G) ι η) = η :=
  ext_weight_bias (fun a v => by rw [weight_restrB hadj, weight_extB hι hadj])
    (fun v => by rw [bias_restrB hbi, bias_extB hι hbi])

/-- Extension by zero and restriction are adjoint. -/
theorem inner_extB {ι : V' → V} (hι : Function.Injective ι)
    (hadj : ∀ a v, G'.adj a v ↔ G.adj (ι a) (ι v))
    (hbi : ∀ v, G'.biased v ↔ G.biased (ι v)) (η : G'.Param) (ξ : G.Param) :
    ⟪extB (G := G) ι η, ξ⟫ = ⟪η, restrB ι ξ⟫ := by
  rw [inner_eq, inner_eq]
  congr 1
  · symm
    refine Fintype.sum_of_injective ι hι _ _ (fun a ha => ?_) (fun a' => ?_)
    · exact Finset.sum_eq_zero fun v _ => by rw [weight_extB_of_notMem_left η ha, zero_mul]
    · refine Fintype.sum_of_injective ι hι _ _ (fun v hv => ?_) (fun v' => ?_)
      · rw [weight_extB_of_notMem_right η _ hv, zero_mul]
      · rw [weight_extB hι hadj, weight_restrB hadj]
  · symm
    refine Fintype.sum_of_injective ι hι _ _ (fun v hv => ?_) (fun v' => ?_)
    · rw [bias_extB_of_notMem η hv, zero_mul]
    · rw [bias_extB hι hbi, bias_restrB hbi]

/-! ### Sub-networks which keep some inputs and some outputs: Lemma `app-m-lem:glue` -/

/-- `ι : V' → V` is the inclusion of a **sub-network** of `G`: it keeps the edges, the inputs,
the outputs and the biases, and every vertex of `G` outside of it is an input or an output. -/
structure IsSub (G : Graph V) (G' : Graph V') (ι : V' → V) : Prop where
  inj : Function.Injective ι
  adj : ∀ a v, G'.adj a v ↔ G.adj (ι a) (ι v)
  inp : ∀ v, G'.IsInput v ↔ G.IsInput (ι v)
  bi : ∀ v, G'.biased v ↔ G.biased (ι v)
  cov : ∀ v, v ∉ Set.range ι → G.IsInput v ∨ G.IsOutput v
  out : ∀ o', G'.IsOutput o' → G.IsOutput (ι o')

section sub

variable {ι : V' → V}

theorem IsSub.term_eq_zero (hs : IsSub G G' ι) (σ : ℝ → ℝ) (θ : G.Param) (x' : G'.Input → ℝ)
    {a : V} (ha : a ∉ Set.range ι) (v : V) :
    weight θ a v * G.act σ θ (xext hs.inp x') a = 0 := by
  rcases hs.cov a ha with hin | hout
  · rw [act_of_isInput _ _ _ hin]
    unfold xext
    rw [dif_neg (fun ⟨a', h⟩ => ha ⟨a', h⟩), mul_zero]
  · rw [weight_of_not_adj θ (hout.2 v), zero_mul]

theorem IsSub.pre_eq (hs : IsSub G G' ι) (σ : ℝ → ℝ) (θ : G.Param) (x' : G'.Input → ℝ)
    (v : V') : G.pre σ θ (xext hs.inp x') (ι v) = G'.pre σ (restrB ι θ) x' v := by
  induction v using G'.acyclic.induction with
  | _ v ih =>
    rw [Graph.pre_eq, Graph.pre_eq, bias_restrB hs.bi]
    congr 1
    symm
    refine Fintype.sum_of_injective ι hs.inj _ _ (fun a ha => ?_) (fun a => ?_)
    · exact hs.term_eq_zero σ θ x' ha _
    · rw [weight_restrB hs.adj]
      by_cases h : G'.adj a v
      · congr 1
        by_cases ha : G'.IsInput a
        · rw [act_of_isInput _ _ _ ha, act_of_isInput _ _ _ ((hs.inp a).mp ha),
            xext_apply hs.inj hs.inp]
        · rw [act_of_not_isInput _ _ _ ha,
            act_of_not_isInput _ _ _ (fun h' => ha ((hs.inp a).mpr h')), ih a h]
      · rw [weight_of_not_adj θ (fun h' => h ((hs.adj a v).mpr h')), zero_mul, zero_mul]

theorem IsSub.act_eq (hs : IsSub G G' ι) (σ : ℝ → ℝ) (θ : G.Param) (x' : G'.Input → ℝ)
    (v : V') : G.act σ θ (xext hs.inp x') (ι v) = G'.act σ (restrB ι θ) x' v := by
  by_cases hv : G'.IsInput v
  · rw [act_of_isInput _ _ _ hv, act_of_isInput _ _ _ ((hs.inp v).mp hv),
      xext_apply hs.inj hs.inp]
  · rw [act_of_not_isInput _ _ _ hv,
      act_of_not_isInput _ _ _ (fun h' => hv ((hs.inp v).mpr h')), hs.pre_eq]

theorem IsSub.back_eq_zero (hs : IsSub G G' ι) (σ : ℝ → ℝ) (θ : G.Param) (x : G.Input → ℝ)
    (o' : V') {t : V} (ht : t ∉ Set.range ι) (hout : G.IsOutput t) :
    G.back σ θ x (ι o') t = 0 := by
  have hto : t ≠ ι o' := fun h => ht ⟨o', h.symm⟩
  have hw : ∀ s, weight θ t s = 0 := fun s => weight_of_not_adj θ (hout.2 s)
  rw [Graph.back_eq _ _ _ hto]
  simp [hw]

theorem IsSub.back_eq (hs : IsSub G G' ι) (σ : ℝ → ℝ) (θ : G.Param) (x' : G'.Input → ℝ)
    (o' v : V') :
    G.back σ θ (xext hs.inp x') (ι o') (ι v) = G'.back σ (restrB ι θ) x' o' v := by
  induction v using G'.wf_flip.induction with
  | _ v ih =>
    by_cases hv : v = o'
    · subst hv; simp
    · have hv' : ι v ≠ ι o' := fun h => hv (hs.inj h)
      rw [Graph.back_eq _ _ _ hv, Graph.back_eq _ _ _ hv', hs.pre_eq]
      congr 1
      symm
      refine Fintype.sum_of_injective ι hs.inj _ _ (fun t ht => ?_) (fun t => ?_)
      · rcases hs.cov t ht with hin | hout
        · rw [weight_of_not_adj θ (hin _), zero_mul]
        · rw [hs.back_eq_zero σ θ _ o' ht hout, mul_zero]
      · rw [weight_restrB hs.adj]
        by_cases h : G'.adj v t
        · rw [ih t h]
        · rw [weight_of_not_adj θ (fun h' => h ((hs.adj v t).mpr h')), zero_mul, zero_mul]

/-- **Lemma `app-m-lem:glue`, for the generators.** For an input which vanishes at the deleted
inputs and for a kept output, the gradient field of the network is the gradient field of the
sub-network, evaluated at the restricted parameter and extended by zero. -/
theorem IsSub.field_eq (hs : IsSub G G' ι) {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ)
    (θ : G.Param) (x' : G'.Input → ℝ) (o' : G'.Output) :
    (G.family σ ∅).field θ (xext hs.inp x') ⟨ι o'.1, hs.out _ o'.2⟩
      = extB ι ((G'.family σ ∅).field (restrB ι θ) x' o') := by
  refine ext_weight_bias (fun a v => ?_) (fun v => ?_)
  · rw [weight_field hσ]
    by_cases ha : a ∈ Set.range ι
    · obtain ⟨a', rfl⟩ := ha
      by_cases hav : G.adj (ι a') v
      · by_cases hv : v ∈ Set.range ι
        · obtain ⟨v', rfl⟩ := hv
          rw [weight_extB hs.inj hs.adj, weight_field hσ, if_pos hav,
            if_pos ((hs.adj a' v').mpr hav), hs.back_eq, hs.act_eq]
        · have hvout : G.IsOutput v := (hs.cov v hv).resolve_left (fun h => h _ hav)
          rw [if_pos hav, weight_extB_of_notMem_right _ _ hv,
            hs.back_eq_zero σ θ _ o'.1 hv hvout, zero_mul]
      · rw [if_neg hav, weight_of_not_adj _ hav]
    · rw [weight_extB_of_notMem_left _ ha]
      by_cases hav : G.adj a v
      · rw [if_pos hav]
        have := hs.term_eq_zero σ θ x' ha v
        rcases hs.cov a ha with hin | hout
        · rw [act_of_isInput _ _ _ hin]
          unfold xext
          rw [dif_neg (fun ⟨a', h⟩ => ha ⟨a', h⟩), mul_zero]
        · exact absurd hav (hout.2 v)
      · rw [if_neg hav]
  · rw [bias_field hσ]
    by_cases hv : v ∈ Set.range ι
    · obtain ⟨v', rfl⟩ := hv
      rw [bias_extB hs.inj hs.bi, bias_field hσ, hs.back_eq]
      simp only [(hs.bi v').symm]
    · rw [bias_extB_of_notMem _ hv]
      by_cases hb : G.biased v
      · have hvout : G.IsOutput v := (hs.cov v hv).resolve_left (fun h => by
          obtain ⟨a, ha⟩ := G.biased_not_input v hb
          exact h a ha)
        rw [if_pos hb, hs.back_eq_zero σ θ _ o'.1 hv hvout]
      · rw [if_neg hb]

/-- **Lemma `app-m-lem:glue`.** The Lie algebra of a sub-network at the restricted parameter,
extended by zero, is contained in the Lie algebra of the network. -/
theorem IsSub.map_extB_lieEval_le (hs : IsSub G G' ι) {σ : ℝ → ℝ}
    (hσ : AnalyticOnNhd ℝ σ Set.univ) (θ : G.Param) :
    (lieEval (G'.family σ ∅).gens (restrB ι θ)).map (extBL (G := G) (G' := G') ι).toLinearMap
      ≤ lieEval (G.family σ ∅).gens θ := by
  have hB : ∀ k, ContDiff ℝ ∞ ((G.family σ ∅).gens k) := fun k => G.contDiff_field hσ k.1 k.2
  have hB' : ∀ k, ContDiff ℝ ∞ ((G'.family σ ∅).gens k) :=
    fun k => G'.contDiff_field hσ k.1 k.2
  have hRE : ∀ η : G'.Param, restrBL (G' := G') ι (extBL (G := G) ι η) = η :=
    fun η => restrB_extB hs.inj hs.adj hs.bi η
  have hfield : ∀ k : (G'.Input → ℝ) × G'.Output, ∃ k₂ : (G.Input → ℝ) × G.Output,
      ∀ θ : G.Param, (G.family σ ∅).gens k₂ θ
        = extBL (G := G) ι ((G'.family σ ∅).gens k (restrBL (G' := G') ι θ)) := by
    intro k
    refine ⟨(xext hs.inp k.1, ⟨ι k.2.1, hs.out _ k.2.2⟩), fun θ => ?_⟩
    exact hs.field_eq (fun z => (hσ z (Set.mem_univ z)).differentiableAt) θ k.1 k.2
  exact map_lieEval_le_of_retract (B := (G.family σ ∅).gens) (B' := (G'.family σ ∅).gens)
    (extBL (G := G) (G' := G') ι) (restrBL (G' := G') ι) hRE hB hB' hfield θ

/-- **Lemma `app-m-lem:glue`, as stated in the paper.** If `ξ` is orthogonal to the evaluation
of the Lie algebra of the network at `θ`, then the part of `ξ` in the parameters of a
sub-network is orthogonal to the evaluation of the Lie algebra of the sub-network at the
restriction of `θ`. -/
theorem IsSub.restrB_mem_orthogonal (hs : IsSub G G' ι) {σ : ℝ → ℝ}
    (hσ : AnalyticOnNhd ℝ σ Set.univ) {θ ξ : G.Param}
    (hξ : ξ ∈ ((G.family σ ∅).lieEval θ)ᗮ) :
    restrB (G' := G') ι ξ ∈ ((G'.family σ ∅).lieEval (restrB ι θ))ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro η hη
  rw [← inner_extB hs.inj hs.adj hs.bi]
  refine (Submodule.mem_orthogonal _ _).mp hξ _ ?_
  rw [Family.lieEval_eq] at hη ⊢
  exact hs.map_extB_lieEval_le hσ θ (Submodule.mem_map.mpr ⟨η, hη, rfl⟩)

end sub

/-! ### Full rank: the reduction of Appendix `c2-analytic` -/

/-- **Full rank transfers from the sub-networks.** If the sub-networks `ι j` cover all edges
and all biased vertices of `G`, and the sub-networks have full Lie rank at the restrictions of
`θ`, then `G` has full Lie rank at `θ`. -/
theorem lieRank_eq_finrank_of_cover {J : Type*} (ι : J → V' → V)
    (hs : ∀ j, IsSub G G' (ι j))
    (hedge : ∀ a v, G.adj a v → ∃ j a' v', ι j a' = a ∧ ι j v' = v)
    (hbias : ∀ v, G.biased v → ∃ j v', ι j v' = v)
    {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) {θ : G.Param}
    (hrank : ∀ j, (G'.family σ ∅).lieRank (restrB (ι j) θ) = finrank ℝ G'.Param) :
    (G.family σ ∅).lieRank θ = finrank ℝ G.Param := by
  have hbot : ((G.family σ ∅).lieEval θ)ᗮ = ⊥ := by
    rw [eq_bot_iff]
    intro ξ hξ
    have hz : ∀ j, restrB (G' := G') (ι j) ξ = 0 := by
      intro j
      have h1 := (hs j).restrB_mem_orthogonal hσ hξ
      have htop : (G'.family σ ∅).lieEval (restrB (ι j) θ) = ⊤ :=
        Submodule.eq_top_of_finrank_eq (hrank j)
      rw [htop, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at h1
      exact h1
    have : ξ = 0 := by
      refine ext_weight_bias (fun a v => ?_) (fun v => ?_)
      · rw [weight_zero]
        by_cases hav : G.adj a v
        · obtain ⟨j, a', v', rfl, rfl⟩ := hedge a v hav
          rw [← weight_restrB (G' := G') (hs j).adj, hz j, weight_zero]
        · exact weight_of_not_adj ξ hav
      · rw [bias_zero]
        by_cases hb : G.biased v
        · obtain ⟨j, v', rfl⟩ := hbias v hb
          rw [← bias_restrB (G' := G') (hs j).bi, hz j, bias_zero]
        · exact bias_of_not_biased ξ hb
    rw [this]; exact Submodule.zero_mem _
  have htop : (G.family σ ∅).lieEval θ = ⊤ := Submodule.orthogonal_eq_bot_iff.mp hbot
  unfold Family.lieRank
  rw [htop, finrank_top]

/-- The parameters at which all restrictions to the sub-networks avoid the zero set of an
analytic function `g ≢ 0`, and no coordinate vanishes, are dense. -/
theorem dense_restrB_ne_zero {J : Type*} [Finite J] (ι : J → V' → V)
    (hs : ∀ j, IsSub G G' (ι j)) {g : G'.Param → ℝ} (hg : AnalyticOnNhd ℝ g Set.univ)
    {θ' : G'.Param} (hg0 : g θ' ≠ 0) :
    Dense ((⋂ j, {θ : G.Param | g (restrB (ι j) θ) ≠ 0}) ∩ {θ | ∀ i : G.Index, θ i ≠ 0}) := by
  have hopen : ∀ j, IsOpen {θ : G.Param | g (restrB (G' := G') (ι j) θ) ≠ 0} := fun j =>
    isOpen_ne_fun (hg.continuous.comp (restrBL (G' := G') (ι j)).continuous) continuous_const
  have hdense : ∀ j, Dense {θ : G.Param | g (restrB (G' := G') (ι j) θ) ≠ 0} := by
    intro j
    have ha : AnalyticOnNhd ℝ (fun θ : G.Param => g (restrBL (G' := G') (ι j) θ)) Set.univ :=
      fun θ _ => (hg _ (Set.mem_univ _)).comp ((restrBL (G' := G') (ι j)).analyticAt θ)
    refine Family.dense_ne_zero_of_analytic ha (θ₀ := extB (ι j) θ') ?_
    show g (restrB (G' := G') (ι j) (extB (ι j) θ')) ≠ 0
    rw [restrB_extB (hs j).inj (hs j).adj (hs j).bi]
    exact hg0
  have hd0 := dense_setOf_ne_zero (G := G) (κ := Empty) (fun j _ => j.elim)
    (fun j => j.elim) (fun j => j.elim)
  have hd0' : Dense {θ : G.Param | ∀ i : G.Index, θ i ≠ 0} := by
    refine hd0.mono ?_
    intro θ hθ
    exact hθ.1
  exact (dense_iInter_of_isOpen hopen hdense).inter_of_isOpen_left hd0'
    (isOpen_iInter_of_finite hopen)

/-- **The reduction to scalar input and output, on a graph**: if the sub-network `G'` has full
Lie rank at some parameter, then `G` has full Lie rank at some parameter. -/
theorem exists_lieRank_eq_finrank_of_cover {J : Type*} [Finite J] (ι : J → V' → V)
    (hs : ∀ j, IsSub G G' (ι j))
    (hedge : ∀ a v, G.adj a v → ∃ j a' v', ι j a' = a ∧ ι j v' = v)
    (hbias : ∀ v, G.biased v → ∃ j v', ι j v' = v)
    {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) (θ' : G'.Param)
    (hθ' : (G'.family σ ∅).lieRank θ' = finrank ℝ G'.Param) :
    ∃ θ : G.Param, (G.family σ ∅).lieRank θ = finrank ℝ G.Param := by
  obtain ⟨g, hg, hg0, hgle⟩ := G'.exists_analytic_le_lieRank hσ θ'
  obtain ⟨θ, hθ1, -⟩ := (dense_restrB_ne_zero ι hs hg hg0).nonempty
  refine ⟨θ, lieRank_eq_finrank_of_cover ι hs hedge hbias hσ fun j => ?_⟩
  have h1 := hgle _ (Set.mem_iInter.mp hθ1 j)
  have h2 : (G'.family σ ∅).lieRank (restrB (ι j) θ) ≤ finrank ℝ G'.Param :=
    Submodule.finrank_le _
  omega

/-! ### `K = D - S` with biases: Theorem `app-m-thm:ext` (ii), reduction -/

/-- **The reduction to one input and one output of Theorem `app-m-thm:ext` (ii).** Let `σ` have
property (H₀), let every hidden neuron of `G` be biased, and let the sub-networks `ι j` cover
all edges and all biased vertices of `G`. If `K = D' - S'` holds for the sub-networks at the
restrictions of `θ`, and no coordinate of `θ` vanishes, then `K(θ) ≥ D - S`. -/
theorem le_lieRank_of_cover_biased {J : Type*} [Nonempty J] (ι : J → V' → V)
    (hs : ∀ j, IsSub G G' (ι j))
    (hedge : ∀ a v, G.adj a v → ∃ j a' v', ι j a' = a ∧ ι j v' = v)
    (hbias : ∀ v, G.biased v → ∃ j v', ι j v' = v)
    (hbh : ∀ v, G.IsHidden v → G.biased v)
    {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) {p r : ℝ} (hH : PropertyH σ p 0 r)
    (hp : p ≠ 0) {θ : G.Param} (hθ : ∀ i : G.Index, θ i ≠ 0)
    (hrank : ∀ j, finrank ℝ G'.Param
      ≤ (G'.family σ ∅).lieRank (restrB (ι j) θ) + Fintype.card G'.Hidden) :
    finrank ℝ G.Param ≤ (G.family σ ∅).lieRank θ + Fintype.card G.Hidden := by
  set W : Submodule ℝ G.Param :=
    Submodule.span ℝ (Set.range fun v : G.Hidden => zeta p 0 r v.1 θ) with hW
  have hmain : ((G.family σ ∅).lieEval θ)ᗮ ≤ W := by
    intro ξ hξ
    have hex : ∀ j, ∃ γ : V → ℝ, (∀ v, ¬ G.IsHidden v → γ v = 0) ∧
        (∀ a' v', weight ξ (ι j a') (ι j v')
          = (p * γ (ι j v') - r * γ (ι j a')) * weight θ (ι j a') (ι j v')) ∧
        ∀ v', bias ξ (ι j v') = p * γ (ι j v') * bias θ (ι j v') := by
      intro j
      have hι := (hs j).inj
      set W' : Submodule ℝ G'.Param := Submodule.span ℝ
        (Set.range fun v : G'.Hidden => zeta p 0 r v.1 (restrB (G' := G') (ι j) θ)) with hW'
      have hnd : ∀ v, G'.IsHidden v →
          ∃ a, G'.adj a v ∧ p * weight (restrB (G' := G') (ι j) θ) a v ≠ 0 := by
        intro v hv
        obtain ⟨a, ha⟩ := hv.1
        refine ⟨a, ha, mul_ne_zero hp ?_⟩
        rw [weight_restrB (hs j).adj]
        exact weight_ne_zero_of_forall_ne_zero hθ (((hs j).adj a v).mp ha)
      have h1 : W'ᗮ ≤ (G'.family σ ∅).lieEval (restrB (ι j) θ) := fun η hη =>
        mem_lieEval_of_orth hσ hH hnd (hrank j) fun v =>
          (Submodule.mem_orthogonal _ _).mp hη _ (Submodule.subset_span ⟨v, rfl⟩)
      have h3 : restrB (G' := G') (ι j) ξ ∈ W' := by
        have := Submodule.orthogonal_le h1 ((hs j).restrB_mem_orthogonal hσ hξ)
        rwa [Submodule.orthogonal_orthogonal] at this
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp h3
      refine ⟨fun v => ∑ u : G'.Hidden, if ι j u.1 = v then c u else 0, fun v hv => ?_,
        fun a' v' => ?_, fun v' => ?_⟩
      · refine Finset.sum_eq_zero fun u _ => ?_
        rw [if_neg]
        intro h
        obtain ⟨⟨a, ha⟩, ⟨t, ht⟩⟩ := u.2
        exact hv (h ▸ ⟨⟨_, ((hs j).adj _ _).mp ha⟩, ⟨_, ((hs j).adj _ _).mp ht⟩⟩)
      · rw [← weight_restrB (G' := G') (hs j).adj ξ, ← hc, weight_sum]
        simp only [weight_smul, weight_zeta, weight_restrB (hs j).adj, hι.eq_iff]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        simp only [@eq_comm _ u.1 v', @eq_comm _ u.1 a']
        split_ifs <;> ring
      · rw [← bias_restrB (G' := G') (hs j).bi ξ, ← hc, bias_sum]
        simp only [bias_smul, bias_zeta, bias_restrB (hs j).bi, hι.eq_iff, add_zero]
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        simp only [@eq_comm _ u.1 v']
        by_cases hb : G'.biased v'
        · simp only [hb, if_true]
          split_ifs <;> ring
        · rw [bias_of_not_biased θ (fun h' => hb (((hs j).bi v').mpr h'))]
          simp [hb]
    choose γ hγ0 hγw hγb using hex
    have hindep : ∀ j₁ j₂ v, γ j₁ v = γ j₂ v := by
      intro j₁ j₂ v
      by_cases hv : G.IsHidden v
      · have hnio : ¬ (G.IsInput v ∨ G.IsOutput v) := by
          rintro (h | h)
          · obtain ⟨a, ha⟩ := hv.1; exact h a ha
          · obtain ⟨t, ht⟩ := hv.2; exact h.2 t ht
        obtain ⟨v₁, hv₁⟩ : v ∈ Set.range (ι j₁) := by
          by_contra h; exact hnio ((hs j₁).cov v h)
        obtain ⟨v₂, hv₂⟩ : v ∈ Set.range (ι j₂) := by
          by_contra h; exact hnio ((hs j₂).cov v h)
        have e1 := hγb j₁ v₁
        have e2 := hγb j₂ v₂
        rw [hv₁] at e1
        rw [hv₂, e1] at e2
        have hb := bias_ne_zero_of_forall_ne_zero hθ (hbh v hv)
        exact mul_left_cancel₀ hp (mul_right_cancel₀ hb e2)
      · rw [hγ0 j₁ v hv, hγ0 j₂ v hv]
    obtain ⟨j₀⟩ := ‹Nonempty J›
    have hentry : ∀ a v, weight ξ a v = (p * γ j₀ v - r * γ j₀ a) * weight θ a v := by
      intro a v
      by_cases hav : G.adj a v
      · obtain ⟨j, a', v', rfl, rfl⟩ := hedge a v hav
        rw [hγw j a' v', hindep j j₀, hindep j j₀ (ι j a')]
      · rw [weight_of_not_adj ξ hav, weight_of_not_adj θ hav, mul_zero]
    have hbentry : ∀ v, bias ξ v = p * γ j₀ v * bias θ v := by
      intro v
      by_cases hb : G.biased v
      · obtain ⟨j, v', rfl⟩ := hbias v hb
        rw [hγb j v', hindep j j₀]
      · rw [bias_of_not_biased ξ hb, bias_of_not_biased θ hb, mul_zero]
    have hsum : ξ = ∑ v : V, γ j₀ v • zeta p 0 r v θ := by
      refine ext_weight_bias (fun a v => ?_) (fun v => ?_)
      · rw [hentry, weight_sum]
        have h1 : ∀ u ∈ (Finset.univ : Finset V), weight (γ j₀ u • zeta p 0 r u θ) a v
            = (if u = v then γ j₀ v * (p * weight θ a v) else 0)
              + (if u = a then γ j₀ a * -(r * weight θ a v) else 0) := by
          intro u _
          rw [weight_smul, weight_zeta]
          by_cases h1 : u = v <;> by_cases h2 : u = a
          · subst h1; subst h2; simp; ring
          · subst h1
            have : ¬ a = u := fun h => h2 h.symm
            simp [h2, this]
          · subst h2
            have : ¬ v = u := fun h => h1 h.symm
            simp [h1, this]
          · have h1' : ¬ v = u := fun h => h1 h.symm
            have h2' : ¬ a = u := fun h => h2 h.symm
            simp [h1, h2, h1', h2']
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ v,
          Finset.sum_ite_eq' Finset.univ a]
        simp only [Finset.mem_univ, if_true]
        ring
      · rw [hbentry, bias_sum]
        have h1 : ∀ u ∈ (Finset.univ : Finset V), bias (γ j₀ u • zeta p 0 r u θ) v
            = if u = v then γ j₀ v * (p * bias θ v) else 0 := by
          intro u _
          rw [bias_smul, bias_zeta]
          by_cases h1 : u = v
          · subst h1
            by_cases hb : G.biased u
            · simp [hb]
            · simp [hb, bias_of_not_biased θ hb]
          · have h1' : ¬ v = u := fun h => h1 h.symm
            simp [h1, h1']
        rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq' Finset.univ v]
        simp only [Finset.mem_univ, if_true]
        ring
    rw [hsum]
    refine Submodule.sum_mem _ fun v _ => ?_
    by_cases hv : G.IsHidden v
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨v, hv⟩, rfl⟩)
    · rw [hγ0 j₀ v hv, zero_smul]; exact Submodule.zero_mem _
  have h1 := Submodule.finrank_mono hmain
  have h2 := ((G.family σ ∅).lieEval θ).finrank_add_finrank_orthogonal
  have h3 : finrank ℝ W ≤ Fintype.card G.Hidden :=
    finrank_range_le_card (R := ℝ) (fun v : G.Hidden => zeta p 0 r v.1 θ)
  unfold Family.lieRank
  omega

/-- **Theorem `app-m-thm:ext` (ii), reduction to one input and one output, on a graph**: if
`K = D' - S'` holds at some parameter of the sub-network `G'`, then `K = D - S` holds at some
parameter of `G`. -/
theorem exists_le_lieRank_of_cover_biased {J : Type*} [Finite J] [Nonempty J] (ι : J → V' → V)
    (hs : ∀ j, IsSub G G' (ι j))
    (hedge : ∀ a v, G.adj a v → ∃ j a' v', ι j a' = a ∧ ι j v' = v)
    (hbias : ∀ v, G.biased v → ∃ j v', ι j v' = v)
    (hbh : ∀ v, G.IsHidden v → G.biased v)
    {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) {p r : ℝ} (hH : PropertyH σ p 0 r)
    (hp : p ≠ 0) (θ' : G'.Param)
    (hθ' : finrank ℝ G'.Param ≤ (G'.family σ ∅).lieRank θ' + Fintype.card G'.Hidden) :
    ∃ θ : G.Param,
      finrank ℝ G.Param ≤ (G.family σ ∅).lieRank θ + Fintype.card G.Hidden := by
  obtain ⟨g, hg, hg0, hgle⟩ := G'.exists_analytic_le_lieRank hσ θ'
  obtain ⟨θ, hθ1, hθ0⟩ := (dense_restrB_ne_zero ι hs hg hg0).nonempty
  refine ⟨θ, le_lieRank_of_cover_biased ι hs hedge hbias hbh hσ hH hp hθ0 fun j => ?_⟩
  have h1 := hgle _ (Set.mem_iInter.mp hθ1 j)
  omega

end Graph

/-! ### The fully connected architectures -/

namespace layered

variable {h : ℕ}

/-- The architecture `(1, d_1, …, d_{h-1}, 1)`. -/
def sc (d : Fin (h + 1) → ℕ) : Fin (h + 1) → ℕ :=
  fun ℓ => if ℓ = 0 ∨ ℓ = Fin.last h then 1 else d ℓ

theorem sc_zero (d : Fin (h + 1) → ℕ) : sc d 0 = 1 := by simp [sc]

theorem sc_last (d : Fin (h + 1) → ℕ) : sc d (Fin.last h) = 1 := by simp [sc]

theorem sc_pos {d : Fin (h + 1) → ℕ} (hd : ∀ ℓ, 0 < d ℓ) (ℓ : Fin (h + 1)) : 0 < sc d ℓ := by
  unfold sc; split_ifs
  · exact one_pos
  · exact hd ℓ

theorem sc_snd {d : Fin (h + 1) → ℕ} (v : LayeredVertex (sc d))
    (hv : v.1 = 0 ∨ v.1 = Fin.last h) : v.2.val = 0 := by
  obtain ⟨ℓ, k⟩ := v
  have := k.isLt
  simp only at hv
  simp only [sc, if_pos hv] at this
  simpa using this

theorem snd_lt {d : Fin (h + 1) → ℕ} (v : LayeredVertex d) {ℓ : Fin (h + 1)} (hv : v.1 = ℓ) :
    v.2.val < d ℓ := by
  subst hv; exact v.2.isLt

/-- The embedding of the architecture `(1, d_1, …, d_{h-1}, 1)` into `(d_0, …, d_h)` which sends
the input to the input `i` and the output to the output `o`. -/
def embS (d : Fin (h + 1) → ℕ) (i : Fin (d 0)) (o : Fin (d (Fin.last h)))
    (v : LayeredVertex (sc d)) : LayeredVertex d :=
  if h0 : v.1 = 0 then ⟨0, i⟩
  else if hl : v.1 = Fin.last h then ⟨Fin.last h, o⟩
  else ⟨v.1, ⟨v.2.val, lt_of_lt_of_eq v.2.isLt (by simp [sc, h0, hl])⟩⟩

theorem embS_fst (d : Fin (h + 1) → ℕ) (i : Fin (d 0)) (o : Fin (d (Fin.last h)))
    (v : LayeredVertex (sc d)) : (embS d i o v).1 = v.1 := by
  by_cases h0 : v.1 = 0
  · simp only [embS, dif_pos h0]; exact h0.symm
  · by_cases hl : v.1 = Fin.last h
    · simp only [embS, dif_neg h0, dif_pos hl]; exact hl.symm
    · simp only [embS, dif_neg h0, dif_neg hl]

theorem embS_snd (d : Fin (h + 1) → ℕ) (i : Fin (d 0)) (o : Fin (d (Fin.last h)))
    (v : LayeredVertex (sc d)) :
    (embS d i o v).2.val
      = if v.1 = 0 then i.val else if v.1 = Fin.last h then o.val else v.2.val := by
  by_cases h0 : v.1 = 0
  · have e : embS d i o v = ⟨0, i⟩ := by unfold embS; rw [dif_pos h0]
    rw [e, if_pos h0]
  · by_cases hl : v.1 = Fin.last h
    · have e : embS d i o v = ⟨Fin.last h, o⟩ := by unfold embS; rw [dif_neg h0, dif_pos hl]
      rw [e, if_neg h0, if_pos hl]
    · have e : embS d i o v = ⟨v.1, ⟨v.2.val,
          lt_of_lt_of_eq v.2.isLt (by simp [sc, h0, hl])⟩⟩ := by
        unfold embS; rw [dif_neg h0, dif_neg hl]
      rw [e, if_neg h0, if_neg hl]

theorem mem_range_embS {d : Fin (h + 1) → ℕ} {i : Fin (d 0)} {o : Fin (d (Fin.last h))}
    {v : LayeredVertex d} (h1 : v.1 = 0 → v.2.val = i.val)
    (h2 : v.1 = Fin.last h → v.2.val = o.val) : v ∈ Set.range (embS d i o) := by
  refine ⟨⟨v.1, ⟨if v.1 = 0 ∨ v.1 = Fin.last h then 0 else v.2.val, ?_⟩⟩, ?_⟩
  · by_cases hv : v.1 = 0 ∨ v.1 = Fin.last h
    · simp [sc, hv]
    · simp only [sc, if_neg hv]; exact v.2.isLt
  · refine lv_ext (embS_fst _ _ _ _) ?_
    rw [embS_snd]
    show (if v.1 = 0 then i.val else if v.1 = Fin.last h then o.val
      else (if v.1 = 0 ∨ v.1 = Fin.last h then 0 else v.2.val)) = v.2.val
    by_cases h0 : v.1 = 0
    · rw [if_pos h0]; exact (h1 h0).symm
    · by_cases hl : v.1 = Fin.last h
      · rw [if_neg h0, if_pos hl]; exact (h2 hl).symm
      · rw [if_neg h0, if_neg hl, if_neg (by tauto)]

theorem exists_pred_iff {e : Fin (h + 1) → ℕ} (he : ∀ ℓ, 0 < e ℓ) (n : ℕ) :
    (∃ a : LayeredVertex e, a.1.val + 1 = n) ↔ 0 < n ∧ n ≤ h + 1 := by
  constructor
  · rintro ⟨a, ha⟩
    have h3 : a.1.val < h + 1 := a.1.isLt
    have h4 : a.1.val + 1 = n := ha
    exact ⟨by omega, by omega⟩
  · rintro ⟨h1, h2⟩
    have h5 : n - 1 < h + 1 := by omega
    have h6 : n - 1 + 1 = n := by omega
    exact ⟨⟨⟨n - 1, h5⟩, ⟨0, he _⟩⟩, h6⟩

/-- The scalar architecture is a sub-network, for every choice of an input and an output. -/
theorem isSub_embS {d : Fin (h + 1) → ℕ} (hd : ∀ ℓ, 0 < d ℓ) (hh : 0 < h) (wb : Prop)
    (i : Fin (d 0)) (o : Fin (d (Fin.last h))) :
    Graph.IsSub (layered d wb) (layered (sc d) wb) (embS d i o) where
  inj := by
    intro v w hvw
    have h1 : v.1 = w.1 := by
      have := congrArg (fun x : LayeredVertex d => x.1) hvw
      simpa [embS_fst] using this
    have h3 : (embS d i o v).2.val = (embS d i o w).2.val := by rw [hvw]
    rw [embS_snd, embS_snd] at h3
    refine lv_ext h1 ?_
    by_cases hv : v.1 = 0 ∨ v.1 = Fin.last h
    · rw [sc_snd v hv, sc_snd w (h1 ▸ hv)]
    · have hv0 : ¬ v.1 = 0 := fun e => hv (Or.inl e)
      have hvl : ¬ v.1 = Fin.last h := fun e => hv (Or.inr e)
      have hw0 : ¬ w.1 = 0 := h1 ▸ hv0
      have hwl : ¬ w.1 = Fin.last h := h1 ▸ hvl
      simpa [hv0, hvl, hw0, hwl] using h3
  adj := by
    intro a v
    show a.1.val + 1 = v.1.val ↔ (embS d i o a).1.val + 1 = (embS d i o v).1.val
    rw [embS_fst, embS_fst]
  inp := by
    intro v
    rw [isInput_iff (sc_pos hd), isInput_iff hd, embS_fst]
  bi := by
    intro v
    show (wb ∧ ∃ a : LayeredVertex (sc d), a.1.val + 1 = v.1.val)
      ↔ (wb ∧ ∃ a : LayeredVertex d, a.1.val + 1 = (embS d i o v).1.val)
    rw [exists_pred_iff (sc_pos hd), exists_pred_iff hd, embS_fst]
  cov := by
    intro v hv
    by_contra hc
    rw [isInput_iff hd, isOutput_iff hd hh] at hc
    refine hv (mem_range_embS (fun e => ?_) (fun e => ?_))
    · exact absurd (by rw [e]; rfl) (fun h' => hc (Or.inl h'))
    · exact absurd (by rw [e]; rfl) (fun h' => hc (Or.inr h'))
  out := by
    intro o' ho
    rw [isOutput_iff (sc_pos hd) hh] at ho
    rw [isOutput_iff hd hh, embS_fst]
    exact ho

/-- Two vertices of which the first is not an output and the second is not an input lie in a
common scalar sub-network. -/
theorem exists_embS {d : Fin (h + 1) → ℕ} (hd : ∀ ℓ, 0 < d ℓ) (a v : LayeredVertex d)
    (ha : a.1 ≠ Fin.last h) (hv : v.1 ≠ 0) :
    ∃ (j : Fin (d 0) × Fin (d (Fin.last h))) (a' v' : LayeredVertex (sc d)),
      embS d j.1 j.2 a' = a ∧ embS d j.1 j.2 v' = v := by
  have hi : (if a.1 = 0 then a.2.val else 0) < d 0 := by
    split_ifs with e
    · exact snd_lt a e
    · exact hd 0
  have ho : (if v.1 = Fin.last h then v.2.val else 0) < d (Fin.last h) := by
    split_ifs with e
    · exact snd_lt v e
    · exact hd _
  obtain ⟨a', ha'⟩ := mem_range_embS (d := d) (i := ⟨_, hi⟩) (o := ⟨_, ho⟩) (v := a)
    (fun e => by simp [e]) (fun e => absurd e ha)
  obtain ⟨v', hv'⟩ := mem_range_embS (d := d) (i := ⟨_, hi⟩) (o := ⟨_, ho⟩) (v := v)
    (fun e => absurd e hv) (fun e => by simp [e])
  exact ⟨(⟨_, hi⟩, ⟨_, ho⟩), a', v', ha', hv'⟩

theorem cover_edge {d : Fin (h + 1) → ℕ} (hd : ∀ ℓ, 0 < d ℓ) (wb : Prop)
    (a v : LayeredVertex d) (hav : (layered d wb).adj a v) :
    ∃ (j : Fin (d 0) × Fin (d (Fin.last h))) (a' v' : LayeredVertex (sc d)),
      embS d j.1 j.2 a' = a ∧ embS d j.1 j.2 v' = v := by
  have hav' : a.1.val + 1 = v.1.val := hav
  refine exists_embS hd a v (fun e => ?_) (fun e => ?_)
  · have := v.1.isLt
    rw [e] at hav'
    simp [Fin.last] at hav'
    omega
  · rw [e] at hav'
    simp at hav'

theorem cover_bias {d : Fin (h + 1) → ℕ} (hd : ∀ ℓ, 0 < d ℓ) (hh : 0 < h) (wb : Prop)
    (v : LayeredVertex d) (hv : (layered d wb).biased v) :
    ∃ (j : Fin (d 0) × Fin (d (Fin.last h))) (v' : LayeredVertex (sc d)),
      embS d j.1 j.2 v' = v := by
  obtain ⟨-, a, ha⟩ := hv
  obtain ⟨j, -, v', -, hv'⟩ := exists_embS hd ⟨0, ⟨0, hd 0⟩⟩ v
    (fun e => by
      have := congrArg Fin.val e
      simp [Fin.last] at this
      omega)
    (fun e => by rw [e] at ha; simp at ha)
  exact ⟨j, v', hv'⟩

/-- **The reduction to scalar input and scalar output** (Appendix `c2-analytic`, "Statement and
conventions", last paragraph), for a real-analytic activation, with or without biases: if the
architecture `(1, d_1, …, d_{h-1}, 1)` has full Lie rank at some parameter, then the
architecture `(d_0, …, d_h)` has full Lie rank at some parameter. -/
theorem exists_fullRank_of_scalar (d : Fin (h + 1) → ℕ) (hd : ∀ ℓ, 0 < d ℓ) (hh : 0 < h)
    (wb : Prop) {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ)
    (θ' : (layered (sc d) wb).Param)
    (hθ' : ((layered (sc d) wb).family σ ∅).lieRank θ'
      = finrank ℝ (layered (sc d) wb).Param) :
    ∃ θ : (layered d wb).Param,
      ((layered d wb).family σ ∅).lieRank θ = finrank ℝ (layered d wb).Param :=
  Graph.exists_lieRank_eq_finrank_of_cover (G := layered d wb) (G' := layered (sc d) wb)
    (fun j : Fin (d 0) × Fin (d (Fin.last h)) => embS d j.1 j.2)
    (fun j => isSub_embS hd hh wb j.1 j.2) (cover_edge hd wb) (cover_bias hd hh wb) hσ θ' hθ'

/-- **Theorem `app-m-thm:ext` (ii), reduction to one input and one output**, for a
real-analytic activation with property (H₀) (for example `c z^r`) and the architecture
`(d_0, …, d_h)` with biases: if `K(θ') = D' - S'` holds at some parameter of the architecture
`(1, d_1, …, d_{h-1}, 1)` with biases, then `K(θ) = D - S` holds at some parameter. -/
theorem exists_le_lieRank_of_scalar (d : Fin (h + 1) → ℕ) (hd : ∀ ℓ, 0 < d ℓ) (hh : 0 < h)
    {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) {p r : ℝ} (hH : PropertyH σ p 0 r)
    (hp : p ≠ 0) (θ' : (layered (sc d) True).Param)
    (hθ' : finrank ℝ (layered (sc d) True).Param
      ≤ ((layered (sc d) True).family σ ∅).lieRank θ'
        + Fintype.card (layered (sc d) True).Hidden) :
    ∃ θ : (layered d True).Param,
      finrank ℝ (layered d True).Param
        ≤ ((layered d True).family σ ∅).lieRank θ
          + Fintype.card (layered d True).Hidden := by
  have : Nonempty (Fin (d 0) × Fin (d (Fin.last h))) := ⟨(⟨0, hd _⟩, ⟨0, hd _⟩)⟩
  exact Graph.exists_le_lieRank_of_cover_biased (G := layered d True)
    (G' := layered (sc d) True)
    (fun j : Fin (d 0) × Fin (d (Fin.last h)) => embS d j.1 j.2)
    (fun j => isSub_embS hd hh True j.1 j.2) (cover_edge hd True) (cover_bias hd hh True)
    (fun v hv => ⟨trivial, hv.1⟩) hσ hH hp θ' hθ'

end layered

/-! ### Theorem `an-main`: reduction to scalar input and output -/

namespace AnalyticStatement

/-- The statement `AnalyticStatement.withBiases` for the architectures with one input and one
output. -/
def scalarWithBiases : Prop :=
  ∀ σ : ℝ → ℝ, AnalyticOnNhd ℝ σ Set.univ → (¬ ∃ c : ℝ, σ = fun _ => c) →
    (¬ ∃ p q r : ℝ, PropertyH σ p q r) →
    ∀ (h : ℕ) (d : Fin (h + 1) → ℕ), 2 ≤ h → (∀ ℓ, 0 < d ℓ) → d 0 = 1 → d (Fin.last h) = 1 →
      ∃ θ : (layered d True).Param,
        ((layered d True).family σ ∅).lieRank θ = finrank ℝ (layered d True).Param

/-- The statement `AnalyticStatement.withoutBiases` for the architectures with one input and
one output. -/
def scalarWithoutBiases : Prop :=
  ∀ σ : ℝ → ℝ, AnalyticOnNhd ℝ σ Set.univ → (¬ ∃ a b : ℝ, σ = fun z => a * z + b) →
    (¬ ∃ p r : ℝ, PropertyH σ p 0 r) →
    ∀ (h : ℕ) (d : Fin (h + 1) → ℕ), 2 ≤ h → (∀ ℓ, 0 < d ℓ) → d 0 = 1 → d (Fin.last h) = 1 →
      ∃ θ : (layered d False).Param,
        ((layered d False).family σ ∅).lieRank θ = finrank ℝ (layered d False).Param

/-- Theorem `an-main` with biases follows from the case of scalar input and scalar output. -/
theorem withBiases_of_scalar (hs : scalarWithBiases) : withBiases := by
  intro σ hσ hc hH h d hh hd
  obtain ⟨θ', hθ'⟩ := hs σ hσ hc hH h (layered.sc d) hh (layered.sc_pos hd)
    (layered.sc_zero d) (layered.sc_last d)
  exact layered.exists_fullRank_of_scalar d hd (by omega) True hσ θ' hθ'

/-- Theorem `an-main` without biases follows from the case of scalar input and scalar
output. -/
theorem withoutBiases_of_scalar (hs : scalarWithoutBiases) : withoutBiases := by
  intro σ hσ hc hH h d hh hd
  obtain ⟨θ', hθ'⟩ := hs σ hσ hc hH h (layered.sc d) hh (layered.sc_pos hd)
    (layered.sc_zero d) (layered.sc_last d)
  exact layered.exists_fullRank_of_scalar d hd (by omega) False hσ θ' hθ'

end AnalyticStatement

end ConservationLaws
