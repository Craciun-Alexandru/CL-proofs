/-
Several outputs: Theorem `app-m-thm:ext` (i) for `d_{h-1} ≥ 2`, by the gluing argument of
Lemma `app-m-lem:glue` (sections/appendix/e-monomial-proof.tex, Section `app-m-sec:ext`).

Paper: for an output `o` consider the sub-network with all inputs and the output `o`. Its Lie
algebra, extended by zero, is contained in the Lie algebra of the network (Lemma
`app-m-lem:glue`). So for `ξ` orthogonal to `ev_θ 𝔏` the part of `ξ` in the parameters of the
sub-network is a combination `∑ c^o_v ζ_v` of the gradients of its laws, by the case of one
output. The coefficients `c^o_v` do not depend on `o`, by induction over the layers, since no
weight vanishes. Hence `ξ` is a combination of the gradients of the laws of the network, and
`K ≥ D - S`.

Here the argument is carried out on an arbitrary graph without biases
(`Graph.exists_le_lieRank_of_outputs`), with an induction along the edges in place of the
induction over the layers, and then applied to the fully connected architectures
(`layered.monomial_several_outputs`). The case `d_{h-1} = 1` of the theorem of the paper uses
part (B) of Theorem `app-thm:monomial` and is not contained in this file.
-/
import ConservationLaws.InputReduction
import ConservationLaws.MonomialCount

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace ConservationLaws

open scoped Classical RealInnerProductSpace Gradient Topology ContDiff
open Finset Module

namespace Graph

variable {V V' : Type*} [Fintype V] [Fintype V'] {G : Graph V} {G' : Graph V'}

/-! ### Lemma `app-m-lem:glue` -/

section glue

variable {ι : V' → V}

/-- If every generator of the sub-network, evaluated at the restricted parameter and extended
by zero, is a generator of the network, then the Lie algebra of the sub-network at the
restricted parameter, extended by zero, is contained in the Lie algebra of the network. -/
theorem map_ext_lieEval_le_of_field (hι : Function.Injective ι)
    (hadj : ∀ a v, G'.adj a v ↔ G.adj (ι a) (ι v)) (hnb' : ∀ v, ¬ G'.biased v) {σ : ℝ → ℝ}
    (hσ : AnalyticOnNhd ℝ σ Set.univ)
    (hfield : ∀ k : (G'.Input → ℝ) × G'.Output, ∃ k₂ : (G.Input → ℝ) × G.Output,
      ∀ θ : G.Param, (G.family σ ∅).field θ k₂.1 k₂.2
        = ext ι ((G'.family σ ∅).field (restr ι θ) k.1 k.2))
    (θ : G.Param) :
    (lieEval (G'.family σ ∅).gens (restr ι θ)).map (extL (G := G) (G' := G') ι).toLinearMap
      ≤ lieEval (G.family σ ∅).gens θ := by
  choose κ hκ using hfield
  set B : (G'.Input → ℝ) × G'.Output → G.Param → G.Param :=
    fun k θ => extL ι ((G'.family σ ∅).gens k (restrL ι θ)) with hB
  have hBgen : ∀ k, B k = (G.family σ ∅).gens (κ k) := by
    intro k
    funext θ
    simp only [hB, Family.gens, extL_apply, restrL_apply]
    exact (hκ k θ).symm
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

/-- **Lemma `app-m-lem:glue`, for the generators**, for a sub-network which forgets some
outputs: the gradient field of the network towards a kept output is the gradient field of the
sub-network, evaluated at the restricted parameter and extended by zero. -/
theorem field_keep (hι : Function.Injective ι) (hadj : ∀ a v, G'.adj a v ↔ G.adj (ι a) (ι v))
    (hinp : ∀ v, G'.IsInput v ↔ G.IsInput (ι v))
    (hcov : ∀ v, ¬ G.IsOutput v → v ∈ Set.range ι)
    (hO : ∀ o', G'.IsOutput o' → G.IsOutput (ι o'))
    (hnb : ∀ v, ¬ G.biased v) (hnb' : ∀ v, ¬ G'.biased v) {σ : ℝ → ℝ}
    (hσ : Differentiable ℝ σ) (θ : G.Param) (x' : G'.Input → ℝ) (o' : G'.Output) :
    (G.family σ ∅).field θ (xext hinp x') ⟨ι o'.1, hO _ o'.2⟩
      = ext ι ((G'.family σ ∅).field (restr ι θ) x' o') := by
  have hnadj : ∀ a, a ∉ Set.range ι → ∀ v, ¬ G.adj a v :=
    fun a ha v h => ha (hcov a fun hout => hout.2 v h)
  have hdead : ∀ a, a ∉ Set.range ι → ∀ v, weight θ a v = 0 :=
    fun a ha v => weight_of_not_adj θ (hnadj a ha v)
  have hw : ∀ a v, weight (restr (G' := G') ι θ) a v = weight θ (ι a) (ι v) :=
    fun a v => weight_restr hadj θ a v
  have hb : ∀ v, bias (restr (G' := G') ι θ) v = bias θ (ι v) := fun v => by
    rw [bias_restr, bias_of_not_biased _ (hnb _)]
  have hx : ∀ v (hv : G'.IsInput v),
      x' ⟨v, hv⟩ = xext hinp x' ⟨ι v, (hinp v).mp hv⟩ :=
    fun v hv => (xext_apply hι hinp x' v hv).symm
  refine ext_weight_bias (fun a v => ?_) (fun v => ?_)
  · rw [weight_field hσ]
    by_cases ha : a ∈ Set.range ι
    · obtain ⟨a', rfl⟩ := ha
      by_cases hav : G.adj (ι a') v
      · by_cases hv : v ∈ Set.range ι
        · obtain ⟨v', rfl⟩ := hv
          rw [weight_ext hι hadj, weight_field hσ, if_pos hav, if_pos ((hadj a' v').mpr hav),
            back_embed hι hadj hinp σ hw hb hdead hx,
            act_embed hι hadj hinp σ hw hb (fun a ha v => hdead a ha _) hx]
        · have hvo : v ≠ ι o'.1 := fun h => hv ⟨o'.1, h.symm⟩
          rw [if_pos hav, weight_ext_of_notMem_right _ _ hv, back_eq _ _ _ hvo]
          simp [hdead v hv]
      · rw [if_neg hav, weight_of_not_adj _ hav]
    · rw [weight_ext_of_notMem_left _ ha, if_neg (hnadj a ha v)]
  · rw [bias_of_not_biased _ (hnb v), bias_of_not_biased _ (hnb v)]

/-- **Lemma `app-m-lem:glue`**, for a sub-network which forgets some outputs. -/
theorem map_ext_lieEval_le_keep (hι : Function.Injective ι)
    (hadj : ∀ a v, G'.adj a v ↔ G.adj (ι a) (ι v))
    (hinp : ∀ v, G'.IsInput v ↔ G.IsInput (ι v))
    (hcov : ∀ v, ¬ G.IsOutput v → v ∈ Set.range ι)
    (hO : ∀ o', G'.IsOutput o' → G.IsOutput (ι o'))
    (hnb : ∀ v, ¬ G.biased v) (hnb' : ∀ v, ¬ G'.biased v) {σ : ℝ → ℝ}
    (hσ : AnalyticOnNhd ℝ σ Set.univ) (θ : G.Param) :
    (lieEval (G'.family σ ∅).gens (restr ι θ)).map (extL (G := G) (G' := G') ι).toLinearMap
      ≤ lieEval (G.family σ ∅).gens θ :=
  map_ext_lieEval_le_of_field hι hadj hnb' hσ (fun k =>
    ⟨(xext hinp k.1, ⟨ι k.2.1, hO _ k.2.2⟩), fun θ =>
      field_keep hι hadj hinp hcov hO hnb hnb'
        (fun z => (hσ z (Set.mem_univ z)).differentiableAt) θ k.1 k.2⟩) θ

/-- The part of a vector `ξ ⊥ ev_θ 𝔏` in the parameters of a sub-network of rank `D' - S'` is
a combination of the vectors `ζ_v` of the sub-network. In terms of the entries of `ξ`: there
are coefficients `γ_v`, zero unless `v` is a hidden neuron, such that the entry of `ξ` at an
edge `(a, v)` of the sub-network is `(p γ_v - r γ_a) w_{av}`. -/
theorem exists_coeff_of_orth (hι : Function.Injective ι)
    (hadj : ∀ a v, G'.adj a v ↔ G.adj (ι a) (ι v))
    (hhid : ∀ v', G'.IsHidden v' → G.IsHidden (ι v')) (hnb' : ∀ v, ¬ G'.biased v)
    {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) {p r : ℝ} (hH : PropertyH σ p 0 r)
    (hp : p ≠ 0) {θ : G.Param} (hθ : ∀ a v, G.adj a v → weight θ a v ≠ 0)
    (hmap : (lieEval (G'.family σ ∅).gens (restr ι θ)).map
      (extL (G := G) (G' := G') ι).toLinearMap ≤ lieEval (G.family σ ∅).gens θ)
    (hrank : finrank ℝ G'.Param
      ≤ (G'.family σ ∅).lieRank (restr ι θ) + Fintype.card G'.Hidden)
    {ξ : G.Param} (hξ : ξ ∈ ((G.family σ ∅).lieEval θ)ᗮ) :
    ∃ γ : V → ℝ, (∀ v, ¬ G.IsHidden v → γ v = 0) ∧
      ∀ a' v', weight ξ (ι a') (ι v')
        = (p * γ (ι v') - r * γ (ι a')) * weight θ (ι a') (ι v') := by
  set W : Submodule ℝ G'.Param := Submodule.span ℝ
    (Set.range fun v : G'.Hidden => zeta p 0 r v.1 (restr (G' := G') ι θ)) with hW
  have hnd : ∀ v, G'.IsHidden v →
      ∃ a, G'.adj a v ∧ p * weight (restr (G' := G') ι θ) a v ≠ 0 := by
    intro v hv
    obtain ⟨a, ha⟩ := hv.1
    refine ⟨a, ha, mul_ne_zero hp ?_⟩
    rw [weight_restr hadj]
    exact hθ _ _ ((hadj a v).mp ha)
  have h1 : Wᗮ ≤ (G'.family σ ∅).lieEval (restr ι θ) := fun η hη =>
    mem_lieEval_of_orth hσ hH hnd hrank fun v =>
      (Submodule.mem_orthogonal _ _).mp hη _ (Submodule.subset_span ⟨v, rfl⟩)
  have h2 : restr (G' := G') ι ξ ∈ ((G'.family σ ∅).lieEval (restr ι θ))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro η hη
    rw [← inner_ext hι hadj]
    refine (Submodule.mem_orthogonal _ _).mp hξ _ ?_
    rw [Family.lieEval_eq] at hη ⊢
    exact hmap (Submodule.mem_map.mpr ⟨η, hη, rfl⟩)
  have h3 : restr (G' := G') ι ξ ∈ W := by
    have := Submodule.orthogonal_le h1 h2
    rwa [Submodule.orthogonal_orthogonal] at this
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp h3
  refine ⟨fun v => ∑ u : G'.Hidden, if ι u.1 = v then c u else 0, fun v hv => ?_,
    fun a' v' => ?_⟩
  · refine Finset.sum_eq_zero fun u _ => ?_
    rw [if_neg]
    intro h
    exact hv (h ▸ hhid _ u.2)
  · rw [← weight_restr (G' := G') hadj ξ, ← hc, weight_sum]
    simp only [weight_smul, weight_zeta, weight_restr hadj, hι.eq_iff]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [@eq_comm _ u.1 v', @eq_comm _ u.1 a']
    split_ifs <;> ring

end glue

/-! ### Gluing the sub-networks with one output -/

/-- **The gluing argument of Theorem `app-m-thm:ext` (i).** Let the sub-networks `ι j` of `G`
contain all vertices of `G` which are not outputs, and let every vertex of `G` lie in one of
them. If `K = D' - S'` holds for all the sub-networks at the restrictions of `θ`, and no weight
of `θ` vanishes, then `K(θ) ≥ D - S`. -/
theorem le_lieRank_of_outputs {J : Type*} [Nonempty J] (ι : J → V' → V)
    (hι : ∀ j, Function.Injective (ι j))
    (hadj : ∀ j a v, G'.adj a v ↔ G.adj (ι j a) (ι j v))
    (hinp : ∀ j v, G'.IsInput v ↔ G.IsInput (ι j v))
    (hcov : ∀ j v, ¬ G.IsOutput v → v ∈ Set.range (ι j))
    (hO : ∀ j o', G'.IsOutput o' → G.IsOutput (ι j o'))
    (hhid : ∀ j v', G'.IsHidden v' → G.IsHidden (ι j v'))
    (hall : ∀ v, ∃ j, v ∈ Set.range (ι j))
    (hnb : ∀ v, ¬ G.biased v) (hnb' : ∀ v, ¬ G'.biased v)
    {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) {p r : ℝ} (hH : PropertyH σ p 0 r)
    (hp : p ≠ 0) {θ : G.Param} (hθ : ∀ a v, G.adj a v → weight θ a v ≠ 0)
    (hrank : ∀ j, finrank ℝ G'.Param
      ≤ (G'.family σ ∅).lieRank (restr (ι j) θ) + Fintype.card G'.Hidden) :
    finrank ℝ G.Param ≤ (G.family σ ∅).lieRank θ + Fintype.card G.Hidden := by
  set W : Submodule ℝ G.Param :=
    Submodule.span ℝ (Set.range fun v : G.Hidden => zeta p 0 r v.1 θ) with hW
  have hmain : ((G.family σ ∅).lieEval θ)ᗮ ≤ W := by
    intro ξ hξ
    have hex : ∀ j, ∃ γ : V → ℝ, (∀ v, ¬ G.IsHidden v → γ v = 0) ∧
        ∀ a' v', weight ξ (ι j a') (ι j v')
          = (p * γ (ι j v') - r * γ (ι j a')) * weight θ (ι j a') (ι j v') := fun j =>
      exists_coeff_of_orth (hι j) (hadj j) (hhid j) hnb' hσ hH hp hθ
        (map_ext_lieEval_le_keep (hι j) (hadj j) (hinp j) (hcov j) (hO j) hnb hnb' hσ θ)
        (hrank j) hξ
    choose γ hγ0 hγ using hex
    -- the coefficients do not depend on the sub-network
    have hindep : ∀ j₁ j₂ v, γ j₁ v = γ j₂ v := by
      intro j₁ j₂ v
      induction v using G.acyclic.induction with
      | _ v ih =>
        by_cases hv : G.IsHidden v
        · obtain ⟨a, ha⟩ := hv.1
          obtain ⟨t, ht⟩ := hv.2
          have hvo : ¬ G.IsOutput v := fun h => h.2 t ht
          have hao : ¬ G.IsOutput a := fun h => h.2 v ha
          obtain ⟨v₁, hv₁⟩ := hcov j₁ v hvo
          obtain ⟨a₁, ha₁⟩ := hcov j₁ a hao
          obtain ⟨v₂, hv₂⟩ := hcov j₂ v hvo
          obtain ⟨a₂, ha₂⟩ := hcov j₂ a hao
          have e1 := hγ j₁ a₁ v₁
          have e2 := hγ j₂ a₂ v₂
          rw [ha₁, hv₁] at e1
          rw [ha₂, hv₂] at e2
          rw [e1, ih a ha] at e2
          have e3 := mul_right_cancel₀ (hθ a v ha) e2
          have e4 : p * γ j₁ v = p * γ j₂ v := by linarith
          exact mul_left_cancel₀ hp e4
        · rw [hγ0 j₁ v hv, hγ0 j₂ v hv]
    obtain ⟨j₀⟩ := ‹Nonempty J›
    have hentry : ∀ a v, weight ξ a v = (p * γ j₀ v - r * γ j₀ a) * weight θ a v := by
      intro a v
      by_cases hav : G.adj a v
      · obtain ⟨j, v', hv'⟩ := hall v
        obtain ⟨a', ha'⟩ := hcov j a (fun h => h.2 v hav)
        have e := hγ j a' v'
        rw [ha', hv'] at e
        rw [e, hindep j j₀ v, hindep j j₀ a]
      · rw [weight_of_not_adj ξ hav, weight_of_not_adj θ hav, mul_zero]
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
      · rw [bias_of_not_biased _ (hnb v), bias_of_not_biased _ (hnb v)]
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

/-- **Theorem `app-m-thm:ext` (i), on a graph.** In the situation of `le_lieRank_of_outputs`:
if `K = D' - S'` holds at some parameter of the sub-network `G'`, then `K = D - S` holds at
some parameter of `G`. -/
theorem exists_le_lieRank_of_outputs {J : Type*} [Finite J] [Nonempty J] (ι : J → V' → V)
    (hι : ∀ j, Function.Injective (ι j))
    (hadj : ∀ j a v, G'.adj a v ↔ G.adj (ι j a) (ι j v))
    (hinp : ∀ j v, G'.IsInput v ↔ G.IsInput (ι j v))
    (hcov : ∀ j v, ¬ G.IsOutput v → v ∈ Set.range (ι j))
    (hO : ∀ j o', G'.IsOutput o' → G.IsOutput (ι j o'))
    (hhid : ∀ j v', G'.IsHidden v' → G.IsHidden (ι j v'))
    (hall : ∀ v, ∃ j, v ∈ Set.range (ι j))
    (hnb : ∀ v, ¬ G.biased v) (hnb' : ∀ v, ¬ G'.biased v)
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
  refine ⟨θ, le_lieRank_of_outputs ι hι hadj hinp hcov hO hhid hall hnb hnb' hσ hH hp
    (fun a v hav => weight_ne_zero_of_forall_ne_zero hθ0.1 hav) (fun j => ?_)⟩
  have := hgle _ (Set.mem_iInter.mp hθ1 j)
  rw [restrL_apply] at this
  omega

end Graph

/-! ### The fully connected architectures -/

namespace layered

variable {h : ℕ}

theorem val_lt_one {d : Fin (h + 1) → ℕ}
    (v : LayeredVertex (Function.update d (Fin.last h) 1)) (hv : v.1 = Fin.last h) :
    v.2.val = 0 := by
  obtain ⟨ℓ, k⟩ := v
  simp only at hv
  subst hv
  have := k.isLt
  simp at this
  simpa using this

/-- The embedding of the architecture `(d_0, …, d_{h-1}, 1)` into `(d_0, …, d_{h-1}, d_h)`
which sends the output to the output `j`. -/
def embOut (d : Fin (h + 1) → ℕ) (j : Fin (d (Fin.last h)))
    (v : LayeredVertex (Function.update d (Fin.last h) 1)) : LayeredVertex d :=
  if hℓ : v.1 = Fin.last h then ⟨Fin.last h, j⟩
  else ⟨v.1, ⟨v.2.val, lt_of_lt_of_eq v.2.isLt (Function.update_of_ne hℓ _ _)⟩⟩

theorem embOut_fst (d : Fin (h + 1) → ℕ) (j : Fin (d (Fin.last h)))
    (v : LayeredVertex (Function.update d (Fin.last h) 1)) : (embOut d j v).1 = v.1 := by
  by_cases hℓ : v.1 = Fin.last h
  · simp only [embOut, dif_pos hℓ]; exact hℓ.symm
  · simp only [embOut, dif_neg hℓ]

theorem embOut_snd (d : Fin (h + 1) → ℕ) (j : Fin (d (Fin.last h)))
    (v : LayeredVertex (Function.update d (Fin.last h) 1)) :
    (embOut d j v).2.val = if v.1 = Fin.last h then j.val else v.2.val := by
  by_cases hℓ : v.1 = Fin.last h
  · have e : embOut d j v = ⟨Fin.last h, j⟩ := by unfold embOut; rw [dif_pos hℓ]
    rw [e, if_pos hℓ]
  · have e : embOut d j v
        = ⟨v.1, ⟨v.2.val, lt_of_lt_of_eq v.2.isLt (Function.update_of_ne hℓ _ _)⟩⟩ := by
      unfold embOut; rw [dif_neg hℓ]
    rw [e, if_neg hℓ]

/-- The lower bound of Theorem `app-m-thm:ext` (i) for `d_{h-1} ≥ 2`, with the lower bound of
part (A) of Theorem `app-thm:monomial` for the architecture `(d_0, …, d_{h-1}, 1)` (that is,
`Function.update d (Fin.last h) 1`) as a hypothesis. -/
theorem exists_le_lieRank_several_outputs_of_le {r : ℕ} (hr : 2 ≤ r) (hh : 2 ≤ h)
    (d : Fin (h + 1) → ℕ) (hlast : 1 ≤ d (Fin.last h))
    (hd : ∀ ℓ : Fin (h + 1), ℓ.val < h → 2 ≤ d ℓ)
    (hlow : ∃ θ : (layered (Function.update d (Fin.last h) 1) False).Param,
      finrank ℝ (layered (Function.update d (Fin.last h) 1) False).Param
        ≤ ((layered (Function.update d (Fin.last h) 1) False).family (fun z => z ^ r) ∅).lieRank θ
          + Fintype.card (layered (Function.update d (Fin.last h) 1) False).Hidden) :
    ∃ θ : (layered d False).Param,
      finrank ℝ (layered d False).Param
        ≤ ((layered d False).family (fun z => z ^ r) ∅).lieRank θ
          + Fintype.card (layered d False).Hidden := by
  have hh0 : 0 < h := by omega
  have hpos : ∀ ℓ, 0 < d ℓ := by
    intro ℓ
    by_cases h1 : ℓ.val < h
    · have := hd ℓ h1; omega
    · have : ℓ = Fin.last h := Fin.ext (by have := ℓ.isLt; simp [Fin.last]; omega)
      rw [this]; exact hlast
  have hlt : ∀ ℓ : Fin (h + 1), ℓ.val < h → ℓ ≠ Fin.last h := by
    intro ℓ hℓ e
    rw [e] at hℓ
    simp [Fin.last] at hℓ
  have hpos' : ∀ ℓ, 0 < Function.update d (Fin.last h) 1 ℓ := by
    intro ℓ
    by_cases e : ℓ = Fin.last h
    · subst e; simp
    · rw [Function.update_of_ne e]; exact hpos ℓ
  obtain ⟨θ', hθ'⟩ := hlow
  have : Nonempty (Fin (d (Fin.last h))) := ⟨⟨0, hlast⟩⟩
  have hinjE : ∀ j : Fin (d (Fin.last h)), Function.Injective (embOut d j) := by
    intro j v w hvw
    have h1 : v.1 = w.1 := by
      have := congrArg (fun x : LayeredVertex d => x.1) hvw
      simpa [embOut_fst] using this
    have h3 : (embOut d j v).2.val = (embOut d j w).2.val := by rw [hvw]
    rw [embOut_snd, embOut_snd] at h3
    refine lv_ext h1 ?_
    by_cases hv : v.1 = Fin.last h
    · have hw : w.1 = Fin.last h := h1 ▸ hv
      rw [val_lt_one v hv, val_lt_one w hw]
    · have hw : ¬ w.1 = Fin.last h := h1 ▸ hv
      simp only [hv, hw, if_false] at h3
      exact h3
  refine Graph.exists_le_lieRank_of_outputs (G := layered d False)
    (G' := layered (Function.update d (Fin.last h) 1) False) (embOut d) hinjE
    (fun j a v => ?_) (fun j v => ?_) (fun j v hv => ?_) (fun j o' ho => ?_)
    (fun j v' hv => ?_) (fun v => ?_) (withoutBiases d) (withoutBiases _)
    (fun z _ => analyticAt_id.pow r) (propertyH₀_monomial (n := r) (by omega)) one_ne_zero
    θ' hθ'
  · show a.1.val + 1 = v.1.val ↔ (embOut d j a).1.val + 1 = (embOut d j v).1.val
    rw [embOut_fst, embOut_fst]
  · rw [isInput_iff hpos', isInput_iff hpos, embOut_fst]
  · rw [isOutput_iff hpos hh0] at hv
    have hv0 : v.1 ≠ Fin.last h := fun e => hv (by rw [e]; rfl)
    refine ⟨⟨v.1, ⟨v.2.val, by rw [Function.update_of_ne hv0]; exact v.2.isLt⟩⟩, ?_⟩
    refine lv_ext (embOut_fst _ _ _) ?_
    rw [embOut_snd]
    simp [hv0]
  · rw [isOutput_iff hpos' hh0] at ho
    rw [isOutput_iff hpos hh0, embOut_fst]
    exact ho
  · rw [isHidden_iff hpos'] at hv
    rw [isHidden_iff hpos, embOut_fst]
    exact hv
  · by_cases hv : v.1 = Fin.last h
    · obtain ⟨ℓ, k⟩ := v
      simp only at hv
      subst hv
      refine ⟨k, ⟨⟨Fin.last h, ⟨0, hpos' _⟩⟩, ?_⟩⟩
      refine lv_ext (embOut_fst _ _ _) ?_
      rw [embOut_snd]
      simp
    · refine ⟨⟨0, hlast⟩,
        ⟨⟨v.1, ⟨v.2.val, by rw [Function.update_of_ne hv]; exact v.2.isLt⟩⟩, ?_⟩⟩
      refine lv_ext (embOut_fst _ _ _) ?_
      rw [embOut_snd]
      simp [hv]

/-- **The lower bound of Theorem `app-m-thm:ext` (i)** for `d_{h-1} ≥ 2`: for `σ(z) = z^r`,
`r ≥ 2`, without biases, `h ≥ 2`, `d_0, …, d_{h-1} ≥ 2` and `d_h ≥ 1`, there is a parameter
with `K(θ) ≥ D - S`. -/
theorem exists_le_lieRank_several_outputs {r : ℕ} (hr : 2 ≤ r) (hh : 2 ≤ h)
    (d : Fin (h + 1) → ℕ) (hlast : 1 ≤ d (Fin.last h))
    (hd : ∀ ℓ : Fin (h + 1), ℓ.val < h → 2 ≤ d ℓ) :
    ∃ θ : (layered d False).Param,
      finrank ℝ (layered d False).Param
        ≤ ((layered d False).family (fun z => z ^ r) ∅).lieRank θ
          + Fintype.card (layered d False).Hidden := by
  have hlt : ∀ ℓ : Fin (h + 1), ℓ.val < h → ℓ ≠ Fin.last h := by
    intro ℓ hℓ e
    rw [e] at hℓ
    simp [Fin.last] at hℓ
  refine exists_le_lieRank_several_outputs_of_le hr hh d hlast hd
    (exists_le_lieRank_monomial hr hh _ (by simp) fun ℓ hℓ => ?_)
  rw [Function.update_of_ne (hlt ℓ hℓ)]; exact hd ℓ hℓ

/-- Theorem `app-m-thm:ext` (i) for `d_{h-1} ≥ 2`, with the lower bound of part (A) of Theorem
`app-thm:monomial` for the architecture `(d_0, …, d_{h-1}, 1)` (that is,
`Function.update d (Fin.last h) 1`) as a hypothesis. -/
theorem monomial_several_outputs_of_le {r : ℕ} (hr : 2 ≤ r) (hh : 2 ≤ h)
    (d : Fin (h + 1) → ℕ) (hlast : 1 ≤ d (Fin.last h))
    (hd : ∀ ℓ : Fin (h + 1), ℓ.val < h → 2 ≤ d ℓ)
    (hlow : ∃ θ : (layered (Function.update d (Fin.last h) 1) False).Param,
      finrank ℝ (layered (Function.update d (Fin.last h) 1) False).Param
        ≤ ((layered (Function.update d (Fin.last h) 1) False).family (fun z => z ^ r) ∅).lieRank θ
          + Fintype.card (layered (Function.update d (Fin.last h) 1) False).Hidden) :
    ∃ g : (layered d False).Param → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 →
        ((layered d False).family (fun z => z ^ r) ∅).lieRank θ
          + Fintype.card (layered d False).Hidden = finrank ℝ (layered d False).Param := by
  have hσ : AnalyticOnNhd ℝ (fun z : ℝ => z ^ r) Set.univ := fun z _ => analyticAt_id.pow _
  obtain ⟨θ₀, hθ₀⟩ := exists_le_lieRank_several_outputs_of_le hr hh d hlast hd hlow
  obtain ⟨g, hg, hg0, hgK⟩ := (layered d False).exists_analytic_le_lieRank hσ θ₀
  refine ⟨g, hg, ⟨θ₀, hg0⟩, fun θ hθ => ?_⟩
  have hle := Graph.lieRank_add_card_hidden_le (G := layered d False) hσ
    (propertyH₀_monomial (n := r) (by omega)) (Or.inr rfl) θ
  have := hgK θ hθ
  omega

/-- **Theorem `app-m-thm:ext` (i)** (several outputs), for `d_{h-1} ≥ 2`. Let `σ(z) = z^r`
with an integer `r ≥ 2`, and let `d = (d_0, …, d_h)` with `h ≥ 2`, `d_0, …, d_{h-1} ≥ 2` and
`d_h ≥ 1`, without biases. Then there is a real-analytic function `g` on the parameter space,
not identically zero, such that `K(θ) + S = D` for every `θ` with `g(θ) ≠ 0`. Moreover
`K(θ) + S ≤ D` at every `θ`. -/
theorem monomial_several_outputs {r : ℕ} (hr : 2 ≤ r) (hh : 2 ≤ h) (d : Fin (h + 1) → ℕ)
    (hlast : 1 ≤ d (Fin.last h)) (hd : ∀ ℓ : Fin (h + 1), ℓ.val < h → 2 ≤ d ℓ) :
    ∃ g : (layered d False).Param → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 →
        ((layered d False).family (fun z => z ^ r) ∅).lieRank θ
          + Fintype.card (layered d False).Hidden = finrank ℝ (layered d False).Param :=
  monomial_several_outputs_of_le hr hh d hlast hd
    (exists_le_lieRank_monomial hr hh _ (by simp) fun ℓ hℓ => by
      rw [Function.update_of_ne (fun e => by rw [e] at hℓ; simp at hℓ)]; exact hd ℓ hℓ)

end layered

end ConservationLaws
