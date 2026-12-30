/-
**Lemma `dag-lem:sum`, dual form**: gluing sub-networks which cover the edges of a graph.
Paper: proof of Theorem `dag-thm:outskip` and Lemma `dag-lem:sum` (sections/appendix/h-dag.tex).

The paper shows `∑_ℓ 𝒦_ℓ = 𝒦(G)`, where `𝒦_ℓ` is the space of vectors supported on the
parameters of the sub-network `N_ℓ` which are annihilated by the differentials of the balances of
`N_ℓ`, and `𝒦(G)` is the common kernel of the differentials of the balances of `G`. Here the
orthogonal complements are compared instead: a vector `ξ ⊥ ev_θ 𝔏(G)` restricts on every
sub-network to a combination of its balance gradients `ζ_v` (as the sub-network has rank
`D' - S'`); the coefficients of the different sub-networks agree, by induction along the graph,
because no weight vanishes; so `ξ` is a combination of the `ζ_v` of `G`, and `K(θ) ≥ D - S`.

* `Graph.le_lieRank_of_cover`: the edges of `G` are covered by sub-networks `N_j` (not
  necessarily induced, but receiving at each hidden vertex all edges of `G`) and by a set `Z` of
  edges between vertices which are not hidden, whose coordinates vanish on `(ev_θ 𝔏)^⊥`.
* `Graph.exists_le_lieRank_of_cover`: the same at some parameter, given parameters of full rank
  of the sub-networks.
-/
import ConservationLaws.Glue

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ConservationLaws

open scoped Classical RealInnerProductSpace Gradient Topology ContDiff
open Finset Module

namespace Graph

variable {V : Type*} [Fintype V] {G : Graph V}
variable {J : Type*} {W : J → Type*} [∀ j, Fintype (W j)] {N : ∀ j, Graph (W j)}

/-- **Lemma `dag-lem:sum`** (dual form, on a graph). Let the sub-networks `N_j` be embedded by
`ι_j` (edges to edges, hidden vertices exactly to hidden vertices, and every edge of `G` into
the image of a hidden vertex comes from `N_j`), and let every edge of `G` be an edge of some
`N_j` or lie in `Z`, a set of edges between vertices which are not hidden and whose coordinates
vanish on `(ev_θ 𝔏)^⊥`. If no weight of `θ` vanishes and `K = D' - S'` holds for every `N_j` at
the restriction of `θ`, then `K(θ) ≥ D - S`. -/
theorem le_lieRank_of_cover (ι : ∀ j, W j → V) (hι : ∀ j, Function.Injective (ι j))
    (hsub : ∀ j a v, (N j).adj a v → G.adj (ι j a) (ι j v))
    (hhid : ∀ j v, (N j).IsHidden v ↔ G.IsHidden (ι j v))
    (hanc : ∀ j v, (N j).IsHidden v → ∀ b, G.adj b (ι j v) → ∃ a, ι j a = b ∧ (N j).adj a v)
    (Z : V → V → Prop) (hZ : ∀ a b, Z a b → ¬ G.IsHidden a ∧ ¬ G.IsHidden b)
    (hcov : ∀ a b, G.adj a b → Z a b ∨ ∃ j a' b', ι j a' = a ∧ ι j b' = b ∧ (N j).adj a' b')
    (hnb : ∀ v, ¬ G.biased v) (hnb' : ∀ j v, ¬ (N j).biased v)
    {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) {p r : ℝ} (hH : PropertyH σ p 0 r)
    (hp : p ≠ 0) {θ : G.Param} (hθ : ∀ a v, G.adj a v → weight θ a v ≠ 0)
    (hmap : ∀ j, (lieEval ((N j).family σ ∅).gens (restr (ι j) θ)).map
      (extL (G := G) (G' := N j) (ι j)).toLinearMap ≤ lieEval (G.family σ ∅).gens θ)
    (hrank : ∀ j, finrank ℝ (N j).Param
      ≤ ((N j).family σ ∅).lieRank (restr (ι j) θ) + Fintype.card (N j).Hidden)
    (hZorth : ∀ ξ ∈ ((G.family σ ∅).lieEval θ)ᗮ, ∀ a b, Z a b → weight ξ a b = 0) :
    finrank ℝ G.Param ≤ (G.family σ ∅).lieRank θ + Fintype.card G.Hidden := by
  set Wz : Submodule ℝ G.Param :=
    Submodule.span ℝ (Set.range fun v : G.Hidden => zeta p 0 r v.1 θ) with hWz
  have hmain : ((G.family σ ∅).lieEval θ)ᗮ ≤ Wz := by
    intro ξ hξ
    have hex : ∀ j, ∃ γ : V → ℝ, (∀ v, ¬ G.IsHidden v → γ v = 0) ∧
        (∀ v', ¬ (N j).IsHidden v' → γ (ι j v') = 0) ∧
        ∀ a' v', (N j).adj a' v' → weight ξ (ι j a') (ι j v')
          = (p * γ (ι j v') - r * γ (ι j a')) * weight θ (ι j a') (ι j v') := fun j =>
      exists_coeff_of_orth' (hι j) (hsub j) (fun v hv => (hhid j v).mp hv) (hnb' j) hσ hH hp
        hθ (hmap j) (hrank j) hξ
    choose γ hγ0 hγ0' hγ using hex
    -- the coefficients do not depend on the sub-network
    have hindep : ∀ v j₁ j₂, v ∈ Set.range (ι j₁) → v ∈ Set.range (ι j₂) →
        γ j₁ v = γ j₂ v := by
      intro v
      induction v using G.acyclic.induction with
      | _ v ih =>
        intro j₁ j₂ h1 h2
        by_cases hv : G.IsHidden v
        · obtain ⟨v₁, rfl⟩ := h1
          obtain ⟨v₂, hv₂⟩ := h2
          obtain ⟨a, ha⟩ := hv.1
          obtain ⟨a₁, ha₁, hadj₁⟩ := hanc j₁ v₁ ((hhid j₁ v₁).mpr hv) a ha
          obtain ⟨a₂, ha₂, hadj₂⟩ := hanc j₂ v₂ ((hhid j₂ v₂).mpr (by rw [hv₂]; exact hv)) a
            (by rw [hv₂]; exact ha)
          have e1 := hγ j₁ a₁ v₁ hadj₁
          have e2 := hγ j₂ a₂ v₂ hadj₂
          rw [ha₁] at e1
          rw [ha₂, hv₂] at e2
          rw [e1, ih a ha j₁ j₂ ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩] at e2
          have e3 := mul_right_cancel₀ (hθ a _ ha) e2
          have e4 : p * γ j₁ (ι j₁ v₁) = p * γ j₂ (ι j₁ v₁) := by linarith
          exact mul_left_cancel₀ hp e4
        · rw [hγ0 j₁ v hv, hγ0 j₂ v hv]
    set γ' : V → ℝ := fun v =>
      if h : ∃ j, v ∈ Set.range (ι j) then γ h.choose v else 0 with hγ'
    have hγ'0 : ∀ v, ¬ G.IsHidden v → γ' v = 0 := fun v hv => by
      simp only [hγ']
      split_ifs
      · exact hγ0 _ v hv
      · rfl
    have hγ'j : ∀ j v', γ' (ι j v') = γ j (ι j v') := fun j v' => by
      have h : ∃ j', ι j v' ∈ Set.range (ι j') := ⟨j, v', rfl⟩
      simp only [hγ', dif_pos h]
      exact hindep _ _ _ h.choose_spec ⟨v', rfl⟩
    have hentry : ∀ a v, weight ξ a v = (p * γ' v - r * γ' a) * weight θ a v := by
      intro a v
      by_cases hav : G.adj a v
      · rcases hcov a v hav with hz | ⟨j, a', v', rfl, rfl, hj⟩
        · rw [hZorth ξ hξ a v hz, hγ'0 a (hZ a v hz).1, hγ'0 v (hZ a v hz).2]; ring
        · rw [hγ j a' v' hj, hγ'j, hγ'j]
      · rw [weight_of_not_adj ξ hav, weight_of_not_adj θ hav, mul_zero]
    have hsum : ξ = ∑ v : V, γ' v • zeta p 0 r v θ := by
      refine ext_weight_bias (fun a v => ?_) (fun v => ?_)
      · rw [hentry, weight_sum]
        have h1 : ∀ u ∈ (Finset.univ : Finset V), weight (γ' u • zeta p 0 r u θ) a v
            = (if u = v then γ' v * (p * weight θ a v) else 0)
              + (if u = a then γ' a * -(r * weight θ a v) else 0) := by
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
    · rw [hγ'0 v hv, zero_smul]; exact Submodule.zero_mem _
  have h1 := Submodule.finrank_mono hmain
  have h2 := ((G.family σ ∅).lieEval θ).finrank_add_finrank_orthogonal
  have h3 : finrank ℝ Wz ≤ Fintype.card G.Hidden :=
    finrank_range_le_card (R := ℝ) (fun v : G.Hidden => zeta p 0 r v.1 θ)
  unfold Family.lieRank
  omega

/-- **Lemma `dag-lem:sum` at a generic parameter.** In the situation of `le_lieRank_of_cover`
(with the inclusions `hmap` and the vanishing `hZorth` at every parameter), if every
sub-network `N_j` has `K = D' - S'` at some parameter, then `K(θ) ≥ D - S` at some parameter
of `G`. -/
theorem exists_le_lieRank_of_cover [Finite J] (ι : ∀ j, W j → V)
    (hι : ∀ j, Function.Injective (ι j))
    (hsub : ∀ j a v, (N j).adj a v → G.adj (ι j a) (ι j v))
    (hhid : ∀ j v, (N j).IsHidden v ↔ G.IsHidden (ι j v))
    (hanc : ∀ j v, (N j).IsHidden v → ∀ b, G.adj b (ι j v) → ∃ a, ι j a = b ∧ (N j).adj a v)
    (Z : V → V → Prop) (hZ : ∀ a b, Z a b → ¬ G.IsHidden a ∧ ¬ G.IsHidden b)
    (hcov : ∀ a b, G.adj a b → Z a b ∨ ∃ j a' b', ι j a' = a ∧ ι j b' = b ∧ (N j).adj a' b')
    (hnb : ∀ v, ¬ G.biased v) (hnb' : ∀ j v, ¬ (N j).biased v)
    {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) {p r : ℝ} (hH : PropertyH σ p 0 r)
    (hp : p ≠ 0)
    (hmap : ∀ j θ, (lieEval ((N j).family σ ∅).gens (restr (ι j) θ)).map
      (extL (G := G) (G' := N j) (ι j)).toLinearMap ≤ lieEval (G.family σ ∅).gens θ)
    (hZorth : ∀ θ, ∀ ξ ∈ ((G.family σ ∅).lieEval θ)ᗮ, ∀ a b, Z a b → weight ξ a b = 0)
    (θ' : ∀ j, (N j).Param)
    (hθ' : ∀ j, finrank ℝ (N j).Param
      ≤ ((N j).family σ ∅).lieRank (θ' j) + Fintype.card (N j).Hidden) :
    ∃ θ : G.Param,
      finrank ℝ G.Param ≤ (G.family σ ∅).lieRank θ + Fintype.card G.Hidden := by
  choose g hg hg0 hgle using fun j => (N j).exists_analytic_le_lieRank hσ (θ' j)
  have hopen : ∀ j, IsOpen {θ : G.Param | g j (restrL (G' := N j) (ι j) θ) ≠ 0} := fun j =>
    isOpen_ne_fun ((hg j).continuous.comp (restrL (G' := N j) (ι j)).continuous)
      continuous_const
  have hdense : ∀ j, Dense {θ : G.Param | g j (restrL (G' := N j) (ι j) θ) ≠ 0} := by
    intro j
    have ha : AnalyticOnNhd ℝ (fun θ : G.Param => g j (restrL (G' := N j) (ι j) θ)) Set.univ :=
      fun θ _ => (hg j _ (Set.mem_univ _)).comp ((restrL (G' := N j) (ι j)).analyticAt θ)
    refine Family.dense_ne_zero_of_analytic ha (θ₀ := ext (ι j) (θ' j)) ?_
    rw [restrL_apply, restr_ext' (hι j) (hsub j) (hnb' j)]
    exact hg0 j
  have hd0 := dense_setOf_ne_zero (G := G) (κ := Empty) (fun j _ => j.elim)
    (fun j => j.elim) (fun j => j.elim)
  have hd1 : Dense (⋂ j, {θ : G.Param | g j (restrL (G' := N j) (ι j) θ) ≠ 0}) :=
    dense_iInter_of_isOpen hopen hdense
  obtain ⟨θ, hθ1, hθ0⟩ := (hd1.inter_of_isOpen_left hd0 (isOpen_iInter_of_finite hopen)).nonempty
  refine ⟨θ, le_lieRank_of_cover ι hι hsub hhid hanc Z hZ hcov hnb hnb' hσ hH hp
    (fun a v hav => weight_ne_zero_of_forall_ne_zero hθ0.1 hav) (fun j => hmap j θ)
    (fun j => ?_) (hZorth θ)⟩
  have := hgle j _ (Set.mem_iInter.mp hθ1 j)
  rw [restrL_apply] at this
  have := hθ' j
  omega

end Graph

end ConservationLaws
