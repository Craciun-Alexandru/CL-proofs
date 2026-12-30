/-
Proposition `dag-prop:module` (b), with the family of laws of its proof
(sections/appendix/h-dag.tex).

Let `σ(z) = z^r`, `r ≥ 1`, and let `(B_i, u_i, t_i)` be private modules whose neurons carry no
bias, with pairwise disjoint sets `E(B_i)`. Near a generic parameter the proof of (b) exhibits
one family of conservation laws: the balances `Λ_v` of all hidden neurons `v`, and for each `i`,
`val(B_i)` further laws of the module `B_i` of the kind of (a), that is, functions of the weights
of `E(B_i)` whose gradients are orthogonal to `∇T_i`. Their gradients are linearly independent
near the parameter, and there are `S + ∑_i val(B_i)` of them.

At a parameter `θ₀` without zero coordinate and with `T_i(θ₀) ≠ 0` for all `i`, the laws of (a)
for `B_i` (among them the balances of the neurons of `B_i`) have independent gradients in the
space `A_i(θ₀)`; the spaces `A_i(θ₀)` and the gradients of the balances of the hidden neurons
outside of all modules are independent (`Graph.injective_lawMap`: first-neuron argument and
Euler's identity). Every hidden neuron outside of the modules has an incoming edge from outside
of the modules, or is the exit of a module, so the hypothesis of that lemma holds at `θ₀`.

* `ModFamily.linearIndependent_sumElim`: the independence at one parameter.
* `ModFamily.module_family_laws`: **Proposition `dag-prop:module` (b)**, the family of laws.
* `ModFamily.module_family_laws_card`: the number of these laws is `S + ∑_i val(B_i)`.
-/
import ConservationLaws.Appendix.ModBalances

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Appendix

namespace ModFamily

open scoped RealInnerProductSpace Gradient Topology Classical ContDiff
open Finset Module Graph

variable {V : Type*} [Fintype V] {G : Graph V}
variable {ι : Type*} [Fintype ι] {B : ι → Finset V} {u t : ι → V}

/-- **Independence at one parameter** (proof of Proposition `dag-prop:module` (b)). Let the sets
`E(B_i)` be pairwise disjoint, `T_i(θ) ≠ 0` for all `i`, and let every hidden neuron outside of
the modules be the exit of a module or have an incoming edge with nonzero weight from a vertex
outside of the modules. If for each `i` the vectors `ξ_{i,k}` are linearly independent and lie
in `A_i(θ)`, then the vectors `ξ_{i,k}` together with the gradients `ζ_v(θ)` of the balances of
the hidden neurons outside of the modules are linearly independent. -/
theorem linearIndependent_sumElim (M : ∀ i, G.IsPrivateModule (B i) (u i) (t i)) (r : ℕ)
    (hdisj : ∀ i j, i ≠ j → Disjoint (G.moduleEdges (B i)) (G.moduleEdges (B j)))
    {θ : G.Param} (hT : ∀ i, G.moduleT (B i) (t i) r θ ≠ 0)
    (hnd : ∀ v : G.Outside B,
      (∃ a, G.adj a v.1 ∧ (∀ i, a ∉ B i) ∧ weight θ a v.1 ≠ 0) ∨ ∃ i, t i = v.1)
    {κ : ι → Type*} [∀ i, Fintype (κ i)] (ξ : ∀ i, κ i → G.Param)
    (hξA : ∀ i k, ξ i k ∈ G.moduleSpace (B i) (t i) r θ)
    (hξli : ∀ i, LinearIndependent ℝ (ξ i)) :
    LinearIndependent ℝ (Sum.elim (fun v : G.Outside B => zeta 1 0 (r : ℝ) v.1 θ)
      (fun p : Σ i, κ i => ξ p.1 p.2)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_sigma] at hc
  set g : (i : ι) → G.moduleSpace (B i) (t i) r θ := fun i =>
    ⟨∑ k, c (Sum.inr ⟨i, k⟩) • ξ i k,
      Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hξA i k)⟩ with hg
  have h0 : G.lawMap B t r θ (g, fun v => c (Sum.inl v)) = G.lawMap B t r θ 0 := by
    rw [map_zero]
    show ∑ i, (g i : G.Param) + ∑ v, c (Sum.inl v) • zeta 1 0 (r : ℝ) v.1 θ = 0
    rw [add_comm]
    exact hc
  have h1 := injective_lawMap M r hdisj hT hnd h0
  rintro (v | ⟨i, k⟩)
  · exact congrFun (congrArg Prod.snd h1) v
  · have hgi : ∑ k, c (Sum.inr ⟨i, k⟩) • ξ i k = 0 :=
      congrArg (fun p : (((i : ι) → G.moduleSpace (B i) (t i) r θ) × (G.Outside B → ℝ)) =>
        ((p.1 i : G.moduleSpace (B i) (t i) r θ) : G.Param)) h1
    exact Fintype.linearIndependent_iff.mp (hξli i) (fun k => c (Sum.inr ⟨i, k⟩)) hgi k

/-- Each hidden neuron either lies outside of all modules, or in a module: the map which sorts
the indices of the family of `module_family_laws` accordingly. -/
noncomputable def split :
    G.Hidden ⊕ (Σ i, Fin (G.val (B i))) → G.Outside B ⊕ Σ i, (B i ⊕ Fin (G.val (B i))) :=
  Sum.elim
    (fun v => if h : ∃ i, v.1 ∈ B i then Sum.inr ⟨h.choose, Sum.inl ⟨v.1, h.choose_spec⟩⟩
      else Sum.inl ⟨v.1, v.2, fun i hi => h ⟨i, hi⟩⟩)
    (fun p => Sum.inr ⟨p.1, Sum.inr p.2⟩)

theorem split_injective (M : ∀ i, G.IsPrivateModule (B i) (u i) (t i)) :
    Function.Injective (split (G := G) (B := B)) := by
  let back : G.Outside B ⊕ (Σ i, (B i ⊕ Fin (G.val (B i)))) → G.Hidden ⊕ Σ i, Fin (G.val (B i)) :=
    Sum.elim (fun v => Sum.inl ⟨v.1, v.2.1⟩)
      (fun p => Sum.elim (fun b : B p.1 => Sum.inl ⟨b.1, (M p.1).hidden b.1 b.2⟩)
        (fun k => Sum.inr ⟨p.1, k⟩) p.2)
  refine Function.LeftInverse.injective (g := back) ?_
  rintro (v | ⟨i, k⟩)
  · simp only [split, Sum.elim_inl]
    split_ifs with h
    · rfl
    · rfl
  · rfl

/-- **Proposition `dag-prop:module` (b), the family of laws of its proof.** Let `σ(z) = z^r`
with `r ≥ 1`, and let `(B_i, u_i, t_i)` be private modules whose neurons carry no bias, with
pairwise disjoint sets `E(B_i)`. There is a real-analytic function `g ≢ 0` on the parameter
space (`g(θ) ≠ 0` exactly when no coordinate of `θ` vanishes and `T_i(θ) ≠ 0` for all `i`) such
that near every `θ₀` with `g(θ₀) ≠ 0`: in every neighbourhood of `θ₀` there is an open
neighbourhood `U` of `θ₀` carrying
* the balances `Λ_v` of all hidden neurons `v` (`-2Λ_v = δ_v`), and
* for each `i`, `val(B_i)` smooth functions `η_{i,k}` of `s = (w_e)_{e ∈ E(B_i)}` with
  `⟨∇η_{i,k}, ∇T_i⟩ = 0` on `U` (laws of the module `B_i` of the kind of (a)),
all of which are conservation laws on `U`, with linearly independent gradients at every point
of `U`. -/
theorem module_family_laws (M : ∀ i, G.IsPrivateModule (B i) (u i) (t i)) {r : ℕ} (hr : r ≠ 0)
    (hunb : ∀ i, ∀ b ∈ B i, ¬ G.biased b)
    (hdisj : ∀ i j, i ≠ j → Disjoint (G.moduleEdges (B i)) (G.moduleEdges (B j))) :
    ∃ g : G.Param → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ (∃ θ, g θ ≠ 0) ∧
      (∀ θ, g θ ≠ 0 ↔ (∀ k : G.Index, θ k ≠ 0) ∧ ∀ i, G.moduleT (B i) (t i) r θ ≠ 0) ∧
      ∀ θ₀, g θ₀ ≠ 0 → ∀ s ∈ 𝓝 θ₀, ∃ U ⊆ s, IsOpen U ∧ θ₀ ∈ U ∧
        ∃ η : ∀ i, Fin (G.val (B i)) → G.Param → ℝ,
          (∀ i k, ContDiffOn ℝ ∞ (η i k) U) ∧
          (∀ i k, ∀ θ ∈ U, ∀ θ' ∈ U,
            (∀ a v, a ∈ B i ∨ v ∈ B i → weight θ a v = weight θ' a v) → η i k θ = η i k θ') ∧
          (∀ i k, ∀ θ ∈ U, ⟪∇ (η i k) θ, ∇ (G.moduleT (B i) (t i) r) θ⟫ = 0) ∧
          (∀ v : G.Hidden, (G.family (fun z => z ^ r) ∅).IsLaw U (Lambda 1 0 (r : ℝ) v.1)) ∧
          (∀ i k, (G.family (fun z => z ^ r) ∅).IsLaw U (η i k)) ∧
          ∀ θ ∈ U, LinearIndependent ℝ
            (Sum.elim (fun v : G.Hidden => ∇ (Lambda 1 0 (r : ℝ) v.1) θ)
              (fun p : Σ i, Fin (G.val (B i)) => ∇ (η p.1 p.2) θ)) := by
  -- the generic condition
  set g : G.Param → ℝ := fun θ => (∏ k : G.Index, θ k) * ∏ i, G.moduleT (B i) (t i) r θ
    with hgdef
  have hgiff : ∀ θ, g θ ≠ 0 ↔ (∀ k : G.Index, θ k ≠ 0) ∧ ∀ i, G.moduleT (B i) (t i) r θ ≠ 0 := by
    intro θ
    simp only [hgdef, mul_ne_zero_iff, Finset.prod_ne_zero_iff, mem_univ, true_imp_iff]
  have hga : AnalyticOnNhd ℝ g Set.univ := by
    intro θ _
    refine AnalyticAt.fun_mul (Finset.analyticAt_fun_prod _ fun k _ => ?_)
      (Finset.analyticAt_fun_prod _ fun i _ =>
        analyticOnNhd_moduleT (B i) (t i) r θ (Set.mem_univ θ))
    exact (EuclideanSpace.proj k : G.Param →L[ℝ] ℝ).analyticAt θ
  have hne : ∃ θ, g θ ≠ 0 := by
    have hdT : Dense (⋂ i, {θ : G.Param | G.moduleT (B i) (t i) r θ ≠ 0}) := by
      refine dense_iInter_of_isOpen (fun i => isOpen_ne_fun ?_ continuous_const) fun i =>
        Family.dense_ne_zero_of_analytic (analyticOnNhd_moduleT (B i) (t i) r)
          ((M i).moduleT_ref_pos r 0).ne'
      exact continuous_iff_continuousAt.mpr fun θ =>
        (analyticOnNhd_moduleT (B i) (t i) r θ (Set.mem_univ θ)).continuousAt
    have hdc : Dense {θ : G.Param | ∀ k : G.Index, θ k ≠ 0} := by
      have hd0 := dense_setOf_ne_zero (G := G) (fun e : Empty => (e.elim : G.Param → ℝ))
        (fun e => e.elim) (fun e => e.elim)
      refine hd0.mono ?_
      intro θ h
      exact h.1
    have hco : IsOpen {θ : G.Param | ∀ k : G.Index, θ k ≠ 0} := by
      simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun k =>
        isOpen_ne_fun (EuclideanSpace.proj k : G.Param →L[ℝ] ℝ).continuous continuous_const
    obtain ⟨θ, h1, h2⟩ := (hdT.inter_of_isOpen_right hdc hco).nonempty
    exact ⟨θ, (hgiff θ).mpr ⟨h2, fun i => Set.mem_iInter.mp h1 i⟩⟩
  refine ⟨g, hga, hne, hgiff, fun θ₀ hθ₀ s hs => ?_⟩
  obtain ⟨hc₀, hT₀⟩ := (hgiff θ₀).mp hθ₀
  have hgf : ∀ i, ModBalances.genericFactor (G := G) (B i) (t i) r θ₀ ≠ 0 := fun i =>
    (ModBalances.genericFactor_ne_zero_iff (B i) (t i) r θ₀).mpr ⟨hT₀ i, fun b hb => by
      obtain ⟨a, ha⟩ := ((M i).hidden b hb).1
      exact ⟨a, ha, weight_ne_zero_of_forall_ne_zero hc₀ ha⟩⟩
  have hmod := fun i =>
    (ModBalances.module_laws_with_balances (M i) r (hunb i)).2.2.2 θ₀ (hgf i) s hs
  choose U hUs hUo hθU η hbal hsm hdep hperp hlaw hli using hmod
  -- the indices of the balances of the neurons of `B_i` among the laws `η_i`
  choose β hβ using hbal
  have hβinj : ∀ i, Function.Injective fun b : B i => β i b.1 b.2 := by
    intro i b b' hbb
    have hli' : LinearIndependent ℝ fun b : B i => zeta 1 0 (r : ℝ) b.1 θ₀ :=
      ModBalances.linearIndependent_zeta_of_subset 1 0 r (B i) θ₀ fun b hb => by
        obtain ⟨a, ha⟩ := ((M i).hidden b hb).1
        exact ⟨a, ha, by simpa using weight_ne_zero_of_forall_ne_zero hc₀ ha⟩
    refine hli'.injective ?_
    have e : η i (β i b.1 b.2) = η i (β i b'.1 b'.2) := congrArg (η i) hbb
    rw [hβ i b.1 b.2, hβ i b'.1 b'.2] at e
    have := congrArg (fun H => ∇ H θ₀) e
    simpa only [gradient_Lambda] using this
  -- the other indices
  set J : ∀ i, Finset (Fin ((G.moduleEdges (B i)).card - 1)) := fun i =>
    univ \ univ.image fun b : B i => β i b.1 b.2 with hJ
  have hJcard : ∀ i, (J i).card = G.val (B i) := by
    intro i
    rw [hJ, Finset.card_sdiff_of_subset (subset_univ _), Finset.card_image_of_injective _ (hβinj i),
      card_univ, card_univ, Fintype.card_fin, Fintype.card_coe]
    unfold Graph.val
    omega
  set e : ∀ i, Fin (G.val (B i)) ↪o Fin ((G.moduleEdges (B i)).card - 1) := fun i =>
    (J i).orderEmbOfFin (hJcard i) with he
  have hemem : ∀ i k, e i k ∈ J i := fun i k => (J i).orderEmbOfFin_mem (hJcard i) k
  set φ : ∀ i, B i ⊕ Fin (G.val (B i)) → Fin ((G.moduleEdges (B i)).card - 1) := fun i =>
    Sum.elim (fun b : B i => β i b.1 b.2) (e i) with hφ
  have hφinj : ∀ i, Function.Injective (φ i) := by
    intro i
    refine Function.Injective.sumElim (hβinj i) (e i).injective fun b k hbk => ?_
    have := hemem i k
    rw [hJ, Finset.mem_sdiff] at this
    exact this.2 (Finset.mem_image.mpr ⟨b, mem_univ _, hbk⟩)
  -- the laws of the family
  set ηm : ∀ i, Fin (G.val (B i)) → G.Param → ℝ := fun i k => η i (e i k) with hηm
  set U₀ : Set G.Param := interior s ∩ ⋂ i, U i with hU₀
  have hU₀o : IsOpen U₀ := isOpen_interior.inter (isOpen_iInter_of_finite hUo)
  have hθU₀ : θ₀ ∈ U₀ := ⟨mem_interior_iff_mem_nhds.mpr hs, Set.mem_iInter.mpr hθU⟩
  have hU₀i : ∀ i, U₀ ⊆ U i := fun i θ hθ => Set.mem_iInter.mp hθ.2 i
  -- independence at `θ₀`
  have hnd : ∀ v : G.Outside B,
      (∃ a, G.adj a v.1 ∧ (∀ i, a ∉ B i) ∧ weight θ₀ a v.1 ≠ 0) ∨ ∃ i, t i = v.1 := by
    intro v
    obtain ⟨a, ha⟩ := v.2.1.1
    by_cases h : ∃ i, a ∈ B i
    · obtain ⟨i, hi⟩ := h
      rcases (M i).suc a hi v.1 ha with h' | h'
      · exact absurd h' (v.2.2 i)
      · exact Or.inr ⟨i, h'.symm⟩
    · push Not at h
      exact Or.inl ⟨a, ha, h, weight_ne_zero_of_forall_ne_zero hc₀ ha⟩
  have hηA : ∀ i j, ∇ (η i j) θ₀ ∈ G.moduleSpace (B i) (t i) r θ₀ := fun i j =>
    mem_moduleSpace.mpr ⟨IsPrivateModule.gradient_mem_moduleSupp (hUo i) (hdep i j) (hθU i)
      (((hsm i j).contDiffAt ((hUo i).mem_nhds (hθU i))).differentiableAt (by simp)),
      hperp i j θ₀ (hθU i)⟩
  have hli₀' := linearIndependent_sumElim M r hdisj hT₀ hnd
    (fun i x => ∇ (η i (φ i x)) θ₀) (fun i x => hηA i _)
    (fun i => (hli i θ₀ (hθU i)).comp (φ i) (hφinj i))
  set F : G.Param → G.Hidden ⊕ (Σ i, Fin (G.val (B i))) → G.Param := fun θ =>
    Sum.elim (fun v : G.Hidden => ∇ (Lambda 1 0 (r : ℝ) v.1) θ)
      (fun p : Σ i, Fin (G.val (B i)) => ∇ (ηm p.1 p.2) θ) with hF
  have hli₀ : LinearIndependent ℝ (F θ₀) := by
    have hcomp : F θ₀ = Sum.elim (fun v : G.Outside B => zeta 1 0 (r : ℝ) v.1 θ₀)
        (fun p : Σ i, (B i ⊕ Fin (G.val (B i))) => ∇ (η p.1 (φ p.1 p.2)) θ₀) ∘ split := by
      funext x
      rcases x with v | ⟨i, k⟩
      · simp only [hF, split, Function.comp_apply, Sum.elim_inl, gradient_Lambda]
        split_ifs with h
        · simp only [Sum.elim_inr, hφ, Sum.elim_inl]
          rw [hβ, gradient_Lambda]
        · rfl
      · rfl
    rw [hcomp]
    exact hli₀'.comp _ (split_injective M)
  -- independence persists near `θ₀`
  have hcont : ContinuousAt F θ₀ := by
    refine continuousAt_pi.mpr fun x => ?_
    rcases x with v | ⟨i, k⟩
    · exact (Family.continuousOn_gradient isOpen_univ
        (contDiff_Lambda 1 0 _ _).contDiffOn).continuousAt Filter.univ_mem
    · exact (Family.continuousOn_gradient (hUo i) ((hsm i (e i k)).of_le (by simp))).continuousAt
        ((hUo i).mem_nhds (hθU i))
  obtain ⟨W, hWli, hWo, hθW⟩ := eventually_nhds_iff.mp (hcont.eventually hli₀.eventually)
  have hK : ∀ z, z ∉ (∅ : Set ℝ) → DifferentiableAt ℝ (fun z : ℝ => z ^ r) z :=
    fun z _ => differentiableAt_pow r
  have hUo' : IsOpen (U₀ ∩ W) := hU₀o.inter hWo
  have hsub : ∀ i, U₀ ∩ W ⊆ U i := fun i θ hθ => hU₀i i hθ.1
  refine ⟨U₀ ∩ W, fun θ hθ => interior_subset hθ.1.1, hUo', ⟨hθU₀, hθW⟩, ηm,
    fun i k => (hsm i (e i k)).mono (hsub i),
    fun i k θ hθ θ' hθ' hw => hdep i (e i k) θ (hsub i hθ) θ' (hsub i hθ') hw,
    fun i k θ hθ => hperp i (e i k) θ (hsub i hθ),
    fun v => (isLaw_Lambda_of_propertyH₀ (propertyH₀_monomial hr) hK v.2).mono hUo'
      (Set.subset_univ _),
    fun i k => (hlaw i (e i k)).mono hUo' (hsub i), fun θ hθ => hWli θ hθ.2⟩

/-- **Proposition `dag-prop:module` (b), count.** The family of `module_family_laws` has
`S + ∑_i val(B_i)` members. -/
theorem module_family_laws_card :
    Fintype.card (G.Hidden ⊕ Σ i, Fin (G.val (B i))) = Fintype.card G.Hidden + ∑ i, G.val (B i) := by
  simp [Fintype.card_sum, Fintype.card_sigma]

end ModFamily

end Appendix

end ConservationLaws
