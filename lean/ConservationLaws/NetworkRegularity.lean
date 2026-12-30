/-
Regularity of the network family, and Appendix A for networks.
Paper: Appendix A (sections/appendix/a-setting.tex), Lemma `app-s-lem:kernel` (c),
Lemma `app-s-lem:generic`, Lemma `app-s-lem:sub` (a); Proposition `dag-prop:H`, last sentence.

`Abstract.lean` proves Appendix A for an abstract family, with the regularity of the family as
a hypothesis (`Family.IsRegular`, respectively analyticity of the vectors `X^i_x(θ)`). This
file proves these hypotheses for the networks of `Network.lean`:

* `Graph.isRegular_family`: for an activation in the sense of the paper (continuous, `C¹`
  outside of a finite set `K` of kinks), admissibility of an input is an open condition on
  `θ`, and `θ ↦ ∇_θ f^o_θ(x)` is continuous on the set of these `θ`;
* `Graph.analyticOnNhd_field`: for a real-analytic activation `θ ↦ ∇_θ f^o_θ(x)` is analytic;
* `Graph.kernel_dropBiases_eq_bot`: Lemma `app-s-lem:sub` (a).

and states the lemmas of Appendix A for networks.
-/
import ConservationLaws.NeuronLawDAG
import ConservationLaws.ClassH
import ConservationLaws.Completeness
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.InnerProductSpace.PiL2

set_option linter.unusedSectionVars false

namespace ConservationLaws

open scoped RealInnerProductSpace Gradient Topology Classical
open Set Filter

/-! ### Two general facts -/

section general

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The gradient of a real-analytic function on a finite-dimensional space is analytic. -/
theorem analyticOnNhd_gradient {g : E → ℝ} (hg : AnalyticOnNhd ℝ g univ) :
    AnalyticOnNhd ℝ (∇ g) univ := by
  have hd : AnalyticOnNhd ℝ (fderiv ℝ g) univ := AnalyticOnNhd.fderiv (F := ℝ) hg
  set b := stdOrthonormalBasis ℝ E with hb
  have hrepr : ∇ g = fun θ => ∑ i, (fderiv ℝ g θ (b i)) • b i := by
    funext θ
    rw [← b.sum_repr' (∇ g θ)]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply
  rw [hrepr]
  intro θ _
  refine Finset.analyticAt_fun_sum _ fun i _ => ?_
  have h1 : AnalyticAt ℝ (fun θ => fderiv ℝ g θ (b i)) θ :=
    ((ContinuousLinearMap.apply ℝ ℝ (b i)).analyticAt _).comp (hd θ (mem_univ θ))
  exact h1.fun_smul analyticAt_const

/-- A conservation law on `U` is a conservation law on every open subset of `U`. -/
theorem Family.IsLaw.mono {X ι : Type*} {F : Family E X ι} {U U' : Set E} {H : E → ℝ}
    (h : F.IsLaw U H) (hU' : IsOpen U') (hsub : U' ⊆ U) : F.IsLaw U' H where
  isOpen := hU'
  contDiffOn := h.contDiffOn.mono hsub
  orth := fun θ hθ => h.orth θ (hsub hθ)

end general

namespace Graph

variable {V : Type*} [Fintype V] {G : Graph V}

theorem weight_eq_weightL (a v : V) :
    (fun θ : G.Param => weight θ a v) = ⇑(weightL (G := G) a v) :=
  funext fun θ => (weightL_apply a v θ).symm

theorem bias_eq_biasL (v : V) : (fun θ : G.Param => bias θ v) = ⇑(biasL (G := G) v) :=
  funext fun θ => (biasL_apply v θ).symm

/-! ### Continuity, `C¹` and analyticity of the forward pass in the parameter -/

/-- For a continuous activation every pre-activation is continuous in the parameter. -/
theorem continuous_pre {σ : ℝ → ℝ} (hσ : Continuous σ) (x : G.Input → ℝ) (v : V) :
    Continuous (fun θ : G.Param => G.pre σ θ x v) := by
  induction v using G.acyclic.induction with
  | _ v ih =>
    have hfun : (fun θ' : G.Param => G.pre σ θ' x v) = fun θ' =>
        (∑ a, if G.adj a v then weight θ' a v * G.act σ θ' x a else 0) + bias θ' v :=
      funext fun θ' => pre_eq_sum_ite σ θ' x v
    rw [hfun]
    have hterm : ∀ a, Continuous fun θ' : G.Param =>
        if G.adj a v then weight θ' a v * G.act σ θ' x a else 0 := by
      intro a
      by_cases h : G.adj a v
      · simp only [h, ↓reduceIte]
        have hw : Continuous fun θ' : G.Param => weight θ' a v := by
          rw [weight_eq_weightL]; exact (weightL (G := G) a v).continuous
        refine hw.mul ?_
        by_cases ha : G.IsInput a
        · simp only [act_of_isInput σ _ x ha]
          exact continuous_const
        · simp only [act_of_not_isInput σ _ x ha]
          exact hσ.comp (ih a h)
      · simp only [h, ↓reduceIte]
        exact continuous_const
    have hb : Continuous fun θ' : G.Param => bias θ' v := by
      rw [bias_eq_biasL]; exact (biasL (G := G) v).continuous
    exact (continuous_finsetSum _ fun a _ => hterm a).add hb

/-- **Admissibility is an open condition on the parameter**: for a continuous activation and a
closed set `K` of kinks, the set of the `θ` with `x ∈ 𝒳_θ` is open. -/
theorem isOpen_setOf_mem_admissible {σ : ℝ → ℝ} (hσ : Continuous σ) {K : Set ℝ}
    (hK : IsClosed K) (x : G.Input → ℝ) : IsOpen {θ : G.Param | x ∈ G.admissible σ K θ} := by
  have : {θ : G.Param | x ∈ G.admissible σ K θ}
      = ⋂ v : V, {θ : G.Param | G.IsHidden v → G.pre σ θ x v ∉ K} := by
    ext θ; simp [admissible]
  rw [this]
  refine isOpen_iInter_of_finite fun v => ?_
  by_cases hv : G.IsHidden v
  · simp only [hv, forall_const]
    exact hK.isOpen_compl.preimage (continuous_pre hσ x v)
  · simp [hv]

/-- At an admissible input every pre-activation is `C¹` in the parameter, if `σ` is `C¹` at
every point outside of `K`. -/
theorem contDiffAt_pre {σ : ℝ → ℝ} {K : Set ℝ} (hK : ∀ z, z ∉ K → ContDiffAt ℝ 1 σ z)
    {θ : G.Param} {x : G.Input → ℝ} (hx : x ∈ G.admissible σ K θ) (v : V) :
    ContDiffAt ℝ 1 (fun θ' : G.Param => G.pre σ θ' x v) θ := by
  induction v using G.acyclic.induction with
  | _ v ih =>
    have hfun : (fun θ' : G.Param => G.pre σ θ' x v) = fun θ' =>
        (∑ a, if G.adj a v then weight θ' a v * G.act σ θ' x a else 0) + bias θ' v :=
      funext fun θ' => pre_eq_sum_ite σ θ' x v
    rw [hfun]
    refine ContDiffAt.add (ContDiffAt.sum fun a _ => ?_) ?_
    · by_cases h : G.adj a v
      · simp only [h, ↓reduceIte]
        refine ContDiffAt.mul ?_ ?_
        · rw [weight_eq_weightL]; exact (weightL (G := G) a v).contDiff.contDiffAt
        · by_cases ha : G.IsInput a
          · simp only [act_of_isInput σ _ x ha]
            exact contDiffAt_const
          · simp only [act_of_not_isInput σ _ x ha]
            exact (hK _ (hx a (G.isHidden_of_adj_of_not_isInput h ha))).comp θ (ih a h)
      · simp only [h, ↓reduceIte]
        exact contDiffAt_const
    · rw [bias_eq_biasL]; exact (biasL (G := G) v).contDiff.contDiffAt

/-- For a real-analytic activation every pre-activation is analytic in the parameter. -/
theorem analyticAt_pre {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ) (x : G.Input → ℝ) (v : V)
    (θ : G.Param) : AnalyticAt ℝ (fun θ' : G.Param => G.pre σ θ' x v) θ := by
  induction v using G.acyclic.induction with
  | _ v ih =>
    have hfun : (fun θ' : G.Param => G.pre σ θ' x v) = fun θ' =>
        (∑ a, if G.adj a v then weight θ' a v * G.act σ θ' x a else 0) + bias θ' v :=
      funext fun θ' => pre_eq_sum_ite σ θ' x v
    rw [hfun]
    refine AnalyticAt.fun_add (Finset.analyticAt_fun_sum _ fun a _ => ?_) ?_
    · by_cases h : G.adj a v
      · simp only [h, ↓reduceIte]
        refine AnalyticAt.fun_mul ?_ ?_
        · rw [weight_eq_weightL]; exact (weightL (G := G) a v).analyticAt θ
        · by_cases ha : G.IsInput a
          · simp only [act_of_isInput σ _ x ha]
            exact analyticAt_const
          · simp only [act_of_not_isInput σ _ x ha]
            exact (hσ _ (mem_univ _)).comp (ih a h)
      · simp only [h, ↓reduceIte]
        exact analyticAt_const
    · rw [bias_eq_biasL]; exact (biasL (G := G) v).analyticAt θ

/-! ### The three statements -/

/-- **The network family is regular** in the sense used in the proof of
Lemma `app-s-lem:kernel` (c): for an activation in the sense of the paper (continuous, `C¹`
outside of the finite set `K` of kinks), and every input `x`, the set of the parameters `θ`
with `x ∈ 𝒳_θ` is open, and `θ ↦ ∇_θ f^o_θ(x)` is continuous on it. -/
theorem isRegular_family (G : Graph V) {σ : ℝ → ℝ} {K : Set ℝ} (hσ : IsActivation σ K) :
    (G.family σ K).IsRegular where
  isOpen_dom := fun x => isOpen_setOf_mem_admissible hσ.continuous hσ.finite.isClosed x
  continuousOn_field := fun x o => by
    have hopen := isOpen_setOf_mem_admissible (G := G) hσ.continuous hσ.finite.isClosed x
    have hK : ∀ z, z ∉ K → ContDiffAt ℝ 1 σ z := fun z hz =>
      hσ.contDiffOn.contDiffAt (hσ.finite.isClosed.isOpen_compl.mem_nhds hz)
    exact Family.continuousOn_gradient hopen
      fun θ hθ => (contDiffAt_pre hK hθ (o : V)).contDiffWithinAt

/-- **For a real-analytic activation (no kinks), the vectors `∇_θ f^o_θ(x)` are analytic in
`θ`.** -/
theorem analyticOnNhd_field (G : Graph V) {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (x : G.Input → ℝ) (o : G.Output) :
    AnalyticOnNhd ℝ (fun θ => (G.family σ ∅).field θ x o) univ :=
  analyticOnNhd_gradient fun θ _ => analyticAt_pre hσ x (o : V) θ

/-- For a real-analytic activation the vectors `∇_θ f^o_θ(x)` are smooth in `θ`. -/
theorem contDiff_field (G : Graph V) {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (x : G.Input → ℝ) (o : G.Output) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun θ => (G.family σ ∅).field θ x o) :=
  (G.analyticOnNhd_field hσ x o).contDiff

/-! ### Networks without biases inside networks with biases -/

/-- The same graph without biases. -/
def dropBiases (G : Graph V) : Graph V where
  adj := G.adj
  acyclic := G.acyclic
  biased := fun _ => False
  biased_not_input := fun _ h => h.elim

/-- The map `W ↦ (W, 0)` from the parameters without biases to the parameters with biases. -/
noncomputable def addZeroBiases (G : Graph V) (W : G.dropBiases.Param) : G.Param :=
  WithLp.toLp 2 fun i => match i with
    | Sum.inl e => W (Sum.inl e)
    | Sum.inr _ => 0

theorem weight_addZeroBiases (G : Graph V) (W : G.dropBiases.Param) (a v : V) :
    weight (G.addZeroBiases W) a v = weight W a v := by
  unfold weight
  by_cases h : G.adj a v
  · have h' : G.dropBiases.adj a v := h
    simp only [h, h', ↓reduceDIte, addZeroBiases]
    rfl
  · have h' : ¬ G.dropBiases.adj a v := h
    simp [h, h']

theorem bias_addZeroBiases (G : Graph V) (W : G.dropBiases.Param) (v : V) :
    bias (G.addZeroBiases W) v = 0 := by
  unfold bias
  split_ifs <;> simp [addZeroBiases]

/-- `W ↦ (W, 0)` as a continuous linear map. -/
noncomputable def addZeroBiasesL (G : Graph V) : G.dropBiases.Param →L[ℝ] G.Param :=
  LinearMap.toContinuousLinearMap
    { toFun := G.addZeroBiases
      map_add' := fun W W' => by
        refine ext_weight_bias (fun a v => ?_) (fun v => ?_)
        · simp [weight_addZeroBiases]
        · simp [bias_addZeroBiases]
      map_smul' := fun c W => by
        refine ext_weight_bias (fun a v => ?_) (fun v => ?_)
        · simp [weight_addZeroBiases]
        · simp [bias_addZeroBiases] }

@[simp] theorem addZeroBiasesL_apply (G : Graph V) (W : G.dropBiases.Param) :
    G.addZeroBiasesL W = G.addZeroBiases W := rfl

theorem addZeroBiases_injective (G : Graph V) : Function.Injective G.addZeroBiases := by
  intro W W' h
  refine ext_weight_bias (fun a v => ?_) (fun v => ?_)
  · rw [← weight_addZeroBiases, ← weight_addZeroBiases, h]
  · rw [bias_of_not_biased W (fun h => h), bias_of_not_biased W' (fun h => h)]

/-- The forward pass of the network without biases at `W` is the forward pass of the network
with biases at `(W, 0)`. -/
theorem pre_dropBiases (G : Graph V) (σ : ℝ → ℝ) (W : G.dropBiases.Param) (x : G.Input → ℝ)
    (v : V) : G.dropBiases.pre σ W x v = G.pre σ (G.addZeroBiases W) x v := by
  induction v using G.acyclic.induction with
  | _ v ih =>
    have e1 := pre_eq_sum_ite (G := G.dropBiases) σ W x v
    have e2 := pre_eq_sum_ite (G := G) σ (G.addZeroBiases W) x v
    rw [e2]
    refine e1.trans ?_
    rw [bias_addZeroBiases, bias_of_not_biased W (fun h => h)]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : G.adj a v
    · have h' : G.dropBiases.adj a v := h
      simp only [h, h', ↓reduceIte, weight_addZeroBiases]
      congr 1
      by_cases ha : G.IsInput a
      · exact (act_of_isInput (G := G.dropBiases) σ W x ha).trans
          (act_of_isInput (G := G) σ _ x ha).symm
      · exact (act_of_not_isInput (G := G.dropBiases) σ W x ha).trans
          ((congrArg σ (ih a h)).trans (act_of_not_isInput (G := G) σ _ x ha).symm)
    · have h' : ¬ G.dropBiases.adj a v := h
      simp only [h, h', ↓reduceIte]

/-- The family of the network without biases is the family `W ↦ f_{(W, 0)}`. -/
theorem family_dropBiases (G : Graph V) (σ : ℝ → ℝ) (K : Set ℝ) :
    G.dropBiases.family σ K = (G.family σ K).comap G.addZeroBiases := by
  have hpre : ∀ (W : G.dropBiases.Param) (x : G.Input → ℝ) (v : V),
      G.dropBiases.pre σ W x v = G.pre σ (G.addZeroBiases W) x v := G.pre_dropBiases σ
  unfold family Family.comap
  congr 1
  · funext W x o
    exact hpre W x o
  · funext W
    ext x
    simp only [admissible, mem_ofPred_eq]
    refine forall_congr' fun v => ?_
    rw [hpre W x v]
    rfl

/-- **Lemma `app-s-lem:sub` (a).** If `N(θ) = 0` for the network with biases at a parameter
`θ = (W, 0)`, then `N(W) = 0` for the network without biases. Here `K` is any set outside of
which `σ` is differentiable. -/
theorem kernel_dropBiases_eq_bot (G : Graph V) {σ : ℝ → ℝ} {K : Set ℝ}
    (hK : ∀ z, z ∉ K → DifferentiableAt ℝ σ z) (W : G.dropBiases.Param)
    (h : (G.family σ K).kernel (G.addZeroBiases W) = ⊥) :
    (G.dropBiases.family σ K).kernel W = ⊥ := by
  rw [family_dropBiases]
  have hΦ : HasFDerivAt G.addZeroBiases G.addZeroBiasesL W := G.addZeroBiasesL.hasFDerivAt
  refine (G.family σ K).kernel_comap_eq_bot hΦ.differentiableAt ?_ ?_ h
  · rw [hΦ.fderiv]
    exact G.addZeroBiases_injective
  · intro x hx o
    exact differentiableAt_pre hK hx (o : V)

/-! ### Appendix A for networks -/

open Module

/-- **Lemma `app-s-lem:kernel` (c) for networks.** Let `σ` be continuous and `C¹` outside of
the finite set `K`. Every `θ₀` has a neighbourhood on which `dim N(θ) ≤ dim N(θ₀)`. -/
theorem eventually_finrank_kernel_le (G : Graph V) {σ : ℝ → ℝ} {K : Set ℝ}
    (hσ : IsActivation σ K) (θ₀ : G.Param) :
    ∀ᶠ θ in 𝓝 θ₀, finrank ℝ ((G.family σ K).kernel θ) ≤ finrank ℝ ((G.family σ K).kernel θ₀) :=
  (G.isRegular_family hσ).eventually_finrank_kernel_le θ₀

/-- **Lemma `app-s-lem:kernel` (c) for networks, second part.** The set `{θ : N(θ) = 0}` is
open. -/
theorem isOpen_kernel_eq_bot (G : Graph V) {σ : ℝ → ℝ} {K : Set ℝ} (hσ : IsActivation σ K) :
    IsOpen {θ | (G.family σ K).kernel θ = ⊥} :=
  (G.isRegular_family hσ).isOpen_kernel_eq_bot

/-- **Lemma `app-s-lem:generic` for networks.** Let `σ` be real-analytic on `ℝ`. If
`dim N(θ₀) ≤ n` for one `θ₀`, then `dim N(θ) ≤ n` for all `θ` outside of a proper analytic
subset: there is an analytic function `g` on the parameter space with `g(θ₀) ≠ 0` such that
`dim N(θ) ≤ n` wherever `g(θ) ≠ 0`. -/
theorem exists_analytic_finrank_kernel_le (G : Graph V) {σ : ℝ → ℝ}
    (hσ : AnalyticOnNhd ℝ σ univ) {θ₀ : G.Param} {n : ℕ}
    (hn : finrank ℝ ((G.family σ ∅).kernel θ₀) ≤ n) :
    ∃ g : G.Param → ℝ, AnalyticOnNhd ℝ g univ ∧ g θ₀ ≠ 0 ∧
      ∀ θ, g θ ≠ 0 → finrank ℝ ((G.family σ ∅).kernel θ) ≤ n :=
  (G.family σ ∅).exists_analytic_finrank_kernel_le (fun _ _ _ _ => notMem_empty _)
    (G.analyticOnNhd_field hσ) hn

/-- Lemma `app-s-lem:generic` for networks: the set of the `θ` with `dim N(θ) ≤ n` contains a
dense open set, as soon as it is not empty. -/
theorem exists_isOpen_dense_finrank_kernel_le (G : Graph V) {σ : ℝ → ℝ}
    (hσ : AnalyticOnNhd ℝ σ univ) {θ₀ : G.Param} {n : ℕ}
    (hn : finrank ℝ ((G.family σ ∅).kernel θ₀) ≤ n) :
    ∃ S : Set G.Param, IsOpen S ∧ Dense S ∧ θ₀ ∈ S ∧
      ∀ θ ∈ S, finrank ℝ ((G.family σ ∅).kernel θ) ≤ n := by
  obtain ⟨g, hg, hg0, hgn⟩ := G.exists_analytic_finrank_kernel_le hσ hn
  refine ⟨{θ | g θ ≠ 0}, ?_, Family.dense_ne_zero_of_analytic hg hg0, hg0, hgn⟩
  exact isOpen_ne_fun (continuous_iff_continuousAt.mpr fun θ => (hg θ (mem_univ θ)).continuousAt)
    continuous_const

/-- **For analytic `σ`, if `N(θ₀) = 0` at one parameter, then `N(θ) = 0` outside of a proper
analytic subset** (Lemma `app-s-lem:generic` with `n = 0`). -/
theorem exists_analytic_kernel_eq_bot (G : Graph V) {σ : ℝ → ℝ}
    (hσ : AnalyticOnNhd ℝ σ univ) {θ₀ : G.Param} (h0 : (G.family σ ∅).kernel θ₀ = ⊥) :
    ∃ g : G.Param → ℝ, AnalyticOnNhd ℝ g univ ∧ g θ₀ ≠ 0 ∧
      ∀ θ, g θ ≠ 0 → (G.family σ ∅).kernel θ = ⊥ := by
  have hn : finrank ℝ ((G.family σ ∅).kernel θ₀) ≤ 0 := by rw [h0, finrank_bot]
  obtain ⟨g, hg, hg0, hgn⟩ := G.exists_analytic_finrank_kernel_le hσ hn
  exact ⟨g, hg, hg0, fun θ hθ => Submodule.finrank_eq_zero.mp (Nat.le_zero.mp (hgn θ hθ))⟩

/-- **Lemma `app-s-lem:generic`, last statement, for networks.** Let `σ` be real-analytic. If
`N(θ₀) = 0` for one `θ₀`, then no network on this graph has a nonconstant conservation law on
any connected open set. -/
theorem IsLaw.eq_of_kernel_eq_bot_of_analytic {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    {θ₀ : G.Param} (h0 : (G.family σ ∅).kernel θ₀ = ⊥) {U : Set G.Param} {H : G.Param → ℝ}
    (hH : (G.family σ ∅).IsLaw U H) (hconn : IsPreconnected U) {θ θ' : G.Param} (hθ : θ ∈ U)
    (hθ' : θ' ∈ U) : H θ = H θ' :=
  Family.IsLaw.eq_of_kernel_eq_bot_of_analytic hH hconn (fun _ _ _ _ => notMem_empty _)
    (G.analyticOnNhd_field hσ) h0 hθ hθ'

/-- Lemmas `app-s-lem:generic` and `app-s-lem:sub` (a) together: let `σ` be real-analytic. If
`N(θ₀) = 0` for the network with biases at one parameter of the form `θ₀ = (W₀, 0)`, then the
network without biases has no nonconstant conservation law on any connected open set. -/
theorem IsLaw.eq_of_kernel_addZeroBiases_eq_bot {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    {W₀ : G.dropBiases.Param} (h0 : (G.family σ ∅).kernel (G.addZeroBiases W₀) = ⊥)
    {U : Set G.dropBiases.Param} {H : G.dropBiases.Param → ℝ}
    (hH : (G.dropBiases.family σ ∅).IsLaw U H) (hconn : IsPreconnected U)
    {W W' : G.dropBiases.Param} (hW : W ∈ U) (hW' : W' ∈ U) : H W = H W' := by
  have hd : ∀ z, z ∉ (∅ : Set ℝ) → DifferentiableAt ℝ σ z :=
    fun z _ => (hσ z (mem_univ z)).differentiableAt
  have h1 : (G.dropBiases.family σ ∅).kernel W₀ = ⊥ := G.kernel_dropBiases_eq_bot hd W₀ h0
  exact IsLaw.eq_of_kernel_eq_bot_of_analytic (G := G.dropBiases) hσ h1 hH hconn hW hW'

/-- **Proposition `dag-prop:H`, last sentence** (= Theorem `app-thm:M` for the laws `Λ_v`). Let
`σ` have property (H) with `(p, q, r)`, and let every hidden neuron be biased, or `q = 0`. Let
`U` be an open set of parameters at which the `S` laws `Λ_v` are independent
(the condition of `linearIndependent_zeta`). If `N(θ)` is spanned by the gradients of the
`Λ_v` for all `θ` in a dense subset of `U`, then the `Λ_v` are complete: every conservation law
`H` on `U` is locally a `C¹` function of the `Λ_v`. -/
theorem IsLaw.exists_eq_comp_Lambda {σ : ℝ → ℝ} {p q r : ℝ} (hσ : PropertyH σ p q r)
    {K : Set ℝ} (hK : ∀ z, z ∉ K → DifferentiableAt ℝ σ z)
    (hbias : (∀ v, G.IsHidden v → G.biased v) ∨ q = 0) {U S : Set G.Param}
    (hnd : ∀ θ ∈ U, ∀ v, G.IsHidden v →
      (∃ a, G.adj a v ∧ p * weight θ a v ≠ 0) ∨ (G.biased v ∧ p * bias θ v + q ≠ 0))
    (hS : U ⊆ closure S)
    (hN : ∀ θ ∈ S, θ ∈ U → (G.family σ K).kernel θ
      = Submodule.span ℝ (range fun v : G.Hidden => ∇ (Lambda p q r v.1) θ))
    {H : G.Param → ℝ} (hH : (G.family σ K).IsLaw U H) {θ₀ : G.Param} (hθ₀ : θ₀ ∈ U) :
    ∃ N ∈ 𝓝 θ₀, ∃ W : Set (G.Hidden → ℝ), IsOpen W ∧ ∃ Ψ : (G.Hidden → ℝ) → ℝ,
      ContDiffOn ℝ 1 Ψ W ∧
        ∀ θ ∈ N, (fun v : G.Hidden => Lambda p q r v.1 θ) ∈ W ∧
          H θ = Ψ fun v : G.Hidden => Lambda p q r v.1 θ := by
  set m := Fintype.card G.Hidden with hm
  let e : G.Hidden ≃ Fin m := Fintype.equivFin G.Hidden
  let Hs : Fin m → G.Param → ℝ := fun j => Lambda p q r (e.symm j).1
  have hlaw : ∀ j, (G.family σ K).IsLaw U (Hs j) := fun j =>
    (isLaw_Lambda hσ hK (e.symm j).2 (hbias.imp (fun h => h _ (e.symm j).2) id)).mono
      hH.isOpen (subset_univ U)
  have hli : ∀ θ ∈ U, LinearIndependent ℝ fun j => ∇ (Hs j) θ := fun θ hθ =>
    (linearIndependent_gradient_Lambda p q r θ (hnd θ hθ)).comp _ e.symm.injective
  have hrange : ∀ θ, (range fun j => ∇ (Hs j) θ)
      = range fun v : G.Hidden => ∇ (Lambda p q r v.1) θ := by
    intro θ
    ext w
    constructor
    · rintro ⟨j, rfl⟩; exact ⟨e.symm j, rfl⟩
    · rintro ⟨v, rfl⟩; exact ⟨e v, by simp [Hs]⟩
  obtain ⟨N, hN', W, hW, Ψ, hΨ, hall⟩ :=
    Family.IsLaw.exists_eq_comp_of_kernel_eq_span hlaw hli hS
      (fun θ h1 h2 => by rw [hrange]; exact hN θ h1 h2) hH hθ₀
  -- transport along `e`
  let L : (G.Hidden → ℝ) →L[ℝ] (Fin m → ℝ) :=
    ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (e.symm j)
  refine ⟨N, hN', L ⁻¹' W, hW.preimage L.continuous, fun y => Ψ (L y),
    hΨ.comp L.contDiff.contDiffOn (fun y hy => hy), fun θ hθ => ?_⟩
  exact hall θ hθ

end Graph

end ConservationLaws
