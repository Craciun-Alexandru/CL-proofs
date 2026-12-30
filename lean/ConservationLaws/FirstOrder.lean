/-
Skip connections between hidden layers: Theorem `dag-thm:firstorder` (sections/appendix/h-dag.tex,
Section `dag-sec:monomial`), abstract form.

Paper: "Let `r ≥ 2`, let `N` be a layered network with `K(N) = D_N - S`, and let `G` be obtained
from `N` by adding a set `E'` of skip connections. Assume that for one parameter `θ` of `G` the
polynomials `x ↦ ∂f_θ(x)/∂w_e = g_t(x) a_u(x)`, `e = (u → t) ∈ E'`, are linearly independent.
Then `K(G) = D - S`."

Here (`Graph.exists_lieRank_eq_of_firstOrder`) the theorem is proved for two graphs `G' ⊆ G` on
the same vertices (`G'` plays the role of `N`), without biases, `σ = z^r`, under the hypotheses
* `G'` is the leading part of `G` for some weights (`dag-lem:leading`): the data `m, M` with
  `hle, hmax, hex, hm`; real weights in `Graph.exists_lieRank_eq_of_firstOrder_real`
  (`LeadingReal.lean`), natural weights in `Graph.exists_lieRank_eq_of_firstOrder` (a corollary);
* `G'` has the single output `o`, and `G`, `G'` have the same hidden neurons;
* `K(G') = D' - S` at some parameter;
* for one parameter `θ₀` of `G` the components `x ↦ ∂f_θ₀(x)/∂w_e` of the fields at the edges
  `e` of `G` which are not edges of `G'` are linearly independent functions of `x`.
The conclusion is `K(θ) + S = D` at some parameter (hence at a generic one, `Graph.balances_iff`).
The application to layered networks with skip connections is `SkipLayered.lean`.

Proof as in the paper: at a parameter `θ` near `θ₀` at which `G'` has full rank,
`ev_θ 𝔏(G)` contains the extension by zero of `ev 𝔏(G')`, of dimension `D' - S`, on which the
coordinates of `E'` vanish, and the fields `X_x(θ)`, whose `E'`-components span `ℝ^{E'}`. The
paper argues "linear independence for one `θ` implies it for generic `θ` (a minor)"; here the
openness of linear independence (`isOpen_setOfPred_linearIndependent`) and the density of the
parameters of full rank of `G'` are used instead.
-/
import ConservationLaws.Leading
import ConservationLaws.LeadingReal
import ConservationLaws.DagRank
import ConservationLaws.Generic

set_option linter.unusedSectionVars false

namespace ConservationLaws

open scoped RealInnerProductSpace Gradient Topology ContDiff Classical
open Set Module

/-- `dim A + dim P(B) ≤ dim (A ⊔ B)` if `P` vanishes on `A`. -/
theorem finrank_add_finrank_map_le {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [FiniteDimensional ℝ X] [AddCommGroup Y] [Module ℝ Y] (P : X →ₗ[ℝ] Y)
    (A B : Submodule ℝ X) (hA : A ≤ LinearMap.ker P) :
    finrank ℝ A + finrank ℝ (B.map P) ≤ finrank ℝ ↥(A ⊔ B) := by
  set W := A ⊔ B
  have h1 := LinearMap.finrank_range_add_finrank_ker (P.domRestrict W)
  rw [LinearMap.range_domRestrict] at h1
  have h2 : finrank ℝ (B.map P) ≤ finrank ℝ (W.map P) :=
    Submodule.finrank_mono (Submodule.map_mono le_sup_right)
  have h3 : finrank ℝ A ≤ finrank ℝ (LinearMap.ker (P.domRestrict W)) := by
    let f : A →ₗ[ℝ] LinearMap.ker (P.domRestrict W) :=
      (Submodule.inclusion (le_sup_left : A ≤ W)).codRestrict _ (fun a => by
        rw [LinearMap.mem_ker, LinearMap.domRestrict_apply]
        exact hA a.2)
    refine LinearMap.finrank_le_finrank_of_injective (f := f) fun a b hab => ?_
    have := congrArg (fun z : LinearMap.ker (P.domRestrict W) => ((z : W) : X)) hab
    exact Subtype.ext this
  omega

namespace Graph

variable {V : Type*} [Fintype V] {G G' : Graph V}

/-- The components of a vector at a set of edges. -/
noncomputable def edgeProj (E' : Type*) (ι : E' → V × V) : G.Param →ₗ[ℝ] (E' → ℝ) :=
  LinearMap.pi fun e => ((weightL (G := G) (ι e).1 (ι e).2 : G.Param →L[ℝ] ℝ) : G.Param →ₗ[ℝ] ℝ)

@[simp] theorem edgeProj_apply (E' : Type*) (ι : E' → V × V) (ξ : G.Param) (e : E') :
    edgeProj (G := G) E' ι ξ e = weight ξ (ι e).1 (ι e).2 := by
  simp [edgeProj]

/-- If finitely many functions `w_e` are linearly independent, the vectors `(w_e(x))_e` span
`ℝ^{E'}`. -/
theorem span_eq_top_of_linearIndependent {X E' : Type*} [Fintype E'] {w : E' → X → ℝ}
    (hw : LinearIndependent ℝ w) :
    Submodule.span ℝ (range fun x => fun e => w e x) = ⊤ := by
  by_contra hne
  obtain ⟨f, hf, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr hne)
    inferInstance
  set c : E' → ℝ := fun e => f (fun j => if e = j then 1 else 0)
  have hfx : ∀ v : E' → ℝ, f v = ∑ e, v e * c e := fun v => by
    rw [LinearMap.pi_apply_eq_sum_univ f v]
    simp [c, smul_eq_mul]
  have hzero : ∑ e, c e • w e = 0 := by
    funext x
    have hx : f (fun e => w e x) = 0 := by
      have : f (fun e => w e x) ∈ (Submodule.span ℝ (range fun x => fun e => w e x)).map f :=
        Submodule.mem_map_of_mem (Submodule.subset_span ⟨x, rfl⟩)
      rw [hmap] at this
      exact (Submodule.mem_bot ℝ).mp this
    rw [hfx] at hx
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [← hx]
    exact Finset.sum_congr rfl fun e _ => mul_comm _ _
  have hc := Fintype.linearIndependent_iff.mp hw c hzero
  apply hf
  refine LinearMap.ext fun v => ?_
  rw [hfx]
  simp [hc]

variable {r : ℕ}

/-- **Theorem `dag-thm:firstorder`** (abstract form, see the header), with `G'` the leading part
of `G` for real weights (`dag-lem:leading` in the generality of the paper, `LeadingReal.lean`). -/
theorem exists_lieRank_eq_of_firstOrder_real {m M : V → ℝ} (hr : r ≠ 0)
    (hnb : ∀ v, ¬ G.biased v)
    (hnb' : ∀ v, ¬ G'.biased v)
    (hle : ∀ a v, G.adj a v → m a ≤ M v) (hmax : ∀ a v, G'.adj a v ↔ G.adj a v ∧ m a = M v)
    (hex : ∀ v, (∃ a, G.adj a v) → ∃ a, G.adj a v ∧ m a = M v)
    (hm : ∀ v, ¬ G.IsInput v → m v = r * M v) (o : G.Output)
    (hout : ∀ v, G'.IsOutput v → v = o.1) (hhid : ∀ v, G'.IsHidden v ↔ G.IsHidden v)
    (hN : ∃ θ' : G'.Param, (G'.family (fun z => z ^ r) ∅).lieRank θ' + Fintype.card G'.Hidden
      = finrank ℝ G'.Param)
    (hind : ∃ θ₀ : G.Param, LinearIndependent ℝ
      (fun e : {e : G.Edge // ¬ G'.adj e.1.1 e.1.2} => fun x : G.Input → ℝ =>
        weight ((G.family (fun z => z ^ r) ∅).field θ₀ x o) e.1.1.1 e.1.1.2)) :
    ∃ θ : G.Param, (G.family (fun z => z ^ r) ∅).lieRank θ + Fintype.card G.Hidden
      = finrank ℝ G.Param := by
  set σ : ℝ → ℝ := fun z => z ^ r with hσdef
  have hσ : AnalyticOnNhd ℝ σ univ := fun z _ => analyticAt_id.pow r
  have hsub : ∀ a v, G'.adj a v → G.adj a v := fun a v h => ((hmax a v).mp h).1
  set E' := {e : G.Edge // ¬ G'.adj e.1.1 e.1.2}
  set P : G.Param →ₗ[ℝ] (E' → ℝ) := edgeProj (G := G) E' (fun e => e.1.1) with hP
  set o' : G'.Output := ⟨o.1, isOutput_of_leading_real hmax hex o.2⟩
  -- the Lie algebra of `G'` is generated by its fields at `o`
  have hlie' : ∀ η, (G'.family σ ∅).lieEval η
      = lieEval (fun x' : G'.Input → ℝ => fun η => (G'.family σ ∅).field η x' o') η := by
    intro η
    rw [Family.lieEval_eq]
    refine le_antisymm (lieEval_mono (fun k => ?_) η) (lieEval_mono (fun k => ?_) η)
    · have hk : k.2 = o' := Subtype.ext (hout k.2.1 k.2.2)
      have : (G'.family σ ∅).gens k = fun η => (G'.family σ ∅).field η k.1 o' := by
        funext η; simp only [Family.gens, hk]
      rw [this]; exact LieSpan.gen k.1
    · exact LieSpan.gen (k, o')
  -- the parameters at which `G'` has full rank are dense
  obtain ⟨θ', hθ'⟩ := hN
  obtain ⟨g, hg, hg0, hgK⟩ := G'.exists_analytic_le_lieRank hσ θ'
  have hfull' : ∀ η, g η ≠ 0 →
      (G'.family σ ∅).lieRank η + Fintype.card G'.Hidden = finrank ℝ G'.Param := by
    intro η hη
    have h1 := hgK η hη
    have h2 := G'.lieRank_add_card_hidden_le hσ (propertyH₀_monomial hr) (Or.inr rfl) η
    omega
  have hgc : AnalyticOnNhd ℝ (fun θ => g (subRestrL G G' θ)) univ :=
    fun θ _ => (hg _ (mem_univ _)).comp ((subRestrL G G').analyticAt θ)
  have hdense : Dense {θ : G.Param | g (subRestrL G G' θ) ≠ 0} :=
    Family.dense_ne_zero_of_analytic hgc (θ₀ := subExt θ') (by
      simp only [subRestrL_apply, subRestr_subExt hsub hnb']; exact hg0)
  -- an open set on which the `E'`-components of the fields span `ℝ^{E'}`
  obtain ⟨θ₀, hθ₀⟩ := hind
  set S0 : Set (E' → ℝ) := range fun x => P ((G.family σ ∅).field θ₀ x o) with hS0
  have hS0top : Submodule.span ℝ S0 = ⊤ := by
    have := span_eq_top_of_linearIndependent hθ₀
    convert this using 3
    funext x e
    simp [hP]
  obtain ⟨t, hts, htspan, htli⟩ := exists_linearIndependent ℝ S0
  have htfin : t.Finite := htli.setFinite
  have : Fintype t := htfin.fintype
  have hcard : Fintype.card t = Fintype.card E' := by
    rw [← finrank_span_eq_card htli, Subtype.range_coe, htspan, hS0top, finrank_top,
      Module.finrank_fintype_fun_eq_card]
  have hxt : ∀ i : t, ∃ x, P ((G.family σ ∅).field θ₀ x o) = i.1 := fun i => hts i.2
  choose xt hxt using hxt
  set F : G.Param → t → (E' → ℝ) := fun θ i => P ((G.family σ ∅).field θ (xt i) o)
  have hFc : Continuous F := by
    refine continuous_pi fun i => ?_
    exact (LinearMap.continuous_of_finiteDimensional P).comp
      (G.contDiff_field hσ (xt i) o (n := 0)).continuous
  have hU : IsOpen {θ | LinearIndependent ℝ (F θ)} :=
    isOpen_setOfPred_linearIndependent.preimage hFc
  have hθ₀U : θ₀ ∈ {θ | LinearIndependent ℝ (F θ)} := by
    have : F θ₀ = ((↑) : t → E' → ℝ) := funext fun i => hxt i
    simp only [mem_ofPred_eq, this]; exact htli
  obtain ⟨θ, hθU, hθg⟩ := hdense.inter_open_nonempty _ hU ⟨θ₀, hθ₀U⟩
  simp only [mem_ofPred_eq] at hθU hθg
  refine ⟨θ, le_antisymm (G.lieRank_add_card_hidden_le hσ (propertyH₀_monomial hr)
    (Or.inr rfl) θ) ?_⟩
  -- the lower bound at `θ`
  set A : Submodule ℝ G.Param :=
    (lieEval (fun x' : G'.Input → ℝ => fun η => (G'.family σ ∅).field η x' o')
      (subRestr θ)).map (subExtL G G').toLinearMap
  set B : Submodule ℝ G.Param :=
    Submodule.span ℝ (range fun i : t => (G.family σ ∅).field θ (xt i) o)
  have hA : A ≤ (G.family σ ∅).lieEval θ := by
    rw [Family.lieEval_eq]
    exact map_subExt_lieEval_le_real hnb hnb' hle hmax hex hm o θ
  have hB : B ≤ (G.family σ ∅).lieEval θ := by
    rw [Family.lieEval_eq]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact (LieSpan.gen (B := (G.family σ ∅).gens) (xt i, o)).mem_lieEval θ
  have hAker : A ≤ LinearMap.ker P := by
    rintro _ ⟨η, -, rfl⟩
    rw [LinearMap.mem_ker]
    funext e
    simp only [hP, edgeProj_apply, ContinuousLinearMap.coe_coe, subExtL_apply,
      weight_subExt hsub, Pi.zero_apply]
    exact weight_of_not_adj η e.2
  have hkey := finrank_add_finrank_map_le P A B hAker
  have hBmap : finrank ℝ (B.map P) = Fintype.card E' := by
    rw [Submodule.map_span, ← range_comp]
    rw [← hcard]
    exact finrank_span_eq_card hθU
  have hAdim : finrank ℝ A = (G'.family σ ∅).lieRank (subRestr θ) := by
    have hinj : Function.Injective (subExtL G G').toLinearMap := fun a b hab => by
      have := congrArg (subRestr (G' := G')) hab
      simpa [subRestr_subExt hsub hnb'] using this
    rw [Family.lieRank, hlie' (subRestr θ)]
    exact (Submodule.equivMapOfInjective _ hinj _).finrank_eq.symm
  have hmono := Submodule.finrank_mono (sup_le hA hB)
  have hfθ := hfull' (subRestr θ) (by simpa using hθg)
  -- dimensions
  have hS : Fintype.card G'.Hidden = Fintype.card G.Hidden :=
    Fintype.card_congr (Equiv.subtypeEquivRight hhid)
  have hD : finrank ℝ G.Param = finrank ℝ G'.Param + Fintype.card E' := by
    have hb : IsEmpty G.Bias := ⟨fun b => hnb b.1 b.2⟩
    have hb' : IsEmpty G'.Bias := ⟨fun b => hnb' b.1 b.2⟩
    rw [finrank_euclideanSpace, finrank_euclideanSpace, Fintype.card_sum, Fintype.card_sum,
      Fintype.card_eq_zero (α := G.Bias), Fintype.card_eq_zero (α := G'.Bias), add_zero,
      add_zero]
    have e1 : G'.Edge ≃ {e : G.Edge // G'.adj e.1.1 e.1.2} :=
      { toFun := fun e => ⟨⟨e.1, hsub _ _ e.2⟩, e.2⟩
        invFun := fun e => ⟨e.1.1, e.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e1, ← Fintype.card_sum,
      Fintype.card_congr (Equiv.sumCompl fun e : G.Edge => G'.adj e.1.1 e.1.2)]
  have : (G.family σ ∅).lieRank θ = finrank ℝ ((G.family σ ∅).lieEval θ) := rfl
  omega


/-- **Theorem `dag-thm:firstorder`** (abstract form, see the header). -/
theorem exists_lieRank_eq_of_firstOrder {m M : V → ℕ} (hr : r ≠ 0)
    (hnb : ∀ v, ¬ G.biased v)
    (hnb' : ∀ v, ¬ G'.biased v)
    (hle : ∀ a v, G.adj a v → m a ≤ M v) (hmax : ∀ a v, G'.adj a v ↔ G.adj a v ∧ m a = M v)
    (hex : ∀ v, (∃ a, G.adj a v) → ∃ a, G.adj a v ∧ m a = M v)
    (hm : ∀ v, ¬ G.IsInput v → m v = r * M v) (o : G.Output)
    (hout : ∀ v, G'.IsOutput v → v = o.1) (hhid : ∀ v, G'.IsHidden v ↔ G.IsHidden v)
    (hN : ∃ θ' : G'.Param, (G'.family (fun z => z ^ r) ∅).lieRank θ' + Fintype.card G'.Hidden
      = finrank ℝ G'.Param)
    (hind : ∃ θ₀ : G.Param, LinearIndependent ℝ
      (fun e : {e : G.Edge // ¬ G'.adj e.1.1 e.1.2} => fun x : G.Input → ℝ =>
        weight ((G.family (fun z => z ^ r) ∅).field θ₀ x o) e.1.1.1 e.1.1.2)) :
    ∃ θ : G.Param, (G.family (fun z => z ^ r) ∅).lieRank θ + Fintype.card G.Hidden
      = finrank ℝ G.Param := by
  refine exists_lieRank_eq_of_firstOrder_real (m := fun v => (m v : ℝ)) (M := fun v => (M v : ℝ))
    hr hnb hnb' (fun a v h => by exact_mod_cast hle a v h) (fun a v => by
      rw [hmax a v]; simp only [Nat.cast_inj]) (fun v h => by
      obtain ⟨a, ha, hma⟩ := hex v h; exact ⟨a, ha, by simp only [hma]⟩)
    (fun v hv => by simp only [hm v hv]; push_cast; ring) o hout hhid hN hind

end Graph

end ConservationLaws
