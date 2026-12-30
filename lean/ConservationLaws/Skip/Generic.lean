/-
The generic parameter `ϑ_*` of the proof of Theorem `dag-thm:skip` (sections/appendix/h-dag.tex).

`skipLayered.exists_generic`: for `r ≥ 2`, `d_0, …, d_{h-2} ≥ 2` and `d_h = 1` there is a
parameter `ϑ_*` of the layered network `N` such that
* `K(N) = D_N - S` at `ϑ_*` (Theorem `app-m-thm:ext`, here `layered_full`);
* the Gram determinants of `Free.lean` do not vanish at `(ϑ_*, (1, …, 1))` in the hidden layers
  (assumption of Lemma `app-m-lem:free`, which holds generically: second statement of the lemma);
* `Γ_t(e_t) ≠ 0` at `ϑ_*` for every hidden neuron `t`, where `Γ_t(z)` is the backward pass at
  `t` computed from the point `z` of the layer of `t` (`backInj`).

Each condition is the nonvanishing of an analytic function of `ϑ` which does not vanish at one
point; their common nonvanishing set is dense (Baire). The paper evaluates `Γ_t(e_t)` by Euler's
identity as `r^{h-j} Φ(e_t)`; here it is shown to be positive at the parameter with all weights
`1` (`backInj_θ0_pos`) instead.
-/
import ConservationLaws.Skip.Line
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.CompleteMetrizable

set_option linter.unusedSectionVars false

namespace ConservationLaws

open scoped Topology ContDiff Classical
open Set Module Filter

namespace skipLayered

variable {h : ℕ} {d : Fin (h + 1) → ℕ} {S : LayeredVertex d → LayeredVertex d → Prop}
  {hS : ∀ a v, S a v → a.1.val + 2 ≤ v.1.val} {r : ℕ}

theorem analyticAt_act_ext (x : (skipLayered d S hS).Input → ℝ) (a : LayeredVertex d)
    (ϑ : (layered d False).Param) :
    AnalyticAt ℝ (fun ϑ : (layered d False).Param =>
      (skipLayered d S hS).act (fun z => z ^ r) (ext ϑ) x a) ϑ := by
  by_cases ha : (skipLayered d S hS).IsInput a
  · rw [show (fun ϑ : (layered d False).Param =>
        (skipLayered d S hS).act (fun z => z ^ r) (ext ϑ) x a) = fun _ => x ⟨a, ha⟩ from
      funext fun ϑ => Graph.act_of_isInput _ _ _ ha]
    exact analyticAt_const
  · rw [show (fun ϑ : (layered d False).Param =>
        (skipLayered d S hS).act (fun z => z ^ r) (ext ϑ) x a)
        = fun ϑ => (skipLayered d S hS).pre (fun z => z ^ r) (ext ϑ) x a ^ r from
      funext fun ϑ => Graph.act_of_not_isInput _ _ _ ha]
    exact (AnalyticAt.comp (f := fun ϑ : (layered d False).Param => ext (S := S) (hS := hS) ϑ)
      (Graph.analyticAt_pre (fun z _ => analyticAt_id.pow r) x a (ext ϑ))
      ((extL (S := S) (hS := hS)).analyticAt ϑ)).pow r

theorem analyticAt_gram (x : (skipLayered d S hS).Input → ℝ) (v : LayeredVertex d)
    (ϑ : (layered d False).Param) :
    AnalyticAt ℝ (fun ϑ => gram (S := S) (hS := hS) (fun z => z ^ r) ϑ x v) ϑ := by
  have hw : ∀ a v : LayeredVertex d,
      AnalyticAt ℝ (fun ϑ : (layered d False).Param => Graph.weight ϑ a v) ϑ := fun a v => by
    rw [Graph.weight_eq_weightL]; exact (Graph.weightL a v).analyticAt ϑ
  have hrow : ∀ a, AnalyticAt ℝ (fun ϑ => rowA (S := S) (hS := hS) (fun z => z ^ r) ϑ x v a) ϑ := by
    intro a
    by_cases hav : (layered d False).adj a v
    · rw [show (fun ϑ => rowA (S := S) (hS := hS) (fun z => z ^ r) ϑ x v a)
          = fun ϑ => (skipLayered d S hS).act (fun z => z ^ r) (ext ϑ) x a from
        funext fun ϑ => if_pos hav]
      exact analyticAt_act_ext x a ϑ
    · rw [show (fun ϑ => rowA (S := S) (hS := hS) (fun z => z ^ r) ϑ x v a) = fun _ => 0 from
        funext fun ϑ => if_neg hav]
      exact analyticAt_const
  show AnalyticAt ℝ (fun ϑ => (∑ a, Graph.weight ϑ a v ^ 2)
    * (∑ a, rowA (S := S) (hS := hS) (fun z => z ^ r) ϑ x v a ^ 2)
    - (∑ a, Graph.weight ϑ a v * rowA (S := S) (hS := hS) (fun z => z ^ r) ϑ x v a) ^ 2) ϑ
  refine ((Finset.analyticAt_fun_sum _ fun a _ => (hw a v).pow 2).mul
    (Finset.analyticAt_fun_sum _ fun a _ => (hrow a).pow 2)).sub
    ((Finset.analyticAt_fun_sum _ fun a _ => (hw a v).mul (hrow a)).pow 2)

theorem analyticAt_Gamma (hlast : d (Fin.last h) = 1) (t : LayeredVertex d)
    (ϑ : (layered d False).Param) :
    AnalyticAt ℝ (fun ϑ => backInj (fun z => z ^ r) t.1.val (ext (S := S) (hS := hS) ϑ)
      (unitAt t) (outV hlast) t) ϑ := by
  have hσ' : AnalyticOnNhd ℝ (deriv (fun z : ℝ => z ^ r)) univ := by
    have : deriv (fun z : ℝ => z ^ r) = fun z => (r : ℝ) * z ^ (r - 1) :=
      funext fun z => hasDeriv_pow z
    rw [this]; exact fun z _ => analyticAt_const.mul (analyticAt_id.pow _)
  have hpair : AnalyticAt ℝ (fun ϑ : (layered d False).Param =>
      (unitAt t, ext (S := S) (hS := hS) ϑ)) ϑ :=
    analyticAt_const.prod ((extL (S := S) (hS := hS)).analyticAt ϑ)
  exact AnalyticAt.comp (f := fun ϑ : (layered d False).Param =>
      (unitAt t, ext (S := S) (hS := hS) ϑ))
    (analyticAt_backInj (fun z _ => analyticAt_id.pow r) hσ' t.1.val (outV hlast) t _) hpair

/-- The parameter of `N` with all weights `1`. -/
noncomputable def ϑ0 : (layered d False).Param :=
  Graph.paramOf (fun _ _ => (1 : ℝ)) (fun _ => 0)

theorem Gamma_ϑ0_pos (hd : ∀ ℓ, 0 < d ℓ) (hr : 2 ≤ r) (hlast : d (Fin.last h) = 1)
    {t : LayeredVertex d} (ht : t.1.val < h) :
    0 < backInj (fun z => z ^ r) t.1.val (ext (S := S) (hS := hS) ϑ0) (unitAt t) (outV hlast) t := by
  rw [backInj_congr_param (fun z => z ^ r) t.1.val (θ' := θ0 (S := S) (hS := hS))
    (fun a v _ => ?_) _ _ t le_rfl]
  · exact backInj_θ0_pos hd hr hlast ht t (Or.inl rfl)
  · rw [weight_ext, weight_θ0, ϑ0, Graph.weight_paramOf]
    by_cases hav : a.1.val + 1 = v.1.val
    · rw [if_pos (layered.adj_iff.mpr hav), if_pos hav]
    · rw [if_neg (fun h' => hav (layered.adj_iff.mp h')), if_neg hav]

/-- A set `{ϑ | P → f ϑ ≠ 0}` with `f` analytic and nonzero at one point if `P` holds is open and
dense. -/
theorem isOpen_dense_imp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {P : Prop}
    {f : E → ℝ} (hf : AnalyticOnNhd ℝ f univ) (h0 : P → ∃ ϑ, f ϑ ≠ 0) :
    IsOpen {ϑ | P → f ϑ ≠ 0} ∧ Dense {ϑ | P → f ϑ ≠ 0} := by
  by_cases hP : P
  · have e : {ϑ | P → f ϑ ≠ 0} = {ϑ | f ϑ ≠ 0} := by
      ext ϑ; simp only [mem_setOf_eq, hP, forall_const]
    rw [e]
    obtain ⟨ϑ, hϑ⟩ := h0 hP
    exact ⟨isOpen_ne_fun hf.continuous continuous_const,
      Family.dense_ne_zero_of_analytic hf hϑ⟩
  · have e : {ϑ | P → f ϑ ≠ 0} = univ := by
      ext ϑ; simp only [mem_setOf_eq, hP, false_imp_iff, mem_univ]
    rw [e]
    exact ⟨isOpen_univ, dense_univ⟩

/-- **The generic parameter** (see the header). -/
theorem exists_generic (hr : 2 ≤ r) (hd : ∀ ℓ, 0 < d ℓ) (hh : 2 ≤ h)
    (hlast : d (Fin.last h) = 1) (hwide : ∀ ℓ : Fin (h + 1), ℓ.val + 2 ≤ h → 2 ≤ d ℓ) :
    ∃ ϑs : (layered d False).Param,
      ((layered d False).family (fun z => z ^ r) ∅).lieRank ϑs
        + Fintype.card (layered d False).Hidden = finrank ℝ (layered d False).Param ∧
      (∀ v : LayeredVertex d, 1 ≤ v.1.val → v.1.val < h →
        gram (S := S) (hS := hS) (fun z => z ^ r) ϑs oneIn v ≠ 0) ∧
      (∀ t : LayeredVertex d, 1 ≤ t.1.val → t.1.val < h →
        backInj (fun z => z ^ r) t.1.val (ext (S := S) (hS := hS) ϑs) (unitAt t)
          (outV hlast) t ≠ 0) := by
  have hσ : AnalyticOnNhd ℝ (fun z : ℝ => z ^ r) univ := fun z _ => analyticAt_id.pow r
  obtain ⟨θ', hθ'⟩ := layered_full hr hd hh hlast hwide
  obtain ⟨g, hg, hg0, hgK⟩ := (layered d False).exists_analytic_le_lieRank hσ θ'
  set U1 : Set (layered d False).Param := {ϑ | g ϑ ≠ 0}
  have hU1 : IsOpen U1 ∧ Dense U1 :=
    ⟨isOpen_ne_fun hg.continuous continuous_const, Family.dense_ne_zero_of_analytic hg hg0⟩
  set U2 : LayeredVertex d → Set (layered d False).Param := fun v =>
    {ϑ | (1 ≤ v.1.val ∧ v.1.val < h) →
      gram (S := S) (hS := hS) (fun z => z ^ r) ϑ oneIn v ≠ 0}
  have hU2 : ∀ v, IsOpen (U2 v) ∧ Dense (U2 v) := fun v =>
    isOpen_dense_imp (fun ϑ _ => analyticAt_gram oneIn v ϑ) fun hv =>
      ⟨ϑ1, gram_ϑ1_ne_zero hd v hv.1 (hwide _ (by simp only; omega))⟩
  set U3 : LayeredVertex d → Set (layered d False).Param := fun t =>
    {ϑ | (1 ≤ t.1.val ∧ t.1.val < h) →
      backInj (fun z => z ^ r) t.1.val (ext (S := S) (hS := hS) ϑ) (unitAt t)
        (outV hlast) t ≠ 0}
  have hU3 : ∀ t, IsOpen (U3 t) ∧ Dense (U3 t) := fun t =>
    isOpen_dense_imp (fun ϑ _ => analyticAt_Gamma hlast t ϑ) fun ht =>
      ⟨ϑ0, (Gamma_ϑ0_pos hd hr hlast ht.2).ne'⟩
  have hD12 : Dense (U1 ∩ ⋂ v, U2 v) :=
    hU1.2.inter_of_isOpen_left (dense_iInter_of_isOpen (fun v => (hU2 v).1) fun v => (hU2 v).2)
      hU1.1
  have hD : Dense ((U1 ∩ ⋂ v, U2 v) ∩ ⋂ t, U3 t) :=
    hD12.inter_of_isOpen_left (dense_iInter_of_isOpen (fun t => (hU3 t).1) fun t => (hU3 t).2)
      (hU1.1.inter (isOpen_iInter_of_finite fun v => (hU2 v).1))
  obtain ⟨ϑs, ⟨hϑ1, hϑ2⟩, hϑ3⟩ := hD.nonempty
  refine ⟨ϑs, ?_, fun v h1 h2 => mem_iInter.mp hϑ2 v ⟨h1, h2⟩,
    fun t h1 h2 => mem_iInter.mp hϑ3 t ⟨h1, h2⟩⟩
  have h1 := hgK ϑs hϑ1
  have h2 := Graph.lieRank_add_card_hidden_le (G := layered d False) hσ
    (propertyH₀_monomial (by omega)) (Or.inr rfl) ϑs
  omega

end skipLayered

end ConservationLaws
