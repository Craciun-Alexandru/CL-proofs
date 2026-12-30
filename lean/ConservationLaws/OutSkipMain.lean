/-
**Theorem `dag-thm:outskip`** (sections/appendix/h-dag.tex): skip connections into the output.

Let `r ≥ 2` and let `G` be obtained from the layered network `(d_0, …, d_{h-1}, 1)` with
`d_0, …, d_{h-2} ≥ 2` by adding edges from arbitrary inputs and hidden neurons to the output.
Then `K(G) = D - S`: near a generic parameter every conservation law is a function of the
balances of `G`.

Proof as in the paper: `f_θ = ∑_ℓ f_ℓ` with `f_ℓ` homogeneous of degree `r^ℓ`
(`outSkip.lieSpan_gradient_part`); for `ℓ ≥ 1` with `A_ℓ ≠ ∅`, `f_ℓ` is the function of the
layered network `N_ℓ = (d_0, …, d_{ℓ-1}, |A_ℓ|, 1)` at the restricted parameter
(`outSkip.part_eq`), so `ev_θ 𝔏(G)` contains `ev 𝔏(N_ℓ)` extended by zero (`outSkip.map_le`),
and `N_ℓ` has full rank by Theorem `app-thm:monomial` (`skipLayered.layered_full`); `f_0` gives
the coordinates `e_{0,i}` (`outSkip.weight_eq_zero_of_orth`). Lemma `dag-lem:sum` is
`Graph.le_lieRank_of_cover` (dual form).
-/
import ConservationLaws.OutSkipSub
import ConservationLaws.BalanceIff

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ConservationLaws

open scoped Classical RealInnerProductSpace Gradient Topology ContDiff
open Finset Module

variable {h : ℕ}

namespace outSkip

variable {d : Fin (h + 1) → ℕ} {A : LayeredVertex d → Prop} {hA : ∀ a, A a → a.1.val + 2 ≤ h}
  {hlast : d (Fin.last h) = 1} {r : ℕ}

section sub

variable (hd : ∀ ℓ, 0 < d ℓ) {ℓ : Fin h} (hne : (rows A hA hlast ℓ).Nonempty)

include hd hne

theorem isOutput_sub_iff (v : LayeredVertex (subWidth A hA hlast ℓ)) :
    (layered (subWidth A hA hlast ℓ) False).IsOutput v ↔ v.1.val = ℓ.val + 1 :=
  layered.isOutput_iff (subWidth_pos A hA hlast hd ℓ hne) (by omega) v

theorem sub_hsub (a v : LayeredVertex (subWidth A hA hlast ℓ))
    (hav : (layered (subWidth A hA hlast ℓ) False).adj a v) :
    (outSkip d A hA).adj (emb A hA hlast ℓ a) (emb A hA hlast ℓ v) := by
  have hav' : a.1.val + 1 = v.1.val := hav
  by_cases hv : v.1.val ≤ ℓ.val
  · left
    rw [emb_fst_of_le hv, emb_fst_of_le (by omega)]
    exact hav'
  · have := v.1.isLt
    rw [emb_of_gt (v := v) (by omega)]
    exact adj_emb_out (v := a) (by omega)

theorem sub_hinp (hh : 0 < h) (v : LayeredVertex (subWidth A hA hlast ℓ)) :
    (layered (subWidth A hA hlast ℓ) False).IsInput v ↔
      (outSkip d A hA).IsInput (emb A hA hlast ℓ v) := by
  rw [layered.isInput_iff (subWidth_pos A hA hlast hd ℓ hne), skipLayered.isInput_iff hd]
  by_cases hv : v.1.val ≤ ℓ.val
  · rw [emb_fst_of_le hv]
  · rw [emb_fst_of_gt (by omega)]; omega

theorem sub_hhid (v : LayeredVertex (subWidth A hA hlast ℓ)) :
    (layered (subWidth A hA hlast ℓ) False).IsHidden v ↔
      (outSkip d A hA).IsHidden (emb A hA hlast ℓ v) := by
  rw [layered.isHidden_iff (subWidth_pos A hA hlast hd ℓ hne), skipLayered.isHidden_iff hd]
  have := ℓ.isLt
  by_cases hv : v.1.val ≤ ℓ.val
  · rw [emb_fst_of_le hv]; omega
  · rw [emb_fst_of_gt (by omega)]; omega

theorem sub_hanc (v : LayeredVertex (subWidth A hA hlast ℓ))
    (hv : ¬ (layered (subWidth A hA hlast ℓ) False).IsOutput v) (b : LayeredVertex d)
    (hb : (outSkip d A hA).adj b (emb A hA hlast ℓ v)) :
    ∃ a, emb A hA hlast ℓ a = b ∧ (layered (subWidth A hA hlast ℓ) False).adj a v := by
  rw [isOutput_sub_iff hd hne] at hv
  have hv' : v.1.val ≤ ℓ.val := by have := v.1.isLt; omega
  have hlt : (emb A hA hlast ℓ v).1.val < h := by rw [emb_fst_of_le hv']; omega
  have hb' := adj_of_lt hb hlt
  rw [emb_fst_of_le hv'] at hb'
  obtain ⟨a, ha, ha1⟩ := exists_emb_eq ℓ b (Or.inl (by omega))
  exact ⟨a, ha, show a.1.val + 1 = v.1.val by omega⟩

/-- **`f_ℓ` is the function of `N_ℓ`** at the restricted parameter. -/
theorem part_eq (hh : 0 < h) (θ : (outSkip d A hA).Param)
    (x' : (layered (subWidth A hA hlast ℓ) False).Input → ℝ) :
    part (r := r) hlast ℓ.val θ (Graph.xext (sub_hinp hd hne hh) x')
      = (layered (subWidth A hA hlast ℓ) False).pre (fun z => z ^ r)
          (Graph.restr (emb A hA hlast ℓ) θ) x' (outN ℓ) := by
  have hinj := emb_injective (A := A) (hA := hA) (hlast := hlast) ℓ
  have hinp := sub_hinp hd hne hh
  rw [Graph.pre_eq, Graph.bias_of_not_biased _ (layered.withoutBiases _ _), add_zero]
  unfold part
  refine (Fintype.sum_of_injective _ hinj _ _ (fun a ha => ?_) (fun a' => ?_)).symm
  · split_ifs with ha1
    · have : ¬ (outSkip d A hA).adj a (skipLayered.outV hlast) := fun hadj => by
        obtain ⟨a', ha', -⟩ := exists_emb_eq ℓ a (Or.inr ⟨ha1, hadj⟩)
        exact ha ⟨a', ha'⟩
      rw [Graph.weight_of_not_adj _ this, zero_mul]
    · rfl
  · rw [Graph.weight_restr', emb_outN]
    have hout : (outN (A := A) (hA := hA) (hlast := hlast) ℓ).1.val = ℓ.val + 1 := by simp [outN]
    by_cases ha' : a'.1.val = ℓ.val
    · have hadj : (layered (subWidth A hA hlast ℓ) False).adj a' (outN ℓ) := by
        show a'.1.val + 1 = (outN (A := A) (hA := hA) (hlast := hlast) ℓ).1.val
        omega
      rw [if_pos hadj, if_pos (by rw [emb_fst_of_le (by omega)]; exact ha')]
      congr 1
      exact (Graph.act_embed_of_anc hinj (sub_hsub hd hne) hinp (sub_hanc hd hne) nb
        (fun v => layered.withoutBiases _ v) _ θ
        (fun v hv => (Graph.xext_apply hinj hinp x' v hv).symm) a'
        (by rw [isOutput_sub_iff hd hne]; omega)).symm
    · have hnadj : ¬ (layered (subWidth A hA hlast ℓ) False).adj a' (outN ℓ) := by
        show ¬ a'.1.val + 1 = (outN (A := A) (hA := hA) (hlast := hlast) ℓ).1.val
        omega
      rw [if_neg hnadj, zero_mul, if_neg]
      have := ℓ.isLt
      by_cases h1 : a'.1.val ≤ ℓ.val
      · rw [emb_fst_of_le h1]; exact ha'
      · rw [emb_fst_of_gt (by omega)]; omega

theorem eq_outN (o : (layered (subWidth A hA hlast ℓ) False).Output) : o.1 = outN ℓ := by
  have h1 := (isOutput_sub_iff hd hne o.1).mp o.2
  refine layered.lv_ext (Fin.ext (by simp [outN, h1])) ?_
  rw [snd_eq_zero_of_gt (by omega)]
  rfl

/-- The fields of `N_ℓ`, extended by zero, lie in `𝔏(G)`. -/
theorem lieSpan_sub_field (hr : 2 ≤ r) (hh : 0 < h)
    (x' : (layered (subWidth A hA hlast ℓ) False).Input → ℝ)
    (o : (layered (subWidth A hA hlast ℓ) False).Output) :
    LieSpan ((outSkip d A hA).family (fun z => z ^ r) ∅).gens (fun θ =>
      Graph.ext (G := outSkip d A hA) (emb A hA hlast ℓ)
        (((layered (subWidth A hA hlast ℓ) False).family (fun z => z ^ r) ∅).field
          (Graph.restr (emb A hA hlast ℓ) θ) x' o)) := by
  have hinj := emb_injective (A := A) (hA := hA) (hlast := hlast) ℓ
  have hσ : Differentiable ℝ (fun z : ℝ => z ^ r) := fun z => differentiableAt_id.pow r
  have h := lieSpan_gradient_part (A := A) (hA := hA) hr hd hh hlast ℓ.val (by omega)
    (Graph.xext (sub_hinp hd hne hh) x')
  have e : (fun θ' => part (r := r) hlast ℓ.val θ' (Graph.xext (sub_hinp hd hne hh) x'))
      = fun θ' => (layered (subWidth A hA hlast ℓ) False).pre (fun z => z ^ r)
          (Graph.restr (emb A hA hlast ℓ) θ') x' o.1 := by
    funext θ'
    rw [part_eq hd hne hh, eq_outN hd hne o]
  have key : (fun θ => Graph.ext (G := outSkip d A hA) (emb A hA hlast ℓ)
        (((layered (subWidth A hA hlast ℓ) False).family (fun z => z ^ r) ∅).field
          (Graph.restr (emb A hA hlast ℓ) θ) x' o))
      = fun θ => ∇ (fun θ' => part (r := r) hlast ℓ.val θ'
          (Graph.xext (sub_hinp hd hne hh) x')) θ := by
    funext θ
    rw [e, Graph.gradient_comp_restr hinj (sub_hsub hd hne)
      (Graph.differentiableAt_pre' hσ _ _ _)]
    rfl
  rw [key]
  exact h

/-- **`ev_θ 𝔏(G) ⊇ 𝒦_ℓ`**: the evaluation of `𝔏(N_ℓ)` at the restricted parameter, extended by
zero, lies in `ev_θ 𝔏(G)`. -/
theorem map_le (hr : 2 ≤ r) (hh : 0 < h) (θ : (outSkip d A hA).Param) :
    (lieEval ((layered (subWidth A hA hlast ℓ) False).family (fun z => z ^ r) ∅).gens
        (Graph.restr (emb A hA hlast ℓ) θ)).map
      (Graph.extL (G := outSkip d A hA) (G' := layered (subWidth A hA hlast ℓ) False)
        (emb A hA hlast ℓ)).toLinearMap
      ≤ lieEval ((outSkip d A hA).family (fun z => z ^ r) ∅).gens θ := by
  have hinj := emb_injective (A := A) (hA := hA) (hlast := hlast) ℓ
  have hσ : AnalyticOnNhd ℝ (fun z : ℝ => z ^ r) Set.univ := fun z _ => analyticAt_id.pow r
  have hY : ∀ k : ((layered (subWidth A hA hlast ℓ) False).Input → ℝ) ×
      (layered (subWidth A hA hlast ℓ) False).Output,
      LieSpan ((outSkip d A hA).family (fun z => z ^ r) ∅).gens (fun θ =>
        (Graph.extL (G := outSkip d A hA) (G' := layered (subWidth A hA hlast ℓ) False)
          (emb A hA hlast ℓ))
        (((layered (subWidth A hA hlast ℓ) False).family (fun z => z ^ r) ∅).gens k
          ((Graph.restrL (G := outSkip d A hA) (G' := layered (subWidth A hA hlast ℓ) False)
            (emb A hA hlast ℓ)) θ))) := by
    intro k
    simp only [Graph.extL_apply, Graph.restrL_apply, Family.gens]
    exact lieSpan_sub_field hd hne hr hh k.1 k.2
  have key := map_lieEval_le_of_section
    (Graph.restrL (G := outSkip d A hA) (G' := layered (subWidth A hA hlast ℓ) False)
      (emb A hA hlast ℓ))
    (Graph.extL (G := outSkip d A hA) (G' := layered (subWidth A hA hlast ℓ) False)
      (emb A hA hlast ℓ))
    (fun p => by
      rw [Graph.extL_apply, Graph.restrL_apply]
      exact Graph.restr_ext' hinj (sub_hsub hd hne) (fun v => layered.withoutBiases _ v) p)
    (B := ((outSkip d A hA).family (fun z => z ^ r) ∅).gens)
    (B' := ((layered (subWidth A hA hlast ℓ) False).family (fun z => z ^ r) ∅).gens)
    (fun k => (layered (subWidth A hA hlast ℓ) False).contDiff_field (n := ∞) hσ k.1 k.2) hY θ
  exact key

/-- `N_ℓ` has rank `D' - S'` (Theorem `app-thm:monomial`). -/
theorem sub_rank (hr : 2 ≤ r) (hℓ : 1 ≤ ℓ.val)
    (hwide : ∀ k : Fin (h + 1), k.val + 2 ≤ h → 2 ≤ d k) :
    ∃ θ' : (layered (subWidth A hA hlast ℓ) False).Param,
      finrank ℝ (layered (subWidth A hA hlast ℓ) False).Param
        ≤ ((layered (subWidth A hA hlast ℓ) False).family (fun z => z ^ r) ∅).lieRank θ'
          + Fintype.card (layered (subWidth A hA hlast ℓ) False).Hidden := by
  obtain ⟨θ', hθ'⟩ := skipLayered.layered_full (h := ℓ.val + 1) hr
    (subWidth_pos A hA hlast hd ℓ hne) (by omega)
    (subWidth_of_gt A hA hlast ℓ (by simp)) (fun j hj => by
      rw [subWidth_of_lt A hA hlast ℓ (by omega)]
      exact hwide _ (by simp only; have := ℓ.isLt; omega))
  exact ⟨θ', hθ'.ge⟩

end sub

/-- **Theorem `dag-thm:outskip`.** Let `r ≥ 2` and let `G` be obtained from the layered network
`(d_0, …, d_{h-1}, 1)`, `h ≥ 2`, with `d_0, …, d_{h-2} ≥ 2`, without biases, by adding edges from
arbitrary inputs and hidden neurons to the output (`outSkip d A hA`). Then `K(G) = D - S` at some
parameter, hence (`Graph.exists_analytic_le_lieRank`) outside the zero set of an analytic
function which is not identically zero. -/
theorem outskip (hr : 2 ≤ r) (hd : ∀ ℓ, 0 < d ℓ) (hh : 2 ≤ h) (hlast : d (Fin.last h) = 1)
    (hwide : ∀ ℓ : Fin (h + 1), ℓ.val + 2 ≤ h → 2 ≤ d ℓ) :
    ∃ θ : (outSkip d A hA).Param,
      ((outSkip d A hA).family (fun z => z ^ r) ∅).lieRank θ
        + Fintype.card (outSkip d A hA).Hidden = finrank ℝ (outSkip d A hA).Param := by
  have hh0 : 0 < h := by omega
  have hσ : AnalyticOnNhd ℝ (fun z : ℝ => z ^ r) Set.univ := fun z _ => analyticAt_id.pow r
  have hH := propertyH₀_monomial (n := r) (by omega)
  let J := {ℓ : Fin h // 1 ≤ ℓ.val ∧ (rows A hA hlast ℓ).Nonempty}
  -- the last hidden layer
  let ℓ₀ : Fin h := ⟨h - 1, by omega⟩
  have hℓ₀ : ℓ₀.val = h - 1 := rfl
  have hne₀ : (rows A hA hlast ℓ₀).Nonempty := ⟨⟨0, hd _⟩, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, Or.inl (by show (lay ℓ₀).val + 1 = (Fin.last h).val; simp [lay]; omega)⟩⟩
  let j₀ : J := ⟨ℓ₀, by omega, hne₀⟩
  have hrank := fun j : J => sub_rank (hlast := hlast) hd j.2.2 hr j.2.1 hwide
  choose θ' hθ' using hrank
  have hZ : ∀ a b : LayeredVertex d, (a.1.val = 0 ∧ b = skipLayered.outV hlast) →
      ¬ (outSkip d A hA).IsHidden a ∧ ¬ (outSkip d A hA).IsHidden b := by
    rintro a b ⟨ha, rfl⟩
    refine ⟨fun h1 => ?_, fun h1 => ?_⟩
    · rw [skipLayered.isHidden_iff hd] at h1; omega
    · rw [skipLayered.isHidden_iff hd] at h1; simp [skipLayered.outV] at h1
  have hcov : ∀ a b, (outSkip d A hA).adj a b → (a.1.val = 0 ∧ b = skipLayered.outV hlast) ∨
      ∃ (j : J) (a' b' : LayeredVertex (subWidth A hA hlast j.1)),
        emb A hA hlast j.1 a' = a ∧ emb A hA hlast j.1 b' = b ∧
          (layered (subWidth A hA hlast j.1) False).adj a' b' := by
    intro a b hab
    rcases hab with hbase | ⟨hb, hAa⟩
    · right
      by_cases hbl : b.1.val < h
      · obtain ⟨a', ha', ha1⟩ := exists_emb_eq ℓ₀ a (Or.inl (by omega))
        obtain ⟨b', hb', hb1⟩ := exists_emb_eq ℓ₀ b (by
          by_cases hb2 : b.1.val < h - 1
          · exact Or.inl hb2
          · refine Or.inr ⟨by omega, Or.inl ?_⟩
            show b.1.val + 1 = (Fin.last h).val
            simp; omega)
        exact ⟨j₀, a', b', ha', hb', show a'.1.val + 1 = b'.1.val by omega⟩
      · have hb' : b = skipLayered.outV hlast :=
          skipLayered.eq_outV_of_layer hlast (by have := b.1.isLt; omega)
        subst hb'
        have hbase' : a.1.val + 1 = h := by simpa [skipLayered.outV] using hbase
        obtain ⟨a', ha', ha1⟩ := exists_emb_eq ℓ₀ a (Or.inr ⟨by omega, Or.inl hbase⟩)
        refine ⟨j₀, a', outN ℓ₀, ha', emb_outN ℓ₀, ?_⟩
        show a'.1.val + 1 = (outN (A := A) (hA := hA) (hlast := hlast) ℓ₀).1.val
        simp [outN]; omega
    · have hb' : b = skipLayered.outV hlast :=
        skipLayered.eq_outV_of_layer hlast (by rw [hb]; simp)
      subst hb'
      by_cases ha0 : a.1.val = 0
      · exact Or.inl ⟨ha0, rfl⟩
      · right
        have ha2 := hA a hAa
        obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Fin h, ℓ.val = a.1.val := ⟨⟨a.1.val, by omega⟩, rfl⟩
        have hadj : (outSkip d A hA).adj a (skipLayered.outV hlast) := Or.inr ⟨rfl, hAa⟩
        obtain ⟨a', ha', ha1⟩ := exists_emb_eq ℓ a (Or.inr ⟨hℓ.symm, hadj⟩)
        have hne : (rows A hA hlast ℓ).Nonempty := by
          have h1 := a'.2.isLt
          have h2 := subWidth_of_eq A hA hlast ℓ (j := a'.1) (by omega)
          exact Finset.card_pos.mp (by omega)
        refine ⟨⟨ℓ, by omega, hne⟩, a', outN ℓ, ha', emb_outN ℓ, ?_⟩
        show a'.1.val + 1 = (outN (A := A) (hA := hA) (hlast := hlast) ℓ).1.val
        simp [outN]; omega
  obtain ⟨θ, hθ⟩ := Graph.exists_le_lieRank_of_cover (G := outSkip d A hA) (J := J)
    (W := fun j => LayeredVertex (subWidth A hA hlast j.1))
    (N := fun j => layered (subWidth A hA hlast j.1) False)
    (fun j => emb A hA hlast j.1) (fun j => emb_injective j.1)
    (fun j a v hav => sub_hsub hd j.2.2 a v hav) (fun j v => sub_hhid hd j.2.2 v)
    (fun j v hv b hb => sub_hanc hd j.2.2 v (fun ho => by
      obtain ⟨t, ht⟩ := hv.2
      exact ho.2 t ht) b hb)
    (fun a b => a.1.val = 0 ∧ b = skipLayered.outV hlast) hZ hcov nb
    (fun j v => layered.withoutBiases _ v) hσ hH one_ne_zero
    (fun j θ => map_le hd j.2.2 hr hh0 θ)
    (fun θ ξ hξ a b hab => by
      obtain ⟨ha, rfl⟩ := hab
      exact weight_eq_zero_of_orth hr hd hh0 hlast θ hξ a ha) θ' hθ'
  exact ⟨θ, le_antisymm (Graph.lieRank_add_card_hidden_le hσ hH (Or.inr rfl) θ) hθ⟩

/-- **Theorem `dag-thm:outskip`, form about laws**: under the hypotheses of `outskip`, near a
generic parameter every `C¹` conservation law is a `C¹` function of the balances of `G`
(`Graph.BalanceComplete`, Lemma `app-lem:balances`). -/
theorem outskip_balances (hr : 2 ≤ r) (hd : ∀ ℓ, 0 < d ℓ) (hh : 2 ≤ h)
    (hlast : d (Fin.last h) = 1) (hwide : ∀ ℓ : Fin (h + 1), ℓ.val + 2 ≤ h → 2 ≤ d ℓ) :
    (outSkip d A hA).BalanceComplete (fun z => z ^ r) 1 0 r :=
  (Graph.balances_iff (fun _ _ => analyticAt_id.pow _) (propertyH₀_monomial (by omega))
    (Or.inr rfl)).mp (outskip hr hd hh hlast hwide)

end outSkip

end ConservationLaws
