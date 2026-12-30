/-
The count for monomial activations without biases: the remaining cases.
Paper: `app-sec:bottleneck` (sections/appendix/d-monomial.tex), the case `q = 0` of part (B) of
Theorem `app-thm:monomial`; Theorem `app-m-thm:ext` (i) (sections/appendix/e-monomial-proof.tex)
in the case `d_{h-1} = 1`; Theorem `thm:monomial` (sections/results.tex), equation `eq:excess`.

* `monomial_partB_zero`: for `d_0 = d_h = 1`, `K(θ) = 1` at a generic parameter.
* `monomial_several_outputs_general`: Theorem `app-m-thm:ext` (i), `K = D - S` for
  `d_0, …, d_{h-2} ≥ 2` and arbitrary `d_{h-1}`, `d_h`.
* `monomial_count`: Theorem `thm:monomial`, second statement, in rank form:
  `K + S + ∑_{ℓ=q+1}^{h} d_ℓ (d_{ℓ-1} - 1) = D` at a generic parameter, where `q` is the
  smallest index with `d_q = 1` (`0 ≤ q ≤ h`).
-/
import ConservationLaws.BottleneckLayered
import ConservationLaws.OutputExtension

set_option linter.unusedSectionVars false

namespace ConservationLaws

open scoped Classical
open Module Finset

/-! ### General graphs: a nonzero field -/

namespace Graph

variable {V : Type*} [Fintype V] {G : Graph V}

/-- At the parameter with all weights `1` and the input with all entries `1`, all activations
of a monomial network without biases are positive. -/
theorem act_ones_pos (hnb : ∀ v, ¬ G.biased v) (r : ℕ) (v : V) :
    0 < G.act (fun z => z ^ r) (WithLp.toLp 2 fun _ => 1 : G.Param) (fun _ => 1) v := by
  have hw : ∀ a v, weight (WithLp.toLp 2 fun _ => 1 : G.Param) a v
      = if G.adj a v then 1 else 0 := by
    intro a v
    unfold weight
    split_ifs <;> simp
  induction v using G.acyclic.induction with
  | _ v ih =>
    by_cases hv : G.IsInput v
    · rw [act_of_isInput _ _ _ hv]
      exact one_pos
    · rw [act_of_not_isInput _ _ _ hv]
      refine pow_pos ?_ r
      rw [pre_eq, bias_of_not_biased _ (hnb v), add_zero]
      obtain ⟨a, ha⟩ : ∃ a, G.adj a v := by
        by_contra hne
        exact hv fun a ha => hne ⟨a, ha⟩
      refine Finset.sum_pos' (fun b _ => ?_) ⟨a, mem_univ _, ?_⟩
      · rw [hw]
        split_ifs with hb
        · rw [one_mul]; exact (ih b hb).le
        · rw [zero_mul]
      · rw [hw]
        simp only [ha, ↓reduceIte, one_mul]
        exact ih a ha

/-- A monomial network without biases with an output has `K(θ) ≥ 1` at the parameter with all
weights `1`: the field `X_x` with `x = (1, …, 1)` does not vanish there. -/
theorem one_le_lieRank_ones (hnb : ∀ v, ¬ G.biased v) (r : ℕ) (o : G.Output) :
    1 ≤ (G.family (fun z => z ^ r) ∅).lieRank (WithLp.toLp 2 fun _ => 1) := by
  obtain ⟨a, ha⟩ := o.2.1
  have hf : (G.family (fun z => z ^ r) ∅).field (WithLp.toLp 2 fun _ => 1) (fun _ => 1) o
      ≠ 0 := by
    intro h0
    have h1 := field_apply_edge (σ := fun z => z ^ r) (differentiable_pow r)
      (WithLp.toLp 2 fun _ => 1 : G.Param) (fun _ => 1) o ⟨(a, o.1), ha⟩
    rw [h0] at h1
    have h2 : (0 : ℝ) = G.act (fun z => z ^ r) (WithLp.toLp 2 fun _ => 1 : G.Param)
        (fun _ => 1) a := by
      simpa using h1
    exact (act_ones_pos hnb r a).ne h2
  refine Nat.succ_le_of_lt (Module.finrank_pos_iff_exists_ne_zero.mpr
    ⟨⟨_, (Family.LieGen.field (F := G.family (fun z => z ^ r) ∅) (fun _ => 1) o).mem_lieEval
      (WithLp.toLp 2 fun _ => 1)⟩, fun h => hf (congrArg Subtype.val h)⟩)

end Graph

namespace layered

variable {h : ℕ}

/-! ### 1. The case `q = 0` of part (B) -/

/-- `K(θ) ≤ 1` at every parameter, for `d_0 = d_h = 1` (paper, `app-sec:bottleneck`: "every
`X_x` is a multiple of `∇T`"). For `h ≥ 2` all hidden neurons form a private module. -/
theorem lieRank_le_one_of_input_one {r : ℕ} (hr : 1 ≤ r) (hh : 1 ≤ h) (d : Fin (h + 1) → ℕ)
    (hpos : ∀ ℓ, 0 < d ℓ) (h0 : d 0 = 1) (hlast : d (Fin.last h) = 1)
    (θ : (layered d False).Param) :
    ((layered d False).family (fun z => z ^ r) ∅).lieRank θ ≤ 1 := by
  by_cases h2 : 2 ≤ h
  · have e : (⟨0, by omega⟩ : Fin (h + 1)) = 0 := Fin.ext (by simp)
    have h0' : d ⟨0, by omega⟩ = 1 := by rw [e]; exact h0
    have M := isPrivateModule_tail d hpos hlast (q := 0) (by omega) h0'
    have hK := Graph.lieRank_add_card_hidden_add_sum_val_le (G := layered d False) (ι := Unit)
      (B := fun _ => tail d 0) (u := fun _ => bneck d hpos 0 (by omega))
      (t := fun _ => outV d hpos) (fun _ => M) (r := r) (by omega)
      (fun _ b _ => withoutBiases d b) (fun i j hij => absurd (Subsingleton.elim i j) hij) θ
    rw [Fintype.sum_unique, Graph.finrank_param_of_withoutBiases (withoutBiases d),
      Graph.card_hidden_eq_filter] at hK
    have hval := M.card_add_one_add_val
    have h1 : (univ.filter fun p : LayeredVertex d × LayeredVertex d =>
        (layered d False).adj p.1 p.2).card
        ≤ ((layered d False).moduleEdges (tail d 0)).card := by
      refine card_le_card fun p hp => ?_
      have hadj := (mem_filter.mp hp).2
      have hadj' : p.1.1.val + 1 = p.2.1.val := hadj
      refine Graph.mem_moduleEdges.mpr ⟨hadj, ?_⟩
      by_cases hlt : p.2.1.val < h
      · exact Or.inr (mem_tail.mpr ⟨by omega, hlt⟩)
      · have := p.2.1.isLt
        exact Or.inl (mem_tail.mpr ⟨by omega, by omega⟩)
    have h3 : (tail d 0).card
        ≤ (univ.filter fun v : LayeredVertex d => (layered d False).IsHidden v).card :=
      card_le_card fun v hv => mem_filter.mpr ⟨mem_univ _, M.hidden v hv⟩
    omega
  · obtain rfl : h = 1 := by omega
    have h1 : ((layered d False).family (fun z => z ^ r) ∅).lieRank θ
        ≤ finrank ℝ (layered d False).Param := Submodule.finrank_le _
    have hl : d 1 = 1 := hlast
    rw [finrank_param] at h1
    simpa [h0, hl] using h1

/-- **Part (B) of Theorem `app-thm:monomial`, the case `q = 0`** (`app-sec:bottleneck`). Let
`σ(z) = z^r`, `r ≥ 1`, and let `d = (1, d_1, …, d_{h-1}, 1)`, `h ≥ 1`, with positive widths,
without biases. Then `K(θ) ≤ 1` at every `θ`, and there is a real-analytic function `g` on the
parameter space, not identically zero, such that `K(θ) = 1` for every `θ` with `g(θ) ≠ 0`. -/
theorem monomial_partB_zero {r : ℕ} (hr : 1 ≤ r) (hh : 1 ≤ h) (d : Fin (h + 1) → ℕ)
    (hpos : ∀ ℓ, 0 < d ℓ) (h0 : d 0 = 1) (hlast : d (Fin.last h) = 1) :
    ∃ g : (layered d False).Param → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 → ((layered d False).family (fun z => z ^ r) ∅).lieRank θ = 1 := by
  have hσ : AnalyticOnNhd ℝ (fun z : ℝ => z ^ r) Set.univ := fun z _ => analyticAt_id.pow _
  have h1 := Graph.one_le_lieRank_ones (G := layered d False) (withoutBiases d) r
    ⟨outV d hpos, isOutput_outV hpos (by omega)⟩
  obtain ⟨g, hg, hg0, hgK⟩ := (layered d False).exists_analytic_le_lieRank hσ
    (WithLp.toLp 2 fun _ => 1)
  refine ⟨g, hg, ⟨_, hg0⟩, fun θ hθ => ?_⟩
  have hle := lieRank_le_one_of_input_one hr hh d hpos h0 hlast θ
  have := hgK θ hθ
  omega

/-! ### 2. Several outputs, `d_{h-1} = 1` -/

/-- `D ≤ D_head + 1` for `q = h - 1`, `d_q = d_h = 1`. -/
theorem finrank_param_le_head_add_one (d : Fin (h + 1) → ℕ) (hpos : ∀ ℓ, 0 < d ℓ)
    (hlast : d (Fin.last h) = 1) {q : ℕ} (hqh : q < h) (hqe : q + 1 = h)
    (hdq : d ⟨q, by omega⟩ = 1) :
    finrank ℝ (layered d False).Param
      ≤ finrank ℝ (layered (headArch d q hqh) False).Param + 1 := by
  rw [Graph.finrank_param_of_withoutBiases (withoutBiases d),
    Graph.finrank_param_of_withoutBiases (withoutBiases _)]
  have hE := card_edges_le d q hqh
  have h1 : (univ.filter fun p : LayeredVertex d × LayeredVertex d =>
      (layered d False).adj p.1 p.2 ∧ q < p.2.1.val).card ≤ 1 := by
    refine (card_le_card (t := {((bneck d hpos q hqh, outV d hpos) :
      LayeredVertex d × LayeredVertex d)}) fun p hp => ?_).trans (card_singleton _).le
    obtain ⟨hadj, hp2⟩ := (mem_filter.mp hp).2
    have hadj' : p.1.1.val + 1 = p.2.1.val := hadj
    have hlt := p.2.1.isLt
    have e1 : p.1.1.val = q := by omega
    have e2 : p.2.1.val = h := by omega
    have e1' : p.1.1 = ⟨q, by omega⟩ := Fin.ext e1
    have e2' : p.2.1 = Fin.last h := Fin.ext e2
    rw [mem_singleton]
    exact Prod.ext (eq_of_width_one e1 (by rw [e1']; exact hdq))
      (eq_of_width_one e2 (by rw [e2']; exact hlast))
  omega

/-- `S_head + 1 ≤ S` for `1 ≤ q < h`. -/
theorem card_hidden_head_add_one_le (d : Fin (h + 1) → ℕ) (hpos : ∀ ℓ, 0 < d ℓ) {q : ℕ}
    (hq1 : 1 ≤ q) (hqh : q < h) :
    Fintype.card (layered (headArch d q hqh) False).Hidden + 1
      ≤ Fintype.card (layered d False).Hidden := by
  rw [Graph.card_hidden_eq_filter, Graph.card_hidden_eq_filter]
  have hH := card_hidden_ge hpos q hq1 hqh
  have h2 : 1 ≤ (univ.filter fun v : LayeredVertex d => q ≤ v.1.val ∧ v.1.val < h).card :=
    card_pos.mpr ⟨bneck d hpos q hqh, mem_filter.mpr ⟨mem_univ _, le_refl q, hqh⟩⟩
  omega

/-- The lower bound for one output and `d_{h-1} = 1` (part (B) with `q = h - 1`), with the
lower bound of part (A) of Theorem `app-thm:monomial` for the head `(d_0, …, d_{h-1})` as a
hypothesis (used only when `h ≥ 3`). -/
theorem exists_le_lieRank_width_one_of_le {r : ℕ} (hr : 2 ≤ r) (hh : 2 ≤ h)
    (d : Fin (h + 1) → ℕ) (hpos : ∀ ℓ, 0 < d ℓ) (hlast : d (Fin.last h) = 1)
    (hdm : d ⟨h - 1, by omega⟩ = 1)
    (hlow : 2 ≤ h - 1 → ∃ θ : (layered (headArch d (h - 1) (by omega)) False).Param,
      finrank ℝ (layered (headArch d (h - 1) (by omega)) False).Param
        ≤ ((layered (headArch d (h - 1) (by omega)) False).family (fun z => z ^ r) ∅).lieRank θ
          + Fintype.card (layered (headArch d (h - 1) (by omega)) False).Hidden) :
    ∃ θ : (layered d False).Param,
      finrank ℝ (layered d False).Param
        ≤ ((layered d False).family (fun z => z ^ r) ∅).lieRank θ
          + Fintype.card (layered d False).Hidden := by
  have hqh : h - 1 < h := by omega
  obtain ⟨g, -, ⟨θ, hθ⟩, hgK⟩ := monomial_partB_head_of_le hr d hpos hlast (q := h - 1)
    (by omega) hqh hdm hlow
  refine ⟨θ, ?_⟩
  have h1 := hgK θ hθ
  have h2 := finrank_param_le_head_add_one d hpos hlast hqh (by omega) hdm
  have h3 := card_hidden_head_add_one_le d hpos (q := h - 1) (by omega) hqh
  omega

/-- The lower bound for one output and `d_{h-1} = 1`: for `d_0, …, d_{h-2} ≥ 2`,
`d_{h-1} = d_h = 1`, `h ≥ 2`, there is a parameter with `K(θ) ≥ D - S` (part (B) with
`q = h - 1`). -/
theorem exists_le_lieRank_width_one {r : ℕ} (hr : 2 ≤ r) (hh : 2 ≤ h) (d : Fin (h + 1) → ℕ)
    (hpos : ∀ ℓ, 0 < d ℓ) (hlast : d (Fin.last h) = 1) (hdm : d ⟨h - 1, by omega⟩ = 1)
    (hd : ∀ ℓ : Fin (h + 1), ℓ.val + 1 < h → 2 ≤ d ℓ) :
    ∃ θ : (layered d False).Param,
      finrank ℝ (layered d False).Param
        ≤ ((layered d False).family (fun z => z ^ r) ∅).lieRank θ
          + Fintype.card (layered d False).Hidden :=
  exists_le_lieRank_width_one_of_le hr hh d hpos hlast hdm fun h2 =>
    exists_le_lieRank_monomial hr h2 _ hdm fun ℓ hℓ =>
      hd ⟨ℓ.val, by omega⟩ (by show ℓ.val + 1 < h; omega)

/-- The lower bound of Theorem `app-m-thm:ext` (i) for `d_{h-1} = 1`, with the lower bound of
part (A) of Theorem `app-thm:monomial` for the head `(d_0, …, d_{h-1})` as a hypothesis (used only
when `h ≥ 3`). -/
theorem exists_le_lieRank_several_outputs_width_one_of_le {r : ℕ} (hr : 2 ≤ r) (hh : 2 ≤ h)
    (d : Fin (h + 1) → ℕ) (hpos : ∀ ℓ, 0 < d ℓ) (hdm : d ⟨h - 1, by omega⟩ = 1)
    (hlow : 2 ≤ h - 1 → ∃ θ : (layered (headArch d (h - 1) (by omega)) False).Param,
      finrank ℝ (layered (headArch d (h - 1) (by omega)) False).Param
        ≤ ((layered (headArch d (h - 1) (by omega)) False).family (fun z => z ^ r) ∅).lieRank θ
          + Fintype.card (layered (headArch d (h - 1) (by omega)) False).Hidden) :
    ∃ θ : (layered d False).Param,
      finrank ℝ (layered d False).Param
        ≤ ((layered d False).family (fun z => z ^ r) ∅).lieRank θ
          + Fintype.card (layered d False).Hidden := by
  have hh0 : 0 < h := by omega
  have hlast : 1 ≤ d (Fin.last h) := hpos _
  have hne : ∀ ℓ : Fin (h + 1), ℓ.val < h → ℓ ≠ Fin.last h := by
    intro ℓ hℓ e
    rw [e] at hℓ
    exact lt_irrefl h hℓ
  have hpos' : ∀ ℓ, 0 < Function.update d (Fin.last h) 1 ℓ := by
    intro ℓ
    by_cases e : ℓ = Fin.last h
    · subst e; simp
    · rw [Function.update_of_ne e]; exact hpos ℓ
  have e : headArch (Function.update d (Fin.last h) 1) (h - 1) (by omega)
      = headArch d (h - 1) (by omega) :=
    funext fun i => Function.update_of_ne (hne _ (by show i.val < h; omega)) _ _
  obtain ⟨θ', hθ'⟩ := exists_le_lieRank_width_one_of_le hr hh
    (Function.update d (Fin.last h) 1) hpos' (by simp)
    (by rw [Function.update_of_ne (hne _ (by show h - 1 < h; omega))]; exact hdm)
    (fun h2 => by rw [e]; exact hlow h2)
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
      simp only [hv, hw, ite_false] at h3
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

/-- **The lower bound of Theorem `app-m-thm:ext` (i)** for `d_{h-1} = 1`: for `σ(z) = z^r`,
`r ≥ 2`, without biases, `h ≥ 2`, `d_0, …, d_{h-2} ≥ 2`, `d_{h-1} = 1` and `d_h ≥ 1`, there is a
parameter with `K(θ) ≥ D - S`. -/
theorem exists_le_lieRank_several_outputs_width_one {r : ℕ} (hr : 2 ≤ r) (hh : 2 ≤ h)
    (d : Fin (h + 1) → ℕ) (hpos : ∀ ℓ, 0 < d ℓ) (hdm : d ⟨h - 1, by omega⟩ = 1)
    (hd : ∀ ℓ : Fin (h + 1), ℓ.val + 1 < h → 2 ≤ d ℓ) :
    ∃ θ : (layered d False).Param,
      finrank ℝ (layered d False).Param
        ≤ ((layered d False).family (fun z => z ^ r) ∅).lieRank θ
          + Fintype.card (layered d False).Hidden :=
  exists_le_lieRank_several_outputs_width_one_of_le hr hh d hpos hdm fun h2 =>
    exists_le_lieRank_monomial hr h2 _ hdm fun ℓ hℓ =>
      hd ⟨ℓ.val, by omega⟩ (by show ℓ.val + 1 < h; omega)

/-- Theorem `app-m-thm:ext` (i) with the lower bounds of part (A) of Theorem `app-thm:monomial`
that it uses as hypotheses: for the architecture `(d_0, …, d_{h-1}, 1)` (that is,
`Function.update d (Fin.last h) 1`) when `d_{h-1} ≥ 2`, and for the head `(d_0, …, d_{h-1})`
when `d_{h-1} = 1` and `h ≥ 3`. -/
theorem monomial_several_outputs_general_of_le {r : ℕ} (hr : 2 ≤ r) (hh : 2 ≤ h)
    (d : Fin (h + 1) → ℕ) (hpos : ∀ ℓ, 0 < d ℓ)
    (hd : ∀ ℓ : Fin (h + 1), ℓ.val + 1 < h → 2 ≤ d ℓ)
    (hlow₁ : 2 ≤ d ⟨h - 1, by omega⟩ →
      ∃ θ : (layered (Function.update d (Fin.last h) 1) False).Param,
      finrank ℝ (layered (Function.update d (Fin.last h) 1) False).Param
        ≤ ((layered (Function.update d (Fin.last h) 1) False).family (fun z => z ^ r) ∅).lieRank θ
          + Fintype.card (layered (Function.update d (Fin.last h) 1) False).Hidden)
    (hlow₂ : d ⟨h - 1, by omega⟩ = 1 → 2 ≤ h - 1 →
      ∃ θ : (layered (headArch d (h - 1) (by omega)) False).Param,
      finrank ℝ (layered (headArch d (h - 1) (by omega)) False).Param
        ≤ ((layered (headArch d (h - 1) (by omega)) False).family (fun z => z ^ r) ∅).lieRank θ
          + Fintype.card (layered (headArch d (h - 1) (by omega)) False).Hidden) :
    ∃ g : (layered d False).Param → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 →
        ((layered d False).family (fun z => z ^ r) ∅).lieRank θ
          + Fintype.card (layered d False).Hidden = finrank ℝ (layered d False).Param := by
  by_cases hc : 2 ≤ d ⟨h - 1, by omega⟩
  · refine monomial_several_outputs_of_le hr hh d (hpos _) (fun ℓ hℓ => ?_) (hlow₁ hc)
    by_cases hℓ' : ℓ.val + 1 < h
    · exact hd ℓ hℓ'
    · have e : ℓ = ⟨h - 1, by omega⟩ := Fin.ext (by show ℓ.val = h - 1; omega)
      rw [e]
      exact hc
  · have hdm : d ⟨h - 1, by omega⟩ = 1 := by
      have := hpos ⟨h - 1, by omega⟩
      omega
    have hσ : AnalyticOnNhd ℝ (fun z : ℝ => z ^ r) Set.univ := fun z _ => analyticAt_id.pow _
    obtain ⟨θ₀, hθ₀⟩ := exists_le_lieRank_several_outputs_width_one_of_le hr hh d hpos hdm
      (hlow₂ hdm)
    obtain ⟨g, hg, hg0, hgK⟩ := (layered d False).exists_analytic_le_lieRank hσ θ₀
    refine ⟨g, hg, ⟨θ₀, hg0⟩, fun θ hθ => ?_⟩
    have hle := Graph.lieRank_add_card_hidden_le (G := layered d False) hσ
      (propertyH₀_monomial (n := r) (by omega)) (Or.inr rfl) θ
    have := hgK θ hθ
    omega

/-- **Theorem `app-m-thm:ext` (i)** (several outputs; first statement of Theorem
`thm:monomial`). Let `σ(z) = z^r` with an integer `r ≥ 2`, and let `d = (d_0, …, d_h)` with
`h ≥ 2`, positive widths and `d_0, …, d_{h-2} ≥ 2`, without biases; `d_{h-1}` and `d_h` are
arbitrary. Then there is a real-analytic function `g` on the parameter space, not identically
zero, such that `K(θ) + S = D` for every `θ` with `g(θ) ≠ 0`. -/
theorem monomial_several_outputs_general {r : ℕ} (hr : 2 ≤ r) (hh : 2 ≤ h)
    (d : Fin (h + 1) → ℕ) (hpos : ∀ ℓ, 0 < d ℓ)
    (hd : ∀ ℓ : Fin (h + 1), ℓ.val + 1 < h → 2 ≤ d ℓ) :
    ∃ g : (layered d False).Param → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 →
        ((layered d False).family (fun z => z ^ r) ∅).lieRank θ
          + Fintype.card (layered d False).Hidden = finrank ℝ (layered d False).Param := by
  have hne : ∀ ℓ : Fin (h + 1), ℓ.val < h → ℓ ≠ Fin.last h := fun ℓ hℓ e => by
    rw [e] at hℓ; exact lt_irrefl h hℓ
  refine monomial_several_outputs_general_of_le hr hh d hpos hd (fun hc => ?_) fun hdm h2 =>
    exists_le_lieRank_monomial hr h2 _ hdm fun ℓ hℓ =>
      hd ⟨ℓ.val, by omega⟩ (by show ℓ.val + 1 < h; omega)
  refine exists_le_lieRank_monomial hr hh _ (by simp) fun ℓ hℓ => ?_
  rw [Function.update_of_ne (hne ℓ hℓ)]
  by_cases hℓ' : ℓ.val + 1 < h
  · exact hd ℓ hℓ'
  · have e : ℓ = ⟨h - 1, by omega⟩ := Fin.ext (by show ℓ.val = h - 1; omega)
    rw [e]
    exact hc

/-! ### 3. The count of the main text -/

/-- Splitting `∑_{ℓ=1}^{h}` at `q`. -/
theorem sum_split (d : Fin (h + 1) → ℕ) {q : ℕ} (hqh : q ≤ h) :
    ∑ ℓ : Fin q, d ⟨ℓ.val + 1, by omega⟩ * (d ⟨ℓ.val, by omega⟩ - 1)
        + ∑ ℓ : Fin h, (if q ≤ ℓ.val then d ℓ.succ * (d ℓ.castSucc - 1) else 0)
      = ∑ ℓ : Fin h, d ℓ.succ * (d ℓ.castSucc - 1) := by
  have hpt : ∀ ℓ : Fin h, d ℓ.succ * (d ℓ.castSucc - 1)
      = (if ℓ.val < q then d ℓ.succ * (d ℓ.castSucc - 1) else 0)
        + (if q ≤ ℓ.val then d ℓ.succ * (d ℓ.castSucc - 1) else 0) := by
    intro ℓ
    by_cases hℓ : q ≤ ℓ.val
    · simp [hℓ, not_lt.mpr hℓ]
    · simp [hℓ, not_le.mp hℓ]
  have h1 : ∑ ℓ : Fin q, d ⟨ℓ.val + 1, by omega⟩ * (d ⟨ℓ.val, by omega⟩ - 1)
      = ∑ ℓ : Fin h, (if ℓ.val < q then d ℓ.succ * (d ℓ.castSucc - 1) else 0) := by
    refine Fintype.sum_of_injective (Fin.castLE hqh) (Fin.castLE_injective hqh) _ _
      (fun ℓ hℓ => ?_) (fun ℓ => ?_)
    · split_ifs with hlt
      · exact absurd ⟨⟨ℓ.val, hlt⟩, Fin.ext rfl⟩ hℓ
      · rfl
    · have hlt : (Fin.castLE hqh ℓ).val < q := ℓ.isLt
      simp only [hlt, ↓reduceIte]
      rfl
  rw [h1, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ℓ _ => (hpt ℓ).symm

/-- Theorem `thm:monomial`, second statement, in rank form, with the lower bounds of part (A) of
Theorem `app-thm:monomial` that it uses as hypotheses: for `d` itself when `q = h ≥ 2`, and for
the head `(d_0, …, d_q)` when `2 ≤ q < h`. -/
theorem monomial_count_of_le {r : ℕ} (hr : 2 ≤ r) (hh : 1 ≤ h) (d : Fin (h + 1) → ℕ)
    (hpos : ∀ ℓ, 0 < d ℓ) (hlast : d (Fin.last h) = 1) {q : ℕ} (hqh : q ≤ h)
    (hdq : d ⟨q, by omega⟩ = 1)
    (hlowA : q = h → 2 ≤ h → ∃ θ : (layered d False).Param,
      finrank ℝ (layered d False).Param
        ≤ ((layered d False).family (fun z => z ^ r) ∅).lieRank θ
          + Fintype.card (layered d False).Hidden)
    (hlowB : ∀ hq : q < h, 2 ≤ q → ∃ θ : (layered (headArch d q hq) False).Param,
      finrank ℝ (layered (headArch d q hq) False).Param
        ≤ ((layered (headArch d q hq) False).family (fun z => z ^ r) ∅).lieRank θ
          + Fintype.card (layered (headArch d q hq) False).Hidden) :
    ∃ g : (layered d False).Param → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 →
        ((layered d False).family (fun z => z ^ r) ∅).lieRank θ
          + Fintype.card (layered d False).Hidden
          + ∑ ℓ : Fin h, (if q ≤ ℓ.val then d ℓ.succ * (d ℓ.castSucc - 1) else 0)
          = finrank ℝ (layered d False).Param := by
  have hσ : AnalyticOnNhd ℝ (fun z : ℝ => z ^ r) Set.univ := fun z _ => analyticAt_id.pow _
  have hD := finrank_param d
  have hS := card_hidden (withBias := False) hpos
  have hid := sum_mul_eq hh d hpos hlast
  have hsp := sum_split d hqh
  by_cases hq : q = h
  · -- part (A)
    have hz : ∑ ℓ : Fin h, (if q ≤ ℓ.val then d ℓ.succ * (d ℓ.castSucc - 1) else 0) = 0 := by
      refine Finset.sum_eq_zero fun ℓ _ => ?_
      split_ifs with hℓ
      · have := ℓ.isLt
        omega
      · rfl
    rw [hz]
    by_cases h2 : 2 ≤ h
    · obtain ⟨g, hg, hg0, hgK⟩ := monomial_partA_of_le hr d (hlowA hq h2)
      exact ⟨g, hg, hg0, fun θ hθ => by rw [add_zero]; exact hgK θ hθ⟩
    · have h1 : h = 1 := by omega
      refine ⟨fun _ => 1, analyticOnNhd_const, ⟨0, one_ne_zero⟩, fun θ _ => ?_⟩
      have hge := Graph.finrank_le_lieRank_of_edges_from_inputs (layered d False)
        (withoutBiases d) (fun a v hav => by
          have hav' : a.1.val + 1 = v.1.val := hav
          have := v.1.isLt
          exact (isInput_iff hpos a).mpr (by omega)) (differentiable_pow r) θ
      have hle := Graph.lieRank_add_card_hidden_le (G := layered d False) hσ
        (propertyH₀_monomial (n := r) (by omega)) (Or.inr rfl) θ
      omega
  · have hK : ∃ g : (layered d False).Param → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ (∃ θ, g θ ≠ 0) ∧
        ∀ θ, g θ ≠ 0 →
          ((layered d False).family (fun z => z ^ r) ∅).lieRank θ
            = 1 + ∑ ℓ : Fin q, d ⟨ℓ.val + 1, by omega⟩ * (d ⟨ℓ.val, by omega⟩ - 1) := by
      by_cases hq0 : q = 0
      · subst hq0
        have e : (⟨0, by omega⟩ : Fin (h + 1)) = 0 := Fin.ext (by simp)
        obtain ⟨g, hg, hg0, hgK⟩ := monomial_partB_zero (r := r) (by omega) hh d hpos
          (by rw [← e]; exact hdq) hlast
        exact ⟨g, hg, hg0, fun θ hθ => by rw [hgK θ hθ]; simp⟩
      · have hqh' : q < h := by omega
        exact monomial_partB_of_le hr d hpos hlast (by omega) hqh' hdq (hlowB hqh')
    obtain ⟨g, hg, hg0, hgK⟩ := hK
    refine ⟨g, hg, hg0, fun θ hθ => ?_⟩
    have h1 := hgK θ hθ
    rw [hD, hS, hid, h1]
    omega

/-- **Theorem `thm:monomial`, second statement (equation `eq:excess`), in rank form.** Let
`σ(z) = z^r` with an integer `r ≥ 2`, and let `d = (d_0, …, d_h)`, `h ≥ 1`, have positive
widths and `d_h = 1`, without biases. Let `q ≤ h` be the smallest index with `d_q = 1`. Then
there is a real-analytic function `g` on the parameter space, not identically zero, such that
`K(θ) + S + ∑_{ℓ=q+1}^{h} d_ℓ (d_{ℓ-1} - 1) = D` for every `θ` with `g(θ) ≠ 0`. (The number of
independent laws near a generic parameter is `D - K`, by the counting theorem `app-thm:MGP`:
`layered.monomial_count_laws` in `BalanceCount.lean`.) -/
theorem monomial_count {r : ℕ} (hr : 2 ≤ r) (hh : 1 ≤ h) (d : Fin (h + 1) → ℕ)
    (hpos : ∀ ℓ, 0 < d ℓ) (hlast : d (Fin.last h) = 1) {q : ℕ} (hqh : q ≤ h)
    (hdq : d ⟨q, by omega⟩ = 1) (hmin : ∀ ℓ : Fin (h + 1), ℓ.val < q → 2 ≤ d ℓ) :
    ∃ g : (layered d False).Param → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 →
        ((layered d False).family (fun z => z ^ r) ∅).lieRank θ
          + Fintype.card (layered d False).Hidden
          + ∑ ℓ : Fin h, (if q ≤ ℓ.val then d ℓ.succ * (d ℓ.castSucc - 1) else 0)
          = finrank ℝ (layered d False).Param :=
  monomial_count_of_le hr hh d hpos hlast hqh hdq
    (fun hq h2 => exists_le_lieRank_monomial hr h2 d hlast fun ℓ hℓ => hmin ℓ (by omega))
    (fun hq hq2 => exists_le_lieRank_monomial hr hq2 (headArch d q hq) hdq fun _ hℓ => hmin _ hℓ)

end layered

end ConservationLaws
