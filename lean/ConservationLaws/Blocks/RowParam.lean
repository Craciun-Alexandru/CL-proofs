/-
The forward construction of the proof of Theorem `app-thm:kernel` (a) with general rows, and the
descent for variations which vanish at the outputs along a curve.
Paper: Proposition `prop:glue` (c), proof ("The rows of the weight matrices are chosen one after
the other, and each may be any row with nonzero entries for which the pre-activation is not
constant, multiplied by a number outside a discrete set").

On a network on a directed acyclic graph whose inputs are restricted to a curve `ξ ↦ c(ξ)`:

* `Blocks.rowParam ρ β s`: the parameter whose row at `v` is `s_v` times the given row
  `(ρ_v, β_v)` (weights `s_v ρ_v(a)`, bias `s_v β_v`).
* `Blocks.rowPre_not_const`: if the row `ρ_v` has a nonzero entry, the pre-activation of the row
  is not constant on the curve (by the separation conclusion at the antecedents).
* `Blocks.exists_rowParam_sepAt`: scales `s_v ≠ 0` for which the separation conclusion holds at
  every edge out of a hidden neuron.
* `Blocks.eq_zero_of_dpre_output_eq_zero`: the descent of `app-thm:kernel` (a) for a variation
  whose output variations vanish on the curve only.
-/
import ConservationLaws.Kernel.Analytic

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Blocks

open Graph

open scoped Topology Classical
open Finset Filter

variable {V : Type*} [Fintype V] {G : Graph V}

/-! ### Rows multiplied by scales -/

variable (G) in
/-- The parameter whose weight on the edge `a → v` is `s_v ρ_v(a)` and whose bias at `v` is
`s_v β_v`. -/
noncomputable def rowParam (ρ : V → V → ℝ) (β : V → ℝ) (s : V → ℝ) : G.Param :=
  WithLp.toLp 2 fun i => match i with
    | Sum.inl e => s e.1.2 * ρ e.1.2 e.1.1
    | Sum.inr u => s u.1 * β u.1

theorem weight_rowParam (ρ : V → V → ℝ) (β : V → ℝ) (s : V → ℝ) (a v : V) :
    weight (rowParam G ρ β s) a v = if G.adj a v then s v * ρ v a else 0 := by
  unfold weight
  split_ifs <;> simp [rowParam]

theorem bias_rowParam (ρ : V → V → ℝ) (β : V → ℝ) (s : V → ℝ) (v : V) :
    bias (rowParam G ρ β s) v = if G.biased v then s v * β v else 0 := by
  unfold bias
  split_ifs <;> simp [rowParam]

variable (G) in
/-- The pre-activation of `v` for the row `(ρ_v, β_v)` along the curve:
`∑_{a ∈ ant(v)} ρ_v(a) a_a + β_v` (the bias only if `v` is biased). -/
noncomputable def rowPre (σ : ℝ → ℝ) (θ : G.Param) (c : ℝ → G.Input → ℝ) (ρ : V → V → ℝ)
    (β : V → ℝ) (v : V) (ξ : ℝ) : ℝ :=
  (∑ a, if G.adj a v then ρ v a * G.act σ θ (c ξ) a else 0) + if G.biased v then β v else 0

theorem pre_rowParam (σ : ℝ → ℝ) (ρ : V → V → ℝ) (β : V → ℝ) (s : V → ℝ)
    (c : ℝ → G.Input → ℝ) (v : V) (ξ : ℝ) :
    G.pre σ (rowParam G ρ β s) (c ξ) v = s v * rowPre G σ (rowParam G ρ β s) c ρ β v ξ := by
  rw [pre_eq_sum_ite, bias_rowParam, rowPre, mul_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [weight_rowParam]
    split_ifs <;> ring
  · split_ifs <;> simp

theorem rowsAgree_rowParam {κ : V → ℕ} {ρ : V → V → ℝ} {β : V → ℝ} {s s' : V → ℝ} {m : ℕ}
    (h : ∀ u, κ u < m → s u = s' u) :
    G.RowsAgree κ (rowParam G ρ β s) (rowParam G ρ β s') m := by
  intro u hu
  refine ⟨fun a => ?_, by rw [bias_rowParam, bias_rowParam, h u hu]⟩
  rw [weight_rowParam, weight_rowParam, h u hu]

/-- **The pre-activation of a row with a nonzero entry is not constant.** If the separation
conclusion holds at the hidden antecedents of `v`, with a conclusion `Q` which fails for
`α = c ≠ 0` constant and `y = 0`, and if `ρ_v(a) ≠ 0` for some antecedent `a` of `v`, then
`∑_a ρ_v(a) a_a + β_v` is not constant on the curve. -/
theorem rowPre_not_const {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) {θ : G.Param}
    {c : ℝ → G.Input → ℝ} {κ : V → ℕ} (hκ : G.IsTopNumbering κ) {I : Set ℝ}
    (hcurve : G.CurveIndep c I) {Q : (ℝ → ℝ) → (ℝ → ℝ) → Prop}
    (hQ : ∀ b : ℝ, b ≠ 0 → ¬ Q (fun _ => b) 0) {ρ : V → V → ℝ} (β : V → ℝ) {v : V}
    (hρ : ∃ a, G.adj a v ∧ ρ v a ≠ 0)
    (hsep : ∀ a, G.adj a v → ¬ G.IsInput a → G.SepAt σ θ c κ I Q a v) :
    ¬ ∃ C : ℝ, ∀ ξ ∈ I, rowPre G σ θ c ρ β v ξ = C := by
  rintro ⟨C, hC⟩
  obtain ⟨h0, h1, h2⟩ := separate hσ hκ hcurve hsep
    ((if G.biased v then β v else 0) - C) (fun a => ρ v a) (fun _ => 0) 0
    (fun ξ hξ => by
      have h := hC ξ hξ
      simp only [rowPre] at h
      simp only [zero_mul, add_zero]
      linarith)
  obtain ⟨a, ha, hρa⟩ := hρ
  by_cases hai : G.IsInput a
  · exact hρa (h1 a ha hai)
  · have h := h2 a ha hai
    have e : (fun ξ => (0 : ℝ) * G.dpre σ θ (c ξ) 0 a) = 0 := by
      funext ξ; simp
    rw [e] at h
    exact hQ _ hρa h

/-- **The choice of the scales for given rows** (paragraphs "Separation" and "Descent", with
general rows). Let the constants and the input coordinates be independent on the analytic curve
`c` on `[0, 1]`, and let every row `ρ_v` of a vertex which is not an input have a nonzero entry
at an antecedent. There are scales `s_v ≠ 0` such that at the parameter `rowParam ρ β s` the
separation conclusion `Q` holds at every edge out of a hidden neuron. -/
theorem exists_rowParam_sepAt {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) {κ : V → ℕ}
    (hκ : G.IsTopNumbering κ) {c : ℝ → G.Input → ℝ}
    (hc : ∀ i ξ, AnalyticAt ℝ (fun ξ => c ξ i) ξ) (hcurve : G.CurveIndep c (Set.Icc 0 1))
    {Q : (ℝ → ℝ) → (ℝ → ℝ) → Prop} (hQ : ∀ b : ℝ, b ≠ 0 → ¬ Q (fun _ => b) 0)
    (hrow : RowSep σ Q) (ρ : V → V → ℝ) (β : V → ℝ)
    (hρ : ∀ v, ¬ G.IsInput v → ∃ a, G.adj a v ∧ ρ v a ≠ 0) :
    ∃ s : V → ℝ, (∀ v, s v ≠ 0) ∧ ∀ a t, G.adj a t → ¬ G.IsInput a →
      G.SepAt σ (rowParam G ρ β s) c κ (Set.Icc 0 1) Q a t := by
  have hσd : Differentiable ℝ σ := fun z => (hσ z (Set.mem_univ _)).differentiableAt
  have P : ∀ n : ℕ, ∃ s : V → ℝ, (∀ v, s v ≠ 0) ∧ ∀ a t, G.adj a t → ¬ G.IsInput a →
      κ a < n → G.SepAt σ (rowParam G ρ β s) c κ (Set.Icc 0 1) Q a t := by
    intro n
    induction n with
    | zero => exact ⟨fun _ => 1, fun _ => one_ne_zero, fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ n ih =>
      obtain ⟨s, hs0, hs⟩ := ih
      by_cases hex : ∃ a, ¬ G.IsInput a ∧ κ a = n
      · obtain ⟨a, hai, han⟩ := hex
        set θ := rowParam G ρ β s with hθ
        set g := rowPre G σ θ c ρ β a with hg
        have hgAn : g ∈ Dilation.An (Set.Icc 0 1) := by
          intro ξ _
          refine AnalyticAt.add (Finset.analyticAt_fun_sum _ fun b _ => ?_) analyticAt_const
          by_cases hb : G.adj b a
          · simp only [hb, ↓reduceIte]
            exact analyticAt_const.mul (analyticAt_curve_pre hσ θ hc b ξ).2
          · simp only [hb, ↓reduceIte]
            exact analyticAt_const
        have hgc : ¬ ∃ C : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, g x = C := by
          refine rowPre_not_const hσd hκ hcurve hQ β (hρ a hai) fun b hb hbi => ?_
          exact hs b a hb hbi (han ▸ hκ.2 b a hb)
        set E : Submodule ℝ (ℝ → ℝ) :=
          ⨆ t : V, if G.adj a t then G.sepSpace σ θ c κ a t else ⊥ with hE
        have hEfg : E.FG := by
          refine Submodule.fg_iSup _ fun t => ?_
          split_ifs
          · exact Module.Finite.iff_fg.mp inferInstance
          · exact Submodule.fg_bot
        have : Module.Finite ℝ E := Module.Finite.iff_fg.mpr hEfg
        have hEAn : E ≤ Dilation.An (Set.Icc 0 1) := by
          refine iSup_le fun t => ?_
          split_ifs
          · exact sup_le (varSpace_le_An hσ θ hc κ _ _ _) (varSpace_le_An hσ θ hc κ _ _ _)
          · exact bot_le
        obtain ⟨r, hr, hr0⟩ := ((hrow g hgAn hgc E hEAn).and self_mem_nhdsWithin).exists
        have hr0' : r ≠ 0 := hr0
        set s' := Function.update s a r with hs'
        have hagree : G.RowsAgree κ θ (rowParam G ρ β s') n := by
          refine rowsAgree_rowParam fun u hu => ?_
          have : u ≠ a := fun h => by rw [h] at hu; omega
          simp [hs', this]
        refine ⟨s', fun v => ?_, fun a' t ha't ha'i ha'n => ?_⟩
        · by_cases hva : v = a
          · subst hva; simpa [hs'] using hr0'
          · simpa [hs', hva] using hs0 v
        · by_cases ha' : a' = a
          · subst ha'
            have hE' : G.sepSpace σ (rowParam G ρ β s') c κ a' t
                = G.sepSpace σ θ c κ a' t := by
              unfold sepSpace
              rw [hagree.varSpace_eq hκ hσd _ t (le_of_eq han),
                hagree.varSpace_eq hκ hσd _ a' (le_of_eq han)]
            have hle : G.sepSpace σ θ c κ a' t ≤ E := by
              refine le_trans ?_ (le_iSup _ t)
              simp only [ha't, ↓reduceIte, le_refl]
            have hpre : ∀ ξ, G.pre σ (rowParam G ρ β s') (c ξ) a' = r * g ξ := by
              intro ξ
              rw [pre_rowParam]
              have e1 : s' a' = r := by simp [hs']
              rw [e1]
              congr 1
              simp only [hg, rowPre]
              congr 1
              refine Finset.sum_congr rfl fun b _ => ?_
              split_ifs with hb
              · rw [hagree.act_eq hκ σ _ (han ▸ hκ.2 b a' hb)]
              · rfl
            intro α hα y hy z hz hrel
            rw [hE'] at hα hy hz
            exact hr α (hle hα) y (hle hy) z (hle hz) fun ξ hξ => by
              rw [← hpre ξ]; exact hrel ξ hξ
          · have ha'n' : κ a' < n := by
              have : κ a' ≠ n := fun h => ha' (hκ.1 (h.trans han.symm))
              omega
            exact SepAt.of_rowsAgree hσd hκ (hagree.mono ha'n') (hs a' t ha't ha'i ha'n')
      · push Not at hex
        refine ⟨s, hs0, fun a t hat hai han => hs a t hat hai ?_⟩
        have := hex a hai
        omega
  obtain ⟨s, hs0, hs⟩ := P (Finset.univ.sup κ + 1)
  exact ⟨s, hs0, fun a t hat hai =>
    hs a t hat hai (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ a)))⟩

/-! ### The descent for variations vanishing at the outputs along the curve -/

/-- **The descent of Theorem `app-thm:kernel` (a) along a curve.** Let the constants and the
input coordinates be independent on the curve, let the weights on the edges out of hidden
neurons be nonzero, and let the separation conclusion `α = y = 0`, `z = 0` hold at every edge
out of a hidden neuron. If the variations of all outputs in the direction `η` vanish on the
curve, then `η = 0`. -/
theorem eq_zero_of_dpre_output_eq_zero {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) {θ : G.Param}
    {c : ℝ → G.Input → ℝ} {κ : V → ℕ} (hκ : G.IsTopNumbering κ) {I : Set ℝ}
    (hcurve : G.CurveIndep c I)
    (hw : ∀ a t, G.adj a t → ¬ G.IsInput a → weight θ a t ≠ 0)
    (hsep : ∀ a t, G.adj a t → ¬ G.IsInput a →
      G.SepAt σ θ c κ I (fun α y => ∀ ξ ∈ I, α ξ = 0 ∧ y ξ = 0) a t)
    {η : G.Param} (hout : ∀ o, G.IsOutput o → ∀ ξ ∈ I, G.dpre σ θ (c ξ) η o = 0) :
    η = 0 := by
  obtain ⟨ξ₀, hξ₀⟩ := hcurve.nonempty
  have A : ∀ t, ¬ G.IsInput t → ∀ ξ ∈ I, G.dpre σ θ (c ξ) η t = 0 := by
    intro t
    induction t using G.wf_flip.induction with
    | _ t ih =>
      intro ht ξ hξ
      by_cases hsuc : ∃ t', G.adj t t'
      · obtain ⟨t', htt'⟩ := hsuc
        have ht' : ¬ G.IsInput t' := G.not_isInput_of_adj htt'
        have h := (separate_dpre hσ hκ hcurve (hsep · t') η 0 (ih t' htt' ht')).2.2 t htt' ht
        exact (mul_eq_zero.mp (h ξ hξ).2).resolve_left (hw t t' htt' ht)
      · exact hout t (isOutput_of_not_isInput ht hsuc) ξ hξ
  have B : ∀ t, ¬ G.IsInput t → bias η t = 0 ∧ ∀ a, weight η a t = 0 := by
    intro t ht
    obtain ⟨h0, h1, h2⟩ := separate_dpre hσ hκ hcurve (hsep · t) η 0 (A t ht)
    refine ⟨h0, fun a => ?_⟩
    by_cases hat : G.adj a t
    · by_cases hai : G.IsInput a
      · exact h1 a hat hai
      · exact (h2 a hat hai ξ₀ hξ₀).1
    · exact weight_of_not_adj η hat
  refine ext_weight_bias (fun a v => ?_) (fun v => ?_)
  · rw [weight_zero]
    by_cases hav : G.adj a v
    · exact (B v (G.not_isInput_of_adj hav)).2 a
    · exact weight_of_not_adj η hav
  · rw [bias_zero]
    by_cases hb : G.biased v
    · obtain ⟨a, ha⟩ := G.biased_not_input v hb
      exact (B v (G.not_isInput_of_adj ha)).1
    · exact bias_of_not_biased η hb

end Blocks

end ConservationLaws
