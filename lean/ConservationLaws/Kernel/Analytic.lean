/-
Theorem `app-thm:kernel` (a) (sections/appendix/c-no-laws.tex, Section `app-sec:kernel`): let
`σ` be real analytic on `ℝ` such that `1, σ, σ'` are linearly independent over the polynomials
(`Dilation.Indep3`). Then `N(θ) = 0` for generic `θ`, for every network on a directed acyclic
graph, with any set of biased vertices (in particular with and without biases).

The parameter is chosen as in the paragraph "Separation": the row of every vertex `v` is `s_v`
times the row `(1, …, 1)`, all biases are zero, and the scales `s_v` are chosen one after the
other along a topological numbering, each by Lemma `na-lem:sep` for one row
(`Dilation.sepRow_indep3`). The inputs are restricted to the moment curve
`ξ ↦ (ξ^{κ i + 1})_i`, `ξ ∈ [0, 1]`, on which the constants and the input coordinates are
independent; fewer inputs only make the kernel larger. By Lemma `app-s-lem:generic`
(`Graph.exists_analytic_kernel_eq_bot`) one parameter with `N(θ) = 0` suffices.

* `Graph.scaledParam`, `Graph.momentCurve`, `Graph.curveIndep_momentCurve`.
* `Graph.unitPre_not_const`: the pre-activations of the row `(1, …, 1)` are not constant on the
  curve (the fact quoted in the paragraph "The domain"); it follows from the separation
  conclusion at the antecedents.
* `Graph.exists_scaledParam_sepAt`: a parameter with nonzero weights at which the separation
  conclusion holds at every edge out of a hidden neuron, for any conclusion `Q` which a single
  row satisfies for all small scales `s ≠ 0`.
* `Graph.exists_kernel_eq_bot_of_indep3`, `Graph.kernel_eq_bot_generic_of_indep3`,
  `Graph.IsLaw.eq_of_indep3`.
-/
import ConservationLaws.Kernel.Descent

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Graph

open scoped Topology Classical
open Finset Filter Polynomial

variable {V : Type*} [Fintype V] {G : Graph V}

/-! ### The parameter and the curve -/

variable (G) in
/-- The parameter whose weights into `v` are all equal to `s v`, with all biases zero. -/
noncomputable def scaledParam (s : V → ℝ) : G.Param :=
  WithLp.toLp 2 fun i => match i with
    | Sum.inl e => s e.1.2
    | Sum.inr _ => 0

theorem weight_scaledParam (s : V → ℝ) (a v : V) :
    weight (G.scaledParam s) a v = if G.adj a v then s v else 0 := by
  unfold weight
  split_ifs <;> simp [scaledParam]

theorem bias_scaledParam (s : V → ℝ) (v : V) : bias (G.scaledParam s) v = 0 := by
  unfold bias
  split_ifs <;> simp [scaledParam]

variable (G) in
/-- The pre-activation of `v` for the row `(1, …, 1)` and zero bias, along the curve:
`∑_{a ∈ ant(v)} a_a`. -/
noncomputable def unitPre (σ : ℝ → ℝ) (θ : G.Param) (c : ℝ → G.Input → ℝ) (v : V) (ξ : ℝ) : ℝ :=
  ∑ a, if G.adj a v then G.act σ θ (c ξ) a else 0

theorem pre_scaledParam (σ : ℝ → ℝ) (s : V → ℝ) (c : ℝ → G.Input → ℝ) (v : V) (ξ : ℝ) :
    G.pre σ (G.scaledParam s) (c ξ) v = s v * G.unitPre σ (G.scaledParam s) c v ξ := by
  rw [pre_eq_sum_ite, bias_scaledParam, add_zero, unitPre, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [weight_scaledParam]
  split_ifs <;> simp

theorem rowsAgree_scaledParam {κ : V → ℕ} {s s' : V → ℝ} {m : ℕ}
    (h : ∀ u, κ u < m → s u = s' u) :
    G.RowsAgree κ (G.scaledParam s) (G.scaledParam s') m := by
  intro u hu
  refine ⟨fun a => ?_, by rw [bias_scaledParam, bias_scaledParam]⟩
  rw [weight_scaledParam, weight_scaledParam, h u hu]

variable (G) in
/-- The moment curve `ξ ↦ (ξ^{κ i + 1})_i` in input space. -/
def momentCurve (κ : V → ℕ) (ξ : ℝ) (i : G.Input) : ℝ := ξ ^ (κ i.1 + 1)

theorem analyticAt_momentCurve (κ : V → ℕ) (i : G.Input) (ξ₀ : ℝ) :
    AnalyticAt ℝ (fun ξ => G.momentCurve κ ξ i) ξ₀ :=
  analyticAt_id.pow _

/-- On the moment curve, the constants and the input coordinates are linearly independent. -/
theorem curveIndep_momentCurve {κ : V → ℕ} (hκ : Function.Injective κ) :
    G.CurveIndep (G.momentCurve κ) (Set.Icc 0 1) := by
  intro b₀ β h
  set β' : V → ℝ := fun a => if G.IsInput a then β a else 0 with hβ'
  set P : ℝ[X] := C b₀ + ∑ a, C (β' a) * X ^ (κ a + 1) with hP
  have heval : ∀ ξ, P.eval ξ = b₀ + ∑ a, β a * G.inputVal (G.momentCurve κ) a ξ := by
    intro ξ
    simp only [hP, eval_add, eval_C, eval_finsetSum, eval_mul, eval_pow, eval_X]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [hβ', inputVal, momentCurve]
    split_ifs <;> simp
  have hP0 : P = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot P
      (Set.Infinite.mono (fun ξ hξ => ?_) (Set.Icc_infinite (zero_lt_one' ℝ)))
    show P.IsRoot ξ
    rw [IsRoot, heval]
    exact h ξ hξ
  have hc : ∀ n, P.coeff n = (if n = 0 then b₀ else 0) + ∑ a, if n = κ a + 1 then β' a else 0 := by
    intro n
    simp only [hP, coeff_add, coeff_C, finsetSum_coeff, coeff_C_mul_X_pow]
  refine ⟨?_, fun a ha => ?_⟩
  · have := hc 0
    rw [hP0, coeff_zero] at this
    simpa using this.symm
  · have h1 := hc (κ a + 1)
    rw [hP0, coeff_zero, Finset.sum_eq_single a] at h1
    · simpa [hβ', ha] using h1.symm
    · intro b _ hb
      have : κ a + 1 ≠ κ b + 1 := fun e => hb (hκ (by omega))
      simp only [this, ↓reduceIte]
    · simp

/-! ### The pre-activations of the unit rows are not constant -/

/-- **The pre-activation of the row `(1, …, 1)` is not constant** (the fact quoted in the
paragraph "The domain" of the proof, for the scaled rows). If the separation conclusion holds
at the hidden antecedents of `v`, with a conclusion `Q` which fails for `α = 1, y = 0`, then
`∑_{a ∈ ant(v)} a_a` is not constant on the curve. -/
theorem unitPre_not_const {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) {θ : G.Param}
    {c : ℝ → G.Input → ℝ} {κ : V → ℕ} (hκ : G.IsTopNumbering κ) {I : Set ℝ}
    (hcurve : G.CurveIndep c I) {Q : (ℝ → ℝ) → (ℝ → ℝ) → Prop} (hQ1 : ¬ Q (fun _ => 1) 0)
    {v : V} (hv : ¬ G.IsInput v)
    (hsep : ∀ a, G.adj a v → ¬ G.IsInput a → G.SepAt σ θ c κ I Q a v) :
    ¬ ∃ C : ℝ, ∀ ξ ∈ I, G.unitPre σ θ c v ξ = C := by
  rintro ⟨C, hC⟩
  obtain ⟨h0, h1, h2⟩ := separate hσ hκ hcurve hsep (-C) (fun _ => 1) (fun _ => 0) 0
    (fun ξ hξ => by
      have h := hC ξ hξ
      simp only [unitPre] at h
      simp only [one_mul, zero_mul, add_zero]
      linarith)
  unfold IsInput at hv
  push Not at hv
  obtain ⟨a, ha⟩ := hv
  by_cases hai : G.IsInput a
  · exact one_ne_zero (h1 a ha hai)
  · have h := h2 a ha hai
    have e : (fun ξ => (0 : ℝ) * G.dpre σ θ (c ξ) 0 a) = 0 := by
      funext ξ; simp
    rw [e] at h
    exact hQ1 h

/-! ### The choice of the scales -/

variable (σ) in
/-- The single-row separation property of Lemma `na-lem:sep` on `[0, 1]`, with the conclusion
`z = 0` and `Q α y`: for a nonconstant analytic `g` and a finite-dimensional space `E` of
analytic functions, for all `s ≠ 0` near `0`, a relation `α σ(s g) + y σ'(s g) + z = 0` with
`α, y, z ∈ E` gives `z = 0` and `Q α y`. -/
def RowSep (Q : (ℝ → ℝ) → (ℝ → ℝ) → Prop) : Prop :=
  ∀ g : ℝ → ℝ, g ∈ Dilation.An (Set.Icc 0 1) → (¬ ∃ C : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, g x = C) →
    ∀ (E : Submodule ℝ (ℝ → ℝ)) [Module.Finite ℝ E], E ≤ Dilation.An (Set.Icc 0 1) →
      ∀ᶠ s in 𝓝[≠] (0 : ℝ), ∀ α ∈ E, ∀ y ∈ E, ∀ z ∈ E,
        (∀ x ∈ Set.Icc (0 : ℝ) 1, α x * σ (s * g x) + y x * deriv σ (s * g x) + z x = 0) →
        (∀ x ∈ Set.Icc (0 : ℝ) 1, z x = 0) ∧ Q α y

/-- **The choice of the rows** (paragraphs "Separation" and "Descent": "We choose the rows of
`θ` one after the other in the topological order"). There are scales `s_v ≠ 0` such that at
the parameter `scaledParam s` the separation conclusion `Q` holds at every edge out of a
hidden neuron, on the moment curve. -/
theorem exists_scaledParam_sepAt {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) {κ : V → ℕ}
    (hκ : G.IsTopNumbering κ) {Q : (ℝ → ℝ) → (ℝ → ℝ) → Prop} (hQ1 : ¬ Q (fun _ => 1) 0)
    (hrow : RowSep σ Q) :
    ∃ s : V → ℝ, (∀ v, s v ≠ 0) ∧ ∀ a t, G.adj a t → ¬ G.IsInput a →
      G.SepAt σ (G.scaledParam s) (G.momentCurve κ) κ (Set.Icc 0 1) Q a t := by
  have hσd : Differentiable ℝ σ := fun z => (hσ z (Set.mem_univ _)).differentiableAt
  have hcurve := curveIndep_momentCurve (G := G) hκ.1
  have hc := analyticAt_momentCurve (G := G) κ
  have P : ∀ n : ℕ, ∃ s : V → ℝ, (∀ v, s v ≠ 0) ∧ ∀ a t, G.adj a t → ¬ G.IsInput a →
      κ a < n → G.SepAt σ (G.scaledParam s) (G.momentCurve κ) κ (Set.Icc 0 1) Q a t := by
    intro n
    induction n with
    | zero => exact ⟨fun _ => 1, fun _ => one_ne_zero, fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ n ih =>
      obtain ⟨s, hs0, hs⟩ := ih
      by_cases hex : ∃ a, ¬ G.IsInput a ∧ κ a = n
      · obtain ⟨a, hai, han⟩ := hex
        set θ := G.scaledParam s with hθ
        set g := G.unitPre σ θ (G.momentCurve κ) a with hg
        have hgAn : g ∈ Dilation.An (Set.Icc 0 1) := by
          intro ξ _
          refine Finset.analyticAt_fun_sum _ fun b _ => ?_
          by_cases hb : G.adj b a
          · simp only [hb, ↓reduceIte]
            exact (analyticAt_curve_pre hσ θ hc b ξ).2
          · simp only [hb, ↓reduceIte]
            exact analyticAt_const
        have hgc : ¬ ∃ C : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, g x = C := by
          refine unitPre_not_const hσd hκ hcurve hQ1 hai fun b hb hbi => ?_
          exact hs b a hb hbi (han ▸ hκ.2 b a hb)
        set E : Submodule ℝ (ℝ → ℝ) :=
          ⨆ t : V, if G.adj a t then G.sepSpace σ θ (G.momentCurve κ) κ a t else ⊥ with hE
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
        have hagree : G.RowsAgree κ θ (G.scaledParam s') n := by
          refine rowsAgree_scaledParam fun u hu => ?_
          have : u ≠ a := fun h => by rw [h] at hu; omega
          simp [hs', this]
        refine ⟨s', fun v => ?_, fun a' t ha't ha'i ha'n => ?_⟩
        · by_cases hva : v = a
          · subst hva; simpa [hs'] using hr0'
          · simpa [hs', hva] using hs0 v
        · by_cases ha' : a' = a
          · subst ha'
            -- the new row
            have hE' : G.sepSpace σ (G.scaledParam s') (G.momentCurve κ) κ a' t
                = G.sepSpace σ θ (G.momentCurve κ) κ a' t := by
              unfold sepSpace
              rw [hagree.varSpace_eq hκ hσd _ t (le_of_eq han),
                hagree.varSpace_eq hκ hσd _ a' (le_of_eq han)]
            have hle : G.sepSpace σ θ (G.momentCurve κ) κ a' t ≤ E := by
              refine le_trans ?_ (le_iSup _ t)
              simp only [ha't, ↓reduceIte, le_refl]
            have hpre : ∀ ξ, G.pre σ (G.scaledParam s') (G.momentCurve κ ξ) a' = r * g ξ := by
              intro ξ
              rw [pre_scaledParam]
              have e1 : s' a' = r := by simp [hs']
              rw [e1]
              congr 1
              simp only [hg, unitPre]
              refine Finset.sum_congr rfl fun b _ => ?_
              split_ifs with hb
              · exact (hagree.act_eq hκ σ _ (han ▸ hκ.2 b a' hb)).symm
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

/-! ### Theorem `app-thm:kernel` (a) -/

/-- Lemma `na-lem:sep`, first case, in the form `RowSep`. -/
theorem rowSep_indep3 {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) (hind : Dilation.Indep3 σ) :
    RowSep σ (fun α y => ∀ ξ ∈ Set.Icc (0 : ℝ) 1, α ξ = 0 ∧ y ξ = 0) := by
  intro g hg hgc E _ hE
  filter_upwards [Dilation.sepRow_indep3 hσ hind zero_lt_one hg hgc E hE]
    with s hs α hα y hy z hz hrel
  have h := hs α hα y hy z hz hrel
  exact ⟨fun x hx => (h x hx).2.2, fun x hx => ⟨(h x hx).1, (h x hx).2.1⟩⟩

/-- **Theorem `app-thm:kernel` (a), one parameter.** Let `σ` be real analytic on `ℝ` such that
`1, σ, σ'` are linearly independent over the polynomials. On every directed acyclic graph,
with any set of biased vertices, there is a parameter (all biases zero, all weights nonzero)
at which the kernel `N(θ)` is zero. -/
theorem exists_kernel_eq_bot_of_indep3 {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ)
    (hind : Dilation.Indep3 σ) : ∃ θ : G.Param, (G.family σ ∅).kernel θ = ⊥ := by
  have hσd : Differentiable ℝ σ := fun z => (hσ z (Set.mem_univ _)).differentiableAt
  obtain ⟨κ, hκ⟩ := G.exists_isTopNumbering
  have hQ1 : ¬ (fun α y : ℝ → ℝ => ∀ ξ ∈ Set.Icc (0 : ℝ) 1, α ξ = 0 ∧ y ξ = 0)
      (fun _ => 1) 0 := fun h => one_ne_zero (h 0 ⟨le_rfl, zero_le_one⟩).1
  obtain ⟨s, hs0, hs⟩ := exists_scaledParam_sepAt hσ hκ hQ1 (rowSep_indep3 hσ hind)
  refine ⟨G.scaledParam s, kernel_eq_bot_of_sepAt hσd hκ (curveIndep_momentCurve hκ.1)
    (fun a t hat _ => ?_) hs⟩
  simp only [weight_scaledParam, hat, ↓reduceIte]
  exact hs0 t

/-- **Theorem `app-thm:kernel` (a).** Let `σ` be real analytic on `ℝ` such that `1, σ, σ'` are
linearly independent over the polynomials. On every directed acyclic graph, with any set of
biased vertices (in particular with and without biases), `N(θ) = 0` for generic `θ`: there is
a real-analytic function `g ≢ 0` on the parameter space with `N(θ) = 0` wherever
`g(θ) ≠ 0`. -/
theorem kernel_eq_bot_generic_of_indep3 {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ)
    (hind : Dilation.Indep3 σ) :
    ∃ g : G.Param → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 → (G.family σ ∅).kernel θ = ⊥ := by
  obtain ⟨θ₀, h0⟩ := exists_kernel_eq_bot_of_indep3 (G := G) hσ hind
  obtain ⟨g, hg, hg0, hgk⟩ := G.exists_analytic_kernel_eq_bot hσ h0
  exact ⟨g, hg, ⟨θ₀, hg0⟩, hgk⟩

/-- **No conservation laws** (the sentence after Theorem `app-thm:kernel`): under the hypotheses
of (a), every conservation law on a connected open set is constant. -/
theorem IsLaw.eq_of_indep3 {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ)
    (hind : Dilation.Indep3 σ) {U : Set G.Param} {H : G.Param → ℝ}
    (hH : (G.family σ ∅).IsLaw U H) (hconn : IsPreconnected U) {θ θ' : G.Param} (hθ : θ ∈ U)
    (hθ' : θ' ∈ U) : H θ = H θ' := by
  obtain ⟨θ₀, h0⟩ := exists_kernel_eq_bot_of_indep3 (G := G) hσ hind
  exact IsLaw.eq_of_kernel_eq_bot_of_analytic hσ h0 hH hconn hθ hθ'

end Graph

end ConservationLaws
