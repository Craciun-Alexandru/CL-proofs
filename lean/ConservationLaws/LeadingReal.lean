/-
Leading parts for real weights: Lemma `dag-lem:leading` (sections/appendix/h-dag.tex, Section
`dag-sec:monomial`) in the generality of the paper, `ω ∈ ℝ^I`.

Paper: let `σ(z) = z^r`, no biases. For `ω ∈ ℝ^I` put `m(i) = ω_i` on the inputs,
`m(v) = r max_{a ∈ ant(v)} m(a)` on hidden neurons and `m(o) = max_{a ∈ ant(o)} m(a)`, and let
`G_ω` be the graph with the edges `a → v` for which `m(a)` is maximal among the antecedents of
`v`. Then the part of `f_θ(x)` of `ω`-weight `m(o)` is the function of `G_ω` with the weights of
`θ`, all other terms have smaller weight, and `𝔏(G) ⊇ 𝔏(G_ω)` (fields extended by zero).

`Leading.lean` proves this for natural weights, by the scaling `x_i ↦ t^{ω_i} x_i` and
polynomial interpolation in `t`. Here the weights are arbitrary real numbers (`m M : V → ℝ`,
same hypotheses `hle`, `hmax`, `hex`, `hm` as there), and the scaling is
`x_i ↦ exp (ω_i s) x_i` (`scaleExpW`):
* `leading_pre_real`: `s ↦ u_v(θ, exp(ω s) x)` is `u_v^{G'}(θ|_{G'}, x) exp (M v · s)` plus a
  combination of exponentials `exp (e s)` with `e < M v`, taken from a finite set of exponents
  which depends only on `v` (not on `θ`, `x`). This is the paper's statement "the part of
  `ω`-weight `m(o)` is the function of `G_ω`, all other terms have smaller weight": a monomial
  `x^α` of `u_v` becomes `x^α exp (⟨ω, α⟩ s)`.
* `exists_leadField_real`: the field of `G'` at `x`, extended by zero, is a fixed linear
  combination of the fields `X_{exp(ω j) x}`, `j = 0, …, n - 1`, of `G` (the leading coefficient
  of an exponential sum with finitely many known exponents is extracted by a Vandermonde system,
  `Real.HasExpLead.exists_extract`).
* `lieSpan_subExt_field_real`, `map_subExt_lieEval_le_real`: `𝔏(G_ω) ⊆ 𝔏(G)`.

The proof is the paper's: induction along the topological order. No positivity or integrality
of `ω` is needed; in particular `ω = (-1, …, -1)` (the part of lowest degree) is covered.
-/
import ConservationLaws.Leading
import ConservationLaws.ForMathlib.ExpLead

set_option linter.unusedSectionVars false

namespace ConservationLaws

open scoped RealInnerProductSpace Gradient Topology ContDiff Classical
open Set Module Real

namespace Graph

variable {V : Type*} [Fintype V] {G G' : Graph V}

section real

variable {r : ℕ} {m M : V → ℝ}

theorem isInput_iff_of_leading_real (hmax : ∀ a v, G'.adj a v ↔ G.adj a v ∧ m a = M v)
    (hex : ∀ v, (∃ a, G.adj a v) → ∃ a, G.adj a v ∧ m a = M v) (v : V) :
    G'.IsInput v ↔ G.IsInput v := by
  constructor
  · intro h a ha
    obtain ⟨b, hb, hbm⟩ := hex v ⟨a, ha⟩
    exact h b ((hmax b v).mpr ⟨hb, hbm⟩)
  · intro h a ha
    exact h a ((hmax a v).mp ha).1

/-- An output of `G` is an output of `G'`. -/
theorem isOutput_of_leading_real (hmax : ∀ a v, G'.adj a v ↔ G.adj a v ∧ m a = M v)
    (hex : ∀ v, (∃ a, G.adj a v) → ∃ a, G.adj a v ∧ m a = M v) {o : V} (ho : G.IsOutput o) :
    G'.IsOutput o := by
  obtain ⟨b, hb, hbm⟩ := hex o ho.1
  exact ⟨⟨b, (hmax b o).mpr ⟨hb, hbm⟩⟩, fun t ht => ho.2 t ((hmax o t).mp ht).1⟩

/-- The scaled input `(exp (m(i) s) x_i)_i`. -/
noncomputable def scaleExpW (m : V → ℝ) (s : ℝ) (x : G.Input → ℝ) : G.Input → ℝ :=
  fun i => Real.exp (m i.1 * s) * x i

/-- **Lemma `dag-lem:leading`, the forward pass, real weights.** For `σ(z) = z^r` without
biases, `s ↦ u_v(θ, (exp (m(i) s) x_i)_i)` is `exp (M v · s)` times the pre-activation `u_v` of
`G'` (the paper's `G_ω`) with the weights of `θ`, plus a linear combination of exponentials
`exp (e s)` with exponents `e < M v` from a finite set which depends only on `v`. -/
theorem leading_pre_real (hnb : ∀ v, ¬ G.biased v) (hnb' : ∀ v, ¬ G'.biased v)
    (hle : ∀ a v, G.adj a v → m a ≤ M v) (hmax : ∀ a v, G'.adj a v ↔ G.adj a v ∧ m a = M v)
    (hex : ∀ v, (∃ a, G.adj a v) → ∃ a, G.adj a v ∧ m a = M v)
    (hm : ∀ v, ¬ G.IsInput v → m v = r * M v) (v : V) :
    ∃ E : Finset ℝ, ∀ (θ : G.Param) (x : G.Input → ℝ), HasExpLead E (M v)
      (G'.pre (fun z => z ^ r) (subRestr θ) (leadIn (isInput_iff_of_leading_real hmax hex) x) v)
      (fun s => G.pre (fun z => z ^ r) θ (scaleExpW m s x) v) := by
  have hinp := isInput_iff_of_leading_real hmax hex
  induction v using G.acyclic.induction with
  | _ v ih =>
    have hact : ∀ a, G.adj a v → ∃ F : Finset ℝ, ∀ (θ : G.Param) (x : G.Input → ℝ),
        HasExpLead F (m a) (G'.act (fun z => z ^ r) (subRestr θ) (leadIn hinp x) a)
          (fun s => G.act (fun z => z ^ r) θ (scaleExpW m s x) a) := by
      intro a ha
      by_cases hin : G.IsInput a
      · refine ⟨∅, fun θ x => ?_⟩
        rw [act_of_isInput _ _ _ ((hinp a).mpr hin)]
        refine (HasExpLead.exp (m a) _).congr fun s => ?_
        rw [act_of_isInput _ _ _ hin]
        simp only [scaleExpW, leadIn]
        ring
      · obtain ⟨E, hE⟩ := ih a ha
        obtain ⟨F, hF⟩ := HasExpLead.pow E (M a) r
        refine ⟨F, fun θ x => ?_⟩
        have h := hF _ _ (hE θ x)
        rw [← hm a hin] at h
        rw [act_of_not_isInput _ _ _ (fun h => hin ((hinp a).mp h))]
        exact h.congr fun s => by rw [act_of_not_isInput _ _ _ hin]
    choose F hF using hact
    let Ea : V → Finset ℝ := fun a => if h : G.adj a v then
      (if m a = M v then F a h else insert (m a) (F a h)) else ∅
    refine ⟨Finset.univ.biUnion Ea, fun θ x => ?_⟩
    have hterm : ∀ a ∈ (Finset.univ : Finset V), HasExpLead (Ea a) (M v)
        (if G'.adj a v then weight (subRestr (G' := G') θ) a v *
          G'.act (fun z => z ^ r) (subRestr θ) (leadIn hinp x) a else 0)
        (fun s => if G.adj a v then
          weight θ a v * G.act (fun z => z ^ r) θ (scaleExpW m s x) a else 0) := by
      intro a _
      by_cases h : G.adj a v
      · by_cases hma : m a = M v
        · have h' : G'.adj a v := (hmax a v).mpr ⟨h, hma⟩
          have hE : Ea a = F a h := by simp only [Ea, dif_pos h, hma, ite_true]
          rw [hE, if_pos h', weight_subRestr, if_pos h']
          have := (hF a h θ x).const_mul (weight θ a v)
          rw [hma] at this
          exact this.congr fun s => by rw [if_pos h]
        · have h' : ¬ G'.adj a v := fun h' => hma ((hmax a v).mp h').2
          have hE : Ea a = insert (m a) (F a h) := by simp only [Ea, dif_pos h, hma, ite_false]
          rw [hE, if_neg h']
          have := ((hF a h θ x).const_mul (weight θ a v)).of_lt
            (lt_of_le_of_ne (hle a v h) hma)
          exact this.congr fun s => by rw [if_pos h]
      · have h' : ¬ G'.adj a v := fun h' => h ((hmax a v).mp h').1
        have hE : Ea a = ∅ := by simp only [Ea, dif_neg h]
        rw [hE, if_neg h']
        exact (HasExpLead.zero (M v)).congr fun s => by rw [if_neg h]
    have hs := HasExpLead.sum Finset.univ hterm
    rw [pre_eq_sum_ite, bias_of_not_biased _ (hnb' v), add_zero]
    exact hs.congr fun s => by rw [pre_eq_sum_ite, bias_of_not_biased _ (hnb v), add_zero]

/-- **Lemma `dag-lem:leading`, the fields, real weights.** The field of `G'` at the output `o`
and the input `x`, extended by zero, is a fixed linear combination (independent of `θ`) of the
fields `X_{exp(m j) x}`, `j = 0, …, n - 1`, of `G`. -/
theorem exists_leadField_real (hnb : ∀ v, ¬ G.biased v) (hnb' : ∀ v, ¬ G'.biased v)
    (hle : ∀ a v, G.adj a v → m a ≤ M v) (hmax : ∀ a v, G'.adj a v ↔ G.adj a v ∧ m a = M v)
    (hex : ∀ v, (∃ a, G.adj a v) → ∃ a, G.adj a v ∧ m a = M v)
    (hm : ∀ v, ¬ G.IsInput v → m v = r * M v) (o : G.Output) (x : G.Input → ℝ) :
    ∃ (n : ℕ) (c : Fin n → ℝ), ∀ θ : G.Param,
      ∑ j : Fin n, c j • (G.family (fun z => z ^ r) ∅).field θ (scaleExpW m (j : ℝ) x) o
        = subExt (G := G) ((G'.family (fun z => z ^ r) ∅).field (subRestr θ)
          (leadIn (isInput_iff_of_leading_real hmax hex) x)
          ⟨o.1, isOutput_of_leading_real hmax hex o.2⟩) := by
  have hsub : ∀ a v, G'.adj a v → G.adj a v := fun a v h => ((hmax a v).mp h).1
  have hσ : Differentiable ℝ (fun z : ℝ => z ^ r) := fun z => (differentiableAt_id.pow r)
  obtain ⟨E, hE⟩ := leading_pre_real hnb hnb' hle hmax hex hm o.1
  obtain ⟨n, c, hc⟩ := HasExpLead.exists_extract E (M o)
  refine ⟨n, c, fun θ => ?_⟩
  have e1 : ∀ j : Fin n,
      (G.family (fun z => z ^ r) ∅).field θ (scaleExpW m ((j : ℕ) : ℝ) x) o
        = ∇ (fun θ' => G.pre (fun z => z ^ r) θ' (scaleExpW m ((j : ℕ) : ℝ) x) o) θ :=
    fun _ => rfl
  simp only [e1]
  rw [← gradient_sum_mul Finset.univ _ _ θ (fun j _ => differentiableAt_pre' hσ θ _ _)]
  have e2 : (fun θ' => ∑ j : Fin n, c j *
      G.pre (fun z => z ^ r) θ' (scaleExpW m ((j : ℕ) : ℝ) x) o)
      = fun θ' => G'.pre (fun z => z ^ r) (subRestr θ')
          (leadIn (isInput_iff_of_leading_real hmax hex) x) o :=
    funext fun θ' => hc _ _ (hE θ' x)
  rw [e2]
  exact gradient_comp_subRestr hsub (differentiableAt_pre' hσ _ _ _)

/-- **Lemma `dag-lem:leading`, `𝔏(G_ω) ⊆ 𝔏(G)`, generators, real weights.** The fields of
`G'` at the output `o`, extended by zero, belong to the Lie algebra generated by the fields
of `G`. -/
theorem lieSpan_subExt_field_real (hnb : ∀ v, ¬ G.biased v) (hnb' : ∀ v, ¬ G'.biased v)
    (hle : ∀ a v, G.adj a v → m a ≤ M v) (hmax : ∀ a v, G'.adj a v ↔ G.adj a v ∧ m a = M v)
    (hex : ∀ v, (∃ a, G.adj a v) → ∃ a, G.adj a v ∧ m a = M v)
    (hm : ∀ v, ¬ G.IsInput v → m v = r * M v) (o : G.Output) (x' : G'.Input → ℝ) :
    LieSpan (G.family (fun z => z ^ r) ∅).gens (fun θ => subExt (G := G)
      ((G'.family (fun z => z ^ r) ∅).field (subRestr θ) x'
        ⟨o.1, isOutput_of_leading_real hmax hex o.2⟩)) := by
  have hinp := isInput_iff_of_leading_real hmax hex
  set x : G.Input → ℝ := fun i => x' ⟨i.1, (hinp i.1).mpr i.2⟩
  have hx : leadIn hinp x = x' := funext fun i => rfl
  obtain ⟨n, c, hc⟩ := exists_leadField_real hnb hnb' hle hmax hex hm o x
  have hfun : (fun θ => subExt (G := G) ((G'.family (fun z => z ^ r) ∅).field (subRestr θ) x'
        ⟨o.1, isOutput_of_leading_real hmax hex o.2⟩))
      = ∑ j : Fin n, c j • (G.family (fun z => z ^ r) ∅).gens (scaleExpW m (j : ℝ) x, o) := by
    funext θ
    rw [← hx, ← hc θ]
    simp [Finset.sum_apply, Family.gens]
  rw [hfun]
  rcases (Finset.univ : Finset (Fin n)).eq_empty_or_nonempty with h0 | hne
  · rw [h0, Finset.sum_empty]
    have := (LieSpan.gen (B := (G.family (fun z => z ^ r) ∅).gens) (x, o)).smul 0
    rwa [zero_smul] at this
  · exact LieSpan.sum _ hne fun j _ => (LieSpan.gen _).smul _

/-- **Lemma `dag-lem:leading`, `𝔏(G) ⊇ 𝔏(G_ω)`, real weights.** The evaluation at the
restricted parameter of the Lie algebra generated by the fields of `G'` at the output `o`,
extended by zero, is contained in the evaluation at `θ` of the Lie algebra of `G`. -/
theorem map_subExt_lieEval_le_real (hnb : ∀ v, ¬ G.biased v) (hnb' : ∀ v, ¬ G'.biased v)
    (hle : ∀ a v, G.adj a v → m a ≤ M v) (hmax : ∀ a v, G'.adj a v ↔ G.adj a v ∧ m a = M v)
    (hex : ∀ v, (∃ a, G.adj a v) → ∃ a, G.adj a v ∧ m a = M v)
    (hm : ∀ v, ¬ G.IsInput v → m v = r * M v) (o : G.Output) (θ : G.Param) :
    (lieEval (fun x' : G'.Input → ℝ => fun η => (G'.family (fun z => z ^ r) ∅).field η x'
        ⟨o.1, isOutput_of_leading_real hmax hex o.2⟩) (subRestr θ)).map
      (subExtL G G').toLinearMap ≤ lieEval (G.family (fun z => z ^ r) ∅).gens θ := by
  have hsub : ∀ a v, G'.adj a v → G.adj a v := fun a v h => ((hmax a v).mp h).1
  have hσ : AnalyticOnNhd ℝ (fun z : ℝ => z ^ r) univ := fun z _ => analyticAt_id.pow r
  set o' : G'.Output := ⟨o.1, isOutput_of_leading_real hmax hex o.2⟩
  set B' : (G'.Input → ℝ) → G'.Param → G'.Param :=
    fun x' η => (G'.family (fun z => z ^ r) ∅).field η x' o' with hB'
  set B : (G'.Input → ℝ) → G.Param → G.Param :=
    fun x' θ => subExtL G G' (B' x' (subRestrL G G' θ)) with hB
  have hsm' : ∀ k, ContDiff ℝ ∞ (B' k) := fun k => G'.contDiff_field hσ k o'
  have hsm : ∀ k, ContDiff ℝ ∞ (B k) := fun k =>
    (subExtL G G').contDiff.comp ((hsm' k).comp (subRestrL G G').contDiff)
  set c : G.Param := θ - subExt (subRestr (G' := G') θ) with hc
  have hrc : subRestr (G' := G') c = 0 := by
    have e2 := (subRestrL G G').map_sub θ (subExt (subRestr (G' := G') θ))
    simp only [subRestrL_apply] at e2
    rw [hc, e2, subRestr_subExt hsub hnb', sub_self]
  have h := map_lieEval_of_related (subExtL G G') c (B := B') (B' := B) hsm' hsm (fun k p => by
      simp only [hB, subExtL_apply, subRestrL_apply]
      have : subRestr (G' := G') (subExt p + c) = p := by
        have e := (subRestrL G G').map_add (subExt p) c
        simp only [subRestrL_apply] at e
        rw [e, hrc, subRestr_subExt hsub hnb', add_zero]
      rw [this]) (subRestr θ)
  rw [h]
  have hθ : subExtL G G' (subRestr θ) + c = θ := by
    rw [subExtL_apply, hc]; abel
  rw [hθ]
  exact lieEval_mono (fun k => lieSpan_subExt_field_real hnb hnb' hle hmax hex hm o k) θ

end real

end Graph

end ConservationLaws
