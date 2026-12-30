/-
The paragraph "Descent" of the proof of Theorem `app-thm:kernel` (a), (b)
(sections/appendix/c-no-laws.tex, Section `app-sec:kernel`), on a network on a directed acyclic
graph whose inputs are restricted to a curve `ξ ↦ c(ξ)`, `ξ ∈ I`.

The separation conclusion of the paragraph "Separation" is a hypothesis here (`Graph.SepAt`):
for the hidden neuron `a` and the successor `t` of `a`, a relation
`α σ(u_a) + y σ'(u_a) + z = 0` on `I` with `α, y, z` in the space `sepSpace a t` (the functions
of the antecedents of `t` which come before `a`, and the space `V_a`) forces `z = 0` and a
condition `Q α y`. In case (a), `Q α y` is `α = y = 0`; in case (b), `σ = c e^{γ z}`, it is
`α + γ y = 0` (equation `app-eq:onescalar` with `(p, q, r) = (0, 1, γ)`).

* `Graph.separate`: one vertex `t`. A relation
  `b₀ + ∑_{a ∈ ant(t)} (β_a a_a + ω_a σ'(u_a) u̇_a) = 0` on `I` is taken apart: the
  antecedents of `t` are removed one after the other, the last one first, and at the end
  `b₀ + ∑_i β_i x_i = 0` on the curve gives `b₀ = 0` and `β_i = 0`.
* `Graph.kernel_eq_bot_of_sepAt`: case (a), `N(θ) = 0`.
* `Graph.kernel_le_span_zeta_of_sepAt`: case (b), `N(θ) ⊆ span{ζ_v(θ) : v hidden and biased}`.

The weights `w_{at}` on the edges out of hidden neurons are assumed to be nonzero. This is used
to pass from `w_{at} u̇_a = 0` (case (a)), respectively from `ẇ_{at} + γ w_{at} u̇_a = 0`
(case (b)), to a statement on `u̇_a`.
-/
import ConservationLaws.Kernel.Var

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Graph

open scoped Topology Classical
open Finset Filter

variable {V : Type*} [Fintype V] {G : Graph V}

variable (G) in
/-- The space of the separation step at the edge `a → t`: the space `varSpace t (κ a)` of the
antecedents of `t` which come before `a`, and the space `V_a ⊆ varSpace a (κ a)`. Neither
depends on the row of `a`. -/
noncomputable def sepSpace (σ : ℝ → ℝ) (θ : G.Param) (c : ℝ → G.Input → ℝ) (κ : V → ℕ)
    (a t : V) : Submodule ℝ (ℝ → ℝ) :=
  G.varSpace σ θ c κ t (κ a) ⊔ G.varSpace σ θ c κ a (κ a)

instance sepSpace_finite (σ : ℝ → ℝ) (θ : G.Param) (c : ℝ → G.Input → ℝ) (κ : V → ℕ)
    (a t : V) : Module.Finite ℝ (G.sepSpace σ θ c κ a t) := by
  unfold sepSpace
  infer_instance

variable (G) in
/-- **The separation conclusion** (paragraph "Separation", relation `app-eq:sep`) for the hidden
neuron `a` and its successor `t`: a relation `α σ(u_a) + y σ'(u_a) + z = 0` on `I` with
`α, y, z ∈ sepSpace a t` forces `z = 0` on `I` and `Q α y`. -/
def SepAt (σ : ℝ → ℝ) (θ : G.Param) (c : ℝ → G.Input → ℝ) (κ : V → ℕ) (I : Set ℝ)
    (Q : (ℝ → ℝ) → (ℝ → ℝ) → Prop) (a t : V) : Prop :=
  ∀ α ∈ G.sepSpace σ θ c κ a t, ∀ y ∈ G.sepSpace σ θ c κ a t, ∀ z ∈ G.sepSpace σ θ c κ a t,
    (∀ ξ ∈ I, α ξ * σ (G.pre σ θ (c ξ) a) + y ξ * deriv σ (G.pre σ θ (c ξ) a) + z ξ = 0) →
    (∀ ξ ∈ I, z ξ = 0) ∧ Q α y

variable (G) in
/-- The constants and the input coordinates are linearly independent along the curve on `I`. -/
def CurveIndep (c : ℝ → G.Input → ℝ) (I : Set ℝ) : Prop :=
  ∀ (b₀ : ℝ) (β : V → ℝ), (∀ ξ ∈ I, b₀ + ∑ a, β a * G.inputVal c a ξ = 0) →
    b₀ = 0 ∧ ∀ a, G.IsInput a → β a = 0

theorem CurveIndep.nonempty {c : ℝ → G.Input → ℝ} {I : Set ℝ} (h : G.CurveIndep c I) :
    I.Nonempty := by
  by_contra hI
  rw [Set.not_nonempty_iff_eq_empty] at hI
  exact one_ne_zero (h 1 0 (by simp [hI])).1

/-- The separation conclusion depends only on the rows of the vertices `u` with `κ u ≤ κ a`. -/
theorem SepAt.of_rowsAgree {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) {θ θ' : G.Param}
    {c : ℝ → G.Input → ℝ} {κ : V → ℕ} (hκ : G.IsTopNumbering κ) {I : Set ℝ}
    {Q : (ℝ → ℝ) → (ℝ → ℝ) → Prop} {a t : V} (h : G.RowsAgree κ θ θ' (κ a + 1))
    (hs : G.SepAt σ θ c κ I Q a t) : G.SepAt σ θ' c κ I Q a t := by
  have hE : G.sepSpace σ θ c κ a t = G.sepSpace σ θ' c κ a t := by
    unfold sepSpace
    rw [h.varSpace_eq hκ hσ c t (Nat.le_succ _), h.varSpace_eq hκ hσ c a (Nat.le_succ _)]
  have hp : ∀ ξ, G.pre σ θ (c ξ) a = G.pre σ θ' (c ξ) a :=
    fun ξ => h.pre_eq hκ σ (c ξ) (Nat.lt_succ_self _)
  intro α hα y hy z hz hrel
  rw [← hE] at hα hy hz
  exact hs α hα y hy z hz fun ξ hξ => by rw [hp ξ]; exact hrel ξ hξ

/-! ### The separation of the antecedents of one vertex -/

section Separate

variable {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) {θ : G.Param} {c : ℝ → G.Input → ℝ}
  {κ : V → ℕ} (hκ : G.IsTopNumbering κ) {I : Set ℝ} {Q : (ℝ → ℝ) → (ℝ → ℝ) → Prop}
  (hcurve : G.CurveIndep c I)
include hσ hκ hcurve

/-- **Separation of the antecedents of a vertex `t`** (paragraph "Descent"). Let the separation
conclusion hold for every hidden antecedent of `t`. A relation
`b₀ + ∑_{a ∈ ant(t)} (β_a a_a + ω_a σ'(u_a) u̇_a) = 0` on `I` gives `b₀ = 0`, `β_a = 0` for the
input antecedents, and `Q (β_a) (ω_a u̇_a)` for the hidden antecedents. -/
theorem separate {t : V} (hsep : ∀ a, G.adj a t → ¬ G.IsInput a → G.SepAt σ θ c κ I Q a t)
    (b₀ : ℝ) (β ω : V → ℝ) (η : G.Param)
    (hrel : ∀ ξ ∈ I, b₀ + ∑ a, (if G.adj a t then
      β a * G.act σ θ (c ξ) a + ω a * G.varAct σ θ c a η ξ else 0) = 0) :
    b₀ = 0 ∧ (∀ a, G.adj a t → G.IsInput a → β a = 0) ∧
      ∀ a, G.adj a t → ¬ G.IsInput a →
        Q (fun _ => β a) (fun ξ => ω a * G.dpre σ θ (c ξ) η a) := by
  set T : V → ℝ → ℝ := fun a ξ => β a * G.act σ θ (c ξ) a + ω a * G.varAct σ θ c a η ξ
    with hT
  set R : ℕ → ℝ → ℝ := fun m ξ =>
    b₀ + ∑ a, (if G.adj a t ∧ (G.IsInput a ∨ κ a < m) then T a ξ else 0) with hR
  -- the partial sums lie in `varSpace t m`
  have hTmem : ∀ a m, G.adj a t → (G.IsInput a ∨ κ a < m) → T a ∈ G.varSpace σ θ c κ t m := by
    intro a m hat ham
    have e : T a = β a • (fun ξ => G.act σ θ (c ξ) a) + ω a • G.varAct σ θ c a η := by
      funext ξ; simp [hT]
    rw [e]
    rcases ham with hai | hlt
    · have e1 : (fun ξ => G.act σ θ (c ξ) a) = G.inputVal c a :=
        funext fun ξ => act_eq_inputVal σ θ c hai ξ
      have e2 : G.varAct σ θ c a η = 0 := by
        funext ξ; simp [varAct_apply, hai]
      rw [e1, e2, smul_zero, add_zero]
      exact Submodule.smul_mem _ _ (inputVal_mem_varSpace σ θ c κ t m a)
    · exact Submodule.add_mem _ (Submodule.smul_mem _ _ (act_mem_varSpace σ θ c κ hat hlt))
        (Submodule.smul_mem _ _ (varAct_mem_varSpace σ θ c κ hat hlt η))
  have hRmem : ∀ m, R m ∈ G.varSpace σ θ c κ t m := by
    intro m
    have e : R m = (fun _ => b₀) + ∑ a, (if G.adj a t ∧ (G.IsInput a ∨ κ a < m) then T a
        else 0) := by
      funext ξ
      simp only [hR, Pi.add_apply, Finset.sum_apply]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs <;> rfl
    rw [e]
    refine Submodule.add_mem _ (const_mem_varSpace σ θ c κ t m b₀)
      (Submodule.sum_mem _ fun a _ => ?_)
    split_ifs with h
    · exact hTmem a m h.1 h.2
    · exact Submodule.zero_mem _
  -- the top partial sum is the given relation
  set N := Finset.univ.sup κ + 1 with hN
  have hκN : ∀ a, κ a < N := fun a => Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ a))
  have hRN : ∀ ξ ∈ I, R N ξ = 0 := by
    intro ξ hξ
    refine Eq.trans ?_ (hrel ξ hξ)
    simp only [hR]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    have : G.IsInput a ∨ κ a < N := Or.inr (hκN a)
    simp only [this, and_true]
    rfl
  -- removing the antecedents one after the other
  have claim : ∀ k m, m + k = N → (∀ ξ ∈ I, R m ξ = 0) ∧
      ∀ a, G.adj a t → ¬ G.IsInput a → m ≤ κ a →
        Q (fun _ => β a) (fun ξ => ω a * G.dpre σ θ (c ξ) η a) := by
    intro k
    induction k with
    | zero =>
      intro m hm
      simp only [add_zero] at hm
      subst hm
      exact ⟨hRN, fun a _ _ ha => absurd (hκN a) (not_lt.mpr ha)⟩
    | succ k ih =>
      intro m hm
      obtain ⟨ih1, ih2⟩ := ih (m + 1) (by omega)
      by_cases hex : ∃ a₀, G.adj a₀ t ∧ ¬ G.IsInput a₀ ∧ κ a₀ = m
      · obtain ⟨a₀, ha₀t, ha₀i, ha₀m⟩ := hex
        have hsplit : ∀ ξ, R (m + 1) ξ = R m ξ + T a₀ ξ := by
          intro ξ
          simp only [hR]
          rw [add_assoc]
          congr 1
          have e0 : T a₀ ξ = ∑ a, (if a = a₀ then T a ξ else 0) := by simp
          rw [e0, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ => ?_
          by_cases hA : a = a₀
          · subst hA
            simp [ha₀t, ha₀i, ha₀m]
          · have e : κ a < m + 1 ↔ κ a < m := by
              have : κ a ≠ m := fun h => hA (hκ.1 (h.trans ha₀m.symm))
              omega
            simp only [e, hA, ↓reduceIte, add_zero]
        have hα : (fun _ : ℝ => β a₀) ∈ G.sepSpace σ θ c κ a₀ t :=
          Submodule.mem_sup_left (const_mem_varSpace σ θ c κ t _ _)
        have hy : (fun ξ => ω a₀ * G.dpre σ θ (c ξ) η a₀) ∈ G.sepSpace σ θ c κ a₀ t :=
          Submodule.mem_sup_right (Submodule.smul_mem _ (ω a₀) (dpre_mem_varSpace hσ θ c hκ η a₀))
        have hz : R m ∈ G.sepSpace σ θ c κ a₀ t := by
          refine Submodule.mem_sup_left ?_
          rw [ha₀m]
          exact hRmem m
        obtain ⟨hz0, hQ⟩ := hsep a₀ ha₀t ha₀i _ hα _ hy _ hz (fun ξ hξ => by
          have h1 := ih1 ξ hξ
          rw [hsplit ξ] at h1
          simp only [hT, act_of_not_isInput σ θ (c ξ) ha₀i, varAct_apply, ha₀i, ↓reduceIte]
            at h1
          linear_combination h1)
        refine ⟨hz0, fun a hat hai ham => ?_⟩
        rcases Nat.eq_or_lt_of_le ham with h | h
        · have : a = a₀ := hκ.1 (h.symm.trans ha₀m.symm)
          subst this
          exact hQ
        · exact ih2 a hat hai h
      · push Not at hex
        refine ⟨fun ξ hξ => ?_, fun a hat hai ham => ?_⟩
        · refine Eq.trans ?_ (ih1 ξ hξ)
          simp only [hR]
          congr 1
          refine Finset.sum_congr rfl fun a _ => ?_
          by_cases hat : G.adj a t
          · by_cases hai : G.IsInput a
            · simp [hat, hai]
            · have e : κ a < m + 1 ↔ κ a < m := by
                have := hex a hat hai
                omega
              simp only [e]
          · simp [hat]
        · exact ih2 a hat hai (lt_of_le_of_ne ham (Ne.symm (hex a hat hai)))
  obtain ⟨h0, hQ⟩ := claim N 0 (by simp)
  -- the remaining input terms
  have hin : ∀ ξ ∈ I, b₀ + ∑ a, (if G.adj a t then β a else 0) * G.inputVal c a ξ = 0 := by
    intro ξ hξ
    refine Eq.trans ?_ (h0 ξ hξ)
    simp only [hR]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hai : G.IsInput a
    · by_cases hat : G.adj a t
      · simp [hat, hai, hT, act_eq_inputVal σ θ c hai, varAct_apply]
      · simp [hat]
    · simp [hai, inputVal]
  obtain ⟨hb, hβ⟩ := hcurve b₀ _ hin
  refine ⟨hb, fun a hat hai => ?_, fun a hat hai => hQ a hat hai (Nat.zero_le _)⟩
  have := hβ a hai
  simpa [hat] using this

/-- `Graph.separate` for a variation `η` with `u̇_t = C` on `I`:
`ḃ_t = C`, `ẇ_{it} = 0` for the input antecedents and `Q (ẇ_{at}) (w_{at} u̇_a)` for the
hidden antecedents. -/
theorem separate_dpre {t : V}
    (hsep : ∀ a, G.adj a t → ¬ G.IsInput a → G.SepAt σ θ c κ I Q a t) (η : G.Param) (C : ℝ)
    (hC : ∀ ξ ∈ I, G.dpre σ θ (c ξ) η t = C) :
    bias η t = C ∧ (∀ a, G.adj a t → G.IsInput a → weight η a t = 0) ∧
      ∀ a, G.adj a t → ¬ G.IsInput a →
        Q (fun _ => weight η a t) (fun ξ => weight θ a t * G.dpre σ θ (c ξ) η a) := by
  obtain ⟨h0, h1, h2⟩ := separate hσ hκ hcurve hsep (bias η t - C) (fun a => weight η a t)
    (fun a => weight θ a t) η (fun ξ hξ => by
      have h := hC ξ hξ
      rw [dpre_curve_eq hσ] at h
      linarith)
  exact ⟨by linarith, h1, h2⟩

end Separate

/-! ### Case (a): the kernel is zero -/

theorem dpre_output_eq_zero {σ : ℝ → ℝ} {θ η : G.Param} (hη : η ∈ (G.family σ ∅).kernel θ)
    {o : V} (ho : G.IsOutput o) (x : G.Input → ℝ) : G.dpre σ θ x η o = 0 := by
  rw [Family.mem_kernel_iff_fderiv] at hη
  exact hη x (fun _ _ => Set.notMem_empty _) ⟨o, ho⟩

theorem isOutput_of_not_isInput {v : V} (hv : ¬ G.IsInput v) (ht : ¬ ∃ t, G.adj v t) :
    G.IsOutput v := by
  refine ⟨?_, fun t h => ht ⟨t, h⟩⟩
  unfold IsInput at hv
  push Not at hv
  exact hv

/-- **Theorem `app-thm:kernel` (a), descent.** Let the inputs be restricted to a curve on which
the constants and the input coordinates are independent, let the weights on the edges out of
hidden neurons be nonzero, and let the separation conclusion `α = y = 0`, `z = 0` hold at every
edge out of a hidden neuron. Then `N(θ) = 0`. -/
theorem kernel_eq_bot_of_sepAt {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) {θ : G.Param}
    {c : ℝ → G.Input → ℝ} {κ : V → ℕ} (hκ : G.IsTopNumbering κ) {I : Set ℝ}
    (hcurve : G.CurveIndep c I)
    (hw : ∀ a t, G.adj a t → ¬ G.IsInput a → weight θ a t ≠ 0)
    (hsep : ∀ a t, G.adj a t → ¬ G.IsInput a →
      G.SepAt σ θ c κ I (fun α y => ∀ ξ ∈ I, α ξ = 0 ∧ y ξ = 0) a t) :
    (G.family σ ∅).kernel θ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro η hη
  obtain ⟨ξ₀, hξ₀⟩ := hcurve.nonempty
  -- all variations vanish on the curve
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
      · exact dpre_output_eq_zero hη (isOutput_of_not_isInput ht hsuc) _
  -- all rows vanish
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

/-! ### Case (b): the kernel is spanned by the vectors `ζ_v` -/

/-- **Theorem `app-thm:kernel` (b), descent.** Let the inputs be restricted to a curve on which
the constants and the input coordinates are independent, let the weights on the edges out of
hidden neurons be nonzero, and let the separation conclusion `α + γ y = 0`, `z = 0` hold at
every edge out of a hidden neuron. Then `N(θ)` is contained in the span of the vectors
`ζ_v(θ)` (with `(p, q, r) = (0, 1, γ)`) of the hidden neurons `v` which carry a bias. -/
theorem kernel_le_span_zeta_of_sepAt {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) {θ : G.Param}
    {c : ℝ → G.Input → ℝ} {κ : V → ℕ} (hκ : G.IsTopNumbering κ) {I : Set ℝ}
    (hcurve : G.CurveIndep c I) {γ : ℝ} (hγ : γ ≠ 0)
    (hw : ∀ a t, G.adj a t → ¬ G.IsInput a → weight θ a t ≠ 0)
    (hsep : ∀ a t, G.adj a t → ¬ G.IsInput a →
      G.SepAt σ θ c κ I (fun α y => ∀ ξ ∈ I, α ξ + γ * y ξ = 0) a t) :
    (G.family σ ∅).kernel θ ≤ Submodule.span ℝ
      (Set.range fun v : {v // G.IsHidden v ∧ G.biased v} => zeta 0 1 γ v.1 θ) := by
  intro η hη
  obtain ⟨ξ₀, hξ₀⟩ := hcurve.nonempty
  set C : V → ℝ := fun t => G.dpre σ θ (c ξ₀) η t with hCdef
  -- every variation is constant on the curve
  have A : ∀ t, ¬ G.IsInput t → ∀ ξ ∈ I, G.dpre σ θ (c ξ) η t = C t := by
    intro t
    induction t using G.wf_flip.induction with
    | _ t ih =>
      intro ht ξ hξ
      by_cases hsuc : ∃ t', G.adj t t'
      · obtain ⟨t', htt'⟩ := hsuc
        have ht' : ¬ G.IsInput t' := G.not_isInput_of_adj htt'
        have h := (separate_dpre hσ hκ hcurve (hsep · t') η (C t') (ih t' htt' ht')).2.2 t htt' ht
        have e1 := h ξ hξ
        have e2 := h ξ₀ hξ₀
        have hne : γ * weight θ t t' ≠ 0 := mul_ne_zero hγ (hw t t' htt' ht)
        have : γ * weight θ t t' * (G.dpre σ θ (c ξ) η t - C t) = 0 := by
          simp only [hCdef]
          linear_combination e1 - e2
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hne)
      · have ho := isOutput_of_not_isInput ht hsuc
        simp only [hCdef]
        rw [dpre_output_eq_zero hη ho, dpre_output_eq_zero hη ho]
  -- the rows
  have B : ∀ t, ¬ G.IsInput t → bias η t = C t ∧
      (∀ a, G.adj a t → G.IsInput a → weight η a t = 0) ∧
      ∀ a, G.adj a t → ¬ G.IsInput a → weight η a t + γ * (weight θ a t * C a) = 0 := by
    intro t ht
    obtain ⟨h0, h1, h2⟩ := separate_dpre hσ hκ hcurve (hsep · t) η (C t) (A t ht)
    exact ⟨h0, h1, fun a hat hai => h2 a hat hai ξ₀ hξ₀⟩
  have hCout : ∀ t, G.IsOutput t → C t = 0 := fun t ho => dpre_output_eq_zero hη ho _
  have hCunb : ∀ t, ¬ G.IsInput t → ¬ G.biased t → C t = 0 := by
    intro t ht hb
    rw [← (B t ht).1, bias_of_not_biased η hb]
  set d : V → ℝ := fun v => if G.IsHidden v ∧ G.biased v then C v else 0 with hd
  have hηeq : η = ∑ v, d v • zeta 0 1 γ v θ := by
    refine ext_weight_bias (fun a t => ?_) (fun t => ?_)
    · have e : weight (∑ v, d v • zeta 0 1 γ v θ) a t = d a * -(γ * weight θ a t) := by
        rw [weight_sum]
        simp only [weight_smul, weight_zeta, zero_mul, ite_self, zero_add, mul_ite, mul_zero]
        rw [Finset.sum_ite_eq]
        simp
      rw [e]
      by_cases hat : G.adj a t
      · have ht : ¬ G.IsInput t := G.not_isInput_of_adj hat
        by_cases hai : G.IsInput a
        · have hda : d a = 0 := by
            have hnh : ¬ (G.IsHidden a ∧ G.biased a) := by
              rintro ⟨⟨⟨b, hb⟩, _⟩, _⟩
              exact hai b hb
            simp only [hd, hnh, ↓reduceIte]
          rw [(B t ht).2.1 a hat hai, hda]
          ring
        · have h2 := (B t ht).2.2 a hat hai
          have hah : G.IsHidden a := G.isHidden_of_adj_of_not_isInput hat hai
          by_cases hab : G.biased a
          · have hda : d a = C a := by simp [hd, hah, hab]
            rw [hda]
            linear_combination h2
          · have hda : d a = 0 := by simp [hd, hab]
            rw [hda, hCunb a hai hab] at *
            linear_combination h2
      · rw [weight_of_not_adj η hat, weight_of_not_adj θ hat]
        ring
    · have e : bias (∑ v, d v • zeta 0 1 γ v θ) t = d t * (if G.biased t then 1 else 0) := by
        rw [bias_sum]
        simp only [bias_smul, bias_zeta, zero_mul, zero_add, mul_ite, mul_zero]
        rw [Finset.sum_ite_eq]
        simp
      rw [e]
      by_cases hb : G.biased t
      · obtain ⟨a, ha⟩ := G.biased_not_input t hb
        have ht : ¬ G.IsInput t := G.not_isInput_of_adj ha
        rw [(B t ht).1]
        by_cases hth : G.IsHidden t
        · simp [hd, hth, hb]
        · have hsuc : ¬ ∃ t', G.adj t t' := fun h => hth ⟨⟨a, ha⟩, h⟩
          rw [hCout t (isOutput_of_not_isInput ht hsuc)]
          simp [hd, hth]
      · simp [bias_of_not_biased η hb, hb]
  rw [hηeq]
  refine Submodule.sum_mem _ fun v _ => ?_
  by_cases hv : G.IsHidden v ∧ G.biased v
  · have : d v = C v := by simp [hd, hv]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨v, hv⟩, rfl⟩)
  · have : d v = 0 := by simp [hd, hv]
    rw [this, zero_smul]
    exact Submodule.zero_mem _

end Graph

end ConservationLaws
