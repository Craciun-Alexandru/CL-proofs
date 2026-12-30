/-
The paragraphs "Separation" and "Descent" of the proof of Theorem `app-thm:kernel` (c)
(sections/appendix/c-no-laws.tex, Section `app-sec:kernel`), for an activation which is only
differentiable (analytic) off a set `K` of kinks, on a network on a directed acyclic graph
whose inputs are restricted to a curve `ξ ↦ c(ξ)` all of whose points are admissible.

In case (c), `σ = c_± |z - z₀|^r`, the separation conclusion is `z = 0` and equation
`app-eq:onescalar` with `(p, q, r) = (1, -z₀, r)`: `ẇ (u_a - z₀) + r y = 0`. It refers to the
pre-activation `u_a` of the neuron, so it is stated here for constant coefficients `α = ẇ`,
which is the only case used in the descent (`Graph.SepAtPow`).

* The formulas of `Kernel/Var.lean` at admissible inputs: `Graph.dpre_curve_eq_of_admissible`,
  `Graph.dpre_mem_varSpace_of_admissible`, `Graph.RowsAgree.varSpace_eq_of_admissible`, and
  the analyticity of the spaces `varSpace` on the curve
  (`Graph.varSpace_le_An_of_admissible`).
* `Graph.separate_pow`: the separation of the antecedents of one vertex.
* `Graph.kernel_le_span_zeta_of_sepAtPow`: the descent,
  `N(θ) ⊆ span{ζ_v(θ) : v hidden}`, with `(p, q, r) = (1, -z₀, r)`.

The weights on the edges out of hidden neurons are assumed to be nonzero, and the hidden
pre-activations are assumed to avoid `z₀` on the curve.
-/
import ConservationLaws.Kernel.Descent

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Graph

open scoped Topology Classical
open Finset Filter

variable {V : Type*} [Fintype V] {G : Graph V}

/-! ### The formulas of `Kernel/Var.lean` at admissible inputs -/

section Admissible

variable {σ : ℝ → ℝ} {K : Set ℝ} (hK : ∀ z, z ∉ K → DifferentiableAt ℝ σ z)
  {c : ℝ → G.Input → ℝ}
include hK

/-- The formula `u̇_t = ḃ_t + ∑_a (ẇ_{at} a_a + w_{at} σ'(u_a) u̇_a)` at an admissible point of
the curve. -/
theorem dpre_curve_eq_of_admissible {θ : G.Param} {ξ : ℝ} (hx : c ξ ∈ G.admissible σ K θ)
    (η : G.Param) (t : V) :
    G.dpre σ θ (c ξ) η t = bias η t + ∑ a, (if G.adj a t then
      weight η a t * G.act σ θ (c ξ) a + weight θ a t * G.varAct σ θ c a η ξ else 0) := by
  rw [dpre_eq_of_admissible hK hx t η, add_comm]
  rfl

/-- `u̇_v ∈ varSpace v (κ v)` if all points of the curve are admissible. -/
theorem dpre_mem_varSpace_of_admissible {θ : G.Param} (hadm : ∀ ξ, c ξ ∈ G.admissible σ K θ)
    {κ : V → ℕ} (hκ : G.IsTopNumbering κ) (η : G.Param) (v : V) :
    (fun ξ => G.dpre σ θ (c ξ) η v) ∈ G.varSpace σ θ c κ v (κ v) := by
  have e : (fun ξ => G.dpre σ θ (c ξ) η v) = (fun _ => bias η v) + ∑ a, (if G.adj a v then
      weight η a v • (fun ξ => G.act σ θ (c ξ) a) + weight θ a v • G.varAct σ θ c a η
      else 0) := by
    funext ξ
    rw [dpre_curve_eq_of_admissible hK (hadm ξ)]
    simp only [Pi.add_apply, Finset.sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> simp
  rw [e]
  refine Submodule.add_mem _ (const_mem_varSpace σ θ c κ v _ _) (Submodule.sum_mem _ fun a _ => ?_)
  split_ifs with ha
  · exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (act_mem_varSpace σ θ c κ ha (hκ.2 a v ha)))
      (Submodule.smul_mem _ _ (varAct_mem_varSpace σ θ c κ ha (hκ.2 a v ha) η))
  · exact Submodule.zero_mem _

variable {κ : V → ℕ} {θ θ' : G.Param} {m : ℕ}

theorem RowsAgree.dpre_eq_of_admissible (hκ : G.IsTopNumbering κ) (h : G.RowsAgree κ θ θ' m)
    {x : G.Input → ℝ} (hx : x ∈ G.admissible σ K θ) (hx' : x ∈ G.admissible σ K θ')
    (η : G.Param) (v : V) (hv : κ v < m) :
    G.dpre σ θ x η v = G.dpre σ θ' x η v := by
  induction v using G.acyclic.induction with
  | _ v ih =>
    rw [ConservationLaws.Graph.dpre_eq_of_admissible hK hx v η,
      ConservationLaws.Graph.dpre_eq_of_admissible hK hx' v η]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : G.adj a v
    · have hav : κ a < m := lt_trans (hκ.2 a v ha) hv
      rw [h.act_eq hκ σ x hav, (h v hv).1 a, h.pre_eq hκ σ x hav, ih a ha hav]
    · simp only [ha, ↓reduceIte]

theorem RowsAgree.varAct_eq_of_admissible (hκ : G.IsTopNumbering κ) (h : G.RowsAgree κ θ θ' m)
    (hadm : ∀ ξ, c ξ ∈ G.admissible σ K θ) (hadm' : ∀ ξ, c ξ ∈ G.admissible σ K θ') {a : V}
    (ha : κ a < m) : G.varAct σ θ c a = G.varAct σ θ' c a := by
  ext η ξ
  rw [varAct_apply, varAct_apply, h.pre_eq hκ σ _ ha,
    h.dpre_eq_of_admissible hK hκ (hadm ξ) (hadm' ξ) η a ha]

theorem RowsAgree.varSpace_eq_of_admissible (hκ : G.IsTopNumbering κ)
    (h : G.RowsAgree κ θ θ' m) (hadm : ∀ ξ, c ξ ∈ G.admissible σ K θ)
    (hadm' : ∀ ξ, c ξ ∈ G.admissible σ K θ') (t : V) {m' : ℕ} (hm : m' ≤ m) :
    G.varSpace σ θ c κ t m' = G.varSpace σ θ' c κ t m' := by
  unfold varSpace
  congr 1
  refine iSup_congr fun a => ?_
  split_ifs with ha
  · have ham : κ a < m := lt_of_lt_of_le ha.2 hm
    rw [h.varAct_eq_of_admissible hK hκ hadm hadm' ham]
    congr 3
    funext ξ
    exact h.act_eq hκ σ _ ham
  · rfl

theorem RowsAgree.sepSpace_eq_of_admissible (hκ : G.IsTopNumbering κ) {a t : V}
    (h : G.RowsAgree κ θ θ' (κ a)) (hadm : ∀ ξ, c ξ ∈ G.admissible σ K θ)
    (hadm' : ∀ ξ, c ξ ∈ G.admissible σ K θ') :
    G.sepSpace σ θ c κ a t = G.sepSpace σ θ' c κ a t := by
  unfold sepSpace
  rw [h.varSpace_eq_of_admissible hK hκ hadm hadm' t le_rfl,
    h.varSpace_eq_of_admissible hK hκ hadm hadm' a le_rfl]

end Admissible

/-! ### Analyticity on the curve -/

section Analytic

theorem analyticAt_inputVal_of_analyticAt {c : ℝ → G.Input → ℝ}
    (hc : ∀ i ξ, AnalyticAt ℝ (fun ξ => c ξ i) ξ) (a : V) (ξ₀ : ℝ) :
    AnalyticAt ℝ (G.inputVal c a) ξ₀ := by
  unfold inputVal
  split_ifs with h
  · exact hc _ ξ₀
  · exact analyticAt_const

variable {σ : ℝ → ℝ} {K : Set ℝ} (hK : ∀ z, z ∉ K → AnalyticAt ℝ σ z) {θ : G.Param}
  {c : ℝ → G.Input → ℝ} (hc : ∀ i ξ, AnalyticAt ℝ (fun ξ => c ξ i) ξ)
  (hadm : ∀ ξ, c ξ ∈ G.admissible σ K θ)
include hK hc hadm

theorem analyticAt_curve_pre_of_admissible (v : V) (ξ₀ : ℝ) :
    AnalyticAt ℝ (fun ξ => G.pre σ θ (c ξ) v) ξ₀ ∧
      (G.IsInput v ∨ G.IsHidden v → AnalyticAt ℝ (fun ξ => G.act σ θ (c ξ) v) ξ₀) := by
  induction v using G.acyclic.induction with
  | _ v ih =>
    have hpre : AnalyticAt ℝ (fun ξ => G.pre σ θ (c ξ) v) ξ₀ := by
      have e : (fun ξ => G.pre σ θ (c ξ) v) = fun ξ =>
          (∑ a, if G.adj a v then weight θ a v * G.act σ θ (c ξ) a else 0) + bias θ v :=
        funext fun ξ => pre_eq_sum_ite σ θ (c ξ) v
      rw [e]
      refine AnalyticAt.add ?_ analyticAt_const
      refine Finset.analyticAt_fun_sum _ fun a _ => ?_
      by_cases ha : G.adj a v
      · simp only [ha, ↓reduceIte]
        refine analyticAt_const.mul ((ih a ha).2 ?_)
        by_cases hai : G.IsInput a
        · exact Or.inl hai
        · exact Or.inr (G.isHidden_of_adj_of_not_isInput ha hai)
      · simp only [ha, ↓reduceIte]
        exact analyticAt_const
    refine ⟨hpre, fun hv => ?_⟩
    by_cases hvi : G.IsInput v
    · have e : (fun ξ => G.act σ θ (c ξ) v) = G.inputVal c v :=
        funext fun ξ => act_eq_inputVal σ θ c hvi ξ
      rw [e]
      exact analyticAt_inputVal_of_analyticAt hc v ξ₀
    · have hvh : G.IsHidden v := hv.resolve_left hvi
      have e : (fun ξ => G.act σ θ (c ξ) v) = fun ξ => σ (G.pre σ θ (c ξ) v) :=
        funext fun ξ => act_of_not_isInput σ θ (c ξ) hvi
      rw [e]
      exact AnalyticAt.comp (g := σ) (hK _ (hadm ξ₀ v hvh)) hpre

theorem analyticAt_curve_dpre_of_admissible (η : G.Param) (v : V) (ξ₀ : ℝ) :
    AnalyticAt ℝ (fun ξ => G.dpre σ θ (c ξ) η v) ξ₀ := by
  have hKd : ∀ z, z ∉ K → DifferentiableAt ℝ σ z := fun z hz => (hK z hz).differentiableAt
  induction v using G.acyclic.induction with
  | _ v ih =>
    have e : (fun ξ => G.dpre σ θ (c ξ) η v) = fun ξ =>
        ∑ a, (if G.adj a v then weight η a v * G.act σ θ (c ξ) a + weight θ a v *
          (if G.IsInput a then 0 else deriv σ (G.pre σ θ (c ξ) a) * G.dpre σ θ (c ξ) η a)
          else 0) + bias η v :=
      funext fun ξ => dpre_eq_of_admissible hKd (hadm ξ) v η
    rw [e]
    refine AnalyticAt.add ?_ analyticAt_const
    refine Finset.analyticAt_fun_sum _ fun a _ => ?_
    by_cases ha : G.adj a v
    · simp only [ha, ↓reduceIte]
      by_cases hai : G.IsInput a
      · simp only [hai, ↓reduceIte, mul_zero, add_zero]
        exact analyticAt_const.mul
          ((analyticAt_curve_pre_of_admissible hK hc hadm a ξ₀).2 (Or.inl hai))
      · simp only [hai, ↓reduceIte]
        have hah := G.isHidden_of_adj_of_not_isInput ha hai
        refine (analyticAt_const.mul
          ((analyticAt_curve_pre_of_admissible hK hc hadm a ξ₀).2 (Or.inr hah))).add
          (analyticAt_const.mul ?_)
        exact (AnalyticAt.comp (g := deriv σ) (f := fun ξ => G.pre σ θ (c ξ) a) (hK _ (hadm ξ₀ a hah)).deriv
          (analyticAt_curve_pre_of_admissible hK hc hadm a ξ₀).1).mul (ih a ha)
    · simp only [ha, ↓reduceIte]
      exact analyticAt_const

theorem analyticAt_varAct_of_admissible {a : V} (ha : G.IsInput a ∨ G.IsHidden a)
    (η : G.Param) (ξ₀ : ℝ) : AnalyticAt ℝ (G.varAct σ θ c a η) ξ₀ := by
  have e : G.varAct σ θ c a η = fun ξ => if G.IsInput a then 0
      else deriv σ (G.pre σ θ (c ξ) a) * G.dpre σ θ (c ξ) η a := rfl
  rw [e]
  by_cases hai : G.IsInput a
  · simp only [hai, ↓reduceIte]
    exact analyticAt_const
  · simp only [hai, ↓reduceIte]
    have hah := ha.resolve_left hai
    exact (AnalyticAt.comp (g := deriv σ) (f := fun ξ => G.pre σ θ (c ξ) a) (hK _ (hadm ξ₀ a hah)).deriv
      (analyticAt_curve_pre_of_admissible hK hc hadm a ξ₀).1).mul
      (analyticAt_curve_dpre_of_admissible hK hc hadm η a ξ₀)

/-- The spaces `varSpace` consist of functions which are analytic on `ℝ`, if all points of the
curve are admissible. -/
theorem varSpace_le_An_of_admissible (κ : V → ℕ) (t : V) (m : ℕ) (S : Set ℝ) :
    G.varSpace σ θ c κ t m ≤ Dilation.An S := by
  refine sup_le ?_ (iSup_le fun a => ?_)
  · refine Submodule.span_le.mpr ?_
    rintro f (rfl | ⟨a, rfl⟩)
    · exact fun ξ _ => analyticAt_const
    · exact fun ξ _ => analyticAt_inputVal_of_analyticAt hc a ξ
  · split_ifs with hat
    · have ha : G.IsInput a ∨ G.IsHidden a := by
        by_cases hai : G.IsInput a
        · exact Or.inl hai
        · exact Or.inr (G.isHidden_of_adj_of_not_isInput hat.1 hai)
      refine sup_le ?_ ?_
      · refine Submodule.span_le.mpr ?_
        rintro f rfl
        exact fun ξ _ => (analyticAt_curve_pre_of_admissible hK hc hadm a ξ).2 ha
      · rintro f ⟨η, rfl⟩
        exact fun ξ _ => analyticAt_varAct_of_admissible hK hc hadm ha η ξ
    · exact bot_le

theorem sepSpace_le_An_of_admissible (κ : V → ℕ) (a t : V) (S : Set ℝ) :
    G.sepSpace σ θ c κ a t ≤ Dilation.An S :=
  sup_le (varSpace_le_An_of_admissible hK hc hadm κ t _ S)
    (varSpace_le_An_of_admissible hK hc hadm κ a _ S)

end Analytic

/-! ### The separation conclusion of case (c) -/

variable (G) in
/-- **The separation conclusion of case (c)** (paragraph "Separation", relations `app-eq:sep`
and `app-eq:onescalar` with `(p, q, r) = (1, -z₀, r)`) for the hidden neuron `a` and its
successor `t`: a relation `ẇ σ(u_a) + y σ'(u_a) + z = 0` on `I` with a number `ẇ` and
`y, z ∈ sepSpace a t` forces `z = 0` and `ẇ (u_a - z₀) + r y = 0` on `I`. -/
def SepAtPow (σ : ℝ → ℝ) (θ : G.Param) (c : ℝ → G.Input → ℝ) (κ : V → ℕ) (I : Set ℝ)
    (z0 r : ℝ) (a t : V) : Prop :=
  ∀ β : ℝ, ∀ y ∈ G.sepSpace σ θ c κ a t, ∀ z ∈ G.sepSpace σ θ c κ a t,
    (∀ ξ ∈ I, β * σ (G.pre σ θ (c ξ) a) + y ξ * deriv σ (G.pre σ θ (c ξ) a) + z ξ = 0) →
    (∀ ξ ∈ I, z ξ = 0) ∧ ∀ ξ ∈ I, β * (G.pre σ θ (c ξ) a - z0) + r * y ξ = 0

/-- The separation conclusion depends only on the rows of the vertices `u` with
`κ u ≤ κ a`. -/
theorem SepAtPow.of_rowsAgree {σ : ℝ → ℝ} {K : Set ℝ}
    (hK : ∀ z, z ∉ K → DifferentiableAt ℝ σ z) {θ θ' : G.Param} {c : ℝ → G.Input → ℝ}
    {κ : V → ℕ} (hκ : G.IsTopNumbering κ) {I : Set ℝ} {z0 r : ℝ} {a t : V}
    (h : G.RowsAgree κ θ θ' (κ a + 1)) (hadm : ∀ ξ, c ξ ∈ G.admissible σ K θ)
    (hadm' : ∀ ξ, c ξ ∈ G.admissible σ K θ') (hs : G.SepAtPow σ θ c κ I z0 r a t) :
    G.SepAtPow σ θ' c κ I z0 r a t := by
  have hE := (h.mono (Nat.le_succ _)).sepSpace_eq_of_admissible hK hκ (t := t) hadm hadm'
  have hp : ∀ ξ, G.pre σ θ (c ξ) a = G.pre σ θ' (c ξ) a :=
    fun ξ => h.pre_eq hκ σ (c ξ) (Nat.lt_succ_self _)
  intro β y hy z hz hrel
  rw [← hE] at hy hz
  obtain ⟨h1, h2⟩ := hs β y hy z hz fun ξ hξ => by rw [hp ξ]; exact hrel ξ hξ
  exact ⟨h1, fun ξ hξ => by rw [← hp ξ]; exact h2 ξ hξ⟩

/-! ### The separation of the antecedents of one vertex -/

section Separate

variable {σ : ℝ → ℝ} {K : Set ℝ} (hK : ∀ z, z ∉ K → DifferentiableAt ℝ σ z) {θ : G.Param}
  {c : ℝ → G.Input → ℝ} (hadm : ∀ ξ, c ξ ∈ G.admissible σ K θ) {κ : V → ℕ}
  (hκ : G.IsTopNumbering κ) {I : Set ℝ} (hcurve : G.CurveIndep c I) {z0 r : ℝ}
include hK hadm hκ hcurve

/-- **Separation of the antecedents of a vertex `t`, case (c)** (paragraph "Descent"). Let the
separation conclusion hold for every hidden antecedent of `t`. A relation
`b₀ + ∑_{a ∈ ant(t)} (β_a a_a + ω_a σ'(u_a) u̇_a) = 0` on `I` gives `b₀ = 0`, `β_a = 0` for the
input antecedents, and `β_a (u_a - z₀) + r ω_a u̇_a = 0` on `I` for the hidden antecedents. -/
theorem separate_pow {t : V}
    (hsep : ∀ a, G.adj a t → ¬ G.IsInput a → G.SepAtPow σ θ c κ I z0 r a t)
    (b₀ : ℝ) (β ω : V → ℝ) (η : G.Param)
    (hrel : ∀ ξ ∈ I, b₀ + ∑ a, (if G.adj a t then
      β a * G.act σ θ (c ξ) a + ω a * G.varAct σ θ c a η ξ else 0) = 0) :
    b₀ = 0 ∧ (∀ a, G.adj a t → G.IsInput a → β a = 0) ∧
      ∀ a, G.adj a t → ¬ G.IsInput a → ∀ ξ ∈ I,
        β a * (G.pre σ θ (c ξ) a - z0) + r * (ω a * G.dpre σ θ (c ξ) η a) = 0 := by
  set T : V → ℝ → ℝ := fun a ξ => β a * G.act σ θ (c ξ) a + ω a * G.varAct σ θ c a η ξ
    with hT
  set R : ℕ → ℝ → ℝ := fun m ξ =>
    b₀ + ∑ a, (if G.adj a t ∧ (G.IsInput a ∨ κ a < m) then T a ξ else 0) with hR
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
  have claim : ∀ k m, m + k = N → (∀ ξ ∈ I, R m ξ = 0) ∧
      ∀ a, G.adj a t → ¬ G.IsInput a → m ≤ κ a → ∀ ξ ∈ I,
        β a * (G.pre σ θ (c ξ) a - z0) + r * (ω a * G.dpre σ θ (c ξ) η a) = 0 := by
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
        have hy : (fun ξ => ω a₀ * G.dpre σ θ (c ξ) η a₀) ∈ G.sepSpace σ θ c κ a₀ t :=
          Submodule.mem_sup_right (Submodule.smul_mem _ (ω a₀)
            (dpre_mem_varSpace_of_admissible hK hadm hκ η a₀))
        have hz : R m ∈ G.sepSpace σ θ c κ a₀ t := by
          refine Submodule.mem_sup_left ?_
          rw [ha₀m]
          exact hRmem m
        obtain ⟨hz0, hQ⟩ := hsep a₀ ha₀t ha₀i (β a₀) _ hy _ hz (fun ξ hξ => by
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

/-- `Graph.separate_pow` for a variation `η` with `u̇_t = s (u_t - z₀)` on `I`:
`ḃ_t = s (b_t - z₀)`, `ẇ_{it} = s w_{it}` for the input antecedents, and
`(ẇ_{at} - s w_{at}) (u_a - z₀) + r w_{at} u̇_a = 0` on `I` for the hidden antecedents. -/
theorem separate_pow_dpre {t : V}
    (hsep : ∀ a, G.adj a t → ¬ G.IsInput a → G.SepAtPow σ θ c κ I z0 r a t) (η : G.Param)
    (s : ℝ) (hs : ∀ ξ ∈ I, G.dpre σ θ (c ξ) η t = s * (G.pre σ θ (c ξ) t - z0)) :
    bias η t - s * (bias θ t - z0) = 0 ∧
      (∀ a, G.adj a t → G.IsInput a → weight η a t - s * weight θ a t = 0) ∧
      ∀ a, G.adj a t → ¬ G.IsInput a → ∀ ξ ∈ I,
        (weight η a t - s * weight θ a t) * (G.pre σ θ (c ξ) a - z0)
          + r * (weight θ a t * G.dpre σ θ (c ξ) η a) = 0 := by
  refine separate_pow hK hadm hκ hcurve hsep (bias η t - s * (bias θ t - z0))
    (fun a => weight η a t - s * weight θ a t) (fun a => weight θ a t) η (fun ξ hξ => ?_)
  have h := hs ξ hξ
  rw [dpre_curve_eq_of_admissible hK (hadm ξ), pre_eq_sum_ite] at h
  have e : ∑ a, (if G.adj a t then (weight η a t - s * weight θ a t) * G.act σ θ (c ξ) a
        + weight θ a t * G.varAct σ θ c a η ξ else 0)
      = ∑ a, (if G.adj a t then weight η a t * G.act σ θ (c ξ) a
          + weight θ a t * G.varAct σ θ c a η ξ else 0)
        - s * ∑ a, (if G.adj a t then weight θ a t * G.act σ θ (c ξ) a else 0) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> ring
  rw [e]
  linear_combination h

end Separate

/-! ### The descent -/

theorem dpre_output_eq_zero_of_mem_kernel {σ : ℝ → ℝ} {K : Set ℝ} {θ η : G.Param}
    (hη : η ∈ (G.family σ K).kernel θ) {o : V} (ho : G.IsOutput o) {x : G.Input → ℝ}
    (hx : x ∈ G.admissible σ K θ) : G.dpre σ θ x η o = 0 := by
  rw [Family.mem_kernel_iff_fderiv] at hη
  exact hη x hx ⟨o, ho⟩

/-- **Theorem `app-thm:kernel` (c), descent, on the curve.** Let the inputs be restricted to a
curve all of whose points are admissible and on which the constants and the input coordinates
are independent, let the hidden pre-activations avoid `z₀` on `I`, let the weights on the edges
out of hidden neurons be nonzero, and let the separation conclusion of case (c) hold at every
edge out of a hidden neuron. If the variation `η` leaves all outputs unchanged at the points of
the curve over `I`, then `η` is a combination of the vectors `ζ_v(θ)`,
`(p, q, r) = (1, -z₀, r)`, of the hidden neurons. -/
theorem mem_span_zeta_of_sepAtPow {σ : ℝ → ℝ} {K : Set ℝ}
    (hK : ∀ z, z ∉ K → DifferentiableAt ℝ σ z) {θ : G.Param} {c : ℝ → G.Input → ℝ}
    (hadm : ∀ ξ, c ξ ∈ G.admissible σ K θ) {κ : V → ℕ} (hκ : G.IsTopNumbering κ)
    {I : Set ℝ} (hcurve : G.CurveIndep c I) {z0 r : ℝ} (hr : r ≠ 0)
    (hw : ∀ a t, G.adj a t → ¬ G.IsInput a → weight θ a t ≠ 0)
    (hside : ∀ a, G.IsHidden a → ∀ ξ ∈ I, G.pre σ θ (c ξ) a ≠ z0)
    (hsep : ∀ a t, G.adj a t → ¬ G.IsInput a → G.SepAtPow σ θ c κ I z0 r a t)
    {η : G.Param} (hη : ∀ o, G.IsOutput o → ∀ ξ ∈ I, G.dpre σ θ (c ξ) η o = 0) :
    η ∈ Submodule.span ℝ (Set.range fun v : G.Hidden => zeta 1 (-z0) r v.1 θ) := by
  obtain ⟨ξ₀, hξ₀⟩ := hcurve.nonempty
  set S : V → ℝ := fun t => if G.IsHidden t then
    G.dpre σ θ (c ξ₀) η t / (G.pre σ θ (c ξ₀) t - z0) else 0 with hSdef
  have step := fun t (s : ℝ) hs =>
    separate_pow_dpre hK hadm hκ hcurve (z0 := z0) (r := r) (t := t) (hsep · t) η s hs
  -- every variation is a multiple of `u_t - z₀` on the curve
  have A : ∀ t, ¬ G.IsInput t → ∀ ξ ∈ I,
      G.dpre σ θ (c ξ) η t = S t * (G.pre σ θ (c ξ) t - z0) := by
    intro t
    induction t using G.wf_flip.induction with
    | _ t ih =>
      intro ht ξ hξ
      by_cases hsuc : ∃ t', G.adj t t'
      · obtain ⟨t', htt'⟩ := hsuc
        have ht' : ¬ G.IsInput t' := G.not_isInput_of_adj htt'
        have hth : G.IsHidden t := G.isHidden_of_adj_of_not_isInput htt' ht
        have h3 := (step t' (S t') (ih t' htt' ht')).2.2 t htt' ht
        have hwt := hw t t' htt' ht
        set k := -(weight η t t' - S t' * weight θ t t') / (r * weight θ t t') with hk
        have hkI : ∀ ξ ∈ I, G.dpre σ θ (c ξ) η t = k * (G.pre σ θ (c ξ) t - z0) := by
          intro ξ hξ
          have e := h3 ξ hξ
          rw [hk]
          field_simp
          linear_combination e
        have hSt : S t = k := by
          have hne : G.pre σ θ (c ξ₀) t - z0 ≠ 0 := sub_ne_zero.mpr (hside t hth ξ₀ hξ₀)
          simp only [hSdef, hth, ↓reduceIte]
          rw [hkI ξ₀ hξ₀]
          field_simp
        rw [hSt]
        exact hkI ξ hξ
      · have ho := isOutput_of_not_isInput ht hsuc
        have hnh : ¬ G.IsHidden t := fun h => ho.2 _ h.2.choose_spec
        simp only [hSdef, hnh, ↓reduceIte, zero_mul]
        exact hη t ho ξ hξ
  have hηeq : η = ∑ v, S v • zeta 1 (-z0) r v θ := by
    refine ext_weight_bias (fun a t => ?_) (fun t => ?_)
    · rw [weight_sum_smul_zeta]
      by_cases hat : G.adj a t
      · have ht : ¬ G.IsInput t := G.not_isInput_of_adj hat
        have st := step t (S t) (A t ht)
        by_cases hai : G.IsInput a
        · have hSa : S a = 0 := by
            have : ¬ G.IsHidden a := fun h => hai _ h.1.choose_spec
            simp [hSdef, this]
          rw [hSa]
          linear_combination st.2.1 a hat hai
        · have hah := G.isHidden_of_adj_of_not_isInput hat hai
          have e1 := st.2.2 a hat hai ξ₀ hξ₀
          rw [A a hai ξ₀ hξ₀] at e1
          have hne : G.pre σ θ (c ξ₀) a - z0 ≠ 0 := sub_ne_zero.mpr (hside a hah ξ₀ hξ₀)
          have : (weight η a t - (S t * (1 * weight θ a t) - S a * (r * weight θ a t)))
              * (G.pre σ θ (c ξ₀) a - z0) = 0 := by linear_combination e1
          linear_combination (mul_eq_zero.mp this).resolve_right hne
      · rw [weight_of_not_adj η hat, weight_of_not_adj θ hat]
        ring
    · rw [bias_sum_smul_zeta]
      by_cases hb : G.biased t
      · obtain ⟨a, ha⟩ := G.biased_not_input t hb
        have ht : ¬ G.IsInput t := G.not_isInput_of_adj ha
        have st := step t (S t) (A t ht)
        simp only [hb, ↓reduceIte]
        linear_combination st.1
      · simp [bias_of_not_biased η hb, hb]
  rw [hηeq]
  refine Submodule.sum_mem _ fun v _ => ?_
  by_cases hv : G.IsHidden v
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨v, hv⟩, rfl⟩)
  · have : S v = 0 := by simp [hSdef, hv]
    rw [this, zero_smul]
    exact Submodule.zero_mem _

/-- **Theorem `app-thm:kernel` (c), descent.** Under the hypotheses of
`mem_span_zeta_of_sepAtPow`, `N(θ)` is contained in the span of the vectors `ζ_v(θ)`,
`(p, q, r) = (1, -z₀, r)`, of the hidden neurons. -/
theorem kernel_le_span_zeta_of_sepAtPow {σ : ℝ → ℝ} {K : Set ℝ}
    (hK : ∀ z, z ∉ K → DifferentiableAt ℝ σ z) {θ : G.Param} {c : ℝ → G.Input → ℝ}
    (hadm : ∀ ξ, c ξ ∈ G.admissible σ K θ) {κ : V → ℕ} (hκ : G.IsTopNumbering κ)
    {I : Set ℝ} (hcurve : G.CurveIndep c I) {z0 r : ℝ} (hr : r ≠ 0)
    (hw : ∀ a t, G.adj a t → ¬ G.IsInput a → weight θ a t ≠ 0)
    (hside : ∀ a, G.IsHidden a → ∀ ξ ∈ I, G.pre σ θ (c ξ) a ≠ z0)
    (hsep : ∀ a t, G.adj a t → ¬ G.IsInput a → G.SepAtPow σ θ c κ I z0 r a t) :
    (G.family σ K).kernel θ ≤
      Submodule.span ℝ (Set.range fun v : G.Hidden => zeta 1 (-z0) r v.1 θ) :=
  fun _ hη => mem_span_zeta_of_sepAtPow hK hadm hκ hcurve hr hw hside hsep
    fun _ ho ξ _ => dpre_output_eq_zero_of_mem_kernel hη ho (hadm ξ)

end Graph

end ConservationLaws
