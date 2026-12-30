/-
The paragraph "Variations" of the proof of Theorem `app-thm:kernel` (a)–(c)
(sections/appendix/c-no-laws.tex, Section `app-sec:kernel`), on a network on a directed acyclic
graph whose inputs are restricted to a curve `ξ ↦ c(ξ)` in input space.

* `Graph.IsTopNumbering`, `Graph.exists_isTopNumbering`: an injective numbering `κ` of the
  vertices which increases along the edges (a topological order).
* `Graph.inputVal`, `Graph.varAct`: the input values and the variations `σ'(u_a) u̇_a` of the
  activations, as functions of `ξ`.
* `Graph.varSpace t m`: the span of the constants, the input values, and the activations and
  activation variations of the antecedents `a` of `t` with `κ a < m`. The space `V_v` of the
  paper is contained in `varSpace v (κ v)`; this space does not depend on the row of `v`.
* `Graph.dpre_curve_eq`: the formula
  `u̇_t = ḃ_t + ∑_a (ẇ_{at} a_a + w_{at} σ'(u_a) u̇_a)` of the paragraph "Descent", and
  `Graph.dpre_mem_varSpace`: `u̇_v ∈ varSpace v (κ v)`.
* `Graph.RowsAgree` and the `*_congr` lemmas: these objects depend only on the rows of the
  vertices with smaller number.
* Finite dimension and analyticity of the spaces `varSpace`.
-/
import ConservationLaws.Kernel.SepRow
import ConservationLaws.Kernel.PowerU
import ConservationLaws.Peel
import ConservationLaws.Backprop

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Graph

open scoped Topology Classical
open Finset Filter

variable {V : Type*} [Fintype V] {G : Graph V}

/-! ### A topological numbering -/

variable (G) in
/-- An injective numbering of the vertices which increases along the edges. -/
def IsTopNumbering (κ : V → ℕ) : Prop :=
  Function.Injective κ ∧ ∀ a v, G.adj a v → κ a < κ v

variable (G) in
/-- The length of a longest path ending at `v`. -/
noncomputable def height : V → ℕ :=
  G.acyclic.fix fun v rec => Finset.univ.sup fun a => if h : G.adj a v then rec a h + 1 else 0

theorem height_lt {a v : V} (h : G.adj a v) : G.height a < G.height v := by
  have e : G.height v = Finset.univ.sup fun a' => if h' : G.adj a' v then G.height a' + 1 else 0 :=
    WellFounded.fix_eq G.acyclic _ v
  have hle := Finset.le_sup (f := fun a' => if h' : G.adj a' v then G.height a' + 1 else 0)
    (Finset.mem_univ a)
  simp only [h, dite_true] at hle
  omega

theorem exists_isTopNumbering (G : Graph V) : ∃ κ : V → ℕ, G.IsTopNumbering κ := by
  set n := Fintype.card V
  let e := Fintype.equivFin V
  refine ⟨fun v => (e v : ℕ) + G.height v * n, ?_, ?_⟩
  · intro a b hab
    have hm := congrArg (· % n) hab
    simp only [Nat.add_mul_mod_self_right] at hm
    rw [Nat.mod_eq_of_lt (e a).2, Nat.mod_eq_of_lt (e b).2] at hm
    exact e.injective (Fin.ext hm)
  · intro a v h
    have h1 := height_lt h
    have h2 := (e a).2
    have h3 : (G.height a + 1) * n ≤ G.height v * n := Nat.mul_le_mul_right _ h1
    simp only
    nlinarith

/-! ### Functions along a curve in input space -/

variable (G) in
/-- The value of the input `a` at the point `c ξ` of the curve; `0` if `a` is not an input. -/
noncomputable def inputVal (c : ℝ → G.Input → ℝ) (a : V) (ξ : ℝ) : ℝ :=
  if h : G.IsInput a then c ξ ⟨a, h⟩ else 0

theorem act_eq_inputVal (σ : ℝ → ℝ) (θ : G.Param) (c : ℝ → G.Input → ℝ) {a : V}
    (ha : G.IsInput a) (ξ : ℝ) : G.act σ θ (c ξ) a = G.inputVal c a ξ := by
  simp [act, inputVal, ha]

variable (G) in
/-- The variation of the activation `a_a` in the direction `η`, as a function on the curve:
`σ'(u_a) u̇_a` for a vertex which is not an input, `0` for an input. -/
noncomputable def varAct (σ : ℝ → ℝ) (θ : G.Param) (c : ℝ → G.Input → ℝ) (a : V) :
    G.Param →ₗ[ℝ] (ℝ → ℝ) where
  toFun η ξ := if G.IsInput a then 0 else deriv σ (G.pre σ θ (c ξ) a) * G.dpre σ θ (c ξ) η a
  map_add' η η' := by
    funext ξ
    simp only [dpre, map_add, Pi.add_apply]
    split_ifs <;> ring
  map_smul' r η := by
    funext ξ
    simp only [dpre, map_smul, smul_eq_mul, Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> ring

theorem varAct_apply (σ : ℝ → ℝ) (θ : G.Param) (c : ℝ → G.Input → ℝ) (a : V) (η : G.Param)
    (ξ : ℝ) : G.varAct σ θ c a η ξ
      = if G.IsInput a then 0 else deriv σ (G.pre σ θ (c ξ) a) * G.dpre σ θ (c ξ) η a := rfl

variable (G) in
/-- The constants and the input values along the curve. -/
noncomputable def baseSpace (c : ℝ → G.Input → ℝ) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ (insert (fun _ => (1 : ℝ)) (Set.range fun a : V => G.inputVal c a))

variable (G) in
/-- **The variation space** `varSpace t m`: the span of the constants, the input values, and
the activations `a_a` and the activation variations `σ'(u_a) u̇_a` of the antecedents `a` of
`t` with `κ a < m`. It depends only on the rows of the vertices with number `< m`. The space
`V_t` of the paragraph "Separation" is contained in `varSpace t (κ t)`. -/
noncomputable def varSpace (σ : ℝ → ℝ) (θ : G.Param) (c : ℝ → G.Input → ℝ) (κ : V → ℕ) (t : V)
    (m : ℕ) : Submodule ℝ (ℝ → ℝ) :=
  G.baseSpace c ⊔ ⨆ a : V, if G.adj a t ∧ κ a < m then
    Submodule.span ℝ {fun ξ => G.act σ θ (c ξ) a} ⊔ LinearMap.range (G.varAct σ θ c a) else ⊥

section Mem

variable (σ : ℝ → ℝ) (θ : G.Param) (c : ℝ → G.Input → ℝ) (κ : V → ℕ)

theorem const_mem_varSpace (t : V) (m : ℕ) (b : ℝ) :
    (fun _ => b) ∈ G.varSpace σ θ c κ t m := by
  have h1 : (fun _ => (1 : ℝ)) ∈ G.baseSpace c := Submodule.subset_span (Set.mem_insert _ _)
  have : (fun _ : ℝ => b) = b • (fun _ => (1 : ℝ)) := by funext; simp
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.mem_sup_left h1)

theorem inputVal_mem_varSpace (t : V) (m : ℕ) (a : V) :
    G.inputVal c a ∈ G.varSpace σ θ c κ t m := by
  have h1 : G.inputVal c a ∈ G.baseSpace c :=
    Submodule.subset_span (Set.mem_insert_of_mem _ ⟨a, rfl⟩)
  exact Submodule.mem_sup_left h1

theorem mem_varSpace_of_le {t : V} {m : ℕ} {a : V} (ha : G.adj a t) (hm : κ a < m) :
    Submodule.span ℝ {fun ξ => G.act σ θ (c ξ) a} ⊔ LinearMap.range (G.varAct σ θ c a)
      ≤ G.varSpace σ θ c κ t m := by
  refine le_trans ?_ (le_sup_right (a := G.baseSpace c))
  refine le_trans ?_ (le_iSup _ a)
  simp only [ha, hm, and_self, ↓reduceIte, le_refl]

theorem act_mem_varSpace {t : V} {m : ℕ} {a : V} (ha : G.adj a t) (hm : κ a < m) :
    (fun ξ => G.act σ θ (c ξ) a) ∈ G.varSpace σ θ c κ t m :=
  mem_varSpace_of_le σ θ c κ ha hm
    (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))

theorem varAct_mem_varSpace {t : V} {m : ℕ} {a : V} (ha : G.adj a t) (hm : κ a < m)
    (η : G.Param) : G.varAct σ θ c a η ∈ G.varSpace σ θ c κ t m :=
  mem_varSpace_of_le σ θ c κ ha hm (Submodule.mem_sup_right ⟨η, rfl⟩)

theorem varSpace_mono {t : V} {m m' : ℕ} (h : m ≤ m') :
    G.varSpace σ θ c κ t m ≤ G.varSpace σ θ c κ t m' := by
  refine sup_le_sup_left (iSup_mono fun a => ?_) _
  by_cases ha : G.adj a t ∧ κ a < m
  · simp only [ha, lt_of_lt_of_le ha.2 h, and_self, ↓reduceIte, le_refl]
  · simp only [ha, ↓reduceIte, bot_le]

end Mem

/-! ### The formula for the variations -/

/-- **The variation of a pre-activation** along the curve (paragraph "Descent"):
`u̇_t = ḃ_t + ∑_{a ∈ ant(t)} (ẇ_{at} a_a + w_{at} σ'(u_a) u̇_a)`, with `σ'(u_a) u̇_a = 0` for an
input `a`. -/
theorem dpre_curve_eq {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (θ : G.Param)
    (c : ℝ → G.Input → ℝ) (η : G.Param) (t : V) (ξ : ℝ) :
    G.dpre σ θ (c ξ) η t = bias η t + ∑ a, (if G.adj a t then
      weight η a t * G.act σ θ (c ξ) a + weight θ a t * G.varAct σ θ c a η ξ else 0) := by
  rw [dpre, fderiv_pre_eq hσ, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : G.adj a t
  · simp only [ha, ↓reduceIte]
    rw [varAct_apply]
    rfl
  · simp only [ha, ↓reduceIte]
    rw [weight_of_not_adj η ha, weight_of_not_adj θ ha]
    ring

/-- **`u̇_v ∈ V_v`**: the variation of `u_v` lies in `varSpace v (κ v)`, which does not depend on
the row of `v`. -/
theorem dpre_mem_varSpace {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (θ : G.Param)
    (c : ℝ → G.Input → ℝ) {κ : V → ℕ} (hκ : G.IsTopNumbering κ) (η : G.Param) (v : V) :
    (fun ξ => G.dpre σ θ (c ξ) η v) ∈ G.varSpace σ θ c κ v (κ v) := by
  have e : (fun ξ => G.dpre σ θ (c ξ) η v) = (fun _ => bias η v) + ∑ a, (if G.adj a v then
      weight η a v • (fun ξ => G.act σ θ (c ξ) a) + weight θ a v • G.varAct σ θ c a η
      else 0) := by
    funext ξ
    rw [dpre_curve_eq hσ]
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

/-! ### Dependence on the rows -/

variable (G) in
/-- `θ` and `θ'` have the same rows (incoming weights and bias) at all vertices with number
`< m`. -/
def RowsAgree (κ : V → ℕ) (θ θ' : G.Param) (m : ℕ) : Prop :=
  ∀ u, κ u < m → (∀ a, weight θ a u = weight θ' a u) ∧ bias θ u = bias θ' u

section Congr

variable {κ : V → ℕ} {θ θ' : G.Param} {m : ℕ}

theorem RowsAgree.mono (h : G.RowsAgree κ θ θ' m) {m' : ℕ} (hm : m' ≤ m) :
    G.RowsAgree κ θ θ' m' := fun u hu => h u (lt_of_lt_of_le hu hm)

theorem RowsAgree.pre_eq (hκ : G.IsTopNumbering κ) (h : G.RowsAgree κ θ θ' m) (σ : ℝ → ℝ)
    (x : G.Input → ℝ) {v : V} (hv : κ v < m) : G.pre σ θ x v = G.pre σ θ' x v :=
  pre_congr_of_downset σ x (S := {u | κ u < m}) (fun a v' ha hv' => lt_trans (hκ.2 a v' ha) hv')
    (fun u hu => h u hu) v hv

theorem RowsAgree.act_eq (hκ : G.IsTopNumbering κ) (h : G.RowsAgree κ θ θ' m) (σ : ℝ → ℝ)
    (x : G.Input → ℝ) {v : V} (hv : κ v < m) : G.act σ θ x v = G.act σ θ' x v := by
  unfold act
  split_ifs
  · rfl
  · rw [h.pre_eq hκ σ x hv]

theorem RowsAgree.dpre_eq (hκ : G.IsTopNumbering κ) (h : G.RowsAgree κ θ θ' m) {σ : ℝ → ℝ}
    (hσ : Differentiable ℝ σ) (x : G.Input → ℝ) (η : G.Param) (v : V) (hv : κ v < m) :
    G.dpre σ θ x η v = G.dpre σ θ' x η v := by
  induction v using G.acyclic.induction with
  | _ v ih =>
    unfold dpre
    rw [fderiv_pre_eq hσ, fderiv_pre_eq hσ]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : G.adj a v
    · have hav : κ a < m := lt_trans (hκ.2 a v ha) hv
      rw [h.act_eq hκ σ x hav, (h v hv).1 a, h.pre_eq hκ σ x hav]
      have := ih a ha hav
      unfold dpre at this
      rw [this]
    · rw [weight_of_not_adj η ha, weight_of_not_adj θ ha, weight_of_not_adj θ' ha]
      ring

theorem RowsAgree.varAct_eq (hκ : G.IsTopNumbering κ) (h : G.RowsAgree κ θ θ' m) {σ : ℝ → ℝ}
    (hσ : Differentiable ℝ σ) (c : ℝ → G.Input → ℝ) {a : V} (ha : κ a < m) :
    G.varAct σ θ c a = G.varAct σ θ' c a := by
  ext η ξ
  rw [varAct_apply, varAct_apply, h.pre_eq hκ σ _ ha, h.dpre_eq hκ hσ _ η a ha]

theorem RowsAgree.varSpace_eq (hκ : G.IsTopNumbering κ) (h : G.RowsAgree κ θ θ' m)
    {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (c : ℝ → G.Input → ℝ) (t : V) {m' : ℕ} (hm : m' ≤ m) :
    G.varSpace σ θ c κ t m' = G.varSpace σ θ' c κ t m' := by
  unfold varSpace
  congr 1
  refine iSup_congr fun a => ?_
  split_ifs with ha
  · have ham : κ a < m := lt_of_lt_of_le ha.2 hm
    rw [h.varAct_eq hκ hσ c ham]
    congr 3
    funext ξ
    exact h.act_eq hκ σ _ ham
  · rfl

end Congr

/-! ### Finite dimension and analyticity -/

theorem varSpace_fg (σ : ℝ → ℝ) (θ : G.Param) (c : ℝ → G.Input → ℝ) (κ : V → ℕ) (t : V)
    (m : ℕ) : (G.varSpace σ θ c κ t m).FG := by
  refine Submodule.FG.sup ?_ (Submodule.fg_iSup _ fun a => ?_)
  · exact Submodule.fg_span ((Set.finite_range _).insert _)
  · split_ifs
    · refine Submodule.FG.sup (Submodule.fg_span_singleton _) ?_
      rw [LinearMap.range_eq_map]
      exact (Module.Finite.fg_top).map _
    · exact Submodule.fg_bot

instance varSpace_finite (σ : ℝ → ℝ) (θ : G.Param) (c : ℝ → G.Input → ℝ) (κ : V → ℕ) (t : V)
    (m : ℕ) : Module.Finite ℝ (G.varSpace σ θ c κ t m) :=
  Module.Finite.iff_fg.mpr (varSpace_fg σ θ c κ t m)

section Analytic

variable {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) (θ : G.Param) {c : ℝ → G.Input → ℝ}
  (hc : ∀ i ξ, AnalyticAt ℝ (fun ξ => c ξ i) ξ)
include hσ hc

theorem analyticAt_inputVal (a : V) (ξ₀ : ℝ) : AnalyticAt ℝ (G.inputVal c a) ξ₀ := by
  unfold inputVal
  split_ifs with h
  · exact hc _ ξ₀
  · exact analyticAt_const

theorem analyticAt_curve_pre (v : V) (ξ₀ : ℝ) :
    AnalyticAt ℝ (fun ξ => G.pre σ θ (c ξ) v) ξ₀ ∧
      AnalyticAt ℝ (fun ξ => G.act σ θ (c ξ) v) ξ₀ := by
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
        exact analyticAt_const.mul (ih a ha).2
      · simp only [ha, ↓reduceIte]
        exact analyticAt_const
    refine ⟨hpre, ?_⟩
    by_cases hv : G.IsInput v
    · have e : (fun ξ => G.act σ θ (c ξ) v) = G.inputVal c v :=
        funext fun ξ => act_eq_inputVal σ θ c hv ξ
      rw [e]
      exact analyticAt_inputVal hσ hc v ξ₀
    · have e : (fun ξ => G.act σ θ (c ξ) v) = fun ξ => σ (G.pre σ θ (c ξ) v) :=
        funext fun ξ => act_of_not_isInput σ θ (c ξ) hv
      rw [e]
      exact AnalyticAt.comp (g := σ) (hσ _ (Set.mem_univ _)) hpre

theorem analyticAt_curve_dpre (η : G.Param) (v : V) (ξ₀ : ℝ) :
    AnalyticAt ℝ (fun ξ => G.dpre σ θ (c ξ) η v) ξ₀ := by
  have hσd : Differentiable ℝ σ := fun z => (hσ z (Set.mem_univ _)).differentiableAt
  induction v using G.acyclic.induction with
  | _ v ih =>
    have e : (fun ξ => G.dpre σ θ (c ξ) η v) = fun ξ =>
        (∑ a, (weight η a v * G.act σ θ (c ξ) a
          + weight θ a v * (if G.IsInput a then 0
              else deriv σ (G.pre σ θ (c ξ) a) * G.dpre σ θ (c ξ) η a))) + bias η v :=
      funext fun ξ => fderiv_pre_eq hσd θ (c ξ) v η
    rw [e]
    refine AnalyticAt.add ?_ analyticAt_const
    refine Finset.analyticAt_fun_sum _ fun a _ => ?_
    by_cases ha : G.adj a v
    · by_cases hai : G.IsInput a
      · simp only [hai, ↓reduceIte, mul_zero, add_zero]
        exact analyticAt_const.mul (analyticAt_curve_pre hσ θ hc a ξ₀).2
      · simp only [hai, ↓reduceIte]
        refine (analyticAt_const.mul (analyticAt_curve_pre hσ θ hc a ξ₀).2).add
          (analyticAt_const.mul ?_)
        exact (AnalyticAt.comp (g := deriv σ) (hσ _ (Set.mem_univ _)).deriv
          (analyticAt_curve_pre hσ θ hc a ξ₀).1).mul (ih a ha)
    · simp only [weight_of_not_adj η ha, weight_of_not_adj θ ha, zero_mul, add_zero]
      exact analyticAt_const

theorem analyticAt_varAct (a : V) (η : G.Param) (ξ₀ : ℝ) :
    AnalyticAt ℝ (G.varAct σ θ c a η) ξ₀ := by
  have e : G.varAct σ θ c a η = fun ξ => if G.IsInput a then 0
      else deriv σ (G.pre σ θ (c ξ) a) * G.dpre σ θ (c ξ) η a := rfl
  rw [e]
  by_cases hai : G.IsInput a
  · simp only [hai, ↓reduceIte]
    exact analyticAt_const
  · simp only [hai, ↓reduceIte]
    exact (AnalyticAt.comp (g := deriv σ) (hσ _ (Set.mem_univ _)).deriv
      (analyticAt_curve_pre hσ θ hc a ξ₀).1).mul (analyticAt_curve_dpre hσ θ hc η a ξ₀)

/-- The spaces `varSpace` consist of functions which are analytic on `ℝ`. -/
theorem varSpace_le_An (κ : V → ℕ) (t : V) (m : ℕ) (S : Set ℝ) :
    G.varSpace σ θ c κ t m ≤ Dilation.An S := by
  refine sup_le ?_ (iSup_le fun a => ?_)
  · refine Submodule.span_le.mpr ?_
    rintro f (rfl | ⟨a, rfl⟩)
    · exact fun ξ _ => analyticAt_const
    · exact fun ξ _ => analyticAt_inputVal hσ hc a ξ
  · split_ifs
    · refine sup_le ?_ ?_
      · refine Submodule.span_le.mpr ?_
        rintro f rfl
        exact fun ξ _ => (analyticAt_curve_pre hσ θ hc a ξ).2
      · rintro f ⟨η, rfl⟩
        exact fun ξ _ => analyticAt_varAct hσ θ hc a η ξ
    · exact bot_le

end Analytic

end Graph

end ConservationLaws
