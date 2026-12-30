/-
**Theorem `app-thm:known` (3), kernel part** (= Corollary `app-s-cor:tanh`,
sections/appendix/c-no-laws.tex), conditional on the quoted theorem of Grohs and Trödler.

The paper quotes without proof (Theorem `app-s-thm:GT`, [GrT26, Theorem 1.3]): *for
`σ = tanh` and every architecture with biases, `N(θ) = 0` if and only if for every hidden layer
`ℓ` every neuron has a nonzero vector of incoming weights and a nonzero vector of outgoing
weights, and `(W_ℓ[i, :], b_{ℓ,i}) ≠ ±(W_ℓ[j, :], b_{ℓ,j})` for all `i ≠ j`.* This is the
named hypothesis `GrohsTroedler` (a `def … : Prop`, passed as an argument), stated for `layered d True`,
`h ≥ 1`, positive widths, with the conditions `GTRegular`.

* `gtRegular_of`: a sufficient condition (rows of each hidden layer positive multiples
  `c_ℓ (k + 1) 𝟙` of one vector);
* `goodParam`: the explicit parameter `W_ℓ[k, j] = k + 1`, all biases `0` (so it is also a
  parameter of the network without biases); `toBiased goodParam` and `sigToTanh goodParam` are
  `GTRegular`;
* `known_three_tanh`, `known_three_sigmoid`: with `GrohsTroedler`, for every architecture
  (`h ≥ 1`), with or without biases, `N(θ) = 0` off the zero set of a real-analytic `g ≢ 0`.

The `tanh` case without biases is Lemma `app-s-lem:sub` (a) at `goodParam`
(`layered.kernel_eq_bot_of_toBiased`); the sigmoid case is Lemma `app-s-lem:sub` (b) with the
map `sigToTanh` (`TanhKernel.kernel_sigmoid_eq_bot`), as in the paper; genericity is Lemma
`app-s-lem:generic` (`Graph.exists_analytic_kernel_eq_bot`).
-/
import ConservationLaws.TanhKernel.Sigmoid

set_option linter.unusedSectionVars false

namespace ConservationLaws

open scoped Classical
open Set

namespace TanhKernel

variable {h : ℕ} {d : Fin (h + 1) → ℕ}

/-- **The conditions of Theorem `app-s-thm:GT`** on a parameter of the network with biases:
every neuron `v` of a hidden layer has a nonzero incoming weight and a nonzero outgoing weight,
and for two different neurons `v' ≠ v` of the same layer
`(W_ℓ[v', :], b_{v'}) ≠ ε (W_ℓ[v, :], b_v)` for `ε = ±1`. -/
def GTRegular (θ : (layered d True).Param) : Prop :=
  ∀ v : LayeredVertex d, 0 < v.1.val → v.1.val < h →
    (∃ a, (layered d True).adj a v ∧ Graph.weight θ a v ≠ 0) ∧
    (∃ t, (layered d True).adj v t ∧ Graph.weight θ v t ≠ 0) ∧
    ∀ v' : LayeredVertex d, v'.1 = v.1 → v' ≠ v → ∀ ε : ℝ, (ε = 1 ∨ ε = -1) →
      ¬ ((∀ a, Graph.weight θ a v' = ε * Graph.weight θ a v) ∧
        Graph.bias θ v' = ε * Graph.bias θ v)

/-- **Theorem `app-s-thm:GT`** ([GrT26, Theorem 1.3], quoted without proof in the paper), as
a named hypothesis: for `σ = tanh` and every architecture `d = (d_0, …, d_h)` (`h ≥ 1`,
positive widths) with biases, `N(θ) = 0` if and only if `θ` satisfies the conditions
`GTRegular`. -/
def GrohsTroedler : Prop :=
  ∀ (h : ℕ) (d : Fin (h + 1) → ℕ), 1 ≤ h → (∀ ℓ, 0 < d ℓ) →
    ∀ θ : (layered d True).Param,
      ((layered d True).family Real.tanh ∅).kernel θ = ⊥ ↔ GTRegular θ

/-- A sufficient condition for `GTRegular`: the incoming weights of the neuron `k` of a hidden
layer `ℓ` all equal `c_ℓ (k + 1)` with `c_ℓ > 0`, and all outgoing weights of hidden neurons
are nonzero. -/
theorem gtRegular_of (hd : ∀ ℓ, 0 < d ℓ) {θ : (layered d True).Param} (c : Fin (h + 1) → ℝ)
    (hc : ∀ ℓ, 0 < c ℓ)
    (hw : ∀ a v : LayeredVertex d, (layered d True).adj a v → 0 < v.1.val → v.1.val < h →
      Graph.weight θ a v = c v.1 * ((v.2.val : ℝ) + 1))
    (hout : ∀ v t : LayeredVertex d, (layered d True).adj v t → 0 < v.1.val → v.1.val < h →
      Graph.weight θ v t ≠ 0) :
    GTRegular θ := by
  intro v h0 hh
  let a : LayeredVertex d := ⟨⟨v.1.val - 1, by omega⟩, ⟨0, hd _⟩⟩
  have ha : (layered d True).adj a v := by show v.1.val - 1 + 1 = v.1.val; omega
  have hpos : ∀ k : ℕ, 0 < c v.1 * ((k : ℝ) + 1) := fun k => mul_pos (hc _) (by positivity)
  refine ⟨⟨a, ha, by rw [hw a v ha h0 hh]; exact (hpos _).ne'⟩, ?_, ?_⟩
  · let t : LayeredVertex d := ⟨⟨v.1.val + 1, by omega⟩, ⟨0, hd _⟩⟩
    have ht : (layered d True).adj v t := rfl
    exact ⟨t, ht, hout v t ht h0 hh⟩
  · intro v' hl hne ε hε ⟨hrow, _⟩
    have ha' : (layered d True).adj a v' := by
      show v.1.val - 1 + 1 = v'.1.val; rw [hl]; omega
    have e := hrow a
    rw [hw a v' ha' (by rw [hl]; exact h0) (by rw [hl]; exact hh), hw a v ha h0 hh] at e
    obtain ⟨ℓ, k⟩ := v
    obtain ⟨ℓ', k'⟩ := v'
    simp only at hl
    subst hl
    rcases hε with rfl | rfl
    · apply hne
      have hc0 := (hc ℓ').ne'
      have : (k'.val : ℝ) = k.val := by
        have := mul_left_cancel₀ hc0 (e.trans (one_mul _))
        linarith
      have hk : k' = k := Fin.ext (by exact_mod_cast this)
      rw [hk]
    · have h1 := hpos k'.val
      have h2 := hpos k.val
      simp only at h1 h2
      linarith

/-- **The explicit parameter**: `W_ℓ[k, j] = k + 1` for all layers, all biases `0`. -/
noncomputable def goodParam {wb : Prop} : (layered d wb).Param :=
  Graph.paramOf (fun _ v => (v.2.val : ℝ) + 1) (fun _ => 0)

theorem weight_goodParam {wb : Prop} {a v : LayeredVertex d} (hadj : (layered d wb).adj a v) :
    Graph.weight (goodParam (d := d) (wb := wb)) a v = (v.2.val : ℝ) + 1 := by
  rw [goodParam, Graph.weight_paramOf]
  exact ite_eq_left_iff.mpr fun h' => absurd hadj h'

theorem gtRegular_toBiased_goodParam (hd : ∀ ℓ, 0 < d ℓ) {wb : Prop} :
    GTRegular (layered.toBiased (goodParam (d := d) (wb := wb))) := by
  refine gtRegular_of hd (fun _ => 1) (fun _ => one_pos) (fun a v hadj _ _ => ?_)
    (fun v t hadj _ _ => ?_)
  · rw [layered.toBiased_apply, layered.weight_toBiasedFun, weight_goodParam (wb := wb) hadj, one_mul]
  · rw [layered.toBiased_apply, layered.weight_toBiasedFun, weight_goodParam (wb := wb) hadj]
    positivity

theorem gtRegular_sigToTanh_goodParam (hd : ∀ ℓ, 0 < d ℓ) {wb : Prop} :
    GTRegular (sigToTanh (goodParam (d := d) (wb := wb))) := by
  let c : Fin (h + 1) → ℝ := fun ℓ =>
    (if ℓ.val = h then 1 else 1 / 2) * (1 - if ℓ.val ≤ 1 then 0 else 1 / 2)
  have hc : ∀ ℓ, 0 < c ℓ := by
    intro ℓ; simp only [c]; split_ifs <;> norm_num
  refine gtRegular_of hd c hc (fun a v hadj _ _ => ?_) (fun v t hadj _ _ => ?_)
  · rw [weight_sigToTanh, sigW, weight_goodParam (wb := wb) hadj]
    rfl
  · rw [weight_sigToTanh, sigW, weight_goodParam (wb := wb) hadj]
    exact mul_ne_zero (mul_ne_zero (sc_ne t) (one_sub_dl_ne t)) (by positivity)

/-- With `GrohsTroedler`: the `tanh` network (with or without biases) has `N(θ) = 0` at every
`θ` whose image `(W, b)` (`(W, 0)` without biases) in the network with biases satisfies the
conditions of `app-s-thm:GT`. -/
theorem kernel_tanh_eq_bot (hGT : GrohsTroedler) {wb : Prop} (hh : 1 ≤ h) (hd : ∀ ℓ, 0 < d ℓ)
    {θ : (layered d wb).Param} (hθ : GTRegular (layered.toBiased θ)) :
    ((layered d wb).family Real.tanh ∅).kernel θ = ⊥ :=
  layered.kernel_eq_bot_of_toBiased
    (fun z => (Dilation.analyticOnNhd_tanh z (mem_univ z)).differentiableAt)
    ((hGT h d hh hd _).mpr hθ)

/-- **Theorem `app-thm:known` (3) for `tanh`, kernel part** (Corollary `app-s-cor:tanh`),
conditional on the quoted theorem `GrohsTroedler`: for every architecture (`h ≥ 1`), with or
without biases, `N(θ) = 0` for all `θ` outside of the zero set of a real-analytic function
`g ≢ 0` (a proper analytic subset). -/
theorem known_three_tanh (hGT : GrohsTroedler) (wb : Prop) (hh : 1 ≤ h) (hd : ∀ ℓ, 0 < d ℓ) :
    ∃ g : (layered d wb).Param → ℝ, AnalyticOnNhd ℝ g univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 → ((layered d wb).family Real.tanh ∅).kernel θ = ⊥ := by
  have h0 := kernel_tanh_eq_bot hGT hh hd (gtRegular_toBiased_goodParam (wb := wb) hd)
  obtain ⟨g, hg, hg0, hgk⟩ := (layered d wb).exists_analytic_kernel_eq_bot
    Dilation.analyticOnNhd_tanh h0
  exact ⟨g, hg, ⟨_, hg0⟩, hgk⟩

/-- **Theorem `app-thm:known` (3) for the logistic sigmoid, kernel part** (Corollary
`app-s-cor:tanh`), conditional on the quoted theorem `GrohsTroedler`: for every architecture
(`h ≥ 1`), with or without biases, `N(θ) = 0` for all `θ` outside of the zero set of a
real-analytic function `g ≢ 0`. -/
theorem known_three_sigmoid (hGT : GrohsTroedler) (wb : Prop) (hh : 1 ≤ h)
    (hd : ∀ ℓ, 0 < d ℓ) :
    ∃ g : (layered d wb).Param → ℝ, AnalyticOnNhd ℝ g univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 → ((layered d wb).family Real.sigmoid ∅).kernel θ = ⊥ := by
  have h0 : ((layered d wb).family Real.sigmoid ∅).kernel goodParam = ⊥ :=
    kernel_sigmoid_eq_bot hd (by omega) ((hGT h d hh hd _).mpr (gtRegular_sigToTanh_goodParam hd))
  obtain ⟨g, hg, hg0, hgk⟩ := (layered d wb).exists_analytic_kernel_eq_bot
    _root_.analyticOnNhd_sigmoid h0
  exact ⟨g, hg, ⟨_, hg0⟩, hgk⟩

end TanhKernel

end ConservationLaws
