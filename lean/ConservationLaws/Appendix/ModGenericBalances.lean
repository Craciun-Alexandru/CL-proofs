/-
The laws of Proposition `dag-prop:module` (b) can be chosen to include the balances
(sections/appendix/h-dag.tex).

The statement of (b) is the count: near a generic parameter there are at least
`S + ∑_i val(B_i)` independent conservation laws (`DagGeneric.module_laws_generic`). Its proof
counts differentials which contain those of the balances. We add that the laws can be chosen
so that the balances `Λ_v` of all hidden neurons are among them: at a generic `θ₀` the
`D - K(θ₀)` laws of the counting theorem `app-thm:MGP` have gradients spanning
`(ev_{θ₀} 𝔏)^⊥`, which contains the independent gradients `ζ_v` of the balances, and the
exchange lemma replaces `S` of them by the balances.

* `ModGenericBalances.module_laws_generic_with_balances`.
-/
import ConservationLaws.Appendix.DagGenericCount
import ConservationLaws.LawCountBasis
import ConservationLaws.ForMathlib.LinearIndependentExchange

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Appendix

namespace ModGenericBalances

open scoped RealInnerProductSpace Gradient Topology Classical ContDiff
open Finset Module Graph

variable {V : Type*} [Fintype V] {G : Graph V}

/-- `∏_{v hidden} ∑_a w_{av}²`: nonzero exactly when every hidden neuron has a nonzero incoming
weight. -/
noncomputable def hiddenFactor (θ : G.Param) : ℝ :=
  ∏ v : G.Hidden, ∑ a, weight θ a v.1 ^ 2

theorem hiddenFactor_ne_zero_iff (θ : G.Param) :
    hiddenFactor θ ≠ 0 ↔ ∀ v : G.Hidden, ∃ a, G.adj a v.1 ∧ weight θ a v.1 ≠ 0 := by
  unfold hiddenFactor
  rw [Finset.prod_ne_zero_iff]
  refine ⟨fun h v => ?_, fun h v _ => ?_⟩
  · by_contra hc
    push Not at hc
    refine h v (mem_univ v) (Finset.sum_eq_zero fun a _ => ?_)
    by_cases hab : G.adj a v.1
    · rw [hc a hab]; ring
    · simp [weight, hab]
  · obtain ⟨a, -, ha⟩ := h v
    refine (Finset.sum_pos' (fun a _ => sq_nonneg _) ⟨a, mem_univ a, ?_⟩).ne'
    positivity

theorem analyticOnNhd_hiddenFactor : AnalyticOnNhd ℝ (hiddenFactor (G := G)) Set.univ := by
  intro θ _
  refine Finset.analyticAt_fun_prod _ fun v _ => Finset.analyticAt_fun_sum _ fun a _ => ?_
  have : (fun θ : G.Param => weight θ a v.1 ^ 2) = fun θ => (weightL a v.1 θ) ^ 2 := by
    funext θ; rw [weightL_apply]
  rw [this]
  exact ((weightL a v.1).analyticAt θ).pow 2

theorem hiddenFactor_one_ne_zero : hiddenFactor (WithLp.toLp 2 fun _ => (1 : ℝ) : G.Param) ≠ 0 :=
  (hiddenFactor_ne_zero_iff _).mpr fun v => by
    obtain ⟨a, ha⟩ := v.2.1
    exact ⟨a, ha, weight_ne_zero_of_forall_ne_zero (by simp) ha⟩

variable {ι : Type*} [Fintype ι] {B : ι → Finset V} {u t : ι → V}

/-- **Proposition `dag-prop:module` (b), with the balances.** Let `σ(z) = z^r` with `r ≥ 1`, and
let `(B_i, u_i, t_i)` be private modules whose neurons carry no bias, with pairwise disjoint sets
`E(B_i)`. There is a real-analytic function `g ≢ 0` on the parameter space such that near every
`θ₀` with `g(θ₀) ≠ 0`: in every neighbourhood of `θ₀` there is an open neighbourhood `U` of `θ₀`
carrying `m ≥ S + ∑_i val(B_i)` smooth conservation laws with linearly independent gradients at
every point of `U`, among which are the balances `Λ_v` of all hidden neurons `v`
(`-2Λ_v = δ_v`). -/
theorem module_laws_generic_with_balances (M : ∀ i, G.IsPrivateModule (B i) (u i) (t i))
    {r : ℕ} (hr : r ≠ 0) (hunb : ∀ i, ∀ b ∈ B i, ¬ G.biased b)
    (hdisj : ∀ i j, i ≠ j → Disjoint (G.moduleEdges (B i)) (G.moduleEdges (B j))) :
    ∃ g : G.Param → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ₀, g θ₀ ≠ 0 → ∀ s ∈ 𝓝 θ₀, ∃ U ⊆ s, IsOpen U ∧ θ₀ ∈ U ∧
        ∃ m, Fintype.card G.Hidden + ∑ i, G.val (B i) ≤ m ∧
        ∃ H : Fin m → G.Param → ℝ,
          (∀ v : G.Hidden, ∃ j, H j = Lambda 1 0 (r : ℝ) v.1) ∧
          (∀ j, ContDiffOn ℝ ∞ (H j) U) ∧ (∀ j, (G.family (fun z => z ^ r) ∅).IsLaw U (H j)) ∧
          ∀ θ ∈ U, LinearIndependent ℝ fun j => ∇ (H j) θ := by
  have hσ : AnalyticOnNhd ℝ (fun z : ℝ => z ^ r) Set.univ := fun z _ => analyticAt_id.pow r
  have hF := fun x o => G.contDiff_field hσ x o (n := ∞)
  obtain ⟨g₁, hg₁, ⟨θ₁, hθ₁⟩, hgen⟩ := DagGeneric.lieRank_generic (G := G) hσ
  -- `g = g₁ · ∏_v ∑_a w_{av}²` is not identically zero
  have hne : ∃ θ, g₁ θ * hiddenFactor θ ≠ 0 := by
    have hd := Family.dense_ne_zero_of_analytic hg₁ hθ₁
    have hc : Continuous (hiddenFactor (G := G)) :=
      continuous_iff_continuousAt.mpr fun θ =>
        (analyticOnNhd_hiddenFactor θ (Set.mem_univ θ)).continuousAt
    obtain ⟨θ, h1, h2⟩ := hd.inter_open_nonempty {θ | hiddenFactor θ ≠ 0}
      (isOpen_ne_fun hc continuous_const) ⟨_, hiddenFactor_one_ne_zero⟩
    exact ⟨θ, mul_ne_zero h2 h1⟩
  refine ⟨fun θ => g₁ θ * hiddenFactor θ,
    fun θ _ => (hg₁ θ (Set.mem_univ θ)).mul (analyticOnNhd_hiddenFactor θ (Set.mem_univ θ)), hne,
    fun θ₀ hθ₀ s hs => ?_⟩
  obtain ⟨hg₁₀, hh₀⟩ := mul_ne_zero_iff.mp hθ₀
  have hnd := (hiddenFactor_ne_zero_iff θ₀).mp hh₀
  obtain ⟨U, hUs, hUo, hθU, H, hH, horth, hli⟩ :=
    (Family.mgp_count.{_, _, _, 0} hF (hgen θ₀ hg₁₀).2).1 s hs
  have hle : Fintype.card G.Hidden + ∑ i, G.val (B i) ≤ (finrank ℝ G.Param - (G.family (fun z => z ^ r) ∅).lieRank θ₀) := by
    have := lieRank_add_card_hidden_add_sum_val_le M hr hunb hdisj θ₀
    omega
  -- the space `(ev_{θ₀} 𝔏)^⊥`, of dimension `D - K(θ₀)`
  have hA : finrank ℝ ((G.family (fun z => z ^ r) ∅).lieEval θ₀)ᗮ = (finrank ℝ G.Param - (G.family (fun z => z ^ r) ∅).lieRank θ₀) := by
    have := Submodule.finrank_add_finrank_orthogonal ((G.family (fun z => z ^ r) ∅).lieEval θ₀)
    have e : (G.family (fun z => z ^ r) ∅).lieRank θ₀ = finrank ℝ ((G.family (fun z => z ^ r) ∅).lieEval θ₀) := rfl
    omega
  have hHA : ∀ j, ∇ (H j) θ₀ ∈ ((G.family (fun z => z ^ r) ∅).lieEval θ₀)ᗮ := fun j =>
    Family.gradient_mem_orthogonal_lieEval hF hUo ((hH j).of_le (by simp)) (horth j) hθU
  have hK : ∀ z, z ∉ (∅ : Set ℝ) → DifferentiableAt ℝ (fun z : ℝ => z ^ r) z :=
    fun z _ => differentiableAt_pow r
  have hΛlaw : ∀ v : G.Hidden, (G.family (fun z => z ^ r) ∅).IsLaw Set.univ (Lambda 1 0 (r : ℝ) v.1) := fun v =>
    isLaw_Lambda_of_propertyH₀ (propertyH₀_monomial hr) hK v.2
  have hΛorth : ∀ v : G.Hidden, ∀ θ, ∀ x o, ⟪∇ (Lambda 1 0 (r : ℝ) v.1) θ, (G.family (fun z => z ^ r) ∅).field θ x o⟫ = 0 :=
    fun v θ x o => (hΛlaw v).orth θ (Set.mem_univ θ) x (fun _ _ => Set.notMem_empty _) o
  have hζA : ∀ v : G.Hidden, ∇ (Lambda 1 0 (r : ℝ) v.1) θ₀ ∈ ((G.family (fun z => z ^ r) ∅).lieEval θ₀)ᗮ := fun v =>
    Family.gradient_mem_orthogonal_lieEval hF isOpen_univ (contDiff_Lambda 1 0 _ _).contDiffOn
      (fun θ _ x o => hΛorth v θ x o) (Set.mem_univ θ₀)
  have hζli : LinearIndependent ℝ fun v : G.Hidden => ∇ (Lambda 1 0 (r : ℝ) v.1) θ₀ :=
    linearIndependent_gradient_Lambda 1 0 r θ₀ fun v hv => by
      obtain ⟨a, ha, hw⟩ := hnd ⟨v, hv⟩
      exact Or.inl ⟨a, ha, by simpa using hw⟩
  -- the exchange
  obtain ⟨c, -, hcB, hcli⟩ :=
    LinearIndependent.exists_injective_sumElim_comp hA (hli θ₀ hθU) hHA hζli hζA
  set J : Fin (finrank ℝ G.Param - (G.family (fun z => z ^ r) ∅).lieRank θ₀) → G.Param → ℝ :=
    fun j => Sum.elim (fun v : G.Hidden => Lambda 1 0 (r : ℝ) v.1) H (c j) with hJ
  have hli₀ : LinearIndependent ℝ fun j => ∇ (J j) θ₀ := by
    have e : (fun j => ∇ (J j) θ₀)
        = Sum.elim (fun v : G.Hidden => ∇ (Lambda 1 0 (r : ℝ) v.1) θ₀)
            (fun j => ∇ (H j) θ₀) ∘ c := by
      funext j
      simp only [hJ, Function.comp_apply]
      rcases c j with v | k <;> rfl
    rw [e]; exact hcli
  have hJsm : ∀ j, ContDiffOn ℝ ∞ (J j) U := fun j => by
    simp only [hJ]
    rcases c j with v | k
    · exact (contDiff_Lambda 1 0 _ _).contDiffOn
    · exact hH k
  have hJorth : ∀ j, ∀ θ ∈ U, ∀ x o, ⟪∇ (J j) θ, (G.family (fun z => z ^ r) ∅).field θ x o⟫ = 0 := by
    intro j θ hθ x o
    simp only [hJ]
    rcases c j with v | k
    · exact hΛorth v θ x o
    · exact horth k θ hθ x o
  -- independence persists near `θ₀`
  have hcont : ContinuousAt (fun θ j => ∇ (J j) θ) θ₀ :=
    continuousAt_pi.mpr fun j =>
      (Family.continuousOn_gradient hUo ((hJsm j).of_le (by simp))).continuousAt
        (hUo.mem_nhds hθU)
  obtain ⟨W, hWli, hWo, hθW⟩ := eventually_nhds_iff.mp (hcont.eventually hli₀.eventually)
  refine ⟨U ∩ W, fun θ hθ => hUs hθ.1, hUo.inter hWo, ⟨hθU, hθW⟩, _, hle, J, fun v => ?_,
    fun j => (hJsm j).mono Set.inter_subset_left, fun j => ?_, fun θ hθ => hWli θ hθ.2⟩
  · obtain ⟨j, hj⟩ := hcB v
    exact ⟨j, by simp only [hJ, hj, Sum.elim_inl]⟩
  · exact ⟨hUo.inter hWo, ((hJsm j).mono Set.inter_subset_left).of_le (by simp),
      fun θ hθ x _ o => hJorth j θ hθ.1 x o⟩

end ModGenericBalances

end Appendix

end ConservationLaws
