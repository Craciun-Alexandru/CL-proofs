/-
The generic rank of a network on a graph, and the count of Proposition `dag-prop:module` (b)
(sections/appendix/h-dag.tex).

* `DagGeneric.lieRank_generic`: the sentence of Section `dag-sec:setting` "in the analytic case the
  rank is locally constant at a generic parameter". For a real-analytic activation there is a
  real-analytic `g ≢ 0` on the parameter space such that at every `θ` with `g(θ) ≠ 0` the rank
  `K(θ)` takes its maximal value `K`, and `K` is constant near `θ`.
* `DagGeneric.module_laws_generic`: **Proposition `dag-prop:module` (b)**: for `σ(z) = z^r` and
  private modules `B_1, …, B_n` with pairwise disjoint sets `E(B_i)`, near a generic parameter
  there are `S + ∑ val(B_i)` independent conservation laws, and `K ≤ D - S - ∑ val(B_i)`.
  The laws come from the counting theorem `app-thm:MGP` (`Family.mgp_count`) and the bound
  `Graph.lieRank_add_card_hidden_add_sum_val_le`.
-/
import ConservationLaws.DagRank
import ConservationLaws.LawCount
import ConservationLaws.Generic

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Appendix

namespace DagGeneric

open scoped RealInnerProductSpace Gradient Topology Classical ContDiff
open Finset Module Graph

variable {V : Type*} [Fintype V] {G : Graph V}

/-- **The rank is locally constant at a generic parameter** (Section `dag-sec:setting`). Let `σ`
be real-analytic. There is a real-analytic function `g` on the parameter space, not identically
zero, such that at every `θ` with `g(θ) ≠ 0` the rank `K(θ)` is maximal, `K(θ') ≤ K(θ)` for all
`θ'`, and `K` is constant on a neighbourhood of `θ`. -/
theorem lieRank_generic {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) :
    ∃ g : G.Param → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 → (∀ θ', (G.family σ ∅).lieRank θ' ≤ (G.family σ ∅).lieRank θ) ∧
        ∀ᶠ θ' in 𝓝 θ, (G.family σ ∅).lieRank θ' = (G.family σ ∅).lieRank θ := by
  set F := G.family σ ∅
  have hle : ∀ θ, F.lieRank θ ≤ finrank ℝ G.Param := fun θ => Submodule.finrank_le _
  set P : ℕ → Prop := fun k => ∃ θ, k ≤ F.lieRank θ with hP
  set m := Nat.findGreatest P (finrank ℝ G.Param) with hm
  have hPm : P m := Nat.findGreatest_spec (P := P) (Nat.zero_le _) ⟨0, Nat.zero_le _⟩
  obtain ⟨θs, hθs⟩ := hPm
  have hmax : ∀ θ, F.lieRank θ ≤ m := fun θ =>
    Nat.le_findGreatest (P := P) (hle θ) ⟨θ, le_rfl⟩
  obtain ⟨g, hg, hg0, hgK⟩ := G.exists_analytic_le_lieRank hσ θs
  refine ⟨g, hg, ⟨θs, hg0⟩, fun θ hθ => ?_⟩
  have h1 : F.lieRank θs ≤ F.lieRank θ := hgK θ hθ
  have hmaxθ : ∀ θ', F.lieRank θ' ≤ F.lieRank θ := fun θ' => by
    have := hmax θ'
    omega
  exact ⟨hmaxθ, Family.lieRank_eventually_eq_of_isMax (fun x o => G.contDiff_field hσ x o) hmaxθ⟩

variable {ι : Type*} [Fintype ι] {B : ι → Finset V} {u t : ι → V}

/-- **Proposition `dag-prop:module` (b).** Let `σ(z) = z^r` with `r ≥ 1`, and let
`(B_i, u_i, t_i)` be private modules whose neurons carry no bias, with pairwise disjoint sets
`E(B_i)`. Then `K(θ) ≤ D - S - ∑_i val(B_i)` at every parameter, and there is a real-analytic
function `g ≢ 0` on the parameter space such that near every `θ₀` with `g(θ₀) ≠ 0` there are
`S + ∑_i val(B_i)` independent conservation laws: in every neighbourhood of `θ₀` there is an
open neighbourhood `U` of `θ₀` carrying `S + ∑_i val(B_i)` smooth conservation laws with
linearly independent gradients at every point of `U`. -/
theorem module_laws_generic (M : ∀ i, G.IsPrivateModule (B i) (u i) (t i)) {r : ℕ} (hr : r ≠ 0)
    (hunb : ∀ i, ∀ b ∈ B i, ¬ G.biased b)
    (hdisj : ∀ i j, i ≠ j → Disjoint (G.moduleEdges (B i)) (G.moduleEdges (B j))) :
    (∀ θ, (G.family (fun z => z ^ r) ∅).lieRank θ
        ≤ finrank ℝ G.Param - Fintype.card G.Hidden - ∑ i, G.val (B i)) ∧
    ∃ g : G.Param → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ₀, g θ₀ ≠ 0 → ∀ s ∈ 𝓝 θ₀, ∃ U ⊆ s, IsOpen U ∧ θ₀ ∈ U ∧
        ∃ H : Fin (Fintype.card G.Hidden + ∑ i, G.val (B i)) → G.Param → ℝ,
          (∀ j, ContDiffOn ℝ ∞ (H j) U) ∧ (∀ j, (G.family (fun z => z ^ r) ∅).IsLaw U (H j)) ∧
          ∀ θ ∈ U, LinearIndependent ℝ fun j => ∇ (H j) θ := by
  have hσ : AnalyticOnNhd ℝ (fun z : ℝ => z ^ r) Set.univ := fun z _ => analyticAt_id.pow r
  have hbound := fun θ => lieRank_add_card_hidden_add_sum_val_le M hr hunb hdisj θ
  refine ⟨fun θ => by have := hbound θ; omega, ?_⟩
  obtain ⟨g, hg, hg0, hgen⟩ := lieRank_generic (G := G) hσ
  refine ⟨g, hg, hg0, fun θ₀ hθ₀ s hs => ?_⟩
  have hex := (Family.mgp_count.{_, _, _, 0} (fun x o => G.contDiff_field hσ x o)
    (hgen θ₀ hθ₀).2).1
  obtain ⟨U, hUs, hUo, hθU, H, hH, horth, hli⟩ := hex s hs
  have hle : Fintype.card G.Hidden + ∑ i, G.val (B i)
      ≤ finrank ℝ G.Param - (G.family (fun z => z ^ r) ∅).lieRank θ₀ := by
    have := hbound θ₀
    omega
  refine ⟨U, hUs, hUo, hθU, fun j => H (Fin.castLE hle j), fun j => hH _, fun j => ?_,
    fun θ hθ => (hli θ hθ).comp _ (Fin.castLE_injective hle)⟩
  exact ⟨hUo, (hH _).of_le (by simp), fun θ hθ x _ o => horth _ θ hθ x o⟩

end DagGeneric

end Appendix

end ConservationLaws
