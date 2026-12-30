/-
Theorem `app-thm:kernel` (d) (sections/appendix/c-no-laws.tex, Section `app-sec:kernel`): let
`σ` be rational, analytic on `ℝ` (no real poles) and not a polynomial. Then `N(θ) = 0` for
generic `θ`, for every layered network `(d_0, …, d_h)`, with and without biases.

The proof here follows the route of the library and not the paper's proof by poles on the
Riemann sphere:

* scalar input (`d_0 = 1`): the kernel is zero at the parameter `Dilation.θ0` with the scales
  `Λ^k` of Section `an-retained` of `c2-analytic.tex` ("Nonpolynomial rational `σ` without real
  poles"); `Dilation.kernel_θ0_ratData` restates the kernel part of
  `AnalyticStatement.fullRankScalar_of_ratData`.
* several inputs and outputs: the paper restricts "to one input axis and one output at a
  time". Here `Graph.kernel_eq_bot_of_cover`: if the sub-networks cover all edges and biases and
  their kernels vanish at the restricted parameter, the kernel vanishes
  (`Graph.IsSub.restrB_mem_kernel` is Lemma `app-m-lem:glue` for the kernel); the generic
  conditions of the sub-networks are imposed together (`Graph.exists_kernel_eq_bot_of_cover`).

* `layered.exists_kernel_eq_bot_rat`, `layered.kernel_eq_bot_generic_rat`.
-/
import ConservationLaws.Dilation.RationalClass
import ConservationLaws.ScalarReduction

set_option linter.unusedSectionVars false

namespace ConservationLaws

open scoped RealInnerProductSpace Topology Classical
open Finset Module

namespace Graph

open Bi

variable {V V' : Type*} [Fintype V] [Fintype V'] {G : Graph V} {G' : Graph V'}

/-- **Lemma `app-m-lem:glue` for the kernel.** The restriction of an element of `N(θ)` to a
sub-network lies in the kernel of the sub-network at the restricted parameter. -/
theorem IsSub.restrB_mem_kernel {ι : V' → V} (hs : IsSub G G' ι) {σ : ℝ → ℝ}
    (hσ : Differentiable ℝ σ) {θ ξ : G.Param} (hξ : ξ ∈ (G.family σ ∅).kernel θ) :
    restrB (G' := G') ι ξ ∈ (G'.family σ ∅).kernel (restrB ι θ) := by
  intro x' _ o'
  rw [real_inner_comm, ← inner_extB hs.inj hs.adj hs.bi, ← hs.field_eq hσ θ x' o',
    real_inner_comm]
  exact hξ _ (fun _ _ => Set.notMem_empty _) _

/-- **The kernel vanishes if it vanishes on a cover by sub-networks.** -/
theorem kernel_eq_bot_of_cover {J : Type*} (ι : J → V' → V) (hs : ∀ j, IsSub G G' (ι j))
    (hedge : ∀ a v, G.adj a v → ∃ j a' v', ι j a' = a ∧ ι j v' = v)
    (hbias : ∀ v, G.biased v → ∃ j v', ι j v' = v)
    {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) {θ : G.Param}
    (hker : ∀ j, (G'.family σ ∅).kernel (restrB (ι j) θ) = ⊥) :
    (G.family σ ∅).kernel θ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro ξ hξ
  have hz : ∀ j, restrB (G' := G') (ι j) ξ = 0 := by
    intro j
    have h1 := (hs j).restrB_mem_kernel hσ hξ
    rw [hker j, Submodule.mem_bot] at h1
    exact h1
  refine ext_weight_bias (fun a v => ?_) (fun v => ?_)
  · rw [weight_zero]
    by_cases hav : G.adj a v
    · obtain ⟨j, a', v', rfl, rfl⟩ := hedge a v hav
      rw [← weight_restrB (G' := G') (hs j).adj, hz j, weight_zero]
    · exact weight_of_not_adj ξ hav
  · rw [bias_zero]
    by_cases hb : G.biased v
    · obtain ⟨j, v', rfl⟩ := hbias v hb
      rw [← bias_restrB (G' := G') (hs j).bi, hz j, bias_zero]
    · exact bias_of_not_biased ξ hb

/-- **The reduction of the kernel to sub-networks** ("Restrict to one input axis and one output
at a time. The finitely many generic conditions which result can be imposed together"): if the
kernel of the sub-network `G'` vanishes at one parameter, the kernel of `G` vanishes at some
parameter. -/
theorem exists_kernel_eq_bot_of_cover {J : Type*} [Finite J] (ι : J → V' → V)
    (hs : ∀ j, IsSub G G' (ι j))
    (hedge : ∀ a v, G.adj a v → ∃ j a' v', ι j a' = a ∧ ι j v' = v)
    (hbias : ∀ v, G.biased v → ∃ j v', ι j v' = v)
    {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) {θ' : G'.Param}
    (hθ' : (G'.family σ ∅).kernel θ' = ⊥) :
    ∃ θ : G.Param, (G.family σ ∅).kernel θ = ⊥ := by
  obtain ⟨g, hg, hg0, hgk⟩ := G'.exists_analytic_kernel_eq_bot hσ hθ'
  obtain ⟨θ, hθ1, -⟩ := (dense_restrB_ne_zero ι hs hg hg0).nonempty
  exact ⟨θ, kernel_eq_bot_of_cover ι hs hedge hbias
    (fun z => (hσ z (Set.mem_univ z)).differentiableAt)
    fun j => hgk _ (Set.mem_iInter.mp hθ1 j)⟩

end Graph

namespace Dilation

open _root_.ConservationLaws.Dilation Polynomial

variable {σ : ℝ → ℝ}

/-- **The kernel at `θ0` for a rational activation, scalar input** (Section `an-retained` of
`c2-analytic.tex`): for `σ = A/B` in lowest terms, without real poles and not a polynomial, the
kernel vanishes at the parameter `θ0` with the scales `Λ^k`, with or without biases. This is the
kernel part of `AnalyticStatement.fullRankScalar_of_ratData`. -/
theorem kernel_θ0_ratData (D : RatData σ) (wb : Prop) {h : ℕ} {d : Fin (h + 1) → ℕ}
    (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) (hh : 0 < h) :
    ((layered d wb).family σ ∅).kernel (θ0 d wb (fun _ => D.sc)) = ⊥ := by
  have hinv : ∀ n, RInv (Dilation.LT σ (dn d) (fun _ => D.sc) n).1
      (Vr σ (dn d) (fun _ => D.sc) n) := by
    intro n
    induction n with
    | zero => exact rinv_zero
    | succ n ih => exact rinv_next D ih (dn_pos hd (n + 1)) (sep_rat D ih _)
  have hV : VarSpaces σ d (fun _ => D.sc) (Vr σ (dn d) (fun _ => D.sc)) := by
    refine ⟨?_, ?_, fun n => ?_, fun n k hk => ?_, fun n k hk v hv => ?_,
      fun n => sep_rat D (hinv n) _⟩
    · exact Submodule.subset_span (by simp)
    · exact Submodule.subset_span (by simp)
    · exact (le_sup_left : _ ≤ minSpace σ _ _ _ _) (Submodule.subset_span rfl)
    · refine (le_sup_right : _ ≤ minSpace σ _ _ _ _) ?_
      refine (le_iSup (fun k : Fin (dn d (n + 1)) =>
        (Submodule.span ℝ {fun x => σ (D.sc k * (Dilation.LT σ (dn d) (fun _ => D.sc) n).1 x)}
          ⊔ (Vr σ (dn d) (fun _ => D.sc) n).map (LinearMap.mulLeft ℝ
            (fun x => deriv σ (D.sc k * (Dilation.LT σ (dn d) (fun _ => D.sc) n).1 x)))))
        ⟨k, hk⟩) ?_
      exact le_sup_left (a := Submodule.span ℝ
        {fun x => σ (D.sc k * (Dilation.LT σ (dn d) (fun _ => D.sc) n).1 x)})
        (Submodule.subset_span rfl)
    · refine (le_sup_right : _ ≤ minSpace σ _ _ _ _) ?_
      refine (le_iSup (fun k : Fin (dn d (n + 1)) =>
        (Submodule.span ℝ {fun x => σ (D.sc k * (Dilation.LT σ (dn d) (fun _ => D.sc) n).1 x)}
          ⊔ (Vr σ (dn d) (fun _ => D.sc) n).map (LinearMap.mulLeft ℝ
            (fun x => deriv σ (D.sc k * (Dilation.LT σ (dn d) (fun _ => D.sc) n).1 x)))))
        ⟨k, hk⟩) ?_
      exact le_sup_right (b := (Vr σ (dn d) (fun _ => D.sc) n).map (LinearMap.mulLeft ℝ
        (fun x => deriv σ (D.sc k * (Dilation.LT σ (dn d) (fun _ => D.sc) n).1 x))))
        ⟨v, hv, rfl⟩
  exact kernel_θ0' D.analytic hd hV hd0 hh

end Dilation

namespace layered

variable {h : ℕ}

/-- **The reduction of the kernel to scalar input and scalar output**, for a real-analytic
activation, with or without biases: if the kernel of the architecture `(1, d_1, …, d_{h-1}, 1)`
vanishes at one parameter, the kernel of `(d_0, …, d_h)` vanishes at some parameter. -/
theorem exists_kernel_eq_bot_of_scalar (d : Fin (h + 1) → ℕ) (hd : ∀ ℓ, 0 < d ℓ) (hh : 0 < h)
    (wb : Prop) {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ)
    (θ' : (layered (sc d) wb).Param)
    (hθ' : ((layered (sc d) wb).family σ ∅).kernel θ' = ⊥) :
    ∃ θ : (layered d wb).Param, ((layered d wb).family σ ∅).kernel θ = ⊥ :=
  Graph.exists_kernel_eq_bot_of_cover (G := layered d wb) (G' := layered (sc d) wb)
    (fun j : Fin (d 0) × Fin (d (Fin.last h)) => embS d j.1 j.2)
    (fun j => isSub_embS hd hh wb j.1 j.2) (cover_edge hd wb) (cover_bias hd hh wb) hσ hθ'

/-- **Theorem `app-thm:kernel` (d), one parameter.** Let `σ` be rational without real poles
and not a polynomial. Every layered network `(d_0, …, d_h)` with `h ≥ 1`, with biases
(`wb = True`) or without (`wb = False`), has a parameter with `N(θ) = 0`. -/
theorem exists_kernel_eq_bot_rat {σ : ℝ → ℝ} (hr : AnalyticStatement.IsRat σ)
    (hp : ¬ AnalyticStatement.IsPoly σ) (wb : Prop) (d : Fin (h + 1) → ℕ) (hd : ∀ ℓ, 0 < d ℓ)
    (hh : 0 < h) : ∃ θ : (layered d wb).Param, ((layered d wb).family σ ∅).kernel θ = ⊥ := by
  obtain ⟨D⟩ := Dilation.exists_ratData hr hp
  exact exists_kernel_eq_bot_of_scalar d hd hh wb D.analytic _
    (Dilation.kernel_θ0_ratData D wb (sc_pos hd) (sc_zero d) hh)

/-- **Theorem `app-thm:kernel` (d).** Let `σ` be rational without real poles and not a
polynomial. For every layered network `(d_0, …, d_h)` with `h ≥ 1`, with biases (`wb = True`)
or without (`wb = False`), `N(θ) = 0` for generic `θ`: there is a real-analytic `g ≢ 0` on the
parameter space with `N(θ) = 0` wherever `g(θ) ≠ 0`. -/
theorem kernel_eq_bot_generic_rat {σ : ℝ → ℝ} (hr : AnalyticStatement.IsRat σ)
    (hp : ¬ AnalyticStatement.IsPoly σ) (wb : Prop) (d : Fin (h + 1) → ℕ) (hd : ∀ ℓ, 0 < d ℓ)
    (hh : 0 < h) :
    ∃ g : (layered d wb).Param → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 → ((layered d wb).family σ ∅).kernel θ = ⊥ := by
  obtain ⟨D⟩ := Dilation.exists_ratData hr hp
  obtain ⟨θ₀, h0⟩ := exists_kernel_eq_bot_rat hr hp wb d hd hh
  obtain ⟨g, hg, hg0, hgk⟩ := (layered d wb).exists_analytic_kernel_eq_bot D.analytic h0
  exact ⟨g, hg, ⟨θ₀, hg0⟩, hgk⟩

end layered

end ConservationLaws
