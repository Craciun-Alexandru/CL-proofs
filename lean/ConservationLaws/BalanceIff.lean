/-
**Lemma `app-lem:balances`, the equivalence**: "`K = D - S` holds if and only if, near a generic
parameter, every conservation law is a function of the balances" (`sections/appendix/d-monomial.tex`).

Here `K` is the generic (maximal) value of `K(θ)`; since `K(θ) ≤ D - S` everywhere
(`Graph.lieRank_add_card_hidden_le`), "`K = D - S`" is "`K(θ) + S = D` for some `θ`".
"Near a generic parameter every law is a function of the balances" is the predicate
`Graph.BalanceComplete`: there is an analytic `g ≢ 0` such that near every `θ₀` with `g(θ₀) ≠ 0`
and no zero coordinate, every `C¹` law on an open set containing `θ₀` is near `θ₀` a `C¹` function
of the balances `Λ_v`. ("Generic" is "outside the zero set of an analytic `g ≢ 0` and of the
coordinate hyperplanes"; the paper says "outside a proper algebraic subset", which is a special
case for the direction `⟹` and a stronger hypothesis than needed for `⟸`.)

* `Family.card_le_of_eventuallyEq_comp`: if `n` functions with independent differentials at `θ₀`
  are near `θ₀` functions of `δ_1, …, δ_s` (differentiable), then `n ≤ s`.
* `Graph.balanceComplete_of_eq`: `K(θ₁) + S = D` for some `θ₁` ⟹ `BalanceComplete`.
* `Graph.eq_of_balanceComplete`: `BalanceComplete` ⟹ `K(θ₀) + S = D` for some `θ₀` (the converse:
  at a generic `θ₀` of maximal rank there are `D - K` laws with independent gradients
  (`Family.mgp_count`), all functions of the `S` balances, so `D - K ≤ S`).
* `Graph.balances_iff` and `layered.balances_iff` (**Lemma `app-lem:balances`**).
-/
import ConservationLaws.BalanceCount

set_option linter.unusedSectionVars false

namespace ConservationLaws

open scoped RealInnerProductSpace Gradient Topology ContDiff Classical
open Set Filter Module

namespace Family

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Functions of `s` functions have at most `s` independent differentials.** If
`H_1, …, H_n` have linearly independent differentials at `θ₀` and each `H_j` agrees near `θ₀`
with `Ψ_j(δ_1, …, δ_s)`, `Ψ_j` differentiable at `δ(θ₀)` and the `δ_v` differentiable at `θ₀`,
then `n ≤ s`. -/
theorem card_le_of_eventuallyEq_comp {n : ℕ} {κ : Type*} [Fintype κ] {H : Fin n → E → ℝ}
    {δ : κ → E → ℝ} {θ₀ : E} (hli : LinearIndependent ℝ fun j => fderiv ℝ (H j) θ₀)
    (hδ : ∀ v, DifferentiableAt ℝ (δ v) θ₀) (Ψ : Fin n → (κ → ℝ) → ℝ)
    (hΨ : ∀ j, DifferentiableAt ℝ (Ψ j) fun v => δ v θ₀)
    (heq : ∀ j, H j =ᶠ[𝓝 θ₀] fun θ => Ψ j fun v => δ v θ) : n ≤ Fintype.card κ := by
  let L : E →L[ℝ] (κ → ℝ) := ContinuousLinearMap.pi fun v => fderiv ℝ (δ v) θ₀
  have hL : HasFDerivAt (fun θ => fun v => δ v θ) L θ₀ :=
    hasFDerivAt_pi.2 fun v => (hδ v).hasFDerivAt
  have hmem : ∀ j, fderiv ℝ (H j) θ₀ ∈
      Submodule.span ℝ (range fun v => fderiv ℝ (δ v) θ₀) := by
    intro j
    have hd : fderiv ℝ (H j) θ₀ = (fderiv ℝ (Ψ j) fun v => δ v θ₀).comp L := by
      rw [(heq j).fderiv_eq]
      exact ((hΨ j).hasFDerivAt.comp θ₀ hL).fderiv
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun v => (fderiv ℝ (Ψ j) fun v => δ v θ₀) (Pi.single v 1), ?_⟩
    rw [hd]
    ext x
    have hx : L x = ∑ v, (fderiv ℝ (δ v) θ₀ x) • (Pi.single v (1 : ℝ) : κ → ℝ) := by
      ext w
      simp [L, Pi.single_apply]
    simp only [ContinuousLinearMap.comp_apply, hx, map_sum, map_smul, smul_eq_mul]
    simp [mul_comm]
  have h1 : Submodule.span ℝ (range fun j => fderiv ℝ (H j) θ₀) ≤
      Submodule.span ℝ (range fun v => fderiv ℝ (δ v) θ₀) :=
    Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact hmem j)
  have h2 := Submodule.finrank_mono h1
  rw [finrank_span_eq_card hli, Fintype.card_fin] at h2
  exact h2.trans (finrank_range_le_card _)

end Family

namespace Graph

variable {V : Type*} [Fintype V] {G : Graph V}

/-- **"Near a generic parameter every conservation law is a function of the balances"**
(Lemma `app-lem:balances`): there is a real-analytic `g ≢ 0` such that near every `θ₀` with
`g(θ₀) ≠ 0` and no zero coordinate, every `C¹` law on an open set containing `θ₀` is near `θ₀` a
`C¹` function of the balances `Λ_v = Λ^{p,q,r}_v`, `v` hidden. -/
def BalanceComplete (G : Graph V) (σ : ℝ → ℝ) (p q r : ℝ) : Prop :=
  ∃ g : G.Param → ℝ, AnalyticOnNhd ℝ g univ ∧ (∃ θ, g θ ≠ 0) ∧
    ∀ θ₀, g θ₀ ≠ 0 → (∀ i, θ₀ i ≠ 0) →
      ∀ (U : Set G.Param), IsOpen U → θ₀ ∈ U → ∀ H : G.Param → ℝ, ContDiffOn ℝ 1 H U →
        (∀ θ ∈ U, ∀ x o, ⟪∇ H θ, (G.family σ ∅).field θ x o⟫ = 0) →
        ∃ V' ∈ 𝓝 θ₀, ∃ W : Set (G.Hidden → ℝ), IsOpen W ∧ ∃ Ψ : (G.Hidden → ℝ) → ℝ,
          ContDiffOn ℝ 1 Ψ W ∧ ∀ θ ∈ V', (fun v : G.Hidden => Lambda p q r v.1 θ) ∈ W ∧
            H θ = Ψ fun v : G.Hidden => Lambda p q r v.1 θ

/-- `K = D - S` implies that near a generic parameter every law is a function of the balances. -/
theorem balanceComplete_of_eq {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ) {p q r : ℝ}
    (hH : PropertyH σ p q r) (hbias : (∀ v, G.IsHidden v → G.biased v) ∨ q = 0)
    {θ₁ : G.Param}
    (hK : (G.family σ ∅).lieRank θ₁ + Fintype.card G.Hidden = finrank ℝ G.Param) :
    G.BalanceComplete σ p q r := by
  obtain ⟨g, hg, hg0, hgK⟩ := G.exists_analytic_le_lieRank hσ θ₁
  refine ⟨g, hg, ⟨θ₁, hg0⟩, fun θ₀ hgθ hθ U hU hθU H hHc hHorth => ?_⟩
  have hK0 : (G.family σ ∅).lieRank θ₀ + Fintype.card G.Hidden = finrank ℝ G.Param := by
    have := lieRank_add_card_hidden_le hσ hH hbias θ₀
    have := hgK θ₀ hgθ
    omega
  refine exists_eq_comp_balances hσ hH hbias (fun v hv => ?_) hK0 hU hθU hHc hHorth
  by_cases hp : p = 0
  · have hq : q ≠ 0 := hH.pq_ne.resolve_left (not_not.mpr hp)
    rcases hbias with hb | hq0
    · exact Or.inr ⟨hb v hv, by rw [hp, zero_mul, zero_add]; exact hq⟩
    · exact absurd hq0 hq
  · obtain ⟨a, ha⟩ := hv.1
    exact Or.inl ⟨a, ha, mul_ne_zero hp (weight_ne_zero_of_forall_ne_zero hθ ha)⟩

/-- Near a generic parameter every law is a function of the balances implies `K = D - S`. -/
theorem eq_of_balanceComplete {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ) {p q r : ℝ}
    (hH : PropertyH σ p q r) (hbias : (∀ v, G.IsHidden v → G.biased v) ∨ q = 0)
    (hc : G.BalanceComplete σ p q r) :
    ∃ θ₀ : G.Param, (G.family σ ∅).lieRank θ₀ + Fintype.card G.Hidden = finrank ℝ G.Param := by
  obtain ⟨g, hg, ⟨θg, hθg⟩, hcomp⟩ := hc
  have hF := fun x o => G.contDiff_field hσ x o (n := ∞)
  -- a parameter of maximal rank
  have hbdd : BddAbove (range (G.family σ ∅).lieRank) :=
    ⟨finrank ℝ G.Param, by rintro _ ⟨θ, rfl⟩; exact Submodule.finrank_le _⟩
  obtain ⟨θm, hθm⟩ : ∃ θm, ∀ θ, (G.family σ ∅).lieRank θ ≤ (G.family σ ∅).lieRank θm := by
    obtain ⟨θm, hθm⟩ := Nat.sSup_mem (range_nonempty (G.family σ ∅).lieRank) hbdd
    exact ⟨θm, fun θ => hθm ▸ le_csSup hbdd ⟨θ, rfl⟩⟩
  set Km := (G.family σ ∅).lieRank θm
  have hO : IsOpen {θ | Km ≤ (G.family σ ∅).lieRank θ} := Family.isOpen_setOf_le_lieRank hF Km
  -- a generic parameter of maximal rank
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun θ =>
    (hg θ (mem_univ θ)).continuousAt
  have hc := dense_setOf_ne_zero (G := G) (κ := Empty) (fun j => j.elim) (fun j => j.elim)
    (fun j => j.elim)
  have hdense := (Family.dense_ne_zero_of_analytic hg hθg).inter_of_isOpen_left hc
    (isOpen_ne_fun hgc continuous_const)
  obtain ⟨θ₀, hθ₀O, hθ₀g, hθ₀c, -⟩ :=
    hdense.inter_open_nonempty _ hO ⟨θm, show Km ≤ Km from le_rfl⟩
  have hmax : ∀ θ, (G.family σ ∅).lieRank θ ≤ (G.family σ ∅).lieRank θ₀ := fun θ =>
    (hθm θ).trans hθ₀O
  have hK := Family.lieRank_eventually_eq_of_isMax hF hmax
  -- `D - K` laws with independent gradients, all functions of the balances
  obtain ⟨U, -, hUo, hθ₀U, H, hHc, hHorth, hli, -, -⟩ :=
    Family.exists_complete_laws hF hK univ_mem
  have hH1 : ∀ j, ContDiffOn ℝ 1 (H j) U := fun j => (hHc j).of_le (by exact_mod_cast le_top)
  have hθ₀c' : ∀ i, θ₀ i ≠ 0 := hθ₀c
  have hcj := fun j => hcomp θ₀ hθ₀g hθ₀c' U hUo hθ₀U (H j) (hH1 j) (hHorth j)
  choose V' hV' W hW Ψ hΨ hVW using hcj
  have hmemW : ∀ j, (fun v : G.Hidden => Lambda p q r v.1 θ₀) ∈ W j := fun j =>
    (hVW j θ₀ (mem_of_mem_nhds (hV' j))).1
  have hΨd : ∀ j, DifferentiableAt ℝ (Ψ j) fun v : G.Hidden => Lambda p q r v.1 θ₀ := fun j =>
    ((hΨ j).contDiffAt ((hW j).mem_nhds (hmemW j))).differentiableAt one_ne_zero
  have hδd : ∀ v : G.Hidden, DifferentiableAt ℝ (Lambda p q r v.1) θ₀ := fun v =>
    (contDiff_Lambda (G := G) p q r v.1 (n := 1)).differentiable one_ne_zero θ₀
  have hev : ∀ j, H j =ᶠ[𝓝 θ₀] fun θ => Ψ j fun v : G.Hidden => Lambda p q r v.1 θ := by
    intro j
    filter_upwards [hV' j] with θ hθ
    exact (hVW j θ hθ).2
  have hli' := Family.linearIndependent_gradient_iff.1 (hli θ₀ hθ₀U)
  have hle := Family.card_le_of_eventuallyEq_comp hli' hδd Ψ hΨd hev
  refine ⟨θ₀, ?_⟩
  have := lieRank_add_card_hidden_le hσ hH hbias θ₀
  have h3 := Submodule.finrank_le ((G.family σ ∅).lieEval θ₀)
  unfold Family.lieRank at this hle ⊢
  omega

/-- **Lemma `app-lem:balances`, the equivalence, for a graph**: for a real-analytic `σ` with
property (H) (every hidden neuron biased, or `q = 0`), `K = D - S` (that is, `K(θ) + S = D` for
some `θ`; `K(θ) + S ≤ D` always) if and only if near a generic parameter every conservation law
is a function of the balances. -/
theorem balances_iff {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ) {p q r : ℝ}
    (hH : PropertyH σ p q r) (hbias : (∀ v, G.IsHidden v → G.biased v) ∨ q = 0) :
    (∃ θ, (G.family σ ∅).lieRank θ + Fintype.card G.Hidden = finrank ℝ G.Param) ↔
      G.BalanceComplete σ p q r :=
  ⟨fun ⟨_, hθ⟩ => balanceComplete_of_eq hσ hH hbias hθ, eq_of_balanceComplete hσ hH hbias⟩

end Graph

namespace layered

variable {h : ℕ}

/-- **Lemma `app-lem:balances`** (last two claims): for the monomial network `σ(z) = z^r`,
`r ≥ 1`, with architecture `d` and without biases, `K = D - S` (`K(θ) + S = D` for some `θ`) if
and only if near a generic parameter every conservation law is a function of the balances
`δ_{ℓ,a} = -2 Λ_{ℓ,a}` (here `Λ_v = Λ^{1,0,r}_v`). -/
theorem balances_iff {r : ℕ} (hr : r ≠ 0) (d : Fin (h + 1) → ℕ) :
    (∃ θ, ((layered d False).family (fun z => z ^ r) ∅).lieRank θ
        + Fintype.card (layered d False).Hidden = finrank ℝ (layered d False).Param) ↔
      (layered d False).BalanceComplete (fun z => z ^ r) 1 0 r :=
  Graph.balances_iff (fun _ _ => analyticAt_id.pow _) (propertyH₀_monomial hr) (Or.inr rfl)

end layered

end ConservationLaws
