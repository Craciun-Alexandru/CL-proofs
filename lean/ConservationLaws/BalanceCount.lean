/-
**Laws as functions of the balances**: Lemma `app-lem:balances` ("`K = D - S` holds if and only if,
near a generic parameter, every conservation law is a function of the balances", the direction
"`K = D - S` ⟹ …") and Theorem `app-thm:monomial` (A), second sentence ("Equivalently, near a
generic parameter every conservation law is a function of the balances").

Paper: `sections/appendix/d-monomial.tex`. The proof there: "the last two claims follow from
Theorem `app-thm:MGP` and a dimension count". Here: `Family.exists_eq_comp_of_laws`
(`LawCountBasis.lean`), whose proof is exactly this (`C¹` laws are orthogonal to `ev_θ 𝔏`, the `S`
balance gradients are independent and span `(ev_θ 𝔏)^⊥` when `K(θ) = D - S`).

* `Graph.exists_eq_comp_balances`: for a real-analytic `σ` with property (H) (with biases at all
  hidden neurons, or `q = 0`), at a parameter `θ₀` with `K(θ₀) + S = D` at which the balances are
  nondegenerate, every `C¹` law on an open set containing `θ₀` is near `θ₀` a `C¹` function of the
  `S` balances `Λ_v`, `v` hidden.
* `layered.monomial_partA_balances`: **Theorem `app-thm:monomial` (A), second sentence**: for
  `σ(z) = z^r`, `r ≥ 2`, `d = (d_0, …, d_{h-1}, 1)`, `h ≥ 2`, `d_0, …, d_{h-1} ≥ 2`, without biases,
  there is a real-analytic `g ≢ 0` such that near every parameter `θ₀` with `g(θ₀) ≠ 0` and no zero
  coordinate, every `C¹` law is a `C¹` function of the balances.
* `complete_laws_of_exp`: **Theorem `thm:complete`, "More precisely, any conservation law `H` can be
  written locally as `H(θ) = g((Λ_{ℓ,k}(θ))_{ℓ,k})`"**, for fully connected networks with biases,
  given the hypothesis `ExpKernelStatement` of `Complete.lean` (the exponential case,
  Theorem `app-thm:exp` (a), not formalized; it is not used for powers).
-/
import ConservationLaws.LawCountBasis
import ConservationLaws.MonomialCount
import ConservationLaws.DagRank
import ConservationLaws.Complete
import ConservationLaws.BottleneckCount

set_option linter.unusedSectionVars false

namespace ConservationLaws

open scoped RealInnerProductSpace Gradient Topology ContDiff Classical
open Set Filter Module

namespace Graph

variable {V : Type*} [Fintype V] {G : Graph V}

/-- **Every law is a function of the balances where `K = D - S`** (Lemma `app-lem:balances`, the
direction "`K = D - S` ⟹ every law is a function of the balances"). Let `σ` be real-analytic with
property (H) for `(p, q, r)`, with every hidden neuron biased or `q = 0`. Let `θ₀` be a parameter
with `K(θ₀) + S = D` at which the balances are nondegenerate. Then every `C¹` conservation law `H`
on an open set `U ∋ θ₀` is, near `θ₀`, a `C¹` function of the balances `Λ_v`, `v` hidden. -/
theorem exists_eq_comp_balances {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ) {p q r : ℝ}
    (hH : PropertyH σ p q r) (hbias : (∀ v, G.IsHidden v → G.biased v) ∨ q = 0) {θ₀ : G.Param}
    (hnd : ∀ v, G.IsHidden v →
      (∃ a, G.adj a v ∧ p * weight θ₀ a v ≠ 0) ∨ (G.biased v ∧ p * bias θ₀ v + q ≠ 0))
    (hK : (G.family σ ∅).lieRank θ₀ + Fintype.card G.Hidden = finrank ℝ G.Param)
    {U : Set G.Param} (hU : IsOpen U) (hθ₀ : θ₀ ∈ U) {H : G.Param → ℝ} (hHc : ContDiffOn ℝ 1 H U)
    (hHorth : ∀ θ ∈ U, ∀ x o, ⟪∇ H θ, (G.family σ ∅).field θ x o⟫ = 0) :
    ∃ V' ∈ 𝓝 θ₀, ∃ W : Set (G.Hidden → ℝ), IsOpen W ∧ ∃ Ψ : (G.Hidden → ℝ) → ℝ,
      ContDiffOn ℝ 1 Ψ W ∧ ∀ θ ∈ V', (fun v : G.Hidden => Lambda p q r v.1 θ) ∈ W ∧
        H θ = Ψ fun v : G.Hidden => Lambda p q r v.1 θ := by
  have hF := fun x o => G.contDiff_field hσ x o (n := ∞)
  have hKd : ∀ z, z ∉ (∅ : Set ℝ) → DifferentiableAt ℝ σ z :=
    fun z _ => (hσ z (mem_univ z)).differentiableAt
  -- `K` is locally constant at `θ₀`: lower semicontinuity and `K ≤ D - S` everywhere
  have hloc : ∀ᶠ θ in 𝓝 θ₀, (G.family σ ∅).lieRank θ = (G.family σ ∅).lieRank θ₀ := by
    filter_upwards [(Family.isOpen_setOf_le_lieRank hF ((G.family σ ∅).lieRank θ₀)).mem_nhds
      (show (G.family σ ∅).lieRank θ₀ ≤ (G.family σ ∅).lieRank θ₀ from le_rfl)] with θ hθ
    have := lieRank_add_card_hidden_le hσ hH hbias θ
    have h2 : (G.family σ ∅).lieRank θ₀ ≤ (G.family σ ∅).lieRank θ := hθ
    omega
  exact Family.exists_eq_comp_of_laws hF hloc hU hθ₀
    (δ := fun v : G.Hidden => Lambda p q r v.1) (fun v => (contDiff_Lambda p q r v.1).contDiffOn)
    (fun v θ _ x o => by
      rw [gradient_Lambda]
      exact inner_zeta_field hH hKd v.2 (hbias.imp (fun h => h v.1 v.2) id)
        (fun _ _ => notMem_empty _) o)
    (linearIndependent_gradient_Lambda p q r θ₀ hnd) hK hHc hHorth

end Graph

namespace layered

variable {h : ℕ}

/-- **Theorem `app-thm:monomial` (A), second sentence**: "near a generic parameter every
conservation law is a function of the balances". Let `σ(z) = z^r` with an integer `r ≥ 2` and
`d = (d_0, …, d_{h-1}, 1)` with `h ≥ 2`, `d_0, …, d_{h-1} ≥ 2`, without biases. There is a
real-analytic function `g ≢ 0` on the parameter space such that, at every parameter `θ₀` with
`g(θ₀) ≠ 0` and no zero coordinate, every `C¹` conservation law on an open set containing `θ₀`
is near `θ₀` a `C¹` function of the `S` balances `Λ_v` (`p = 1`, `q = 0`). -/
theorem monomial_partA_balances {r : ℕ} (hr : 2 ≤ r) (hh : 2 ≤ h) (d : Fin (h + 1) → ℕ)
    (hlast : d (Fin.last h) = 1) (hd : ∀ ℓ : Fin (h + 1), ℓ.val < h → 2 ≤ d ℓ) :
    ∃ g : (layered d False).Param → ℝ, AnalyticOnNhd ℝ g univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ₀, g θ₀ ≠ 0 → (∀ i, θ₀ i ≠ 0) →
        ∀ (U : Set (layered d False).Param), IsOpen U → θ₀ ∈ U →
        ∀ H : (layered d False).Param → ℝ, ContDiffOn ℝ 1 H U →
          (∀ θ ∈ U, ∀ x o,
            ⟪∇ H θ, ((layered d False).family (fun z => z ^ r) ∅).field θ x o⟫ = 0) →
          ∃ V' ∈ 𝓝 θ₀, ∃ W : Set ((layered d False).Hidden → ℝ), IsOpen W ∧
            ∃ Ψ : ((layered d False).Hidden → ℝ) → ℝ, ContDiffOn ℝ 1 Ψ W ∧
              ∀ θ ∈ V', (fun v : (layered d False).Hidden => Graph.Lambda 1 0 r v.1 θ) ∈ W ∧
                H θ = Ψ fun v : (layered d False).Hidden => Graph.Lambda 1 0 r v.1 θ := by
  obtain ⟨g, hg, hg0, hgK⟩ := monomial_partA hr hh d hlast hd
  refine ⟨g, hg, hg0, fun θ₀ hgθ hθ U hU hθU H hHc hHorth => ?_⟩
  have hσ : AnalyticOnNhd ℝ (fun z : ℝ => z ^ r) univ := fun z _ => analyticAt_id.pow _
  have hH := propertyH₀_monomial (n := r) (by omega)
  refine Graph.exists_eq_comp_balances hσ hH (Or.inr rfl) (fun v hv => ?_) (hgK θ₀ hgθ) hU hθU
    hHc hHorth
  obtain ⟨a, ha⟩ := hv.1
  exact Or.inl ⟨a, ha, by
    rw [one_mul]
    exact Graph.weight_ne_zero_of_forall_ne_zero hθ ha⟩

end layered

/-- **Theorem `thm:complete`** (Completeness), the form "any conservation law `H` can be written
locally as `H(θ) = g((Λ_{ℓ,k}(θ))_{ℓ,k})` for some `C¹` function `g`", given `ExpKernelStatement`
(used only for exponentials). Let `σ` be real-analytic, not affine, with property (H) for
`(p, q, r)`, and `d = (d_0, …, d_h)`, `h ≥ 1`, with biases. There is a real-analytic `g ≢ 0` on the
parameter space such that near every parameter `θ₀` with `g(θ₀) ≠ 0` and no zero coordinate, every
`C¹` law on an open set containing `θ₀` is a `C¹` function of the `S` functions `Λ_v = Λ_{ℓ,k}`.
Together with `K(θ₀) + S = D` (`complete_of_exp`) and `Family.mgp_count` this is "exactly `S`
independent conservation laws near a generic parameter". -/
theorem complete_laws_of_exp (hexp : ExpKernelStatement) {σ : ℝ → ℝ}
    (hσ : AnalyticOnNhd ℝ σ univ) (hna : ¬ ∃ a b : ℝ, σ = fun z => a * z + b) {p q r : ℝ}
    (hH : PropertyH σ p q r) {h : ℕ} (hh : 1 ≤ h) (d : Fin (h + 1) → ℕ) (hd : ∀ ℓ, 0 < d ℓ) :
    ∃ g : (layered d True).Param → ℝ, AnalyticOnNhd ℝ g univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ₀, g θ₀ ≠ 0 → (∀ i, θ₀ i ≠ 0) →
        ∀ (U : Set (layered d True).Param), IsOpen U → θ₀ ∈ U →
        ∀ H : (layered d True).Param → ℝ, ContDiffOn ℝ 1 H U →
          (∀ θ ∈ U, ∀ x o, ⟪∇ H θ, ((layered d True).family σ ∅).field θ x o⟫ = 0) →
          ∃ V' ∈ 𝓝 θ₀, ∃ W : Set ((layered d True).Hidden → ℝ), IsOpen W ∧
            ∃ Ψ : ((layered d True).Hidden → ℝ) → ℝ, ContDiffOn ℝ 1 Ψ W ∧
              ∀ θ ∈ V', (fun v : (layered d True).Hidden => Graph.Lambda p q r v.1 θ) ∈ W ∧
                H θ = Ψ fun v : (layered d True).Hidden => Graph.Lambda p q r v.1 θ := by
  obtain ⟨g, hg, hg0, hgK⟩ := complete_of_exp hexp hσ hna ⟨p, q, r, hH⟩ hh d hd
  refine ⟨g, hg, hg0, fun θ₀ hgθ hθ U hU hθU H hHc hHorth => ?_⟩
  refine Graph.exists_eq_comp_balances hσ hH (Or.inl (layered.biased_of_isHidden d))
    (fun v hv => ?_) (hgK θ₀ hgθ) hU hθU hHc hHorth
  by_cases hp : p = 0
  · have hq : q ≠ 0 := hH.pq_ne.resolve_left (not_not.mpr hp)
    exact Or.inr ⟨layered.biased_of_isHidden d v hv, by rw [hp, zero_mul, zero_add]; exact hq⟩
  · obtain ⟨a, ha⟩ := hv.1
    exact Or.inl ⟨a, ha, mul_ne_zero hp (Graph.weight_ne_zero_of_forall_ne_zero hθ ha)⟩

namespace layered

variable {h : ℕ}

/-- **Theorem `thm:monomial`, second statement, as a count of laws** (`eq:excess`: "besides the `S`
balances there are exactly `∑_{ℓ>q} d_ℓ d_{ℓ-1} - ∑_{q<ℓ<h} d_ℓ - 1` further independent laws";
`app-thm:monomial` (B)). In the setting of `layered.monomial_count`, there is a real-analytic
`g ≢ 0` such that at every `θ₀` with `g(θ₀) ≠ 0` the Lie rank is locally constant and
`D - K(θ₀) = S + ∑_{ℓ=q+1}^{h} d_ℓ (d_{ℓ-1} - 1)`; so by `Family.mgp_count` there are exactly that
many independent laws near `θ₀` (existence with independent gradients, and no more), and by
`Family.exists_complete_laws` every law is near `θ₀` a function of them. -/
theorem monomial_count_laws {r : ℕ} (hr : 2 ≤ r) (hh : 1 ≤ h) (d : Fin (h + 1) → ℕ)
    (hpos : ∀ ℓ, 0 < d ℓ) (hlast : d (Fin.last h) = 1) {q : ℕ} (hqh : q ≤ h)
    (hdq : d ⟨q, by omega⟩ = 1) (hmin : ∀ ℓ : Fin (h + 1), ℓ.val < q → 2 ≤ d ℓ) :
    ∃ g : (layered d False).Param → ℝ, AnalyticOnNhd ℝ g univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ₀, g θ₀ ≠ 0 →
        (∀ᶠ θ in 𝓝 θ₀, ((layered d False).family (fun z => z ^ r) ∅).lieRank θ
          = ((layered d False).family (fun z => z ^ r) ∅).lieRank θ₀) ∧
        finrank ℝ (layered d False).Param
          - ((layered d False).family (fun z => z ^ r) ∅).lieRank θ₀
          = Fintype.card (layered d False).Hidden
            + ∑ ℓ : Fin h, (if q ≤ ℓ.val then d ℓ.succ * (d ℓ.castSucc - 1) else 0) := by
  obtain ⟨g, hg, hg0, hgK⟩ := monomial_count hr hh d hpos hlast hqh hdq hmin
  refine ⟨g, hg, hg0, fun θ₀ hgθ => ⟨?_, by have := hgK θ₀ hgθ; omega⟩⟩
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun θ =>
    (hg θ (mem_univ θ)).continuousAt
  filter_upwards [(isOpen_ne_fun hgc continuous_const).mem_nhds hgθ] with θ hθ
  have h1 := hgK θ hθ
  have h2 := hgK θ₀ hgθ
  omega

end layered

end ConservationLaws
