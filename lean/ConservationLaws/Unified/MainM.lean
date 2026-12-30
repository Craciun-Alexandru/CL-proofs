/-
The count for monomial activations without biases, case (M) of Proposition `app-m-prop:main`, and
Theorems `app-thm:monomial` (A) and `app-m-thm:ext` (i).
Paper: Appendix D (sections/appendix/d-monomial.tex), `app-sec:cases`.

Let `σ(z) = z^r` with an integer `r ≥ 2` and let `d = (d_0, …, d_h)`, `h ≥ 1`, have positive
widths with `d_0, …, d_{h-2} ≥ 2`, without biases. The width `d_{h-1}` of the last hidden layer
and the number `d_h` of outputs are arbitrary.

* `Unified.towerM_exists_le_lieDim_pre`: the rank condition for the coefficient fields of the
  network `(D 0, …, D L, D (L + 1))` with several outputs, evaluated at truncated power series.
* `layered.exists_le_lieRank_monomial_unified`: for `d_h = 1`, `K(θ) ≥ D - S` at some parameter
  (Proposition `app-m-prop:main`, case (M), with one output).
* `layered.monomial_partA_unified`: for `d_h = 1`, `K(θ) + S = D` outside the zero set of a
  real-analytic function which is not identically zero (Theorem `app-thm:monomial` (A)).
* `layered.monomial_partA_balances_unified`: for `d_h = 1`, near a generic parameter every
  conservation law is a function of the balances (Theorem `app-thm:monomial` (A), second
  sentence).
* `layered.exists_le_lieRank_several_outputs_unified`, `layered.monomial_several_outputs_unified`:
  the same count with `d_h` outputs (Theorem `app-m-thm:ext` (i)).
-/
import ConservationLaws.BalanceCount
import ConservationLaws.Unified.BridgeOutputs
import ConservationLaws.Unified.Good
import ConservationLaws.Unified.SeveralOutputs

set_option linter.unusedSectionVars false

namespace ConservationLaws

open scoped RealInnerProductSpace Gradient Topology ContDiff Classical
open Set Filter Module

namespace Unified

/-- **The rank condition with several outputs** (Theorem `app-m-thm:ext` (i), case (M) of
`app-sec:cases`): for `2 ≤ r`, widths `D 0, …, D L` with `D i ≥ 2` for `i < L`, `D L ≥ 1` and
`D (L + 1) ≥ 1` outputs, the coefficient fields of the outputs of the network with the activation
`z^r` in the hidden layers, evaluated at truncated power series of order `r`, have at some
parameter a Lie algebra whose value has dimension at least the number of parameters minus the
number of balances. -/
theorem towerM_exists_le_lieDim_pre {r : ℕ} (hr : 2 ≤ r) (D : ℕ → ℕ) (L : ℕ)
    (hd : ∀ i < L, 2 ≤ D i) (hL : 1 ≤ D L) (hq : 1 ≤ D (L + 1)) :
    ∃ θ : towerIdx D L ⊕ Fin (D (L + 1)) × Fin (D L) → ℝ,
      Fintype.card (towerIdx D L) + D (L + 1) * D L ≤
        lieDim (coeffFam r fun k : Inputs (D 0) × Fin (D (L + 1)) =>
          (towerM D r L).pre (D (L + 1)) k.1 k.2) θ
        + Fintype.card (towerM D r L).κ + Fintype.card (towerM D r L).τ := by
  cases L with
  | zero =>
    obtain ⟨θ, hθ⟩ := inputSys.le_lieDim_pre (n := D 0) (q := D (0 + 1)) (N := r) (by omega)
    exact ⟨θ, le_trans hθ (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))⟩
  | succ L =>
    have hg := towerM_good (d := D) hr le_rfl L fun i hi => hd i (by omega)
    have key : ∀ m, 1 ≤ m → ∃ θ : towerIdx D (L + 1) ⊕ Fin m × Fin (D (L + 1)) → ℝ,
        Fintype.card (towerIdx D (L + 1)) + m * D (L + 1) ≤
          lieDim (coeffFam r fun k : Inputs (D 0) × Fin m =>
            (towerM D r (L + 1)).pre m k.1 k.2) θ
          + Fintype.card (towerM D r (L + 1)).κ + Fintype.card (towerM D r (L + 1)).τ := by
      intro m hm
      obtain ⟨q, rfl⟩ : ∃ q, m = q + 1 := ⟨m - 1, by omega⟩
      obtain ⟨Pf, hPf, hPf'⟩ := FeatSys.exists_poly_free_layer (r := r) (by omega)
        (hd L (by omega)) (hg.nz _) hg.free0 (D (L + 1))
      exact FeatSys.exists_le_lieDim_pre (towerM D r (L + 1)) (by omega)
        (inputSys.linInput (D 0)) (hg.laws.layer _) (by omega) (fun _ _ h => h)
        (towerM_complete hr le_rfl (L + 1) hd hL)
        ⟨_, hg.lowerIndep.choose_spec.layer hg.nb_injective (by omega) (V := fun _ => 1)
          fun _ => ⟨⟨0, by omega⟩, one_ne_zero⟩⟩ ⟨Pf, hPf, hPf'⟩ q
    exact key _ hq

end Unified

namespace layered

variable {h : ℕ}

/-- **Proposition `app-m-prop:main`, case (M), with one output**: for `σ(z) = z^r`, `r ≥ 2`, and
`d = (d_0, …, d_h)`, `h ≥ 1`, with positive widths, `d_h = 1` and `d_0, …, d_{h-2} ≥ 2`, without
biases, there is a parameter with `K(θ) ≥ D - S`. The width `d_{h-1}` is arbitrary. -/
theorem exists_le_lieRank_monomial_unified {r : ℕ} (hr : 2 ≤ r) (hh : 1 ≤ h)
    (d : Fin (h + 1) → ℕ) (hpos : ∀ ℓ, 0 < d ℓ) (hlast : d (Fin.last h) = 1)
    (hd : ∀ ℓ : Fin (h + 1), ℓ.val + 1 < h → 2 ≤ d ℓ) :
    ∃ θ : (layered d False).Param,
      finrank ℝ (layered d False).Param
        ≤ ((layered d False).family (fun z => z ^ r) ∅).lieRank θ
          + Fintype.card (layered d False).Hidden := by
  refine layered.exists_le_lieRank_of_complete hh d hlast hpos (N := r)
    (Unified.towerM_complete hr le_rfl (h - 1) (fun i hi => ?_) ?_)
  · show 2 ≤ (if hi : i < h + 1 then d ⟨i, hi⟩ else 1)
    rw [dite_eq_left_of_eq_true (eq_true (by omega))]
    exact hd _ (by show i + 1 < h; omega)
  · show 1 ≤ (if hi : h - 1 < h + 1 then d ⟨h - 1, hi⟩ else 1)
    rw [dite_eq_left_of_eq_true (eq_true (by omega))]
    exact hpos _

/-- **Theorem `app-thm:monomial`, part (A)**, by the route of Proposition `app-m-prop:main`. Let
`σ(z) = z^r` with an integer `r ≥ 2`, and let `d = (d_0, …, d_h)`, `h ≥ 1`, have positive widths,
`d_h = 1` and `d_0, …, d_{h-2} ≥ 2`, without biases. Then there is a real-analytic function `g` on
the parameter space, not identically zero, such that `K(θ) + S = D` for every `θ` with
`g(θ) ≠ 0`. -/
theorem monomial_partA_unified {r : ℕ} (hr : 2 ≤ r) (hh : 1 ≤ h) (d : Fin (h + 1) → ℕ)
    (hpos : ∀ ℓ, 0 < d ℓ) (hlast : d (Fin.last h) = 1)
    (hd : ∀ ℓ : Fin (h + 1), ℓ.val + 1 < h → 2 ≤ d ℓ) :
    ∃ g : (layered d False).Param → ℝ, AnalyticOnNhd ℝ g univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 →
        ((layered d False).family (fun z => z ^ r) ∅).lieRank θ
          + Fintype.card (layered d False).Hidden = finrank ℝ (layered d False).Param := by
  have hσ : AnalyticOnNhd ℝ (fun z : ℝ => z ^ r) univ := fun z _ => analyticAt_id.pow _
  obtain ⟨θ₀, hθ₀⟩ := exists_le_lieRank_monomial_unified hr hh d hpos hlast hd
  obtain ⟨g, hg, hg0, hgK⟩ := (layered d False).exists_analytic_le_lieRank hσ θ₀
  refine ⟨g, hg, ⟨θ₀, hg0⟩, fun θ hθ => ?_⟩
  have hle := Graph.lieRank_add_card_hidden_le (G := layered d False) hσ
    (propertyH₀_monomial (n := r) (by omega)) (Or.inr rfl) θ
  have := hgK θ hθ
  omega

/-- **Theorem `app-thm:monomial` (A), second sentence**, by the route of Proposition
`app-m-prop:main`: under the hypotheses of `monomial_partA_unified` there is a real-analytic
`g ≢ 0` on the parameter space such that, at every parameter `θ₀` with `g(θ₀) ≠ 0` and no zero
coordinate, every `C¹` conservation law on an open set containing `θ₀` is near `θ₀` a `C¹`
function of the `S` balances `Λ_v`. -/
theorem monomial_partA_balances_unified {r : ℕ} (hr : 2 ≤ r) (hh : 1 ≤ h) (d : Fin (h + 1) → ℕ)
    (hpos : ∀ ℓ, 0 < d ℓ) (hlast : d (Fin.last h) = 1)
    (hd : ∀ ℓ : Fin (h + 1), ℓ.val + 1 < h → 2 ≤ d ℓ) :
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
  obtain ⟨g, hg, hg0, hgK⟩ := monomial_partA_unified hr hh d hpos hlast hd
  refine ⟨g, hg, hg0, fun θ₀ hgθ hθ U hU hθU H hHc hHorth => ?_⟩
  have hσ : AnalyticOnNhd ℝ (fun z : ℝ => z ^ r) univ := fun z _ => analyticAt_id.pow _
  have hH := propertyH₀_monomial (n := r) (by omega)
  refine Graph.exists_eq_comp_balances hσ hH (Or.inr rfl) (fun v hv => ?_) (hgK θ₀ hgθ) hU hθU
    hHc hHorth
  obtain ⟨a, ha⟩ := hv.1
  exact Or.inl ⟨a, ha, by
    rw [one_mul]
    exact Graph.weight_ne_zero_of_forall_ne_zero hθ ha⟩

/-- **Theorem `app-m-thm:ext` (i)**, lower bound, by the route of Proposition `app-m-prop:main`:
for `σ(z) = z^r`, `r ≥ 2`, and `d = (d_0, …, d_h)`, `h ≥ 1`, with positive widths and
`d_0, …, d_{h-2} ≥ 2`, without biases, there is a parameter with `K(θ) ≥ D - S`. The width
`d_{h-1}` of the last hidden layer and the number `d_h` of outputs are arbitrary. -/
theorem exists_le_lieRank_several_outputs_unified {r : ℕ} (hr : 2 ≤ r) (hh : 1 ≤ h)
    (d : Fin (h + 1) → ℕ) (hpos : ∀ ℓ, 0 < d ℓ)
    (hd : ∀ ℓ : Fin (h + 1), ℓ.val + 1 < h → 2 ≤ d ℓ) :
    ∃ θ : (layered d False).Param,
      finrank ℝ (layered d False).Param
        ≤ ((layered d False).family (fun z => z ^ r) ∅).lieRank θ
          + Fintype.card (layered d False).Hidden := by
  refine layered.exists_le_lieRank_of_pre hh d hpos (N := r)
    (Unified.towerM_exists_le_lieDim_pre hr _ (h - 1) (fun i hi => ?_) ?_ ?_)
  · show 2 ≤ (if hi : i < h + 1 then d ⟨i, hi⟩ else 1)
    rw [dite_eq_left_of_eq_true (eq_true (by omega))]
    exact hd _ (by show i + 1 < h; omega)
  · show 1 ≤ (if hi : h - 1 < h + 1 then d ⟨h - 1, hi⟩ else 1)
    rw [dite_eq_left_of_eq_true (eq_true (by omega))]
    exact hpos _
  · show 1 ≤ (if hi : h - 1 + 1 < h + 1 then d ⟨h - 1 + 1, hi⟩ else 1)
    rw [dite_eq_left_of_eq_true (eq_true (by omega))]
    exact hpos _

/-- **Theorem `app-m-thm:ext` (i)** (several outputs), by the route of Proposition
`app-m-prop:main`. Let `σ(z) = z^r` with an integer `r ≥ 2`, and let `d = (d_0, …, d_h)` with
`h ≥ 1`, positive widths and `d_0, …, d_{h-2} ≥ 2`, without biases; `d_{h-1}` and `d_h` are
arbitrary. Then there is a real-analytic function `g` on the parameter space, not identically
zero, such that `K(θ) + S = D` for every `θ` with `g(θ) ≠ 0`. -/
theorem monomial_several_outputs_unified {r : ℕ} (hr : 2 ≤ r) (hh : 1 ≤ h)
    (d : Fin (h + 1) → ℕ) (hpos : ∀ ℓ, 0 < d ℓ)
    (hd : ∀ ℓ : Fin (h + 1), ℓ.val + 1 < h → 2 ≤ d ℓ) :
    ∃ g : (layered d False).Param → ℝ, AnalyticOnNhd ℝ g univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 →
        ((layered d False).family (fun z => z ^ r) ∅).lieRank θ
          + Fintype.card (layered d False).Hidden = finrank ℝ (layered d False).Param := by
  have hσ : AnalyticOnNhd ℝ (fun z : ℝ => z ^ r) univ := fun z _ => analyticAt_id.pow _
  obtain ⟨θ₀, hθ₀⟩ := exists_le_lieRank_several_outputs_unified hr hh d hpos hd
  obtain ⟨g, hg, hg0, hgK⟩ := (layered d False).exists_analytic_le_lieRank hσ θ₀
  refine ⟨g, hg, ⟨θ₀, hg0⟩, fun θ hθ => ?_⟩
  have hle := Graph.lieRank_add_card_hidden_le (G := layered d False) hσ
    (propertyH₀_monomial (n := r) (by omega)) (Or.inr rfl) θ
  have := hgK θ hθ
  omega

end layered

end ConservationLaws
