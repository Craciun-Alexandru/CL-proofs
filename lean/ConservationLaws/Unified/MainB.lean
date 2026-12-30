/-
The count for monomial activations without biases with a layer of width one: Theorem
`app-thm:monomial` (B) and Theorem `thm:monomial`, equation `eq:excess`, with the lower bound of
part (A) taken from case (M) of Proposition `app-m-prop:main`.
Paper: Appendix D (sections/appendix/d-monomial.tex), `app-sec:cases`, `app-sec:bottleneck`.

Let `σ(z) = z^r` with an integer `r ≥ 2`, let `d = (d_0, …, d_h)` have positive widths with
`d_h = 1`, without biases, and let `d_q = 1` with `d_0, …, d_{q-2} ≥ 2`.

* `layered.monomial_partB_unified`: for `1 ≤ q < h`, `K(θ) = 1 + ∑_{ℓ=1}^{q} d_ℓ (d_{ℓ-1} - 1)`
  at a generic parameter.
* `layered.monomial_count_unified`: for `0 ≤ q ≤ h`,
  `K + S + ∑_{ℓ=q+1}^{h} d_ℓ (d_{ℓ-1} - 1) = D` at a generic parameter.

The reduction to the head `(d_0, …, d_q)` is the one of `monomial_partB_of_le` and
`monomial_count_of_le`; the count for the head is `exists_le_lieRank_monomial_unified`.
-/
import ConservationLaws.BottleneckCount
import ConservationLaws.Unified.MainM

set_option linter.unusedSectionVars false

namespace ConservationLaws

open scoped Classical
open Module Finset

namespace layered

variable {h : ℕ}

/-- **Theorem `app-thm:monomial` (B)**: for `σ(z) = z^r`, `r ≥ 2`, without biases, `d_h = 1`,
`d_q = 1` with `1 ≤ q < h` and `d_0, …, d_{q-2} ≥ 2`, the rank at a generic parameter is
`1 + ∑_{ℓ=1}^{q} d_ℓ (d_{ℓ-1} - 1)`. The count for the head `(d_0, …, d_q)` is case (M) of
Proposition `app-m-prop:main`. -/
theorem monomial_partB_unified {r : ℕ} (hr : 2 ≤ r) (d : Fin (h + 1) → ℕ) (hpos : ∀ ℓ, 0 < d ℓ)
    (hlast : d (Fin.last h) = 1) {q : ℕ} (hq1 : 1 ≤ q) (hqh : q < h)
    (hdq : d ⟨q, by omega⟩ = 1) (hmin : ∀ ℓ : Fin (h + 1), ℓ.val + 1 < q → 2 ≤ d ℓ) :
    ∃ g : (layered d False).Param → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 →
        ((layered d False).family (fun z => z ^ r) ∅).lieRank θ
          = 1 + ∑ ℓ : Fin q, d ⟨ℓ.val + 1, by omega⟩ * (d ⟨ℓ.val, by omega⟩ - 1) :=
  monomial_partB_of_le hr d hpos hlast hq1 hqh hdq fun _ =>
    exists_le_lieRank_monomial_unified hr hq1 (headArch d q hqh) (headArch_pos hpos q hqh) hdq
      fun _ hℓ => hmin _ hℓ

/-- **Theorem `thm:monomial`, equation `eq:excess`**, in rank form: for `σ(z) = z^r`, `r ≥ 2`,
without biases, `d_h = 1`, `d_q = 1` with `0 ≤ q ≤ h` and `d_0, …, d_{q-2} ≥ 2`,
`K + S + ∑_{ℓ=q+1}^{h} d_ℓ (d_{ℓ-1} - 1) = D` at a generic parameter. The lower bounds are case
(M) of Proposition `app-m-prop:main`. -/
theorem monomial_count_unified {r : ℕ} (hr : 2 ≤ r) (hh : 1 ≤ h) (d : Fin (h + 1) → ℕ)
    (hpos : ∀ ℓ, 0 < d ℓ) (hlast : d (Fin.last h) = 1) {q : ℕ} (hqh : q ≤ h)
    (hdq : d ⟨q, by omega⟩ = 1) (hmin : ∀ ℓ : Fin (h + 1), ℓ.val + 1 < q → 2 ≤ d ℓ) :
    ∃ g : (layered d False).Param → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 →
        ((layered d False).family (fun z => z ^ r) ∅).lieRank θ
          + Fintype.card (layered d False).Hidden
          + ∑ ℓ : Fin h, (if q ≤ ℓ.val then d ℓ.succ * (d ℓ.castSucc - 1) else 0)
          = finrank ℝ (layered d False).Param :=
  monomial_count_of_le hr hh d hpos hlast hqh hdq
    (fun hq _ => exists_le_lieRank_monomial_unified hr hh d hpos hlast
      fun ℓ hℓ => hmin ℓ (by omega))
    (fun hq hq2 => exists_le_lieRank_monomial_unified hr (by omega) (headArch d q hq)
      (headArch_pos hpos q hq) hdq fun _ hℓ => hmin _ hℓ)

end layered

end ConservationLaws
