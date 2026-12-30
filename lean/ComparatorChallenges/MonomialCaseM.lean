/-
Challenge: Theorems app-thm:monomial (A), (B), app-m-thm:ext (i) and thm:monomial (equation
eq:excess) in rank form, with the hypotheses of case (M) of Proposition app-m-prop:main: h ≥ 1,
d_0, …, d_{h-2} ≥ 2, the width d_{h-1} arbitrary.
Solutions: ConservationLaws.layered.monomial_partA_unified, monomial_several_outputs_unified
(ConservationLaws/Unified/MainM.lean), monomial_partB_unified, monomial_count_unified
(ConservationLaws/Unified/MainB.lean).
-/
import ComparatorChallenges.Defs.Network
import Mathlib.Analysis.Analytic.Basic

namespace ConservationLaws

open scoped RealInnerProductSpace Gradient Topology ContDiff Classical

open Set Filter Module

namespace layered

variable {h : ℕ}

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
          + Fintype.card (layered d False).Hidden = finrank ℝ (layered d False).Param := sorry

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
          + Fintype.card (layered d False).Hidden = finrank ℝ (layered d False).Param := sorry

end layered

end ConservationLaws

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
          = 1 + ∑ ℓ : Fin q, d ⟨ℓ.val + 1, by omega⟩ * (d ⟨ℓ.val, by omega⟩ - 1) := sorry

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
          = finrank ℝ (layered d False).Param := sorry

end layered

end ConservationLaws
