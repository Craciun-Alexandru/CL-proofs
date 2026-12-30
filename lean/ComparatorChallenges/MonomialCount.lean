/-
Challenge: Theorem thm:monomial, second statement (equation eq:excess), in rank form.
Solution: ConservationLaws.layered.monomial_count (ConservationLaws/BottleneckCount.lean).
The statement of monomial_count refers to the proof of q < h + 1 created with
monomial_count_of_le, which precedes it in the library, so monomial_count_of_le (the same count
with the lower bounds of part (A) as hypotheses) and the definition headArch are stated here
too.
-/
import ComparatorChallenges.Defs.Network
import Mathlib.Analysis.Analytic.Basic

namespace ConservationLaws

open scoped Classical

open Module Finset

namespace layered

variable {h : ℕ}

/-- The architecture `(d_0, …, d_q)` of the head. -/
def headArch (d : Fin (h + 1) → ℕ) (q : ℕ) (hq : q < h) : Fin (q + 1) → ℕ :=
  fun i => d ⟨i.val, by omega⟩

end layered

end ConservationLaws

namespace ConservationLaws

open scoped Classical

open Module Finset

namespace layered

variable {h : ℕ}

/-- Theorem `thm:monomial`, second statement, in rank form, with the lower bounds of part (A) of
Theorem `app-thm:monomial` that it uses as hypotheses: for `d` itself when `q = h ≥ 2`, and for
the head `(d_0, …, d_q)` when `2 ≤ q < h`. -/
theorem monomial_count_of_le {r : ℕ} (hr : 2 ≤ r) (hh : 1 ≤ h) (d : Fin (h + 1) → ℕ)
    (hpos : ∀ ℓ, 0 < d ℓ) (hlast : d (Fin.last h) = 1) {q : ℕ} (hqh : q ≤ h)
    (hdq : d ⟨q, by omega⟩ = 1)
    (hlowA : q = h → 2 ≤ h → ∃ θ : (layered d False).Param,
      finrank ℝ (layered d False).Param
        ≤ ((layered d False).family (fun z => z ^ r) ∅).lieRank θ
          + Fintype.card (layered d False).Hidden)
    (hlowB : ∀ hq : q < h, 2 ≤ q → ∃ θ : (layered (headArch d q hq) False).Param,
      finrank ℝ (layered (headArch d q hq) False).Param
        ≤ ((layered (headArch d q hq) False).family (fun z => z ^ r) ∅).lieRank θ
          + Fintype.card (layered (headArch d q hq) False).Hidden) :
    ∃ g : (layered d False).Param → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 →
        ((layered d False).family (fun z => z ^ r) ∅).lieRank θ
          + Fintype.card (layered d False).Hidden
          + ∑ ℓ : Fin h, (if q ≤ ℓ.val then d ℓ.succ * (d ℓ.castSucc - 1) else 0)
          = finrank ℝ (layered d False).Param := sorry

/-- **Theorem `thm:monomial`, second statement (equation `eq:excess`), in rank form.** Let
`σ(z) = z^r` with an integer `r ≥ 2`, and let `d = (d_0, …, d_h)`, `h ≥ 1`, have positive
widths and `d_h = 1`, without biases. Let `q ≤ h` be the smallest index with `d_q = 1`. Then
there is a real-analytic function `g` on the parameter space, not identically zero, such that
`K(θ) + S + ∑_{ℓ=q+1}^{h} d_ℓ (d_{ℓ-1} - 1) = D` for every `θ` with `g(θ) ≠ 0`. (The number of
independent laws near a generic parameter is `D - K`, by the counting theorem `app-thm:MGP`:
`layered.monomial_count_laws` in `BalanceCount.lean`.) -/
theorem monomial_count {r : ℕ} (hr : 2 ≤ r) (hh : 1 ≤ h) (d : Fin (h + 1) → ℕ)
    (hpos : ∀ ℓ, 0 < d ℓ) (hlast : d (Fin.last h) = 1) {q : ℕ} (hqh : q ≤ h)
    (hdq : d ⟨q, by omega⟩ = 1) (hmin : ∀ ℓ : Fin (h + 1), ℓ.val < q → 2 ≤ d ℓ) :
    ∃ g : (layered d False).Param → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 →
        ((layered d False).family (fun z => z ^ r) ∅).lieRank θ
          + Fintype.card (layered d False).Hidden
          + ∑ ℓ : Fin h, (if q ≤ ℓ.val then d ℓ.succ * (d ℓ.castSucc - 1) else 0)
          = finrank ℝ (layered d False).Param := sorry

end layered

end ConservationLaws
