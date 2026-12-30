/-
Challenge: Theorem app-m-thm:ext (i) = first statement of Theorem thm:monomial.
Solution: ConservationLaws.layered.monomial_several_outputs_general
(ConservationLaws/BottleneckCount.lean).
-/
import ComparatorChallenges.Defs.Network
import Mathlib.Analysis.Analytic.Basic

namespace ConservationLaws

open scoped Classical

open Module Finset

namespace layered

variable {h : ℕ}

/-- **Theorem `app-m-thm:ext` (i)** (several outputs; first statement of Theorem
`thm:monomial`). Let `σ(z) = z^r` with an integer `r ≥ 2`, and let `d = (d_0, …, d_h)` with
`h ≥ 2`, positive widths and `d_0, …, d_{h-2} ≥ 2`, without biases; `d_{h-1}` and `d_h` are
arbitrary. Then there is a real-analytic function `g` on the parameter space, not identically
zero, such that `K(θ) + S = D` for every `θ` with `g(θ) ≠ 0`. -/
theorem monomial_several_outputs_general {r : ℕ} (hr : 2 ≤ r) (hh : 2 ≤ h)
    (d : Fin (h + 1) → ℕ) (hpos : ∀ ℓ, 0 < d ℓ)
    (hd : ∀ ℓ : Fin (h + 1), ℓ.val + 1 < h → 2 ≤ d ℓ) :
    ∃ g : (layered d False).Param → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 →
        ((layered d False).family (fun z => z ^ r) ∅).lieRank θ
          + Fintype.card (layered d False).Hidden = finrank ℝ (layered d False).Param := sorry

end layered

end ConservationLaws
