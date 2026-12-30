/-
Challenge: Proposition prop:onepower, by the argument of the proposition: σ(z) = z^r, r ≥ 2, one
hidden layer, no biases, d = (d_0, m, 1) with d_0 ≥ 2. There is a parameter with
K(θ) ≥ m d_0 = D - m, and K(θ) + m = D off the zero set of a real-analytic function which is not
identically zero.
Solutions: ConservationLaws.OnePowerProp.exists_le_lieRank, monomial_partA,
exists_mul_le_lieRank (ConservationLaws/OnePower/Main.lean).
-/
import ComparatorChallenges.Defs.Network
import Mathlib.Analysis.Analytic.Basic

namespace ConservationLaws.OnePowerProp

open scoped RealInnerProductSpace Gradient ContDiff Classical

open Module

variable {d : Fin 3 → ℕ}

/-- **Proposition `prop:onepower`, the rank at one parameter**: for `σ(z) = z^r`, `r ≥ 2`, and
`d = (d_0, d_1, d_2)` with positive widths, `d_2 = 1` and `d_0 ≥ 2`, without biases, there is a
parameter with `K(θ) ≥ D - S = d_0 d_1`. This is the case `h = 2` of
`layered.exists_le_lieRank_monomial_unified`, proved by the argument of the proposition. -/
theorem exists_le_lieRank {r : ℕ} (hr : 2 ≤ r) (d : Fin 3 → ℕ) (hpos : ∀ ℓ, 0 < d ℓ)
    (hlast : d (Fin.last 2) = 1) (hd : ∀ ℓ : Fin 3, ℓ.val + 1 < 2 → 2 ≤ d ℓ) :
    ∃ θ : (layered d False).Param,
      finrank ℝ (layered d False).Param
        ≤ ((layered d False).family (fun z => z ^ r) ∅).lieRank θ
          + Fintype.card (layered d False).Hidden := sorry

/-- **Proposition `prop:onepower`** (the case `h = 2` of Theorem `app-thm:monomial` (A),
`layered.monomial_partA_unified`), by the argument of the proposition: for `σ(z) = z^r`,
`r ≥ 2`, and `d = (d_0, d_1, 1)` with `d_0 ≥ 2`, without biases, there is a real-analytic function
`g` on the parameter space, not identically zero, such that `K(θ) + S = D` for every `θ` with
`g(θ) ≠ 0`: the `S = d_1` balances are complete. -/
theorem monomial_partA {r : ℕ} (hr : 2 ≤ r) (d : Fin 3 → ℕ) (hpos : ∀ ℓ, 0 < d ℓ)
    (hlast : d (Fin.last 2) = 1) (hd : ∀ ℓ : Fin 3, ℓ.val + 1 < 2 → 2 ≤ d ℓ) :
    ∃ g : (layered d False).Param → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 →
        ((layered d False).family (fun z => z ^ r) ∅).lieRank θ
          + Fintype.card (layered d False).Hidden = finrank ℝ (layered d False).Param := sorry

/-- **Proposition `prop:onepower`** for `f(x) = ∑_{k=1}^m a_k ⟨w_k, x⟩^r` on `ℝ^{d_0}`: for `r ≥ 2`,
`d_0 ≥ 2` and `m ≥ 1` there is a parameter at which the Lie rank is at least `m d_0 = D - m`. -/
theorem exists_mul_le_lieRank {r : ℕ} (hr : 2 ≤ r) {d₀ m : ℕ} (hd₀ : 2 ≤ d₀) (hm : 1 ≤ m) :
    ∃ θ : (layered ![d₀, m, 1] False).Param,
      m * d₀ ≤ ((layered ![d₀, m, 1] False).family (fun z => z ^ r) ∅).lieRank θ := sorry

end ConservationLaws.OnePowerProp
