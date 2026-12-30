/-
Challenge: Proposition app-m-prop:main in case (S), as the lower bound K(θ) ≥ D - S' for the
polynomial network (1, d_1, …, d_{h-1}, 1) without biases (equation pt-top).
Solution: ConservationLaws.layered.exists_le_lieRank_add_of_poly
(ConservationLaws/Unified/BridgeS.lean).
-/
import ComparatorChallenges.Defs.Network
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Defs

namespace ConservationLaws

open scoped Classical

/-- **Proposition `app-m-prop:main` in case (S) implies the lower bound `K(θ) ≥ D - S'`** for the
real polynomial network (equation `pt-top`): for an architecture `d = (d_0, …, d_h)` with `h ≥ 2`,
`d_0 = d_h = 1`, no biases, `d_ℓ ≥ 2` for `1 ≤ ℓ ≤ h - 2`, and the activation `σ = s` in all hidden
layers, where `r = deg σ ≥ 2`, `p < r` is the second largest exponent with `σ_p ≠ 0`, there is a
parameter with `D ≤ K(θ) + (S - d_1)`. -/
theorem layered.exists_le_lieRank_add_of_poly {h : ℕ} (hh : 2 ≤ h) (d : Fin (h + 1) → ℕ)
    (hfirst : d 0 = 1) (hlast : d (Fin.last h) = 1) (hpos : ∀ ℓ, 0 < d ℓ)
    (hd : ∀ ℓ : Fin (h + 1), 1 ≤ (ℓ : ℕ) → (ℓ : ℕ) + 2 ≤ h → 2 ≤ d ℓ)
    {s : Polynomial ℝ} {p : ℕ} (hr : 2 ≤ s.natDegree) (hp : p < s.natDegree)
    (hsp : s.coeff p ≠ 0) (hgap : ∀ i, p < i → i < s.natDegree → s.coeff i = 0) :
    ∃ θ : (layered d False).Param,
      Module.finrank ℝ (layered d False).Param
        ≤ ((layered d False).family (fun z => s.eval z) ∅).lieRank θ
          + (Fintype.card (layered d False).Hidden - d ⟨1, by omega⟩) := sorry

end ConservationLaws
