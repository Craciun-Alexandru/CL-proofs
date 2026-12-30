/-
Challenge: Proposition prop:wide: the network (1, m, 1) without biases with σ(z) = z² + z has
full Lie rank K(θ) = 2m at every parameter whose output weights vanish and whose input weights
are distinct and nonzero, hence full Lie rank at some parameter. The vertices vIn, vHid k, vOut
of the network are copied below.
Solutions: ConservationLaws.Wide.lieRank_eq_finrank, exists_lieRank_eq_finrank
(ConservationLaws/Wide/Network.lean).
-/
import ComparatorChallenges.Defs.Network

namespace ConservationLaws

namespace Wide

open Module VectorField Graph

open scoped Classical ContDiff

variable {m : ℕ}

/-- The architecture `(1, m, 1)`. -/
abbrev dims (m : ℕ) : Fin 3 → ℕ := ![1, m, 1]

/-- The input vertex. -/
def vIn : LayeredVertex (dims m) := ⟨0, ⟨0, by simp⟩⟩

/-- The hidden neuron `k`. -/
def vHid (k : Fin m) : LayeredVertex (dims m) := ⟨1, k⟩

/-- The output vertex. -/
def vOut : LayeredVertex (dims m) := ⟨2, ⟨0, by simp⟩⟩

/-- **Proposition `prop:wide`.** For the network `(1, m, 1)` without biases and with the
activation `σ(z) = z² + z`, the Lie rank is full, `K(θ) = 2m`, at every parameter whose
output weights `a_k` vanish and whose input weights `w_1, …, w_m` are distinct and nonzero. -/
theorem lieRank_eq_finrank (θ : (layered ![1, m, 1] False).Param)
    (ha : ∀ k, weight θ (vHid k) vOut = 0)
    (hinj : Function.Injective fun k => weight θ vIn (vHid k))
    (h0 : ∀ k, weight θ vIn (vHid k) ≠ 0) :
    ((layered ![1, m, 1] False).family (fun z => z ^ 2 + z) ∅).lieRank θ
      = finrank ℝ (layered ![1, m, 1] False).Param := sorry

/-- **Proposition `prop:wide`, generic full rank**: the network `(1, m, 1)` without biases and
with `σ(z) = z² + z` has full Lie rank at some parameter. This is the case `d = (1, m, 1)`,
`σ(z) = z² + z` of the statement `AnalyticStatement.polyTwoPowers` (`FullRankScalar False σ`). -/
theorem exists_lieRank_eq_finrank (m : ℕ) :
    ∃ θ : (layered ![1, m, 1] False).Param,
      ((layered ![1, m, 1] False).family (fun z => z ^ 2 + z) ∅).lieRank θ
        = finrank ℝ (layered ![1, m, 1] False).Param := sorry

end Wide

end ConservationLaws
