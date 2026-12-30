/-
Challenge: Theorem dag-thm:skip in rank form: layered networks (d_0, …, d_{h-1}, 1) without
biases, d_0, …, d_{h-2} ≥ 2, σ(z) = z^r, with an arbitrary set of skip connections.
Solution: ConservationLaws.skipLayered.skip (ConservationLaws/Skip/Main.lean).
-/
import ComparatorChallenges.Defs.Network

namespace ConservationLaws

open scoped RealInnerProductSpace Gradient Topology ContDiff Classical

open Set Module

variable {h : ℕ}

/-- The layered architecture `(d_0, …, d_h)` without biases with the additional edges `S`
(skip connections, from layer `i` to layer `j ≥ i + 2`). -/
def skipLayered (d : Fin (h + 1) → ℕ) (S : LayeredVertex d → LayeredVertex d → Prop)
    (hS : ∀ a v, S a v → a.1.val + 2 ≤ v.1.val) : Graph (LayeredVertex d) where
  adj := fun a v => a.1.val + 1 = v.1.val ∨ S a v
  acyclic := by
    refine Subrelation.wf (r := InvImage (· < ·) fun v : LayeredVertex d => v.1.val) ?_
      (InvImage.wf _ Nat.lt_wfRel.wf)
    intro a v hav
    show a.1.val < v.1.val
    rcases hav with h1 | h1
    · omega
    · have := hS a v h1; omega
  biased := fun _ => False
  biased_not_input := fun _ h => h.elim

end ConservationLaws

namespace ConservationLaws

open scoped RealInnerProductSpace Gradient Topology ContDiff Classical

open Set Module Filter

namespace skipLayered

variable {h : ℕ} {d : Fin (h + 1) → ℕ} {S : LayeredVertex d → LayeredVertex d → Prop}
  {hS : ∀ a v, S a v → a.1.val + 2 ≤ v.1.val} {r : ℕ}

/-- **Theorem `dag-thm:skip`.** Let `r ≥ 2`, `d_0, …, d_{h-2} ≥ 2`, `d_h = 1`, and let `S` be an
arbitrary set of skip connections. Then `K(θ) + S = D` at some (hence, by
`Graph.exists_analytic_le_lieRank`, at a generic) parameter. -/
theorem skip (hr : 2 ≤ r) (hd : ∀ ℓ, 0 < d ℓ) (hh : 2 ≤ h) (hlast : d (Fin.last h) = 1)
    (hwide : ∀ ℓ : Fin (h + 1), ℓ.val + 2 ≤ h → 2 ≤ d ℓ) :
    ∃ θ : (skipLayered d S hS).Param,
      ((skipLayered d S hS).family (fun z => z ^ r) ∅).lieRank θ
        + Fintype.card (skipLayered d S hS).Hidden = finrank ℝ (skipLayered d S hS).Param := sorry

end skipLayered

end ConservationLaws
