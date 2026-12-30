/-
Trusted definitions: the vector ζ_{m,c} and the law Λ_{m,c} of a hidden channel of a
convolutional network.
Source: ConservationLaws/Conv/ChannelLaw.lean.
Copied verbatim from the library by tools/extract_challenge.py; only Mathlib is imported.
-/
import ComparatorChallenges.Defs.Conv

namespace ConservationLaws

namespace Conv

open scoped RealInnerProductSpace Gradient Topology Classical

open Finset

namespace Arch

variable {N : Arch} {wb : Prop}

/-- The coefficients of the quadratic part of `Λ_{m,c}`: `p` at the incoming kernel and the
bias of the channel `c` of level `m + 1`, `-r` at its outgoing kernel. -/
noncomputable def wcoef (p r : ℝ) (m : ℕ) (c : Fin (N.C (m + 1))) : N.Index wb → ℝ
  | Sum.inl ⟨n, d, d', _⟩ => (if n.1 = m ∧ d.1 = c.1 then p else 0)
      + (if n.1 = m + 1 ∧ d'.1 = c.1 then -r else 0)
  | Sum.inr ⟨⟨n, d⟩, _⟩ => if n.1 = m ∧ d.1 = c.1 then p else 0

/-- The coefficients of the linear part of `Λ_{m,c}`: `q` at the bias of the channel. -/
noncomputable def bcoef (q : ℝ) (m : ℕ) (c : Fin (N.C (m + 1))) : N.Index wb → ℝ
  | Sum.inl _ => 0
  | Sum.inr ⟨⟨n, d⟩, _⟩ => if n.1 = m ∧ d.1 = c.1 then q else 0

/-- **The vector `ζ_{m,c}(θ)`** for the channel `c` of the hidden level `m + 1`:
`p K_m[c, d', τ]` at the incoming kernel, `p b^{m+1}_c + q` at the bias of the channel (if the
network has biases), `-r K_{m+1}[d'', c, τ]` at the outgoing kernel, and zero elsewhere. -/
noncomputable def zeta (p q r : ℝ) (m : ℕ) (c : Fin (N.C (m + 1))) (θ : N.Param wb) :
    N.Param wb :=
  WithLp.toLp 2 fun i => wcoef p r m c i * θ i + bcoef q m c i

/-- **The function `Λ_{m,c}`** (Proposition `prop:shared`):
`Λ_{m,c}(θ) = p/2 (∑_{d',τ} K_m[c,d',τ]² + (b^{m+1}_c)²) + q b^{m+1}_c - r/2 ∑_{d'',τ} K_{m+1}[d'',c,τ]²`.
Without biases the terms in `b^{m+1}_c` are absent (`bias θ m c = 0`). -/
noncomputable def Lambda (p q r : ℝ) (m : ℕ) (c : Fin (N.C (m + 1))) (θ : N.Param wb) : ℝ :=
  p / 2 * (∑ d', ∑ τ, kern θ m c d' τ ^ 2 + bias θ m c ^ 2) + q * bias θ m c
    - r / 2 * ∑ d'', ∑ τ, kern θ (m + 1) d'' c τ ^ 2

end Arch

end Conv

end ConservationLaws
