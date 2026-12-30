/-
Challenge: Proposition prop:shared: in a convolutional network (Defs/Conv.lean) whose levels are
joined by per-channel linear maps, with σ with property (H) and biases, or with property (H₀)
without biases, every hidden channel carries the conservation law Λ_{m,c} (copied below, with
its gradient ζ_{m,c}); these laws are independent at the parameters where every hidden channel
has an incoming kernel entry with p K ≠ 0 (or p b + q ≠ 0), and then dim N(θ) is at least the
number of hidden channels; they are also independent where every hidden channel has an
outgoing kernel entry with r K ≠ 0.
Solutions: ConservationLaws.Conv.Arch.isLaw_Lambda, isLaw_Lambda_withBiases,
isLaw_Lambda_withoutBiases, linearIndependent_zeta, linearIndependent_zeta_of_out,
linearIndependent_gradient_Lambda, card_hidden_le_finrank_kernel
(ConservationLaws/Conv/ChannelLaw.lean).
-/
import ComparatorChallenges.Defs.Conv
import ComparatorChallenges.Defs.PropertyH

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

/-- **One law per hidden channel** (Proposition `prop:shared`). Let `σ` have property (H) with
`(p, q, r)`, and let the network have biases, or let `q = 0`. Then for every channel `c` of
every hidden level `m + 1` (`m < L`), `Λ_{m,c}` is a conservation law of the convolutional
network on the whole parameter space. -/
theorem isLaw_Lambda {σ : ℝ → ℝ} {p q r : ℝ} (hσ : PropertyH σ p q r) {K : Set ℝ}
    (hK : ∀ z, z ∉ K → DifferentiableAt ℝ σ z) {m : ℕ} (hm : m < N.L)
    (c : Fin (N.C (m + 1))) (hbias : wb ∨ q = 0) :
    (family N wb σ K).IsLaw Set.univ (Lambda p q r m c) := sorry

/-- Proposition `prop:shared`, case *with biases*. -/
theorem isLaw_Lambda_withBiases {σ : ℝ → ℝ} {p q r : ℝ} (hσ : PropertyH σ p q r) {K : Set ℝ}
    (hK : ∀ z, z ∉ K → DifferentiableAt ℝ σ z) {m : ℕ} (hm : m < N.L)
    (c : Fin (N.C (m + 1))) :
    (family N True σ K).IsLaw Set.univ (Lambda p q r m c) := sorry

/-- Proposition `prop:shared`, case *without biases*: if `σ` has property (H₀), every hidden
channel of a network without biases carries the law
`Λ_{m,c} = p/2 |K_m[c,:,:]|² - r/2 |K_{m+1}[:,c,:]|²`. -/
theorem isLaw_Lambda_withoutBiases {σ : ℝ → ℝ} {p r : ℝ} (hσ : PropertyH₀ σ p r) {K : Set ℝ}
    (hK : ∀ z, z ∉ K → DifferentiableAt ℝ σ z) {m : ℕ} (hm : m < N.L)
    (c : Fin (N.C (m + 1))) :
    (family N False σ K).IsLaw Set.univ (Lambda p 0 r m c) := sorry

/-- **Independence** (Proposition `prop:shared`). At every `θ` at which, for every hidden channel
`c` of a level `m + 1`, the numbers `p K_m[c, d', τ]` and (if the network has biases)
`p b^{m+1}_c + q` do not all vanish, the vectors `ζ_{m,c}(θ)` are linearly independent. -/
theorem linearIndependent_zeta (p q r : ℝ) (θ : N.Param wb)
    (hnd : ∀ h : N.Hidden, (∃ d' τ, p * kern θ h.1.1 h.2 d' τ ≠ 0)
      ∨ (wb ∧ p * bias θ h.1.1 h.2 + q ≠ 0)) :
    LinearIndependent ℝ fun h : N.Hidden => zeta p q r h.1.1 h.2 θ := sorry

/-- **Independence, by the outgoing kernels.** At every `θ` at which every hidden channel `c` of
a level `m + 1` has an outgoing kernel entry with `r K_{m+1}[d'', c, τ] ≠ 0`, the vectors
`ζ_{m,c}(θ)` are linearly independent. -/
theorem linearIndependent_zeta_of_out (p q r : ℝ) (θ : N.Param wb)
    (hnd : ∀ h : N.Hidden, ∃ d'' τ, r * kern θ (h.1.1 + 1) d'' h.2 τ ≠ 0) :
    LinearIndependent ℝ fun h : N.Hidden => zeta p q r h.1.1 h.2 θ := sorry

/-- **The laws `Λ_{m,c}` are independent** at the parameters of `linearIndependent_zeta`. -/
theorem linearIndependent_gradient_Lambda (p q r : ℝ) (θ : N.Param wb)
    (hnd : ∀ h : N.Hidden, (∃ d' τ, p * kern θ h.1.1 h.2 d' τ ≠ 0)
      ∨ (wb ∧ p * bias θ h.1.1 h.2 + q ≠ 0)) :
    LinearIndependent ℝ fun h : N.Hidden => ∇ (Lambda p q r h.1.1 h.2) θ := sorry

/-- **`dim N(θ) ≥` the number of hidden channels**, at the parameters of
`linearIndependent_zeta`, if `σ` has property (H) and the network has biases or `q = 0`. -/
theorem card_hidden_le_finrank_kernel {σ : ℝ → ℝ} {p q r : ℝ} (hσ : PropertyH σ p q r)
    {K : Set ℝ} (hK : ∀ z, z ∉ K → DifferentiableAt ℝ σ z) (hbias : wb ∨ q = 0)
    (θ : N.Param wb)
    (hnd : ∀ h : N.Hidden, (∃ d' τ, p * kern θ h.1.1 h.2 d' τ ≠ 0)
      ∨ (wb ∧ p * bias θ h.1.1 h.2 + q ≠ 0)) :
    Fintype.card N.Hidden ≤ Module.finrank ℝ ((family N wb σ K).kernel θ) := sorry

end Arch

end Conv

end ConservationLaws
