/-
Challenge: Theorem app-thm:monomial (B) and Theorem thm:monomial (equation eq:excess) in rank
form, by the argument of the paper (lower bound by Lemma app-m-lem:factor, upper bound by the
form (A, φ ∇T) of the Lie algebra): σ = z^r, r ≥ 2, no biases, d_h = 1, d_q = 1, and
d_0, …, d_{q-2} ≥ 2.
Solutions: ConservationLaws.layered.monomial_partB_paper, monomial_partB_zero_paper,
monomial_count_paper (ConservationLaws/Unified/PartBUpper.lean).
The statement of monomial_partB_paper refers to the proof of q < h + 1 created with the upper
bound lieRank_add_card_hidden_head_le_of_form, which precedes it in the library, so this upper
bound (K(θ) + S_head ≤ D_head at every parameter) and the definition headArch are stated here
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

open scoped RealInnerProductSpace Gradient Topology Classical ContDiff

open Finset Module

namespace layered

variable {h : ℕ}

/-- **The upper bound of Theorem `app-thm:monomial` (B)**, by the argument of the paper: the
statement of `lieRank_add_card_hidden_head_le`. For `σ(z) = z^r`, `r ≥ 1`, without biases,
`d_h = 1`, `d_q = 1` with `1 ≤ q < h`, `K(θ) + S_head ≤ D_head` at every parameter. For
`q + 1 < h` it holds at a generic parameter by `lieRank_add_card_hidden_head_le_of_good`, hence
everywhere since `K` is lower semicontinuous. For `q + 1 = h` the parameters after `q` are the
single weight `T = W_h`, every vector in this coordinate is a multiple of `∇T`, and the bound is
`K ≤ D - S`. -/
theorem lieRank_add_card_hidden_head_le_of_form {r : ℕ} (hr : 1 ≤ r) (d : Fin (h + 1) → ℕ)
    (hpos : ∀ ℓ, 0 < d ℓ) (hlast : d (Fin.last h) = 1) {q : ℕ} (hq1 : 1 ≤ q) (hqh : q < h)
    (hdq : d ⟨q, by omega⟩ = 1) (θ : (layered d False).Param) :
    ((layered d False).family (fun z => z ^ r) ∅).lieRank θ
        + Fintype.card (layered (headArch d q hqh) False).Hidden
      ≤ finrank ℝ (layered (headArch d q hqh) False).Param := sorry

/-- **Theorem `app-thm:monomial` (B)**, entirely by the argument of the paper: for
`σ(z) = z^r`, `r ≥ 2`, without biases, `d_h = 1`, `d_q = 1` with `1 ≤ q < h` and
`d_0, …, d_{q-2} ≥ 2`, the rank at a generic parameter is `1 + ∑_{ℓ=1}^{q} d_ℓ (d_{ℓ-1} - 1)`.
The lower bound is Lemma `app-m-lem:factor` with case (M) of Proposition `app-m-prop:main` for
the head; the upper bound is the form `(A, φ ∇T)` of the Lie algebra with Euler's identity for
`Λ_{q,1}`. -/
theorem monomial_partB_paper {r : ℕ} (hr : 2 ≤ r) (d : Fin (h + 1) → ℕ) (hpos : ∀ ℓ, 0 < d ℓ)
    (hlast : d (Fin.last h) = 1) {q : ℕ} (hq1 : 1 ≤ q) (hqh : q < h)
    (hdq : d ⟨q, by omega⟩ = 1) (hmin : ∀ ℓ : Fin (h + 1), ℓ.val + 1 < q → 2 ≤ d ℓ) :
    ∃ g : (layered d False).Param → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 →
        ((layered d False).family (fun z => z ^ r) ∅).lieRank θ
          = 1 + ∑ ℓ : Fin q, d ⟨ℓ.val + 1, by omega⟩ * (d ⟨ℓ.val, by omega⟩ - 1) := sorry

/-- **Theorem `app-thm:monomial` (B), `q = 0`**, by the argument of the paper: for
`d = (1, d_1, …, d_{h-1}, 1)`, `K(θ) = 1` outside the zero set of a real-analytic function which
is not identically zero. -/
theorem monomial_partB_zero_paper {r : ℕ} (hh : 1 ≤ h) (d : Fin (h + 1) → ℕ)
    (hpos : ∀ ℓ, 0 < d ℓ) (h0 : d 0 = 1) (hlast : d (Fin.last h) = 1) :
    ∃ g : (layered d False).Param → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 → ((layered d False).family (fun z => z ^ r) ∅).lieRank θ = 1 := sorry

/-- **Theorem `thm:monomial`, equation `eq:excess`**, in rank form, with Theorem
`app-thm:monomial` (B) entirely by the argument of the paper (`monomial_partB_paper`,
`monomial_partB_zero_paper`): for `σ(z) = z^r`, `r ≥ 2`, without biases, `d_h = 1`, `d_q = 1`
with `0 ≤ q ≤ h` and `d_0, …, d_{q-2} ≥ 2`, `K + S + ∑_{ℓ=q+1}^{h} d_ℓ (d_{ℓ-1} - 1) = D` at a
generic parameter. -/
theorem monomial_count_paper {r : ℕ} (hr : 2 ≤ r) (hh : 1 ≤ h) (d : Fin (h + 1) → ℕ)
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
