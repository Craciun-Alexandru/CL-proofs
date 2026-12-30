/-
The private module of a layered network behind a layer of width one.
Paper: Remark `dag-rem:layeredB` (sections/appendix/h-dag.tex): in a layered network
`(d_0, …, d_{h-1}, 1)` with `d_q = 1`, `q ≤ h - 2`, the neurons of the layers `q + 1, …, h - 1`
form a private module `B` with entry the neuron of layer `q` and exit the output, and
`val(B) = ∑_{ℓ > q} d_ℓ d_{ℓ-1} - ∑_{q < ℓ < h} d_ℓ - 1`.

The edges with an end in `B` are exactly the edges into the layers `q + 1, …, h`
(`moduleEdges_tail`); counting them and the neurons of `B` gives the formula (`val_tail`). The
sums are written over `ℓ : Fin h` with `ℓ + 1` for the paper's `ℓ` in the first sum.
-/
import ConservationLaws.BottleneckLayered
import ConservationLaws.PrivateModule

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Appendix

namespace TailModule

open scoped Classical
open Finset layered

variable {h : ℕ}

/-- The edges with an end in the tail are the edges into the layers `> q`. -/
theorem moduleEdges_tail (d : Fin (h + 1) → ℕ) {q : ℕ} (hq : q + 1 < h) :
    (layered d False).moduleEdges (tail d q)
      = univ.filter fun p : LayeredVertex d × LayeredVertex d =>
          (layered d False).adj p.1 p.2 ∧ q < p.2.1.val := by
  ext p
  rw [Graph.mem_moduleEdges, mem_filter, mem_tail, mem_tail]
  constructor
  · rintro ⟨hadj, h1 | h1⟩
    · have : p.1.1.val + 1 = p.2.1.val := hadj
      exact ⟨mem_univ _, hadj, by omega⟩
    · exact ⟨mem_univ _, hadj, h1.1⟩
  · rintro ⟨-, hadj, h2⟩
    have hadj' : p.1.1.val + 1 = p.2.1.val := hadj
    refine ⟨hadj, ?_⟩
    by_cases hlt : p.2.1.val < h
    · exact Or.inr ⟨h2, hlt⟩
    · have := p.2.1.isLt
      exact Or.inl ⟨by omega, by omega⟩

/-- The number of edges out of a vertex into the layers `> q`. -/
theorem sum_adj_gt (d : Fin (h + 1) → ℕ) (q : ℕ) (a : LayeredVertex d) :
    (∑ v : LayeredVertex d, if (layered d False).adj a v ∧ q < v.1.val then 1 else 0)
      = if hl : a.1.val < h then (if q ≤ a.1.val then d ⟨a.1.val + 1, by omega⟩ else 0)
        else 0 := by
  have e : ∀ v : LayeredVertex d, (if (layered d False).adj a v ∧ q < v.1.val then 1 else 0)
      = if q ≤ a.1.val then (if (layered d False).adj a v then 1 else 0) else 0 := fun v => by
    by_cases hadj : (layered d False).adj a v
    · have : a.1.val + 1 = v.1.val := hadj
      by_cases hq : q ≤ a.1.val
      · simp [hadj, hq, show q < v.1.val by omega]
      · simp [hadj, hq, show ¬ q < v.1.val by omega]
    · simp [hadj]
  simp only [e]
  by_cases hq : q ≤ a.1.val
  · simp only [hq, ↓reduceIte]
    rw [sum_adj]
  · simp [hq]

/-- `|E(B)| = ∑_{ℓ > q} d_ℓ d_{ℓ-1}`. -/
theorem card_moduleEdges_tail (d : Fin (h + 1) → ℕ) {q : ℕ} (hq : q + 1 < h) :
    ((layered d False).moduleEdges (tail d q)).card
      = ∑ ℓ : Fin h, if q ≤ ℓ.val then d ℓ.castSucc * d ℓ.succ else 0 := by
  rw [moduleEdges_tail d hq, Finset.card_filter, Fintype.sum_prod_type,
    Finset.sum_congr rfl fun a _ => sum_adj_gt d q a, Fintype.sum_sigma, Fin.sum_univ_castSucc]
  simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, Finset.sum_const_zero, add_zero,
    Fin.val_castSucc, Fin.is_lt]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  split_ifs with hℓ
  · refine (Finset.sum_congr rfl fun x _ => (show _ = d ℓ.succ from rfl)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  · simp

/-- `|B| = ∑_{q < ℓ < h} d_ℓ`. -/
theorem card_tail (d : Fin (h + 1) → ℕ) (q : ℕ) :
    (tail d q).card = ∑ ℓ : Fin (h + 1), if q < ℓ.val ∧ ℓ.val < h then d ℓ else 0 := by
  rw [tail, Finset.card_filter, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  split_ifs <;> simp

/-- **Remark `dag-rem:layeredB`.** In the layered network `(d_0, …, d_h)` without biases with
positive widths and `d_h = 1`, let `d_q = 1` with `q ≤ h - 2`. The neurons `B` of the layers
`q + 1, …, h - 1` form a private module with entry the neuron of layer `q` and exit the output,
and `val(B) = ∑_{ℓ > q} d_ℓ d_{ℓ-1} - ∑_{q < ℓ < h} d_ℓ - 1`. -/
theorem val_tail (d : Fin (h + 1) → ℕ) (hpos : ∀ ℓ, 0 < d ℓ) (hlast : d (Fin.last h) = 1)
    {q : ℕ} (hq : q + 1 < h) (hdq : d ⟨q, by omega⟩ = 1) :
    (layered d False).IsPrivateModule (tail d q) (bneck d hpos q (by omega)) (outV d hpos) ∧
    (layered d False).val (tail d q)
      = (∑ ℓ : Fin h, if q ≤ ℓ.val then d ℓ.castSucc * d ℓ.succ else 0)
        - (∑ ℓ : Fin (h + 1), if q < ℓ.val ∧ ℓ.val < h then d ℓ else 0) - 1 := by
  refine ⟨isPrivateModule_tail d hpos hlast hq hdq, ?_⟩
  rw [Graph.val, card_moduleEdges_tail d hq, card_tail]

/-- **The value matches the additional laws of Theorem `app-thm:monomial` (B)**:
`val(B) = ∑_{ℓ > q} d_ℓ (d_{ℓ-1} - 1)`, the excess in the count of Theorem `thm:monomial` with
`ℓ₁ = q`. -/
theorem val_tail_eq_excess (d : Fin (h + 1) → ℕ) (hpos : ∀ ℓ, 0 < d ℓ)
    (hlast : d (Fin.last h) = 1) {q : ℕ} (hq : q + 1 < h) :
    (layered d False).val (tail d q)
      = ∑ ℓ : Fin h, if q ≤ ℓ.val then d ℓ.succ * (d ℓ.castSucc - 1) else 0 := by
  rw [Graph.val, card_moduleEdges_tail d hq, card_tail]
  -- `d_ℓ d_{ℓ+1} = d_{ℓ+1} (d_ℓ - 1) + d_{ℓ+1}`
  have h1 : ∀ ℓ : Fin h, (if q ≤ ℓ.val then d ℓ.castSucc * d ℓ.succ else 0)
      = (if q ≤ ℓ.val then d ℓ.succ * (d ℓ.castSucc - 1) else 0)
        + (if q ≤ ℓ.val then d ℓ.succ else 0) := fun ℓ => by
    split_ifs
    · obtain ⟨k, hk⟩ : ∃ k, d ℓ.castSucc = k + 1 :=
        ⟨d ℓ.castSucc - 1, by have := hpos ℓ.castSucc; omega⟩
      rw [hk, Nat.add_sub_cancel]; ring
    · rfl
  -- `∑_{ℓ ≥ q} d_{ℓ+1} = ∑_{q < ℓ < h} d_ℓ + d_h`
  have h2 : (∑ ℓ : Fin h, if q ≤ ℓ.val then d ℓ.succ else 0)
      = (∑ ℓ : Fin (h + 1), if q < ℓ.val ∧ ℓ.val < h then d ℓ else 0) + 1 := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.not_lt_zero, false_and, ↓reduceIte, zero_add, Fin.val_succ]
    have e : ∀ ℓ : Fin h, (if q ≤ ℓ.val then d ℓ.succ else 0)
        = (if q < ℓ.val + 1 ∧ ℓ.val + 1 < h then d ℓ.succ else 0)
          + (if ℓ.val + 1 = h then d ℓ.succ else 0) := fun ℓ => by
      have := ℓ.isLt
      by_cases h3 : ℓ.val + 1 = h
      · simp [h3, show q ≤ ℓ.val by omega]
      · by_cases h4 : q ≤ ℓ.val
        · simp [h3, h4, show q < ℓ.val + 1 by omega, show ℓ.val + 1 < h by omega]
        · simp [h3, h4, show ¬ q < ℓ.val + 1 by omega]
    rw [Finset.sum_congr rfl fun ℓ _ => e ℓ, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single (⟨h - 1, by omega⟩ : Fin h)]
    · have hs : (⟨h - 1, by omega⟩ : Fin h).succ = Fin.last h := Fin.ext (by simp; omega)
      simp only [show h - 1 + 1 = h by omega, ↓reduceIte, hs, hlast]
    · intro ℓ _ hℓ
      have : ℓ.val + 1 ≠ h := fun e => hℓ (Fin.ext (by simp; omega))
      simp [this]
    · intro h'; exact absurd (mem_univ _) h'
  rw [Finset.sum_congr rfl fun ℓ _ => h1 ℓ, Finset.sum_add_distrib, h2]
  omega

/-- **No excess if `q ≥ h - 1`** (Remark `dag-rem:layeredB`): if `d_q = 1` with `q ≥ h - 1`, the
excess `∑_{ℓ > q} d_ℓ (d_{ℓ-1} - 1)` of Theorem `thm:monomial` vanishes. -/
theorem excess_eq_zero (d : Fin (h + 1) → ℕ) {q : ℕ} (hq : h ≤ q + 1) (hqh : q ≤ h)
    (hdq : d ⟨q, by omega⟩ = 1) :
    (∑ ℓ : Fin h, if q ≤ ℓ.val then d ℓ.succ * (d ℓ.castSucc - 1) else 0) = 0 := by
  refine Finset.sum_eq_zero fun ℓ _ => ?_
  split_ifs with hℓ
  · have := ℓ.isLt
    have e : ℓ.castSucc = ⟨q, by omega⟩ := Fin.ext (by simp; omega)
    rw [e, hdq, Nat.sub_self, mul_zero]
  · rfl

end TailModule

end Appendix

end ConservationLaws
