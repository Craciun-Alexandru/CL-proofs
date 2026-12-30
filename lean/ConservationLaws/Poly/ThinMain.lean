/-
Copyright 2026 Alexandru Craciun.
Released under the Apache License 2.0, see the file LICENSE.
-/
import ConservationLaws.Poly.Thin
import ConservationLaws.Poly.DepthTwoMain

/-!
# Thin first layers: Corollaries C-thin* and B2-thin*

By induction on the depth, from Theorems C-2 and B2-2 (depth two, `Poly/DepthTwoMain`) and the
thin steps C-thin and B2-thin (`Poly/Thin`): every network `(1, 1, …, 1, d_{h−1}, 1)` without
biases (all hidden widths `1` except possibly the last one) has full Lie rank at some parameter,
for `σ = a z^n + c` (`a c ≠ 0`, `n ≥ 2`) and for polynomials with two nonzero coefficients of
degrees `2 ≤ r < s`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ConservationLaws

namespace PolyThin

open PolySplit Module Polynomial AnalyticStatement
open scoped Classical

/-- A scalar architecture `(1, 1, …, 1, d_{h−1}, 1)`: all layers below the last hidden one have
width `1`. -/
def ThinArch {h : ℕ} (d : Fin (h + 1) → ℕ) : Prop := ∀ ℓ : Fin (h + 1), (ℓ : ℕ) + 2 ≤ h → d ℓ = 1

/-- The tail of a thin architecture is thin. -/
theorem ThinArch.tail {h : ℕ} {d : Fin (h + 2) → ℕ} (hT : ThinArch d) : ThinArch (dt d) :=
  fun ℓ hℓ => hT ℓ.succ (by simp; omega)

/-- The induction on the depth, for any activation with a depth-two theorem and a thin step. -/
theorem fullRank_thinArch {σ : ℝ → ℝ}
    (h2 : ∀ d : Fin (2 + 1) → ℕ, (∀ ℓ, 0 < d ℓ) → d 0 = 1 → d (Fin.last 2) = 1 →
      ∃ θ : (layered d False).Param,
        ((layered d False).family σ ∅).lieRank θ = finrank ℝ (layered d False).Param)
    (hstep : ∀ h : ℕ, 2 ≤ h → ∀ d : Fin (h + 2) → ℕ, (∀ ℓ, 0 < d ℓ) → d 0 = 1 → d 1 = 1 →
      d (Fin.last (h + 1)) = 1 →
      (∃ ϑ : (layered (dt d) False).Param,
        ((layered (dt d) False).family σ ∅).lieRank ϑ = finrank ℝ (layered (dt d) False).Param) →
      ∃ θ : (layered d False).Param,
        ((layered d False).family σ ∅).lieRank θ = finrank ℝ (layered d False).Param) :
    ∀ (h : ℕ) (d : Fin (h + 1) → ℕ), 2 ≤ h → (∀ ℓ, 0 < d ℓ) → d 0 = 1 → d (Fin.last h) = 1 →
      ThinArch d → ∃ θ : (layered d False).Param,
        ((layered d False).family σ ∅).lieRank θ = finrank ℝ (layered d False).Param := by
  intro h
  induction h with
  | zero => intro d hh; omega
  | succ h ih =>
    intro d hh hd hd0 hdl hT
    rcases Nat.lt_or_ge h 2 with hlt | hge
    · obtain rfl : h = 1 := by omega
      exact h2 d hd hd0 hdl
    · have hd1 : d 1 = 1 := hT 1 (by simp; omega)
      refine hstep h hge d hd hd0 hd1 hdl ?_
      refine ih (dt d) hge (dt_pos hd) (by simp [dt, Fin.succ_zero_eq_one, hd1]) ?_ hT.tail
      simp only [dt, Fin.succ_last]
      exact hdl

/-- **Corollary C-thin*** (blueprint `polynomial-deep` §2.2): for `σ(z) = a z^n + c` with
`a c ≠ 0` and `n ≥ 2`, every network `(1, 1, …, 1, d_{h−1}, 1)` without biases, `h ≥ 2`, has
full Lie rank at some parameter. -/
theorem onePower_thinArch (a c : ℝ) (n : ℕ) (ha : a ≠ 0) (hc : c ≠ 0) (hn : 2 ≤ n)
    (h : ℕ) (d : Fin (h + 1) → ℕ) (hh : 2 ≤ h) (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1)
    (hdl : d (Fin.last h) = 1) (hT : ThinArch d) :
    ∃ θ : (layered d False).Param,
      ((layered d False).family (fun z => a * z ^ n + c) ∅).lieRank θ
        = finrank ℝ (layered d False).Param :=
  fullRank_thinArch (AnalyticStatement.onePower_two a c n ha hc hn)
    (fun h hH d hd hd0 hd1 hdl ht => onePower_thin a c n ha hc hn hH d hd hd0 hd1 hdl ht)
    h d hh hd hd0 hdl hT

/-- **Corollary B2-thin*** (blueprint `polynomial-deep` §4.1): for a polynomial `P` with two
nonzero coefficients of degrees `2 ≤ r < s`, every network `(1, 1, …, 1, d_{h−1}, 1)` without
biases, `h ≥ 2`, has full Lie rank at some parameter. -/
theorem twoPowers_thinArch (P : ℝ[X]) {r s : ℕ} (hr2 : 2 ≤ r) (hrs : r < s)
    (hr : P.coeff r ≠ 0) (hs : P.coeff s ≠ 0)
    (h : ℕ) (d : Fin (h + 1) → ℕ) (hh : 2 ≤ h) (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1)
    (hdl : d (Fin.last h) = 1) (hT : ThinArch d) :
    ∃ θ : (layered d False).Param,
      ((layered d False).family (fun z => P.eval z) ∅).lieRank θ
        = finrank ℝ (layered d False).Param :=
  fullRank_thinArch (fun d hd hd0 hdl => PolyTwoPowersTwo.twoPowers_depthTwo P hr2 hrs hr hs d hd hd0 hdl)
    (fun h hH d hd hd0 hd1 hdl ht =>
      twoPowers_thin P (by omega) hrs hr hs (by omega) d hd hd0 hd1 hdl ht)
    h d hh hd hd0 hdl hT

/-- **Corollary B2-thin*, class form**: the hypotheses of `polyTwoPowersFlat` (two positive powers,
`P'(0) = 0`). -/
theorem twoPowersFlat_thinArch (P : ℝ[X]) (hP : TwoPowers P) (h0 : (derivative P).eval 0 = 0)
    (h : ℕ) (d : Fin (h + 1) → ℕ) (hh : 2 ≤ h) (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1)
    (hdl : d (Fin.last h) = 1) (hT : ThinArch d) :
    ∃ θ : (layered d False).Param,
      ((layered d False).family (fun z => P.eval z) ∅).lieRank θ
        = finrank ℝ (layered d False).Param := by
  obtain ⟨i, j, hi, hij, hci, hcj⟩ := hP
  have h1 : P.coeff 1 = 0 := by
    have := coeff_derivative P 0
    rw [← coeff_zero_eq_eval_zero] at h0
    rw [h0] at this
    simpa using this.symm
  have hi2 : 2 ≤ i := by
    by_contra hlt
    obtain rfl : i = 1 := by omega
    exact hci h1
  exact twoPowers_thinArch P hi2 hij hci hcj h d hh hd hd0 hdl hT

end PolyThin

end ConservationLaws
