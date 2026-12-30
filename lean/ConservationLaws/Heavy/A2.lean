/-
Copyright 2026 Alexandru Craciun.
Released under the Apache License 2.0, see the file LICENSE.
-/
import ConservationLaws.Heavy.A2Red
import ConservationLaws.Poly.Class

/-!
# Theorem A2 by induction on the depth, from the lift statement L(G)

Blueprint `polynomial-heavy` §4.5 and §7 (the induction DAG): A2(h) follows from Lemma
A2-red (`HeavyA2.a2_red`) and L(G) for the tail of depth `h − 1`; L(G) needs A2 for the tail
(its gradient fields have full rank), which is A2^vec(h − 1), obtained from A2(h − 1) by
`ScalarReduction.exists_fullRank_of_scalar`. The base is A2(2) (blueprint `polynomial-rest`
Lemma A2-2, `PolyBiasedTwo.power_depthTwo`).

`LG` is the statement L(G) for tails of depth `≥ 2` (named hypothesis);
`polyShiftedPowerBiased_of_LG` proves `AnalyticStatement.polyShiftedPowerBiased` from it.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ConservationLaws

namespace HeavyA2

open PolySplit PolyRead Graph Polynomial Module
open scoped Classical

/-- The gradient fields of the tail (network `(d_1, …, d_{h+1})` with biases) have full rank at
some parameter. -/
def TailFull {h : ℕ} (d : Fin (h + 2) → ℕ) (P : ℝ[X]) : Prop :=
  ∃ ϑ : (layered (dt d) True).Param,
    ((layered (dt d) True).family (σP P) ∅).lieRank ϑ = finrank ℝ (layered (dt d) True).Param

/-- **Statement L(G)** (blueprint `polynomial-heavy` §4.5) for biased tails of depth `≥ 2`, as a named
hypothesis: if the gradient fields of the tail have full rank, the lifted fields
`T̃_A = ∇_ϑ G(A) − c ∑_i G_i(A) ∂_{τ_i}` have full rank on a dense set. -/
def LG : Prop :=
  ∀ (h : ℕ) (d : Fin (h + 2) → ℕ) (hd : ∀ ℓ, 0 < d ℓ) (hh : 0 < h) (a c : ℝ) (n : ℕ),
    2 ≤ h → d (Fin.last (h + 1)) = 1 → a ≠ 0 → c ≠ 0 → 2 ≤ n → TailFull d (C a * X ^ n + C c) →
      LiftFull (wb := True) hd hh (C a * X ^ n + C c) (-c)

/-- **Theorem A2 for `σ = a z^n + c`**, every depth, from L(G). -/
theorem a2_of_LG (H : LG) {a c : ℝ} {n : ℕ} (ha : a ≠ 0) (hc : c ≠ 0) (hn2 : 2 ≤ n) :
    ∀ h, 1 ≤ h → ∀ d : Fin (h + 2) → ℕ, (∀ ℓ, 0 < d ℓ) → d 0 = 1 → d (Fin.last (h + 1)) = 1 →
      ∃ θ : (layered d True).Param,
        ((layered d True).family (σP (C a * X ^ n + C c)) ∅).lieRank θ =
          finrank ℝ (layered d True).Param := by
  intro h h1
  induction h, h1 using Nat.le_induction with
  | base =>
    intro d hd hd0 hdl
    exact PolyBiasedTwo.power_depthTwo trivial hd hd0 hdl ha hc hn2
  | succ h hh1 ih =>
    intro d hd hd0 hdl
    have hσ := PolyNet.analyticOnNhd_poly (C a * X ^ n + C c)
    obtain ⟨θ', hθ'⟩ := ih (layered.sc (dt d)) (layered.sc_pos (dt_pos hd)) (layered.sc_zero _) (layered.sc_last _)
    have htail : TailFull d (C a * X ^ n + C c) :=
      layered.exists_fullRank_of_scalar (dt d) (dt_pos hd) (Nat.succ_pos h) True hσ θ' hθ'
    exact a2_red trivial hd (Nat.succ_pos h) n c hd0 hdl ha hc hn2
      (H (h + 1) d hd (Nat.succ_pos h) a c n (by omega) hdl ha hc hn2 htail)

/-- **`polyShiftedPowerBiased` from L(G)** (Theorem A2 of the blueprint `polynomial-rest`; paper:
Section `an-bias`). -/
theorem polyShiftedPowerBiased_of_LG (H : LG) : AnalyticStatement.polyShiftedPowerBiased := by
  intro a z₀ c n ha hc hn2 h d h2 hd hd0 hdl
  obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
  obtain ⟨θ₀, hθ₀⟩ := a2_of_LG H ha hc hn2 h' (by omega) d hd hd0 hdl
  refine ⟨θ₀ - (layered d True).shiftVec z₀, ?_⟩
  have hb : ∀ v, (layered d True).IsHidden v → (layered d True).biased v := fun v hv =>
    ⟨trivial, hv.1⟩
  have := Graph.lieRank_shift (σ₀ := σP (C a * X ^ n + C c))
    (PolyNet.analyticOnNhd_poly (C a * X ^ n + C c)) z₀ hb (θ₀ - (layered d True).shiftVec z₀)
  rw [sub_add_cancel, hθ₀] at this
  rw [← this]
  congr 3
  funext z
  simp [σP]

end HeavyA2

end ConservationLaws
