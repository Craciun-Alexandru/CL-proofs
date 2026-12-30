/-
Copyright 2026 Alexandru Craciun.
Released under the Apache License 2.0, see the file LICENSE.
-/
import ConservationLaws.Poly.B2.StepB2
import ConservationLaws.Poly.Thin
import ConservationLaws.Poly.Class

/-!
# B2 by induction on the depth (blueprint `polynomial-b2` §6.3, WP-B7)

`polyTwoPowersFlat` (two positive powers, `σ'(0) = 0`, no biases) from the named hypothesis
`GoodB2Open`: for every bias-free architecture `(1, d_1, d_2, …, 1)` with `d_1 ≥ 2` and every such
`P`, `GoodB2` holds on a nonempty open set of points `(v, y)`. The first width `d_1 = 1` does not
need it: there the step is Theorem B2-thin (`PolyThin.twoPowers_thin`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ConservationLaws

namespace PolyB2

open PolySplit PolyNet PolyRead Module Polynomial AnalyticStatement
open scoped Classical

/-- **The hypothesis of the B2 induction** (what WP-B1–WP-B6 prove, blueprint
blueprint `polynomial-b2` §6.1): for every polynomial `P` with two positive powers and `P'(0) = 0`, and
every bias-free network `(1, d_1, …, d_{h+1})` with `h ≥ 1`, `d_1 ≥ 2` and `d_{h+1} = 1`, the
predicate `GoodB2` holds on a nonempty open set of points `(v, y)`. -/
def GoodB2Open : Prop :=
  ∀ P : ℝ[X], TwoPowers P → (derivative P).eval 0 = 0 →
    ∀ (h : ℕ) (d : Fin (h + 2) → ℕ) (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) (hh : 0 < h),
      d (Fin.last (h + 1)) = 1 → 2 ≤ d 1 →
      ∃ U : Set (Vt d × Yt d False), IsOpen U ∧ U.Nonempty ∧ ∀ q ∈ U, GoodB2 hd hd0 hh P q

/-- **B2 for one polynomial** (blueprint `polynomial-b2` §6.3; paper: Section `an-fast`,
Lemma `an-quad`, bias-free half): induction on the depth; the step is
`exists_fullRank_step_of_good` when the first width is at least `2` and Theorem B2-thin when it
is `1`; the tail's full rank is the induction hypothesis transported to vector input by
`layered.exists_fullRank_of_scalar`. -/
theorem fullRankScalar_twoPowers_of_good (hgood : GoodB2Open) (P : ℝ[X]) (hP : TwoPowers P)
    (h0 : (derivative P).eval 0 = 0) : FullRankScalar False (fun z => P.eval z) := by
  obtain ⟨r, s, hr0, hrs, hr, hs⟩ := hP
  intro H
  induction H using Nat.strong_induction_on with
  | _ H ih =>
  intro d hH hd hd0 hdl
  obtain ⟨h, rfl⟩ : ∃ h, H = h + 1 := ⟨H - 1, by omega⟩
  have hh : 0 < h := by omega
  have htail : ∃ ϑ : (layered (dt d) False).Param,
      ((layered (dt d) False).family (σP P) ∅).lieRank ϑ
        = finrank ℝ (layered (dt d) False).Param := by
    by_cases h1 : h = 1
    · subst h1
      exact ⟨0, PolyBase.lieRank_one_layer (dt_pos hd) _ (Polynomial.differentiable P) 0⟩
    · obtain ⟨θ', hθ'⟩ := ih h (by omega) (layered.sc (dt d)) (by omega)
        (layered.sc_pos (dt_pos hd)) (layered.sc_zero _) (layered.sc_last _)
      exact layered.exists_fullRank_of_scalar (dt d) (dt_pos hd) hh False (analyticOnNhd_poly P)
        θ' hθ'
  by_cases hd1 : d 1 = 1
  · exact PolyThin.twoPowers_thin P hr0 hrs hr hs hh d hd hd0 hd1 hdl htail
  · have h2 : 2 ≤ d 1 := by have := hd 1; omega
    exact exists_fullRank_step_of_good hd hd0 hh P hdl
      (hgood P ⟨r, s, hr0, hrs, hr, hs⟩ h0 h d hd hd0 hh hdl h2) htail

/-- **`polyTwoPowersFlat` from `GoodB2Open`** (blueprint `polynomial-b2` §6.3). -/
theorem polyTwoPowersFlat_of_good (hgood : GoodB2Open) : polyTwoPowersFlat :=
  fun P hP h0 => fullRankScalar_twoPowers_of_good hgood P hP h0

end PolyB2

end ConservationLaws
