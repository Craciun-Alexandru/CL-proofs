/-
The interface between the algebra of B2 (blueprint `polynomial-b2`, §2–§6.1) and the
step lemma (§6.2, WP-B7): the predicate `GoodB2` on points `q = (v, y)` of `V × Y`.

Paper: `appendix/c2-analytic.tex`, Section `an-fast`, "Freezing the slow parameters" and
Lemma `an-quad` (bias-free half). `GoodB2 q` replaces the constant frame `PolyRead.Frm` (which is
impossible when `σ'(0) = 0`) together with `PolyStep.mem_vertSp_Tf`: at `q = (v, y)`
* the frozen system at the slow point `y` has a fast frame at `v`: the `V`-components of
  `ev_{(v, 0)} Lie{A^y}` exhaust `V`;
* every target field `Tf P j` takes at `y` a value in the vertical space `E(v, y)`.
-/
import ConservationLaws.Poly.Step

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace PolyB2

open PolySplit PolyFrame PolyNet PolyRead PolyStep Polynomial
open scoped Classical

variable {h : ℕ} {d : Fin (h + 2) → ℕ} {wb : Prop}

variable (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) (hh : 0 < h) (P : ℝ[X])

/-- The frozen (auxiliary) system `A^y_t(v, η) = (t g(t v, y), q(t v, y))` of the network
`(1, d_1, …, d_{h+1})` with activation `P` (blueprint `polynomial-b2` §1, Lemma TS). -/
noncomputable abbrev auxB2 (y : Yt d wb) : ℝ → Vt d × Yt d wb → Vt d × Yt d wb :=
  TwoScale.auxField (Pf (gN hd hd0 hh (σP P))) (Qf (qN hd hd0 hh (σP P))) y

/-- **`GoodB2`** (blueprint `polynomial-b2` §6.2, what replaces `Frm`): at `q = (v, y)` the
frozen system at `y` has a fast frame at `v`, and every target `Tf P j` lies at `y` in the
vertical space `E(v, y) = TwoScale.vertSp … v y`. It is stated for any `wb`; B2 uses it with
`wb = False` (no biases). -/
def GoodB2 (q : Vt d × Yt d wb) : Prop :=
  (∀ a : Vt d, ∃ η : Yt d wb, (a, η) ∈ lieEval (auxB2 hd hd0 hh P q.2) (q.1, 0)) ∧
    ∀ j, Tf P j q.2 ∈ TwoScale.vertSp (Pf (gN hd hd0 hh (σP P))) (Qf (qN hd hd0 hh (σP P)))
      q.1 q.2

end PolyB2

end ConservationLaws
