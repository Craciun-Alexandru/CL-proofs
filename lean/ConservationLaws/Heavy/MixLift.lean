/-
**L-mix(H), the TL step** (blueprint `polynomial-heavy` §4.4, first sentence of the proof).

For the bias-free tail `H` (`layered (dt d) False`, scalar output) with full rank of its gradient
fields (`TailFullNB`, `C^vec`), the fields `∇_ϑ H(A)` have full rank on a dense open set of
parameters (`gradT_dense`). If the lifted fields `T̃_A = (∇_ϑ H(A), κ (H_i(A))_i)`
(`HeavyA2.liftF`) were rank-deficient on an open set `V`, Lemma TL
(`LiftTL.exists_closed_of_lift_deficient`) would give a nonempty open `O' ⊆ V`, a linear form
`l ≠ 0` and a smooth `Φ` with `dΦ(∇_ϑ H(A)) = l(κ H_·(A))` on `O'` for all `A`.

`NoPrimMix` is the statement that no such `(O', l, Φ)` exists; `liftFull_of_noPrim` proves
L-mix(H) in the form `HeavyA2.LiftFull` from it.
-/
import ConservationLaws.Heavy.MixTail
import ConservationLaws.Lift.TL
import ConservationLaws.Poly.Thin

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ConservationLaws

namespace Heavy

namespace Mix

open PolySplit PolyRead PolyBiasedNet HeavyA2 Graph Module Set
open scoped Classical Topology ContDiff

noncomputable section

variable {h : ℕ} {d : Fin (h + 2) → ℕ} (hd : ∀ ℓ, 0 < d ℓ) (hh : 0 < h)
  (hdl : d (Fin.last (h + 1)) = 1) (P : Polynomial ℝ)

include hdl in
/-- The tail family and the fields `A ↦ ∇_ϑ H(A)` have the same Lie evaluation. -/
theorem lieEval_gradT (ϑ : Th d False) :
    lieEval (fun A => gradT (wb := False) hd hh P A) ϑ =
      lieEval ((layered (dt d) False).family (σP P) ∅).gens ϑ := by
  refine le_antisymm ?_ ?_
  · exact lieEval_comp_le ((layered (dt d) False).family (σP P) ∅).gens
      (fun A => (tin A, outT hd hh)) ϑ
  · refine lieEval_mono (fun k => ?_) ϑ
    obtain ⟨x, o⟩ := k
    have e : ((layered (dt d) False).family (σP P) ∅).gens (x, o) =
        gradT (wb := False) hd hh P (fun j => x ⟨⟨0, j⟩, (layered.isInput_iff (dt_pos hd) _).mpr
          rfl⟩) := by
      show (fun θ => ((layered (dt d) False).family (σP P) ∅).field θ x o) = _
      funext θ
      rw [gradT, ← PolyStep.tin_eq hd x, ← PolyStep.out_eq hd hh hdl o]
    rw [e]
    exact LieSpan.gen _

include hdl in
/-- **Genericity**: full rank of the tail at one parameter gives full rank of `A ↦ ∇_ϑ H(A)` on
a dense open set. -/
theorem gradT_dense (hT : TailFullNB d P) :
    IsOpen {ϑ : Th d False | lieDim (fun A => gradT (wb := False) hd hh P A) ϑ =
        finrank ℝ (Th d False)} ∧
      Dense {ϑ : Th d False | lieDim (fun A => gradT (wb := False) hd hh P A) ϑ =
        finrank ℝ (Th d False)} := by
  obtain ⟨θ₀, hθ₀⟩ := hT
  have e : {ϑ : Th d False | lieDim (fun A => gradT (wb := False) hd hh P A) ϑ =
      finrank ℝ (Th d False)} = {θ | ((layered (dt d) False).family (σP P) ∅).lieRank θ
        = finrank ℝ (layered (dt d) False).Param} := by
    ext θ
    simp only [Set.mem_ofPred_eq, lieDim, Family.lieRank_eq]
    rw [lieEval_gradT hd hh hdl P]
  rw [e]
  exact PolyThin.generic_full P hθ₀

/-- **No primitive** (the conclusion of §4.4 after TL): there is no nonempty open set `O` of tail
parameters, linear form `l ≠ 0` and function `Φ`, smooth on `O`, with
`dΦ(∇_ϑ H(A)) = l(κ H_·(A))` on `O` for all inputs `A`. -/
def NoPrimMix (κ : ℝ) : Prop :=
  ∀ O : Set (Th d False), IsOpen O → O.Nonempty → ∀ l : (Fin (dt d 0) → ℝ) →L[ℝ] ℝ, l ≠ 0 →
    ∀ Φ : Th d False → ℝ, ContDiffOn ℝ ∞ Φ O →
      ¬ ∀ A, ∀ ϑ ∈ O, fderiv ℝ Φ ϑ (gradT (wb := False) hd hh P A ϑ) =
        l (fun i => κ * GiT (wb := False) hd P i A ϑ)

include hdl in
/-- **L-mix(H) from the no-primitive statement** (Lemma TL). -/
theorem liftFull_of_noPrim (κ : ℝ) (hT : TailFullNB d P) (hNP : NoPrimMix hd hh P κ) :
    LiftFull (wb := False) hd hh P κ := by
  intro V hV hVne
  obtain ⟨hSo, hSd⟩ := gradT_dense hd hh hdl P hT
  set S := {ϑ : Th d False | lieDim (fun A => gradT (wb := False) hd hh P A) ϑ =
    finrank ℝ (Th d False)} with hS
  have hOne : (V ∩ S).Nonempty := by
    obtain ⟨ϑ, hϑ⟩ := hSd.inter_open_nonempty V hV hVne
    exact ⟨ϑ, hϑ.1, hϑ.2⟩
  by_contra hcon
  push Not at hcon
  have hX : ∀ A, ContDiff ℝ ∞ (gradT (wb := False) hd hh P A) := fun A => contDiff_gradT hd hh P A
  have hφ : ∀ A, ContDiff ℝ ∞ (fun ϑ : Th d False => fun i => κ * GiT (wb := False) hd P i A ϑ) :=
    fun A => contDiff_pi.2 fun i => contDiff_const.mul (contDiff_GiT hd P A i)
  have hlift : liftF (wb := False) hd hh P κ =
      LiftTL.transLift (fun A => gradT (wb := False) hd hh P A)
        (fun A ϑ => fun i => κ * GiT (wb := False) hd P i A ϑ) := rfl
  obtain ⟨O', hO'sub, hO'ne, hO'o, l, hl, Φ, hΦ, hΦY⟩ :=
    LiftTL.exists_closed_of_lift_deficient hX hφ (hV.inter hSo) hOne (fun b hb => hb.2)
      (fun b hb => by
        have := hcon b hb.1
        rw [hlift, Module.finrank_prod] at this
        exact this)
  refine hNP O' hO'o hO'ne l hl Φ hΦ fun A ϑ hϑ => ?_
  have := hΦY _ (LieSpan.gen A) ϑ hϑ 0
  simpa [LiftTL.transLift] using this

/-- **The exponent comparison** (blueprint `polynomial-heavy` §4.4, "The left side … The right side …
Compare"): a primitive `Φ` with `dΦ(∇_ϑ H(A)) = l(κ H_·(A))` on `O` forces `l(H_·(A)) = 0` on `O`
for all `A` (the two sides have exponents `≡ 0` and `≡ n − 1 mod n` along `A ↦ sA`; for a linear
tail, evaluate at `A = 0`). -/
def ExpMix (κ : ℝ) : Prop :=
  ∀ O : Set (Th d False), IsOpen O → ∀ l : (Fin (dt d 0) → ℝ) →L[ℝ] ℝ,
    ∀ Φ : Th d False → ℝ, ContDiffOn ℝ ∞ Φ O →
      (∀ A, ∀ ϑ ∈ O, fderiv ℝ Φ ϑ (gradT (wb := False) hd hh P A ϑ) =
        l (fun i => κ * GiT (wb := False) hd P i A ϑ)) →
      ∀ A, ∀ ϑ ∈ O, l (fun i => GiT (wb := False) hd P i A ϑ) = 0

/-- **Genericity** (blueprint `polynomial-heavy` §4.4, "This fails at generic parameters"): for
`l ≠ 0`, the derivative `l(H_·(A; ϑ))` of the tail in the direction `l` does not vanish for all
inputs `A` and all `ϑ` in a nonempty open set. -/
def GenMix : Prop :=
  ∀ O : Set (Th d False), IsOpen O → O.Nonempty → ∀ l : (Fin (dt d 0) → ℝ) →L[ℝ] ℝ, l ≠ 0 →
    ¬ ∀ A, ∀ ϑ ∈ O, l (fun i => GiT (wb := False) hd P i A ϑ) = 0

theorem noPrim_of_exp_gen (κ : ℝ) (hE : ExpMix hd hh P κ) (hG : GenMix (d := d) hd P) :
    NoPrimMix hd hh P κ := fun O hO hOne l hl Φ hΦ hid =>
  hG O hO hOne l hl (hE O hO l Φ hΦ hid)

end

end Mix

end Heavy

end ConservationLaws
