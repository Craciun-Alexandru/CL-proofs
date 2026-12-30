/-
**MIX(k; 1, d²)** (blueprint `polynomial-heavy` §4.3, §4.4, §7): `MixStmt` from the remaining step of
L-mix(H), the no-primitive statement `NoPrimMix` (the exponent comparison mod `n` of §4.4 and
the genericity of the tail), kept as the named hypothesis `NoPrimMixStmt`.

Chain: `NoPrimMix` → `LiftFull` (Lemma TL, `liftFull_of_noPrim`) → full rank of the AN-fields
(`mix_of_liftFull`: FAST/Krylov witness, constant frame, R-exc, lifted tail fields in the
vertical space, the `τ` coordinates, Lemma TS and the rescaling).
-/
import ConservationLaws.Heavy.MixLift

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Heavy

namespace Mix

open PolySplit Polynomial
open scoped Classical

/-- **The remaining step of L-mix(H)** (blueprint `polynomial-heavy` §4.4, after TL), as a named
hypothesis: for every bias-free tail of depth `≥ 1` with scalar output and `C^vec`
(`TailFullNB`), there is no primitive `Φ` with `dΦ(∇_ϑ H(A)) = −c l·(H_i(A))_i` on an open set,
`l ≠ 0` (`NoPrimMix` with `κ = −c`). -/
def NoPrimMixStmt (a c : ℝ) (n : ℕ) : Prop :=
  ∀ (h : ℕ) (d : Fin (h + 2) → ℕ) (hd : ∀ ℓ, 0 < d ℓ) (hh : 0 < h),
    d (Fin.last (h + 1)) = 1 → TailFullNB d (C a * X ^ n + C c) →
      NoPrimMix hd hh (C a * X ^ n + C c) (-c)

/-- **MIX(k; 1, d²) from the no-primitive statement** (blueprint `polynomial-heavy` §4.3). -/
theorem mixStmt_of_noPrim {a c : ℝ} {n : ℕ} (ha : a ≠ 0) (hc : c ≠ 0) (hn2 : 2 ≤ n)
    (H : NoPrimMixStmt a c n) : MixStmt a c n := by
  intro h d hd hh hd0 hdl hT δ hδ
  exact mix_of_liftFull hd hd0 hh (δ ^ 2) ha hc hn2 (pow_ne_zero 2 hδ)
    (liftFull_of_noPrim hd hh hdl _ (-c) hT (H h d hd hh hdl hT))

end Mix

end Heavy

end ConservationLaws
