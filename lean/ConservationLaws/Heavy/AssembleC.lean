/-
**The class C (`σ = a z^n + c`, no biases, all widths and depths) from the named pieces**
(blueprint `polynomial-heavy` §7, the node `C(h)`).

The depth induction (strong induction on the depth `H`, all scalar architectures):
* `H = 2`: `AnalyticStatement.onePower_two` (depth two, all widths).
* `H ≥ 3`, `d₁ = 1`: the thin step `PolyThin.onePower_thin` (§6.1) from `C(H − 1)` (induction
  hypothesis).
* `H ≥ 3`, `d₁ ≥ 2`: the identification with the model without column (`Identify`, §5.1) and the
  width induction (`Width.FR_noCol_of_pieces`, §6), whose base `m = 1` (§6.2–6.4) is proved
  (`OneNeuron.fr_one`, `r11rat`, `r12rat`) from FAST and NZ of the tail (`fast_tailPoly`,
  `nz_tailPoly`, `Jg_linearIndependent`, proved) and MIX of the tail; MIX is the named hypothesis
  `MixHyp`, whose premise `C^vec` of the tail (`TailFull`) is supplied here from the induction
  hypothesis (`exists_fullRank_of_scalar`) or, for a tail of depth one, from
  `PolyBase.lieRank_one_layer`. This is the edge `MIX(k) ⇐ C^vec(k − 1)` of the DAG of §7: the
  hypothesis is used non-circularly.

Named hypotheses of the final theorem `onePower_of_pieces`:
* `Width.PropagationHyp11`, `Width.PropagationHyp12`: the remaining steps of §6.6 (equations (P)),
  proved in `Heavy/Propagate*`;
* `MixHyp a c n`: MIX(k; 1, d²) (§4.3), proved in `Heavy/Mix*`.
-/
import ConservationLaws.Heavy.Identify
import ConservationLaws.Heavy.WidthInduction
import ConservationLaws.Heavy.FastBridgeChain
import ConservationLaws.Poly.ThinMain
import ConservationLaws.Poly.Base
import ConservationLaws.ScalarReduction

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Heavy

namespace AssembleC

open MvPolynomial PolySplit PolyRead Graph Module Width Identify
open scoped Classical

/-- **`C^vec` for a bias-free tail** (blueprint `polynomial-heavy` §4.1, §7): the bias-free tail
`layered (dt d) False` with activation `σ = P` has full Lie rank at some parameter. -/
def TailFull {h : ℕ} (d : Fin (h + 2) → ℕ) (P : Polynomial ℝ) : Prop :=
  ∃ ϑ : (layered (dt d) False).Param,
    ((layered (dt d) False).family (σP P) ∅).lieRank ϑ = finrank ℝ (layered (dt d) False).Param

/-- **MIX(k; 1, d²)** (blueprint `polynomial-heavy` §4.1, §4.3, node `MIX(h − 1; 1, d²)` of §7; paper:
Section `an-bias`, "Mixed bias pattern") for `σ = a z^n + c`: for every bias-free tail of depth
`h ≥ 1` with scalar output that has full rank (`TailFull`, i.e. `C^vec` of the tail), and every
`δ ≠ 0`, the AN-fields of `F = tailPoly` with multipliers `(1, δ²)` have full rank at some real
point (the hypothesis `hY` of `OneNeuron.fr_one`). **Named hypothesis**, proved in
`Heavy/Mix*`. -/
def MixHyp (a c : ℝ) (n : ℕ) : Prop :=
  ∀ (h : ℕ) (d : Fin (h + 2) → ℕ) (hd : ∀ ℓ, 0 < d ℓ), 0 < h → d 0 = 1 →
    d (Fin.last (h + 1)) = 1 → TailFull d (Polynomial.C a * Polynomial.X ^ n + Polynomial.C c) →
    ∀ δ : ℝ, δ ≠ 0 → ∃ b₀ : AnVar (Fin (dt d 0)) (TY d False) → ℝ,
      lieDim (fun s : ℝ => polyEval (anField (tailPoly (wb := False) hd
        (Polynomial.C a * Polynomial.X ^ n + Polynomial.C c)) 1 (δ ^ 2) s)) b₀ =
        Fintype.card (AnVar (Fin (dt d 0)) (TY d False))

variable {h : ℕ} {D : Fin (h + 1 + 2) → ℕ} (hD : ∀ ℓ, 0 < D ℓ)

/-- The tail architecture `(1, d₂, …, 1)` of the network `D = (1, d₁, d₂, …, 1)`: its own tail
is `dt (dt D)`. -/
def dD (D : Fin (h + 1 + 2) → ℕ) : Fin (h + 2) → ℕ := Fin.cons 1 (dt (dt D))

include hD in
theorem dD_pos : ∀ ℓ, 0 < dD D ℓ := by
  intro ℓ
  refine Fin.cases ?_ (fun i => ?_) ℓ
  · simp [dD]
  · simp only [dD, Fin.cons_succ]
    exact hD _

variable {a c : ℝ} {n : ℕ}

include hD in
/-- **FAST and NZ for the tail polynomial of `D`** (blueprint `polynomial-heavy` §3.4, proved:
`fast_tailPoly`, `nz_tailPoly`, `Jg_linearIndependent`), depth `h + 2 ≥ 3`. -/
theorem fastNZ_FD (ha : a ≠ 0) (hn : 2 ≤ n) (hh : 0 < h) : FastNZ (FD hD a c n) := by
  intro k _ _
  have hd' := dD_pos hD
  have hdeg : 2 ≤ (PolyThin.Pn a c n).natDegree := by rw [PolyThin.natDegree_Pn ha]; exact hn
  refine ⟨fast_tailPoly (wb := False) hd' rfl hh _ hdeg k,
    fun m => nz_tailPoly (wb := False) hd' rfl hh _ hdeg k m, fun l hl h0 => hl ?_⟩
  refine Jg_linearIndependent (wb := False) hd' rfl hh _ hdeg k l (shiftAt_zero_injective k ?_)
  have e : shiftAt k (0 : k) (∑ m, C (l m) * Jg (map (algebraMap ℝ k) (FD hD a c n)) m) =
      ∑ m, C (l m) * shiftAt k 0 (Jg (map (algebraMap ℝ k) (FD hD a c n)) m) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul]
    congr 1
    simp [shiftAt]
  rw [map_zero]
  exact e.trans h0

/-- The statement `C(H)` for all scalar architectures of depth `H`. -/
def CStmt (a c : ℝ) (n H : ℕ) : Prop :=
  ∀ D : Fin (H + 1) → ℕ, 2 ≤ H → (∀ ℓ, 0 < D ℓ) → D 0 = 1 → D (Fin.last H) = 1 →
    ∃ θ : (layered D False).Param,
      ((layered D False).family (fun z => a * z ^ n + c) ∅).lieRank θ =
        finrank ℝ (layered D False).Param

include hD in
/-- **`C^vec` of the tail from `C` at smaller depths** (§7, edge `MIX(k) ⇐ C^vec(k − 1)`): for a
tail of depth one by `PolyBase.lieRank_one_layer`, otherwise by `exists_fullRank_of_scalar`. -/
theorem tailFull_of_lower (hh : 0 < h) (IH : ∀ m < h + 2, CStmt a c n m) :
    TailFull (dD D) (PolyThin.Pn a c n) := by
  rcases Nat.lt_or_ge h 2 with hlt | hge
  · obtain rfl : h = 1 := by omega
    exact ⟨0, PolyBase.lieRank_one_layer (dt_pos (dt_pos hD)) _
      (Polynomial.differentiable _) 0⟩
  · obtain ⟨θ', hθ'⟩ := IH h (by omega) (layered.sc (dt (dt D))) hge
      (layered.sc_pos (dt_pos (dt_pos hD))) (layered.sc_zero _) (layered.sc_last _)
    rw [← PolyThin.σP_Pn] at hθ'
    exact layered.exists_fullRank_of_scalar (dt (dt D)) (dt_pos (dt_pos hD)) hh False
      (PolyNet.analyticOnNhd_poly _) θ' hθ'

include hD in
/-- MIX for the tail polynomial of `D`, from `MixHyp` and the induction hypothesis. -/
theorem mixReal_FD (hh : 0 < h) (hDl : D (Fin.last (h + 1 + 1)) = 1) (hMix : MixHyp a c n)
    (IH : ∀ m < h + 2, CStmt a c n m) : MixReal (FD hD a c n) :=
  fun δ hδ => hMix h (dD D) (dD_pos hD) hh rfl hDl (tailFull_of_lower hD hh IH) δ hδ

/-- **Theorem C (`an-onepower`) from the named pieces** (blueprint `polynomial-heavy` §7): for
`σ = a z^n + c` with `a c ≠ 0`, `n ≥ 2`, every scalar network without biases has full Lie rank
at some parameter, given the two propagation steps of §6.6 and MIX. -/
theorem onePower_of_pieces (hP11 : PropagationHyp11) (hP12 : PropagationHyp12)
    (hMix : ∀ (a c : ℝ) (n : ℕ), a ≠ 0 → c ≠ 0 → 2 ≤ n → MixHyp a c n) :
    AnalyticStatement.onePower := by
  intro a c n ha hc hn H
  induction H using Nat.strong_induction_on with
  | _ H IH =>
  intro D hH hD hD0 hDl
  rcases (show H = 2 ∨ 3 ≤ H by omega) with rfl | h3
  · exact AnalyticStatement.onePower_two a c n ha hc hn D hD hD0 hDl
  obtain ⟨h, rfl⟩ : ∃ h, H = h + 1 + 1 := ⟨H - 2, by omega⟩
  have hh : 0 < h := by omega
  by_cases hD1 : D 1 = 1
  · exact PolyThin.onePower_thin a c n ha hc hn (h := h + 1) (by omega) D hD hD0 hD1 hDl
      (IH (h + 1) (by omega) (dt D) (by omega) (dt_pos hD) hD1 hDl)
  · have hm : 2 ≤ dt D 0 := by
      have h1 := hD 1
      show 2 ≤ D 1
      omega
    have hFR := FR_noCol_of_pieces (n := n) (c := c) (F := FD (h := h) hD a c n) hn hc (hD _)
      (fastNZ_FD hD ha hn hh) (mixReal_FD hD hh hDl (hMix a c n ha hc hn) IH) hP11 hP12
      (dt D 0) hm
    exact exists_fullRank_of_FR (h := h) hD hD0 c hh ha (by omega) hDl hFR

end AssembleC

end Heavy

end ConservationLaws
