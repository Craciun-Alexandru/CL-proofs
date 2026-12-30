/-
**`FR_h(1, d)`** (blueprint `polynomial-heavy` §6.2): the column model with one neuron has full rank.

In the coordinates `((B, D, y), v)` (`coordL`), `X_t = X̂_{c + t v^n}` with
`X̂_s = (Y_s, (n/v) P_s(B))` (`coord_grad`). The chain of Lie dimensions at a point `(b, 2)`:
coefficient fields in `t` ↔ the fields at fixed `t` (`lieDim_atField_eq`), the linear change of
coordinates (`lieDim_eq_of_equiv`), then **REIDX**, **GL** and translation in `v`
(`lieDim_chain_gen`).
So if `FR` fails, the translation lift `(Y^{(k)}, P^{(k)}(B))` is deficient over the open set
where `Y` has full rank, and **TL** (`exists_primitive_gen`), **RAT**
(`exists_closedForm_of_fderiv`) give a closed rational form `ω` with `ω(Y_s) = P_s(B)`, which
**NP** (`np`) excludes.

Hypotheses on the rest `F` (over `ℝ`): FAST, NZ (`J(D; y) ≠ 0`), and the full rank of the
AN-fields `Y_s` with multipliers `(1, d²)` (`lieDim = card` at a real point; this is
`MIX(h − 1; 1, d²)` of the blueprint).
-/
import ConservationLaws.Heavy.OneNeuronFRCoord
import ConservationLaws.Heavy.OneNeuronChain

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Heavy

namespace OneNeuron

open MvPolynomial Finset AnVar Model Module
open scoped ContDiff

noncomputable section

variable {d₂ : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y]

local notation "Ix" => Idx 1 d₂ (Fin d₂ ⊕ Y)
local notation "AV" => AnVar (Fin d₂) Y
local notation "E" => AnVar (Fin d₂) Y → ℝ

variable (M : ColModel 1 d₂ Y)

/-- The fields `X_t` at fixed `t` in the coordinates `((B, D, y), v)`. -/
def Gt (hd : M.d ≠ 0) (t : ℝ) (q : E × ℝ) : E × ℝ :=
  coordL hd (M.grad t ((coordL hd).symm q) 0)

theorem contDiff_grad (t : ℝ) : ContDiff ℝ ∞ fun x => M.grad t x 0 := by
  have e : (fun x => M.grad t x 0) = polyEval (atField (M.core.subst M.core.F) t) := by
    funext x
    exact (ColModel.polyEval_atField M t x).symm
  rw [e]
  exact contDiff_polyEval _

theorem contDiff_Gt (hd : M.d ≠ 0) (t : ℝ) : ContDiff ℝ ∞ (Gt M hd t) := by
  unfold Gt
  exact (coordL hd).contDiff.comp ((contDiff_grad M t).comp (coordL hd).symm.contDiff)

theorem card_Ix : Fintype.card Ix = Fintype.card AV + 1 := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- **The chain of Lie dimensions**: at the point with coordinates `(b, 2)`, `lieDim` of the
coefficient fields of the model is `lieDim` of the translation lift `(Y^{(k)}, P^{(k)}(B))` at
`(b, 0)`. -/
theorem lieDim_chain (hd : M.d ≠ 0) (hn : 1 ≤ M.n) (b : E) :
    lieDim (fun j : ℕ => polyEval (M.core.field j)) ((coordL hd).symm (b, 2)) =
      lieDim (LiftTL.transLift (Ygen (Ycoef M.F (M.d ^ 2))) (φgen (Pcoef M.F M.c))) (b, 0) := by
  set x := (coordL hd).symm (b, 2)
  -- coefficient fields → fields at fixed `t`
  have h1 : lieDim (fun j : ℕ => polyEval (M.core.field j)) x =
      lieDim (fun t : ℝ => fun x => M.grad t x 0) x := by
    rw [show (fun j : ℕ => polyEval (M.core.field j)) =
      fun j => polyEval (coefField (M.core.subst M.core.F) j) from rfl,
      ← lieDim_atField_eq (M.core.subst M.core.F) x]
    congr 1
    funext t x'
    exact ColModel.polyEval_atField M t x'
  -- the change of coordinates
  have h2 : lieDim (fun t : ℝ => fun x => M.grad t x 0) x = lieDim (Gt M hd) (b, 2) := by
    have := lieDim_eq_of_equiv (coordL hd) 0 (contDiff_grad M) (contDiff_Gt M hd)
      (fun t p => by simp [Gt]) x
    rw [← this]
    simp [x]
  rw [h1, h2]
  refine lieDim_chain_gen _ _ (sdeg M.F (M.d ^ 2) M.c)
    (fun k hk => Ycoef_eq_zero M.F (M.d ^ 2) M.c hk) (fun k hk => Pcoef_eq_zero M.F (M.d ^ 2) M.c hk)
    M.n hn M.c (Gt M hd) (contDiff_Gt M hd) (fun t q hq => ?_) b
  rw [Gt, coord_grad M hd hn t q (by linarith), polyEval_anField_eq_sum M.F (M.d ^ 2) M.c,
    Finset.sum_apply, eval_anRhs_eq_sum M.F (M.d ^ 2) M.c]
  rfl

/-- **`FR_h(1, d)`** (blueprint `polynomial-heavy` §6.2): with FAST, NZ and the full rank of the
AN-fields `Y_s` (multipliers `(1, d²)`) for the rest `F`, `c ≠ 0`, `d ≠ 0`, `n ≥ 1`. -/
theorem fr_one (hn : 1 ≤ M.n) (hc : M.c ≠ 0) (hd : M.d ≠ 0) (hfast : Fast M.F)
    (hJ : ∃ m, shiftAt ℝ 0 (Jg M.F m) ≠ 0)
    (hY : ∃ b₀ : E, lieDim (fun s : ℝ => polyEval (anField M.F 1 (M.d ^ 2) s)) b₀ =
      Fintype.card AV) :
    M.core.FR := by
  by_contra hFR
  obtain ⟨b₀, hb₀⟩ := hY
  -- `Y` in coefficient form
  have hYc : lieDim (fun k : ℕ => polyEval (Ycoef M.F (M.d ^ 2) k)) b₀ = Fintype.card AV := by
    rw [← hb₀]
    have e : (fun s : ℝ => polyEval (anField M.F 1 (M.d ^ 2) s)) = fun s : ℝ =>
        ∑ k ∈ range (sdeg M.F (M.d ^ 2) M.c + 1), s ^ k • polyEval (Ycoef M.F (M.d ^ 2) k) := by
      funext s
      exact polyEval_anField_eq_sum M.F (M.d ^ 2) M.c s
    rw [e, lieDim_tsum_eq _ (sdeg M.F (M.d ^ 2) M.c) (fun k hk => ?_) b₀]
    rw [Ycoef_eq_zero M.F (M.d ^ 2) M.c hk]
    funext b i
    simp [polyEval]
  have hdef : ∀ b : E, lieDim (LiftTL.transLift (Ygen (Ycoef M.F (M.d ^ 2)))
      (φgen (Pcoef M.F M.c))) (b, 0) < Fintype.card AV + 1 := by
    intro b
    rw [← lieDim_chain M hd hn b, ← card_Ix]
    have hle : lieDim (fun j : ℕ => polyEval (M.core.field j)) ((coordL hd).symm (b, 2)) ≤
        finrank ℝ (Ix → ℝ) := Submodule.finrank_le _
    rw [Module.finrank_fintype_fun_eq_card] at hle
    exact lt_of_le_of_ne hle fun h => hFR ⟨_, h⟩
  obtain ⟨w, hw, hwv⟩ := exists_closed_of_deficient _ _ ⟨b₀, hYc⟩ hdef
  -- NP
  refine np (F := M.F) (c := M.c) (δ := M.d ^ 2) hfast hc hJ ⟨w, hw, fun s => ?_⟩
  rw [polyField_anField_eq_sum M.F (M.d ^ 2) M.c s, dotProduct_sum,
    algebraMap_anRhs_eq_sum M.F (M.d ^ 2) M.c s]
  refine sum_congr rfl fun k _ => ?_
  rw [dotProduct_smul, hwv k, smul_eq_mul]

end

end OneNeuron

end Heavy

end ConservationLaws
