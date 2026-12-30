/-
One neuron (blueprint `polynomial-heavy` §6.1, §6.2): the chain REIDX, GL, TL, RAT in a form common to
the model with a column (`FR_h(1, d)`, `OneNeuronFR`) and without (`FR_h(1, 0)`,
`OneNeuronNoCol`).

Data: polynomial fields `Ycoef k` on `ℝ^σ` and polynomials `Pcoef k` (`k ≤ N`), the base
`Y_s = Σ_k s^k Y^{(k)}` and the forcing `P_s = Σ_k s^k P^{(k)}`; a family `G_t` of smooth fields
on `ℝ^σ × ℝ` (the coordinate `v` last) with `G_t = X̂_{c + t v^n}`, `X̂_s = (Y_s, (n/v) P_s)` on
`{v ≥ 1}`.

* `lieDim_chain_gen`: `lieDim G (b, 2) = lieDim (transLift Y^{(·)} P^{(·)}) (b, 0)`, by the
  local equality on `{v > 1}`, `lieDim_tsum_fin`, **REIDX** (`lieEval_reindex`, `h = v^n`),
  truncation, **GL** (`lieDim_gaugeLift_eq`, gauge `n / gq`), and translation in `v`.
* `exists_closed_of_deficient`: if `Y^{(·)}` has full rank at a point and the translation lift is
  deficient at every `(b, 0)`, then **TL** (`exists_primitive_gen`) and **RAT**
  (`exists_closedForm_of_fderiv`) give a closed rational form `ω` with `ω(Y^{(k)}) = P^{(k)}`
  for all `k`.
-/
import ConservationLaws.Heavy.OneNeuronFRCoef
import ConservationLaws.Heavy.Forms
import ConservationLaws.Lift.TL

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Heavy

namespace OneNeuron

open MvPolynomial Finset Model Module
open scoped ContDiff

noncomputable section

variable {σ : Type} [Fintype σ] [DecidableEq σ]
  (Ycoef : ℕ → σ → MvPolynomial σ ℝ) (Pcoef : ℕ → MvPolynomial σ ℝ)

local notation "E" => σ → ℝ

/-- The coefficient fields `Y^{(k)}`, evaluated. -/
def Ygen (k : ℕ) : E → E := polyEval (Ycoef k)

/-- The coefficients `P^{(k)}`, evaluated. -/
def φgen (k : ℕ) (b : E) : ℝ := eval b (Pcoef k)

/-- The gauge `n / v` (made smooth: `n / gq v`). -/
def ggen (n : ℕ) (v : ℝ) : ℝ := n / gq v

theorem contDiff_Ygen (k : ℕ) : ContDiff ℝ ∞ (Ygen Ycoef k) := contDiff_polyEval _

theorem contDiff_φgen (k : ℕ) : ContDiff ℝ ∞ (φgen Pcoef k) := contDiff_eval _

theorem contDiff_ggen (n : ℕ) : ContDiff ℝ ∞ (ggen n) :=
  contDiff_const.div contDiff_gq fun v => (gq_pos v).ne'

theorem contDiff_gaugeLift_gen (n k : ℕ) :
    ContDiff ℝ ∞ (LiftTL.gaugeLift (Ygen Ycoef) (φgen Pcoef) (ggen n) k) :=
  ((contDiff_Ygen Ycoef k).comp contDiff_fst).prodMk
    (((contDiff_ggen n).comp contDiff_snd).mul ((contDiff_φgen Pcoef k).comp contDiff_fst))

theorem contDiff_transLift_gen (k : ℕ) :
    ContDiff ℝ ∞ (LiftTL.transLift (Ygen Ycoef) (φgen Pcoef) k) :=
  ((contDiff_Ygen Ycoef k).comp contDiff_fst).prodMk ((contDiff_φgen Pcoef k).comp contDiff_fst)

/-- **The chain REIDX, GL, translation**: if `G_t = X̂_{c + t v^n}` on `{v ≥ 1}`, then
`lieDim G (b, 2) = lieDim (transLift Y^{(·)} P^{(·)}) (b, 0)`. -/
theorem lieDim_chain_gen (N : ℕ) (hY : ∀ k, N < k → Ycoef k = 0)
    (hP : ∀ k, N < k → Pcoef k = 0) (n : ℕ) (hn : 1 ≤ n) (c : ℝ)
    (G : ℝ → E × ℝ → E × ℝ) (hG : ∀ t, ContDiff ℝ ∞ (G t))
    (hGeq : ∀ t (q : E × ℝ), 1 ≤ q.2 → G t q =
      (∑ k ∈ range (N + 1), (c + t * q.2 ^ n) ^ k • polyEval (Ycoef k) q.1,
        (n / q.2) * ∑ k ∈ range (N + 1), (c + t * q.2 ^ n) ^ k * eval q.1 (Pcoef k)))
    (b : E) :
    lieDim G (b, 2) = lieDim (LiftTL.transLift (Ygen Ycoef) (φgen Pcoef)) (b, 0) := by
  set Ch : Fin (N + 1) → E × ℝ → E × ℝ := fun k =>
    LiftTL.gaugeLift (Ygen Ycoef) (φgen Pcoef) (ggen n) k with hChdef
  have hCh : ∀ k, ContDiff ℝ ∞ (Ch k) := fun k => contDiff_gaugeLift_gen Ycoef Pcoef n k
  set hv : E × ℝ → ℝ := fun q => q.2 ^ n with hvdef
  have hhv : ContDiff ℝ ∞ hv := contDiff_snd.pow _
  set Rf := LiftTL.reindex Ch hv c with hRfdef
  have hRf : ∀ j, ContDiff ℝ ∞ (Rf j) := fun j => by
    rw [hRfdef]
    unfold LiftTL.reindex
    exact ContDiff.sum fun k _ => (LiftTL.contDiff_reidxMat hhv c j k).smul (hCh k)
  -- on `{v ≥ 1}`, `G_t = Σ_j t^j R_j`
  have hGR : ∀ t (q : E × ℝ), 1 ≤ q.2 → G t q = ∑ j : Fin (N + 1), t ^ (j : ℕ) • Rf j q := by
    intro t q hq
    rw [hRfdef, LiftTL.sum_pow_smul_reindex, hGeq t q hq]
    refine Prod.ext ?_ ?_
    · dsimp only
      rw [Prod.fst_sum, ← Fin.sum_univ_eq_sum_range (fun k => (c + t * q.2 ^ n) ^ k •
        polyEval (Ycoef k) q.1)]
      refine sum_congr rfl fun k _ => ?_
      simp [hChdef, hvdef, LiftTL.gaugeLift, Ygen]
    · dsimp only
      rw [Prod.snd_sum, ← Fin.sum_univ_eq_sum_range (fun k => (c + t * q.2 ^ n) ^ k *
        eval q.1 (Pcoef k)), mul_sum]
      refine sum_congr rfl fun k _ => ?_
      simp only [hChdef, hvdef, LiftTL.gaugeLift, Prod.smul_snd, smul_eq_mul, ggen, φgen,
        gq_of_one_le hq]
      ring
  set T : ℝ → E × ℝ → E × ℝ := fun t => ∑ j : Fin (N + 1), t ^ (j : ℕ) • Rf j
  have hT : ∀ t, ContDiff ℝ ∞ (T t) := fun t => by
    have e : T t = fun q => ∑ j : Fin (N + 1), t ^ (j : ℕ) • Rf j q := by
      funext q
      simp [T, Finset.sum_apply]
    rw [e]
    exact ContDiff.sum fun j _ => (hRf j).const_smul _
  have hU : IsOpen {q : E × ℝ | 1 < q.2} := isOpen_lt continuous_const continuous_snd
  have h3 : lieEval G (b, 2) = lieEval T (b, 2) := by
    refine LiftTL.lieEval_eq_of_locSpan hT hG hU (fun t => ?_) (fun t => ?_) (by norm_num)
    · refine .of (ψ := fun _ => 1) contDiffOn_const (LieSpan.gen t) fun q hq => ?_
      rw [one_smul, hGR t q (le_of_lt hq)]
      simp [T]
    · refine .of (ψ := fun _ => 1) contDiffOn_const (LieSpan.gen t) fun q hq => ?_
      rw [one_smul, hGR t q (le_of_lt hq)]
      simp [T]
  have h4 : lieDim T (b, 2) = lieDim Rf (b, 2) := lieDim_tsum_fin _ hRf _
  -- REIDX
  have h5 : lieEval Rf (b, 2) = lieEval Ch (b, 2) :=
    LiftTL.lieEval_reindex hCh hhv c (by simp [hvdef])
  -- truncation
  have h6 : lieEval Ch (b, 2) =
      lieEval (LiftTL.gaugeLift (Ygen Ycoef) (φgen Pcoef) (ggen n)) (b, 2) := by
    refine lieEval_trunc _ (contDiff_gaugeLift_gen Ycoef Pcoef n) _ (fun k hk => ?_) _
    funext q
    refine Prod.ext ?_ ?_
    · simp only [LiftTL.gaugeLift, Ygen, hY k hk, Prod.fst_zero, Pi.zero_apply]
      funext i
      simp [polyEval]
    · simp [LiftTL.gaugeLift, φgen, hP k hk]
  -- GL
  have h7 : lieDim (LiftTL.gaugeLift (Ygen Ycoef) (φgen Pcoef) (ggen n)) (b, 2) =
      lieDim (LiftTL.transLift (Ygen Ycoef) (φgen Pcoef)) (b, 2) := by
    refine LiftTL.lieDim_gaugeLift_eq (contDiff_Ygen Ycoef) (contDiff_φgen Pcoef)
      (contDiff_ggen n) ?_
    simp only [ggen]
    exact div_ne_zero (by exact_mod_cast (show n ≠ 0 by omega)) (gq_pos 2).ne'
  -- translation invariance in `v`
  have h8 : lieDim (LiftTL.transLift (Ygen Ycoef) (φgen Pcoef)) (b, 2) =
      lieDim (LiftTL.transLift (Ygen Ycoef) (φgen Pcoef)) (b, 0) := by
    have := lieDim_eq_of_equiv (ContinuousLinearEquiv.refl ℝ (E × ℝ)) ((0 : E), (2 : ℝ))
      (contDiff_transLift_gen Ycoef Pcoef) (contDiff_transLift_gen Ycoef Pcoef)
      (fun k p => by simp [LiftTL.transLift]) (b, 0)
    simpa using this
  rw [lieDim, h3, ← lieDim, h4, lieDim, h5, h6, ← lieDim, h7, h8]

/-- **TL and RAT**: if `Y^{(·)}` has full rank at a point and the translation lift
`(Y^{(·)}, P^{(·)})` is deficient at every `(b, 0)`, there is a closed rational form `ω` with
`ω(Y^{(k)}) = P^{(k)}` for all `k`. -/
theorem exists_closed_of_deficient
    (hbase : ∃ b₀ : E, lieDim (fun k : ℕ => polyEval (Ycoef k)) b₀ = Fintype.card σ)
    (hdef : ∀ b : E, lieDim (LiftTL.transLift (Ygen Ycoef) (φgen Pcoef)) (b, 0) <
      Fintype.card σ + 1) :
    ∃ w : σ → FractionRing (MvPolynomial σ ℝ), IsClosedForm w ∧
      ∀ k, w ⬝ᵥ polyField (Ycoef k) = algebraMap _ _ (Pcoef k) := by
  obtain ⟨b₀, hb₀⟩ := hbase
  obtain ⟨Z, -, hZk, hdet⟩ := exists_frame_of_lieDim_eq hb₀
  set O := {b : E | eval b (Matrix.of Z).det ≠ 0}
  have hO : IsOpen O := isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const
  have hfull : ∀ b ∈ O, lieDim (Ygen Ycoef) b = finrank ℝ E := by
    intro b hb
    rw [Module.finrank_fintype_fun_eq_card]
    exact lieDim_eq_of_frame Z (fun a => by simpa only [mapField_real] using hZk ℝ a) hb
  have hdef' : ∀ b ∈ O, lieDim (LiftTL.transLift (Ygen Ycoef) (φgen Pcoef)) (b, 0) <
      finrank ℝ E + finrank ℝ ℝ := by
    intro b _
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_self]
    exact hdef b
  obtain ⟨O', -, hne', hO', l, hl, Φ, hΦ, hΦv⟩ :=
    LiftTL.exists_primitive_gen (contDiff_Ygen Ycoef) (contDiff_φgen Pcoef) hO ⟨b₀, hdet⟩ hfull
      hdef'
  have hlx : ∀ x : ℝ, l x = x * l 1 := fun x => by
    rw [← smul_eq_mul, ← l.map_smul, smul_eq_mul, mul_one]
  have hl1 : l 1 ≠ 0 := fun h => hl (ContinuousLinearMap.ext fun x => by simp [hlx x, h])
  have hX : FieldFullRank fun k : ℕ => polyField (Ycoef k) := by
    have := fieldFullRank_of_lieDim_eq hb₀ ℝ
    simpa only [mapField_real] using this
  obtain ⟨Δ, Nn, -, hω, hωv, -⟩ := exists_closedForm_of_fderiv hX
    (fun k => C (l 1) * Pcoef k) hO' hne' (hΦ.of_le (by norm_num))
    (fun k x hx => by
      rw [show polyEval (Ycoef k) x = Ygen Ycoef k x from rfl, hΦv k x hx, hlx,
        map_mul, eval_C, φgen, mul_comm])
  refine ⟨(l 1)⁻¹ • _, hω.smul _, fun k => ?_⟩
  rw [smul_dotProduct, hωv k, Algebra.smul_def, IsScalarTower.algebraMap_apply ℝ (MvPolynomial σ ℝ),
    algebraMap_eq, ← map_mul, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hl1, C_1, one_mul]

end

end OneNeuron

end Heavy

end ConservationLaws
