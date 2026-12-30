/-
**`FR_h(1, 0)`** (blueprint `polynomial-heavy` §6.1): the model without column with one neuron,
`noColCore n c F : Core 1 d₂ Y`, has full rank.

In the coordinates `((W, y), v)` (`coordN`), `X_t = X̂_{c + t v^n}` with
`X̂_A = (∇_{(W,y)} G(A), (n/v)(A − c) G'(A))`, `G(A) = F(W A; y)` (`coordN_ncGrad`). The chain
REIDX, GL, translation (`lieDim_chain_gen`) reduces full rank to the translation lift
`∇_{(W,y)} G(A) + (A − c) G'(A) ∂_v` over the base `∇_{(W,y)} G(A)` (full rank: the hypothesis
`hbase`, which is `C(h − 1)` in the blueprint). If it is deficient, TL and RAT give a closed
rational `ω` with `ω(∇G_k) = [(A − c) G'(A)]_k` for every coefficient `k`
(`exists_closed_of_deficient`). At `k = j − 1` with `G_{j−1} = 0` the left side is `0` and the
right side is `−c j G_j` (`PcoefN_pred`), so `G_j = 0`.

* `fr_noCol_one`: the hypothesis on `G` is: some `G_j ≠ 0` (`j ≥ 1`) has `G_{j−1} = 0`.
* `fr_noCol_one_pow` (`h ≥ 3` in the blueprint): `G ∈ ℝ[W, y][A^n]`, `n ≥ 2`, and `G` depends on
  `A` (the exponent argument of the blueprint: `−1 ≢ 0 mod n`).
* `fr_noCol_one_lin` (`h = 2`): `F = Z`, `d₂ = 1` (the constant term `l c W = 0`).
-/
import ConservationLaws.Heavy.OneNeuronNoColCoef

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Heavy

namespace OneNeuron

open MvPolynomial Finset Model Module
open scoped ContDiff

noncomputable section

variable {d₂ : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y]

local notation "Θ" => Fin d₂ ⊕ Y
local notation "IxN" => Idx 1 d₂ Y

variable (n : ℕ) (c : ℝ) (F : MvPolynomial (Fin d₂ ⊕ Y) ℝ)

/-- The fields `X_t` at fixed `t` in the coordinates `((W, y), v)`. -/
def GtN (t : ℝ) (q : (Θ → ℝ) × ℝ) : (Θ → ℝ) × ℝ := coordN (ncGrad n c F t (coordN.symm q))

theorem contDiff_ncGrad (t : ℝ) : ContDiff ℝ ∞ (ncGrad (m := 1) n c F t) := by
  have e : ncGrad (m := 1) n c F t = polyEval (atField ((noColCore (m := 1) n c F).subst F) t) := by
    funext x
    exact (polyEval_atField_noCol n c F t x).symm
  rw [e]
  exact contDiff_polyEval _

theorem contDiff_GtN (t : ℝ) : ContDiff ℝ ∞ (GtN n c F t) := by
  unfold GtN
  exact coordN.contDiff.comp ((contDiff_ncGrad n c F t).comp coordN.symm.contDiff)

theorem card_IxN : Fintype.card IxN = Fintype.card Θ + 1 := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- **The chain of Lie dimensions** for the model without column. -/
theorem lieDim_chain_noCol (hn : 1 ≤ n) (b : Θ → ℝ) :
    lieDim (fun j : ℕ => polyEval ((noColCore (m := 1) n c F).field j)) (coordN.symm (b, 2)) =
      lieDim (LiftTL.transLift (Ygen (coefField (scalePoly F))) (φgen (PcoefN F c))) (b, 0) := by
  set x := (coordN (d₂ := d₂) (Y := Y)).symm (b, 2)
  have h1 : lieDim (fun j : ℕ => polyEval ((noColCore (m := 1) n c F).field j)) x =
      lieDim (fun t : ℝ => ncGrad (m := 1) n c F t) x := by
    rw [show (fun j : ℕ => polyEval ((noColCore (m := 1) n c F).field j)) =
      fun j => polyEval (coefField ((noColCore (m := 1) n c F).subst F) j) from rfl,
      ← lieDim_atField_eq ((noColCore (m := 1) n c F).subst F) x]
    congr 1
    funext t x'
    exact polyEval_atField_noCol n c F t x'
  have h2 : lieDim (fun t : ℝ => ncGrad (m := 1) n c F t) x = lieDim (GtN n c F) (b, 2) := by
    have := lieDim_eq_of_equiv coordN 0 (contDiff_ncGrad n c F) (contDiff_GtN n c F)
      (fun t p => by simp [GtN]) x
    rw [← this]
    simp [x]
  rw [h1, h2]
  refine lieDim_chain_gen _ _ (NbN F) (fun k hk => coefField_scalePoly_eq_zero F hk)
    (fun k hk => PcoefN_eq_zero F c hk) n hn c (GtN n c F) (contDiff_GtN n c F)
    (fun t q hq => ?_) b
  rw [GtN, coordN_ncGrad n hn c F t q (by linarith)]
  refine Prod.ext ?_ ?_
  · funext i
    simp only [polyEval, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, atField]
    exact eval_pderiv_eval_C_eq_sum _ (natDegree_scalePoly_lt F) _ _ _
  · dsimp only
    rw [eval_eval_C_eq_sum _ (natDegree_PpolyN_lt F c)]
    rfl

/-- **`FR_h(1, 0)`** (blueprint `polynomial-heavy` §6.1): if the base `∇_{(W,y)} G(A)` has full rank
(`C(h − 1)`), `c ≠ 0`, `n ≥ 1`, and some coefficient `G_j ≠ 0` (`j ≥ 1`) of
`G(A) = F(W A; y)` has `G_{j−1} = 0`, then `noColCore n c F` (one neuron) has full rank. -/
theorem fr_noCol_one (hn : 1 ≤ n) (hc : c ≠ 0)
    (hbase : ∃ b₀ : Θ → ℝ, lieDim (fun A : ℝ => polyEval (atField (scalePoly F) A)) b₀ =
      Fintype.card Θ)
    (hG : ∃ j, 1 ≤ j ∧ (scalePoly F).coeff j ≠ 0 ∧ (scalePoly F).coeff (j - 1) = 0) :
    (noColCore (m := 1) n c F).FR := by
  by_contra hFR
  obtain ⟨b₀, hb₀⟩ := hbase
  have hbase' : lieDim (fun k : ℕ => polyEval (coefField (scalePoly F) k)) b₀ = Fintype.card Θ := by
    rw [← lieDim_atField_eq, hb₀]
  have hdef : ∀ b : Θ → ℝ, lieDim (LiftTL.transLift (Ygen (coefField (scalePoly F)))
      (φgen (PcoefN F c))) (b, 0) < Fintype.card Θ + 1 := by
    intro b
    rw [← lieDim_chain_noCol n c F hn b, ← card_IxN]
    have hle : lieDim (fun j : ℕ => polyEval ((noColCore (m := 1) n c F).field j))
        (coordN.symm (b, 2)) ≤ finrank ℝ (IxN → ℝ) := Submodule.finrank_le _
    rw [Module.finrank_fintype_fun_eq_card] at hle
    exact lt_of_le_of_ne hle fun h => hFR ⟨_, h⟩
  obtain ⟨w, -, hwv⟩ := exists_closed_of_deficient _ _ ⟨b₀, hbase'⟩ hdef
  obtain ⟨j, hj, hGj, hG0⟩ := hG
  have h := hwv (j - 1)
  have hzero : coefField (scalePoly F) (j - 1) = 0 := by
    funext i
    simp [coefField, hG0]
  rw [hzero, show polyField (0 : Θ → MvPolynomial Θ ℝ) = 0 by funext i; simp, dotProduct_zero,
    eq_comm, map_eq_zero_iff _ (IsFractionRing.injective _ _), PcoefN_pred F c hj hG0,
    neg_eq_zero] at h
  have hj0 : (j : MvPolynomial Θ ℝ) ≠ 0 := by
    rw [← map_natCast (C : ℝ →+* MvPolynomial Θ ℝ)]
    exact (C_ne_zero).2 (by exact_mod_cast (show j ≠ 0 by omega))
  exact mul_ne_zero ((C_ne_zero).2 hc) (mul_ne_zero hGj hj0) h

/-- `FR_h(1, 0)` for `h ≥ 3` (blueprint `polynomial-heavy` §6.1): `G ∈ ℝ[W, y][A^n]` with `n ≥ 2`,
and `G` depends on `A`. -/
theorem fr_noCol_one_pow (hn : 2 ≤ n) (hc : c ≠ 0)
    (hbase : ∃ b₀ : Θ → ℝ, lieDim (fun A : ℝ => polyEval (atField (scalePoly F) A)) b₀ =
      Fintype.card Θ)
    (hpow : ∀ k, ¬ n ∣ k → (scalePoly F).coeff k = 0)
    (hdep : ∃ j, 1 ≤ j ∧ (scalePoly F).coeff j ≠ 0) :
    (noColCore (m := 1) n c F).FR := by
  obtain ⟨j, hj, hGj⟩ := hdep
  refine fr_noCol_one n c F (by omega) hc hbase ⟨j, hj, hGj, hpow _ fun hdvd => ?_⟩
  have hnj : n ∣ j := by
    by_contra h
    exact hGj (hpow j h)
  have h1 : n ∣ 1 := by
    have := Nat.dvd_sub hnj hdvd
    rwa [Nat.sub_sub_self hj] at this
  have := Nat.le_of_dvd one_pos h1
  omega

/-- `FR_2(1, 0)` (blueprint `polynomial-heavy` §6.1, `h = 2`): `F = Z`, `d₂ = 1`, no other parameters. -/
theorem fr_noCol_one_lin (hn : 1 ≤ n) (hc : c ≠ 0) :
    (noColCore (m := 1) (d₂ := 1) (Y := Empty) n c (X (Sum.inl 0))).FR := by
  have hG : scalePoly (d₂ := 1) (Y := Empty) (X (Sum.inl 0)) =
      Polynomial.C (X (Sum.inl 0)) * Polynomial.X := by
    simp [scalePoly, scaleS]
  refine fr_noCol_one n c _ hn hc ⟨0, ?_⟩ ⟨1, le_rfl, ?_, ?_⟩
  · have hcard : Fintype.card (Fin 1 ⊕ Empty) = 1 := by simp
    rw [hcard]
    refine le_antisymm ?_ ?_
    · have := Submodule.finrank_le (lieEval (fun A : ℝ => polyEval (atField
        (scalePoly (d₂ := 1) (Y := Empty) (X (Sum.inl 0))) A)) 0)
      rwa [Module.finrank_fintype_fun_eq_card, hcard] at this
    · have hmem := (LieSpan.gen (B := fun A : ℝ => polyEval (atField
        (scalePoly (d₂ := 1) (Y := Empty) (X (Sum.inl 0))) A)) 1).mem_lieEval 0
      have hne : polyEval (atField (scalePoly (d₂ := 1) (Y := Empty) (X (Sum.inl 0))) 1) 0 ≠ 0 := by
        intro h
        have := congrFun h (Sum.inl 0)
        simp [polyEval, atField, hG] at this
      refine Nat.one_le_iff_ne_zero.2 fun h0 => hne ?_
      have := Submodule.finrank_eq_zero.1 h0
      rw [this] at hmem
      exact (Submodule.mem_bot ℝ).1 hmem
  · rw [hG, Polynomial.coeff_C_mul_X]
    exact X_ne_zero _
  · rw [hG]
    simp

end

end OneNeuron

end Heavy

end ConservationLaws
