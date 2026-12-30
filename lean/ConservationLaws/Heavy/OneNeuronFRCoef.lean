/-
`FR_h(1, d)`, preparation (blueprint `polynomial-heavy` §6.2): the AN-fields `Y_s` and the forcing
`P_s(B)` as polynomials in `s`, their coefficient fields, and two facts on Lie evaluations of
families polynomial in a parameter.

* `Ypoly F δ`, `Ppoly F c`: `Y_s` (multipliers `(1, δ)`) and `P_s(B) = (s − c) J(D + sB)·B` as
  polynomials in `s` over `ℝ[B, D, y]`; `Ycoef`, `Pcoef` their coefficients, zero above `sdeg`.
* `lieEval_trunc`: a family `B : ℕ → E → E` vanishing above `N` and its restriction to
  `Fin (N + 1)` have the same Lie evaluation.
* `lieDim_tsum_fin`: `lieDim (t ↦ Σ_{j ≤ N} t^j R_j) = lieDim R` for `R : Fin (N + 1) → E → E`
  (from `lieDim_tsum_eq`).
* `gq`: a smooth function with `gq v = v` for `v ≥ 1` and `gq > 0`, used for the gauge `n / v`.
-/
import ConservationLaws.Heavy.PrimitiveCor
import ConservationLaws.Heavy.AddNeuronGrad
import ConservationLaws.Lift.Reindex
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Heavy

namespace OneNeuron

open MvPolynomial Finset AnVar
open scoped ContDiff

noncomputable section

/-! ### Lie evaluations of families polynomial in a parameter -/

section lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A family vanishing above `N` and its restriction to `Fin (N + 1)` have the same Lie
evaluation. -/
theorem lieEval_trunc (B : ℕ → E → E) (hB : ∀ j, ContDiff ℝ ∞ (B j)) (N : ℕ)
    (hN : ∀ j, N < j → B j = 0) (p : E) :
    lieEval (fun j : Fin (N + 1) => B j) p = lieEval B p := by
  refine LiftTL.lieEval_eq_of_locSpan (C := fun j : Fin (N + 1) => B j) hB (fun j => hB j) isOpen_univ (fun k => ?_) (fun j => ?_)
    (Set.mem_univ p)
  · exact .of (ψ := fun _ => 1) contDiffOn_const (LieSpan.gen (k : ℕ)) fun θ _ => by simp
  · by_cases hj : j < N + 1
    · exact .of (ψ := fun _ => 1) contDiffOn_const (LieSpan.gen (⟨j, hj⟩ : Fin (N + 1)))
        fun θ _ => by simp
    · refine .of (ψ := fun _ => 0) contDiffOn_const (LieSpan.gen (0 : Fin (N + 1)))
        fun θ _ => ?_
      rw [hN j (by omega)]
      simp

/-- `lieDim (t ↦ Σ_{j ≤ N} t^j R_j) = lieDim R`. -/
theorem lieDim_tsum_fin [FiniteDimensional ℝ E] {N : ℕ} (R : Fin (N + 1) → E → E)
    (hR : ∀ j, ContDiff ℝ ∞ (R j)) (p : E) :
    lieDim (fun t : ℝ => ∑ j : Fin (N + 1), t ^ (j : ℕ) • R j) p = lieDim R p := by
  set B : ℕ → E → E := fun j => if h : j < N + 1 then R ⟨j, h⟩ else 0 with hBdef
  have hB : ∀ j, ContDiff ℝ ∞ (B j) := fun j => by
    simp only [hBdef]
    split_ifs
    · exact hR _
    · exact contDiff_const
  have hBN : ∀ j, N < j → B j = 0 := fun j hj => by
    simp only [hBdef]
    split_ifs with h
    · exact absurd h (by omega)
    · rfl
  have hBR : (fun j : Fin (N + 1) => B j) = R := by
    funext j
    simp only [hBdef]
    split_ifs with h
    · rfl
    · exact absurd j.2 h
  have e : (fun t : ℝ => ∑ j : Fin (N + 1), t ^ (j : ℕ) • R j) =
      fun t : ℝ => ∑ j ∈ range (N + 1), t ^ j • B j := by
    funext t
    rw [← Fin.sum_univ_eq_sum_range (fun j => t ^ j • B j)]
    refine sum_congr rfl fun j _ => ?_
    rw [← hBR]
  rw [e, lieDim_tsum_eq B N hBN p]
  unfold lieDim
  rw [← lieEval_trunc B hB N hBN p, hBR]

end lie

/-! ### A smooth substitute for `v` -/

/-- `gq v = v` for `v ≥ 1`, `gq v = 1` for `v ≤ 0`, smooth and positive. -/
def gq (v : ℝ) : ℝ := v * Real.smoothTransition v + (1 - Real.smoothTransition v)

theorem gq_of_one_le {v : ℝ} (hv : 1 ≤ v) : gq v = v := by
  simp [gq, Real.smoothTransition.one_of_one_le hv]

theorem gq_pos (v : ℝ) : 0 < gq v := by
  unfold gq
  have h0 := Real.smoothTransition.nonneg v
  have h1 := Real.smoothTransition.le_one v
  by_cases hv : 0 < v
  · rcases eq_or_lt_of_le h1 with h | h
    · rw [h]; simpa using hv
    · nlinarith [mul_nonneg hv.le h0]
  · rw [Real.smoothTransition.zero_of_nonpos (not_lt.1 hv)]
    simp

theorem contDiff_gq : ContDiff ℝ ∞ gq := by
  have h : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  exact (contDiff_id.mul h).add (contDiff_const.sub h)

/-! ### `Y_s` and `P_s(B)` as polynomials in `s` -/

variable {ιZ ιY : Type*} [Fintype ιZ] [DecidableEq ιZ] [Fintype ιY] [DecidableEq ιY]

local notation "Rθ" => MvPolynomial (AnVar ιZ ιY) ℝ

/-- `Y_s` (multipliers `(1, δ)`) as a polynomial in `s`. -/
def Ypoly (F : MvPolynomial (ιZ ⊕ ιY) ℝ) (δ : ℝ) : AnVar ιZ ιY → Polynomial Rθ :=
  Sum.elim (fun m => Polynomial.X * shiftPoly ιZ ιY ℝ (Jg F m))
    (Sum.elim (fun m => Polynomial.C (C δ) * shiftPoly ιZ ιY ℝ (Jg F m))
      fun l => shiftPoly ιZ ιY ℝ (Fy F l))

/-- `P_s(B) = (s − c) J(D + sB)·B` as a polynomial in `s`. -/
def Ppoly (F : MvPolynomial (ιZ ⊕ ιY) ℝ) (c : ℝ) : Polynomial Rθ :=
  ∑ m, shiftPoly ιZ ιY ℝ (Jg F m) * ((Polynomial.X - Polynomial.C (C c)) *
    Polynomial.C (X (B m)))

theorem Ypoly_eval (F : MvPolynomial (ιZ ⊕ ιY) ℝ) (δ s : ℝ) (i : AnVar ιZ ιY) :
    (Ypoly F δ i).eval (C s) = anField F 1 δ s i := by
  rcases i with m | m | l
  · simp [Ypoly, anField, shiftPoly_eval]
  · simp [Ypoly, anField, shiftPoly_eval]
  · simp [Ypoly, anField, shiftPoly_eval]

theorem Ppoly_eval (F : MvPolynomial (ιZ ⊕ ιY) ℝ) (c s : ℝ) :
    (Ppoly F c).eval (C s) = anRhs F (fun m => X (B m)) (fun m => C (-c) * X (B m)) s := by
  simp only [Ppoly, anRhs, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, shiftPoly_eval, map_neg]
  refine sum_congr rfl fun m _ => ?_
  ring

/-- A common bound for the degrees in `s`. -/
def sdeg (F : MvPolynomial (ιZ ⊕ ιY) ℝ) (δ c : ℝ) : ℕ :=
  (∑ i, (Ypoly F δ i).natDegree) + (Ppoly F c).natDegree

theorem natDegree_Ypoly_lt (F : MvPolynomial (ιZ ⊕ ιY) ℝ) (δ c : ℝ) (i : AnVar ιZ ιY) :
    (Ypoly F δ i).natDegree < sdeg F δ c + 1 := by
  have := single_le_sum (f := fun i => (Ypoly F δ i).natDegree) (fun _ _ => Nat.zero_le _)
    (mem_univ i)
  simp only [sdeg]
  omega

theorem natDegree_Ppoly_lt (F : MvPolynomial (ιZ ⊕ ιY) ℝ) (δ c : ℝ) :
    (Ppoly F c).natDegree < sdeg F δ c + 1 := by
  simp only [sdeg]
  omega

/-- The coefficient fields of `Y_s`. -/
def Ycoef (F : MvPolynomial (ιZ ⊕ ιY) ℝ) (δ : ℝ) (k : ℕ) : AnVar ιZ ιY → Rθ :=
  fun i => (Ypoly F δ i).coeff k

/-- The coefficients of `P_s(B)`. -/
def Pcoef (F : MvPolynomial (ιZ ⊕ ιY) ℝ) (c : ℝ) (k : ℕ) : Rθ := (Ppoly F c).coeff k

theorem Ycoef_eq_zero (F : MvPolynomial (ιZ ⊕ ιY) ℝ) (δ c : ℝ) {k : ℕ}
    (hk : sdeg F δ c < k) : Ycoef F δ k = 0 := by
  funext i
  exact Polynomial.coeff_eq_zero_of_natDegree_lt
    (lt_of_lt_of_le (natDegree_Ypoly_lt F δ c i) hk)

theorem Pcoef_eq_zero (F : MvPolynomial (ιZ ⊕ ιY) ℝ) (δ c : ℝ) {k : ℕ}
    (hk : sdeg F δ c < k) : Pcoef F c k = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (natDegree_Ppoly_lt F δ c) hk)

/-- `Y_s = Σ_k s^k Y^{(k)}`, evaluated. -/
theorem polyEval_anField_eq_sum (F : MvPolynomial (ιZ ⊕ ιY) ℝ) (δ c s : ℝ) :
    polyEval (anField F 1 δ s) =
      ∑ k ∈ range (sdeg F δ c + 1), s ^ k • polyEval (Ycoef F δ k) := by
  funext b i
  simp only [polyEval, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [← Ypoly_eval]
  exact Model.eval_eval_C_eq_sum _ (natDegree_Ypoly_lt F δ c i) b s

/-- `P_s(B) = Σ_k s^k P^{(k)}`, evaluated. -/
theorem eval_anRhs_eq_sum (F : MvPolynomial (ιZ ⊕ ιY) ℝ) (δ c s : ℝ) (b : AnVar ιZ ιY → ℝ) :
    eval b (anRhs F (fun m => X (B m)) (fun m => C (-c) * X (B m)) s) =
      ∑ k ∈ range (sdeg F δ c + 1), s ^ k * eval b (Pcoef F c k) := by
  rw [← Ppoly_eval]
  exact Model.eval_eval_C_eq_sum _ (natDegree_Ppoly_lt F δ c) b s

local notation "𝕃" => FractionRing Rθ
local notation "ι₀" => algebraMap Rθ (FractionRing Rθ)

/-- `Y_s = Σ_k s^k Y^{(k)}` as rational fields. -/
theorem polyField_anField_eq_sum (F : MvPolynomial (ιZ ⊕ ιY) ℝ) (δ c s : ℝ) :
    polyField (anField F 1 δ s) =
      ∑ k ∈ range (sdeg F δ c + 1), ι₀ (C (s ^ k)) • polyField (Ycoef F δ k) := by
  funext i
  simp only [polyField_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [← Ypoly_eval, Polynomial.eval_eq_sum_range' (natDegree_Ypoly_lt F δ c i), map_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [← C_pow, map_mul, mul_comm]
  rfl

theorem algebraMap_anRhs_eq_sum (F : MvPolynomial (ιZ ⊕ ιY) ℝ) (δ c s : ℝ) :
    ι₀ (anRhs F (fun m => X (B m)) (fun m => C (-c) * X (B m)) s) =
      ∑ k ∈ range (sdeg F δ c + 1), ι₀ (C (s ^ k)) * ι₀ (Pcoef F c k) := by
  rw [← Ppoly_eval, Polynomial.eval_eq_sum_range' (natDegree_Ppoly_lt F δ c), map_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [← C_pow, map_mul, mul_comm]
  rfl

end

end OneNeuron

end Heavy

end ConservationLaws
