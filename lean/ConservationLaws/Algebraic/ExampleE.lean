/-
Section `an-rad` of Appendix `sec:appendix-analytic` (sections/appendix/c2-analytic.tex),
"Allowing moving coefficients", without biases: an instance of class E,
`σ = ((z² + 3)(z⁴ - 4z² + 24)²)^(-1/2)` (`m = 2`, `S = σ² = 1/G(z²)`,
`G(w) = (w + 3)(w² - 4w + 24)² = w⁵ - 5w⁴ + 40w³ + 1728`,
`R = -(z - z⁻¹ + 12 z⁻³ + 72 z⁻⁵)/5`). It shows that the hypotheses of
`fullRankScalar_of_caseE` can be satisfied, and that they are not those of `Alg.CaseA0`
(`R` has four exponents) nor of the paper's path case (`σ²` has degree `-10`, so it is not
`M(z²)` for a Möbius map `M`).
-/
import ConservationLaws.Algebraic.CaseE
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

namespace ConservationLaws

namespace Alg

open Polynomial ConservationLaws.AnalyticStatement

/-- `Q(z) = (z² + 3)(z⁴ - 4z² + 24)² = z¹⁰ - 5z⁸ + 40z⁶ + 1728`. -/
noncomputable def QE : ℝ[X] := X ^ 10 - C 5 * X ^ 8 + C 40 * X ^ 6 + C 1728

theorem QE_eval (z : ℝ) : QE.eval z = (z ^ 2 + 3) * (z ^ 4 - 4 * z ^ 2 + 24) ^ 2 := by
  simp only [QE, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]
  ring

theorem QE_pos (z : ℝ) : 0 < QE.eval z := by
  rw [QE_eval]
  have h1 : 0 < z ^ 4 - 4 * z ^ 2 + 24 := by nlinarith [sq_nonneg (z ^ 2 - 2)]
  positivity

/-- The activation of class E, written with `exp` and `log`. -/
noncomputable def sigE (z : ℝ) : ℝ := Real.exp (-(Real.log (QE.eval z) / 2))

theorem sigE_sq (z : ℝ) : QE.eval z * sigE z ^ 2 = 1 := by
  unfold sigE
  rw [← Real.exp_natCast_mul]
  have : ((2 : ℕ) : ℝ) * -(Real.log (QE.eval z) / 2) = -Real.log (QE.eval z) := by
    push_cast; ring
  rw [this, Real.exp_neg, Real.exp_log (QE_pos z)]
  exact mul_inv_cancel₀ (QE_pos z).ne'

theorem sigE_eq (z : ℝ) :
    sigE z = (Real.sqrt ((z ^ 2 + 3) * (z ^ 4 - 4 * z ^ 2 + 24) ^ 2))⁻¹ := by
  rw [← QE_eval]
  have hpos : 0 < sigE z := Real.exp_pos _
  have h := sigE_sq z
  have hs : 0 < Real.sqrt (QE.eval z) := Real.sqrt_pos.2 (QE_pos z)
  have h2 : (Real.sqrt (QE.eval z) * sigE z) ^ 2 = 1 := by
    rw [mul_pow, Real.sq_sqrt (QE_pos z).le]
    exact h
  have h3 : Real.sqrt (QE.eval z) * sigE z = 1 := by
    have h0 : 0 < Real.sqrt (QE.eval z) * sigE z := mul_pos hs hpos
    nlinarith
  exact eq_inv_of_mul_eq_one_right h3

theorem sigE_analytic : AnalyticOnNhd ℝ sigE Set.univ := by
  intro z _
  unfold sigE
  have h1 : AnalyticAt ℝ (fun z : ℝ => QE.eval z) z := AnalyticOnNhd.eval_polynomial (𝕜 := ℝ) QE z (Set.mem_univ _)
  have h2 : AnalyticAt ℝ (fun z : ℝ => Real.log (QE.eval z)) z :=
    AnalyticAt.log h1 (QE_pos z)
  exact ((h2.div_const (c := 2)).neg).rexp

theorem sigE_rel (z : ℝ) :
    (C 2 * QE).eval z * deriv sigE z + (derivative QE).eval z * sigE z = 0 := by
  have h2 := (QE.hasDerivAt z).log (QE_pos z).ne'
  have h3 := ((h2.div_const 2).neg).exp
  have hd : deriv sigE z
      = Real.exp (-(Real.log (QE.eval z) / 2)) * -((derivative QE).eval z / QE.eval z / 2) :=
    h3.deriv
  rw [hd, eval_mul, eval_C]
  unfold sigE
  have := (QE_pos z).ne'
  field_simp
  ring

/-- `Q` is not a square in `ℝ[X]`: at a root `ζ` of `z² + 3` it vanishes to the first order. -/
theorem QE_not_sq (R : ℝ[X]) : R ^ 2 ≠ QE := by
  intro h
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, ζ ^ 2 = -3 := IsAlgClosed.exists_pow_nat_eq (-3) (by norm_num)
  have hQ : aeval ζ QE = 0 := by
    simp only [QE, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C,
      Complex.ofReal_ofNat, algebraMap_eq, eq_ratCast, Complex.coe_algebraMap]
    push_cast
    linear_combination (ζ ^ 8 - 8 * ζ ^ 6 + 64 * ζ ^ 4 - 192 * ζ ^ 2 + 576) * hζ
  have hR : aeval ζ R = 0 := by
    have h1 := congrArg (aeval ζ) h
    rw [map_pow, hQ] at h1
    exact pow_eq_zero_iff (by norm_num) |>.1 h1
  have h2 : aeval ζ (derivative QE) = 0 := by
    rw [← h, derivative_pow]
    simp [hR]
  have h3 : aeval ζ (derivative QE) = 450 * ζ ^ 5 := by
    simp only [QE, derivative_add, derivative_sub, derivative_mul, derivative_C,
      derivative_X_pow, zero_mul, zero_add, map_add, map_sub, map_mul, map_pow, aeval_X,
      aeval_C, map_natCast, map_zero, mul_zero, add_zero, zero_add]
    push_cast
    linear_combination (10 * ζ ^ 7 - 70 * ζ ^ 5) * hζ
  rw [h3] at h2
  have hζ0 : ζ ≠ 0 := by
    rintro rfl
    norm_num at hζ
  exact hζ0 (by simpa using h2)

theorem sigE_not_isRat : ¬ IsRat sigE := by
  rintro ⟨P, Q, hQ, hσ⟩
  have hfun : P ^ 2 * QE = Q ^ 2 := by
    apply Polynomial.funext
    intro z
    have h := sigE_sq z
    rw [hσ] at h
    have hq := hQ z
    simp only [eval_mul, eval_pow]
    field_simp at h
    linarith
  have hQ0 : Q ≠ 0 := by
    rintro rfl
    exact hQ 0 (by simp)
  have hP0 : P ≠ 0 := by
    rintro rfl
    rw [zero_pow (by norm_num), zero_mul] at hfun
    exact hQ0 (pow_eq_zero_iff (by norm_num) |>.1 hfun.symm)
  have hdvd : P ∣ Q :=
    (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (two_ne_zero)).1 ⟨_, hfun.symm⟩
  obtain ⟨R, rfl⟩ := hdvd
  rw [mul_pow] at hfun
  exact QE_not_sq R (mul_left_cancel₀ (pow_ne_zero 2 hP0) hfun).symm

/-- `G(w) = w⁵ - 5w⁴ + 40w³ + 1728`. -/
noncomputable def GE : ℝ[X] := X ^ 5 - C 5 * X ^ 4 + C 40 * X ^ 3 + C 1728

/-- `Ñ(w) = (w³ - w² + 12 w + 72)/5`, so `R = -z Ñ(z²)/z⁶`. -/
noncomputable def NE : ℝ[X] := C (1 / 5) * (X ^ 3 - X ^ 2 + C 12 * X + C 72)

theorem expand_GE : expand ℝ 2 GE = QE := by
  simp only [GE, QE, map_add, map_sub, map_mul, map_pow, expand_X, expand_C]
  ring

theorem natDegree_NE : NE.natDegree = 3 := by
  unfold NE
  compute_degree!

theorem caseE_sigE : CaseE sigE (derivative QE) (C 2 * QE) := by
  refine ⟨⟨GE, NE, 2, 3, by norm_num, ?_, ?_, ?_, natDegree_NE, ?_, ?_⟩⟩
  · simp [GE]
  · intro z
    rw [expand_GE]
    exact sigE_sq z
  · apply Polynomial.funext
    intro z
    simp only [NE, QE, eval_mul, eval_pow, eval_X, eval_C, expand_eval, eval_add, eval_sub,
      derivative_add, derivative_sub, derivative_mul, derivative_C, derivative_X_pow,
      zero_mul, zero_add, eval_natCast, eval_zero, mul_zero, add_zero]
    push_cast
    ring
  · intro a h
    have := congrArg (eval 0) h
    simp [NE] at this
  · intro hdvd
    have hX : (X * expand ℝ 2 NE : ℝ[X]) ≠ 0 := by
      refine mul_ne_zero X_ne_zero fun h => ?_
      rw [expand_eq_zero (by norm_num)] at h
      have := natDegree_NE
      rw [h, natDegree_zero] at this
      exact absurd this (by norm_num)
    have h1 := natDegree_le_of_dvd hdvd hX
    rw [natDegree_mul X_ne_zero (fun h => hX (by rw [h, mul_zero])), natDegree_expand,
      natDegree_expand, natDegree_NE, natDegree_X] at h1
    have : GE.natDegree = 5 := by
      unfold GE
      compute_degree!
    omega

end Alg

namespace AnalyticStatement

open Polynomial

/-- **Section `an-rad` without biases, class E, an instance**: the activation
`σ(z) = ((z² + 3)(z⁴ - 4z² + 24)²)^(-1/2)` has full Lie rank without biases (scalar input and
output, any widths). It satisfies the hypotheses of `algRadPathUnbiased` but is neither in
"The case `a = 0`" nor in the paper's path case. -/
theorem fullRankScalar_sigE :
    FullRankScalar False
      (fun z : ℝ => (Real.sqrt ((z ^ 2 + 3) * (z ^ 4 - 4 * z ^ 2 + 24) ^ 2))⁻¹) := by
  have he : (fun z : ℝ => (Real.sqrt ((z ^ 2 + 3) * (z ^ 4 - 4 * z ^ 2 + 24) ^ 2))⁻¹)
      = Alg.sigE := funext fun z => (Alg.sigE_eq z).symm
  rw [he]
  refine fullRankScalar_of_caseE Alg.sigE_analytic Alg.sigE_not_isRat
    (P1 := derivative Alg.QE) (P2 := C 2 * Alg.QE) (fun z => ?_) ?_ Alg.caseE_sigE
  · rw [add_comm, ← Alg.sigE_rel z, add_comm]
  · intro h
    have := congrArg (eval 1) h
    simp [Alg.QE] at this
    norm_num at this

end AnalyticStatement

end ConservationLaws
