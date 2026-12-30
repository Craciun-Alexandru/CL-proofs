/-
Section `an-rad` of Appendix `sec:appendix-analytic` (sections/appendix/c2-analytic.tex),
"The case `a = 0`", without biases: an instance, `σ = (1 + z⁴)^(-1/2)`
(`m = 2`, `p = 4`, `S = σ² = 1/(z⁴ + 1)`). It shows that the hypotheses of
`fullRankScalar_of_rad_a0` can be satisfied.
-/
import ConservationLaws.Algebraic.CaseA0
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

namespace ConservationLaws

namespace Alg

open Polynomial ConservationLaws.AnalyticStatement

/-- The activation `(1 + z⁴)^(-1/2)`, written with `exp` and `log`. -/
noncomputable def invSqrtQuartic (z : ℝ) : ℝ := Real.exp (-(Real.log (1 + z ^ 4) / 2))

theorem quartic_pos (z : ℝ) : 0 < 1 + z ^ 4 := by positivity

theorem invSqrtQuartic_sq (z : ℝ) : (1 + z ^ 4) * invSqrtQuartic z ^ 2 = 1 := by
  unfold invSqrtQuartic
  rw [← Real.exp_natCast_mul]
  have : ((2 : ℕ) : ℝ) * -(Real.log (1 + z ^ 4) / 2) = -Real.log (1 + z ^ 4) := by
    push_cast; ring
  rw [this, Real.exp_neg, Real.exp_log (quartic_pos z)]
  exact mul_inv_cancel₀ (quartic_pos z).ne'

theorem invSqrtQuartic_eq (z : ℝ) : invSqrtQuartic z = (Real.sqrt (1 + z ^ 4))⁻¹ := by
  have hpos : 0 < invSqrtQuartic z := Real.exp_pos _
  have h := invSqrtQuartic_sq z
  have hs : 0 < Real.sqrt (1 + z ^ 4) := Real.sqrt_pos.2 (quartic_pos z)
  have h2 : (Real.sqrt (1 + z ^ 4) * invSqrtQuartic z) ^ 2 = 1 := by
    rw [mul_pow, Real.sq_sqrt (quartic_pos z).le]
    exact h
  have h3 : Real.sqrt (1 + z ^ 4) * invSqrtQuartic z = 1 := by
    have h0 : 0 < Real.sqrt (1 + z ^ 4) * invSqrtQuartic z := mul_pos hs hpos
    nlinarith
  exact eq_inv_of_mul_eq_one_right h3

theorem invSqrtQuartic_analytic : AnalyticOnNhd ℝ invSqrtQuartic Set.univ := by
  intro z _
  unfold invSqrtQuartic
  have h1 : AnalyticAt ℝ (fun z : ℝ => 1 + z ^ 4) z := by fun_prop
  have h2 : AnalyticAt ℝ (fun z : ℝ => Real.log (1 + z ^ 4)) z := AnalyticAt.log h1 (quartic_pos z)
  have h3 : AnalyticAt ℝ (fun z : ℝ => -(Real.log (1 + z ^ 4) / 2)) z :=
    (h2.div_const (c := 2)).neg
  exact h3.rexp

theorem invSqrtQuartic_rel (z : ℝ) :
    (1 + z ^ 4) * deriv invSqrtQuartic z + 2 * z ^ 3 * invSqrtQuartic z = 0 := by
  have h1 : HasDerivAt (fun z : ℝ => 1 + z ^ 4) (4 * z ^ 3) z := by
    simpa using ((hasDerivAt_pow 4 z).const_add 1)
  have h2 := h1.log (quartic_pos z).ne'
  have h3 := ((h2.div_const 2).neg).exp
  have hd : deriv invSqrtQuartic z
      = Real.exp (-(Real.log (1 + z ^ 4) / 2)) * -(4 * z ^ 3 / (1 + z ^ 4) / 2) := h3.deriv
  rw [hd]
  unfold invSqrtQuartic
  have := (quartic_pos z).ne'
  field_simp
  ring

/-- A complex fourth root of `-1`. -/
theorem exists_zeta : ∃ ζ : ℂ, ζ ^ 4 = -1 := IsAlgClosed.exists_pow_nat_eq (-1) (by norm_num)

/-- `1 + X⁴` is not a square in `ℝ[X]`. -/
theorem quartic_not_sq (R : ℝ[X]) : R ^ 2 ≠ 1 + X ^ 4 := by
  intro h
  obtain ⟨ζ, hζ⟩ := exists_zeta
  have h1 := congrArg (aeval ζ) h
  simp only [map_pow, map_add, map_one, aeval_X, hζ] at h1
  have hR : aeval ζ R = 0 := by
    have : aeval ζ R ^ 2 = 0 := by rw [h1]; ring
    exact pow_eq_zero_iff (by norm_num) |>.1 this
  have h2 := congrArg (fun p => aeval ζ (derivative p)) h
  simp only [derivative_pow, derivative_one, derivative_X,
    map_mul, map_pow, map_add, aeval_X, hR, map_natCast] at h2
  have hζ0 : ζ ≠ 0 := by
    rintro rfl
    norm_num at hζ
  have : ζ ^ 3 ≠ 0 := pow_ne_zero _ hζ0
  simp at h2
  exact this (by simpa using h2)

theorem invSqrtQuartic_not_isRat : ¬ IsRat invSqrtQuartic := by
  rintro ⟨P, Q, hQ, hσ⟩
  have hfun : P ^ 2 * (1 + X ^ 4) = Q ^ 2 := by
    apply Polynomial.funext
    intro z
    have h := invSqrtQuartic_sq z
    rw [hσ] at h
    have hq := hQ z
    simp only [eval_mul, eval_pow, eval_add, eval_one, eval_X]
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
  exact quartic_not_sq R (mul_left_cancel₀ (pow_ne_zero 2 hP0) hfun).symm

theorem caseA0_invSqrtQuartic :
    CaseA0 invSqrtQuartic (C 2 * X ^ 3) (1 + X ^ 4) := by
  have h4 : ∀ z, ((1 + X ^ 4) ^ 2 : ℝ[X]).eval z * invSqrtQuartic z ^ 4 = (1 : ℝ[X]).eval z :=
    fun z => by
      have h := invSqrtQuartic_sq z
      simp only [eval_pow, eval_add, eval_one, eval_X]
      calc (1 + z ^ 4) ^ 2 * invSqrtQuartic z ^ 4
          = ((1 + z ^ 4) * invSqrtQuartic z ^ 2) ^ 2 := by ring
        _ = 1 := by rw [h]; ring
  have hq0 : (1 + X ^ 4 : ℝ[X]) ≠ 0 := fun h => by
    have := congrArg (eval 0) h
    simp at this
  refine ⟨⟨C (1 / 2) * (1 + X ^ 4), 1, (1 + X ^ 4) ^ 2, 1, (1 + X ^ 4) ^ 2,
    C (1 / 2) * (1 + X ^ 4) ^ 3, 3, 0, 0, 8, 3, 8, 1 / 2, 1 / 2, ?_, ?_, by norm_num, rfl,
    by norm_num, h4, one_ne_zero, pow_ne_zero 2 hq0, by ring, ?_, rfl, by norm_num, h4,
    pow_ne_zero 2 hq0, ?_⟩⟩
  · have : (C (1 / 2) * C 2 : ℝ[X]) = 1 := by rw [← C_mul]; norm_num
    calc (X ^ 3 * (1 + X ^ 4) : ℝ[X]) = (C (1 / 2) * C 2) * (X ^ 3 * (1 + X ^ 4)) := by rw [this, one_mul]
      _ = C (1 / 2) * (1 + X ^ 4) * (C 2 * X ^ 3) := by ring
  · ring
  · have : (C (1 / 2) * (1 + X ^ 4) ^ 3 : ℝ[X])
        = C (1 / 2) * X ^ 12 + C (3 / 2) * X ^ 8 + C (3 / 2) * X ^ 4 + C (1 / 2) := by
      have e1 : (C (3 / 2) : ℝ[X]) = 3 * C (1 / 2) := by
        rw [show (3 : ℝ[X]) = C 3 from rfl, ← C_mul]; norm_num
      rw [e1]; ring
    rw [this]
    simp [coeff_X_pow]
  · intro e' M h
    obtain ⟨ζ, hζ⟩ := exists_zeta
    have h' : (1 + X ^ 4) * (C (1 / 2) * X ^ e') = (1 + X ^ 4) * (M * (1 + X ^ 4)) := by
      linear_combination h
    have h1 := congrArg (aeval ζ) (mul_left_cancel₀ hq0 h')
    simp only [map_pow, map_add, map_one, map_mul, aeval_X, aeval_C, hζ] at h1
    have hζ0 : ζ ≠ 0 := by
      rintro rfl
      norm_num at hζ
    simp at h1
    exact hζ0 h1.1

end Alg

namespace AnalyticStatement

open Polynomial

/-- **Section `an-rad` without biases, "The case `a = 0`", an instance**: the activation
`σ(z) = (1 + z⁴)^(-1/2)` has full Lie rank without biases (scalar input and output, any
widths). -/
theorem fullRankScalar_invSqrtQuartic :
    FullRankScalar False (fun z : ℝ => (Real.sqrt (1 + z ^ 4))⁻¹) := by
  have he : (fun z : ℝ => (Real.sqrt (1 + z ^ 4))⁻¹) = Alg.invSqrtQuartic :=
    funext fun z => (Alg.invSqrtQuartic_eq z).symm
  rw [he]
  refine fullRankScalar_of_rad_a0 Alg.invSqrtQuartic_analytic Alg.invSqrtQuartic_not_isRat
    (P1 := C 2 * X ^ 3) (P2 := 1 + X ^ 4) (fun z => ?_) ?_ ?_ Alg.caseA0_invSqrtQuartic
  · simp only [eval_add, eval_one, eval_pow, eval_X, eval_mul, eval_C]
    exact Alg.invSqrtQuartic_rel z
  · intro h
    have := congrArg (eval 1) h
    simp at this
  · intro a h
    have := congrArg (eval 0) h
    simp at this

end AnalyticStatement

end ConservationLaws
