/-
`arctan` as an instance of "When the derivative alone is rational" (Section `an-dilation` of
Appendix `sec:appendix-analytic`, sections/appendix/c2-analytic.tex; the paper says "This
proves descent and includes `arctan`"): `arctan' = 1/(1 + z²)` and `arctan` is not rational.
-/
import ConservationLaws.Dilation.RatDerivClass
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Topology.Algebra.Order.Polynomial

namespace ConservationLaws

namespace Dilation

open scoped Topology
open Polynomial Filter Real

theorem analyticOnNhd_arctan : AnalyticOnNhd ℝ Real.arctan Set.univ := fun _ _ =>
  Real.contDiff_arctan.contDiffAt.analyticAt

/-- `arctan` is not a rational function: it is odd, so numerator and denominator would have
different degrees, and then the quotient tends to `0` or is unbounded at `+∞`. -/
theorem not_isRat_arctan : ¬ AnalyticStatement.IsRat Real.arctan := by
  rintro ⟨P, Q, hQ, h⟩
  have hval : ∀ z, Real.arctan z = P.eval z / Q.eval z := fun z => congrFun h z
  have hQ0 : Q ≠ 0 := fun h0 => hQ 0 (by rw [h0, eval_zero])
  have hP0 : P ≠ 0 := by
    intro h0
    have h1 := hval 1
    rw [h0, eval_zero, zero_div, Real.arctan_one] at h1
    linarith [Real.pi_pos]
  have hlim : Tendsto (fun z => P.eval z / Q.eval z) atTop (𝓝 (π / 2)) := by
    have h1 := Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
    rwa [h] at h1
  rcases lt_trichotomy P.natDegree Q.natDegree with hlt | heq | hgt
  · have h0 := Polynomial.div_tendsto_atTop_zero_of_degree_lt (degree_lt_degree hlt)
    have h1 := tendsto_nhds_unique hlim h0
    linarith [Real.pi_pos]
  · have hH : P * Q.comp (-X) + P.comp (-X) * Q = 0 := Polynomial.funext fun z => by
      have h1 := hval z
      have h2 := hval (-z)
      rw [Real.arctan_neg, h1] at h2
      have hq1 := hQ z
      have hq2 := hQ (-z)
      simp only [eval_add, eval_mul, eval_comp, eval_neg, eval_X, eval_zero]
      field_simp at h2
      linarith
    have hnX : (-X : ℝ[X]).natDegree ≠ 0 := by
      rw [natDegree_neg, natDegree_X]
      exact one_ne_zero
    have hlX : (-X : ℝ[X]).leadingCoeff = -1 := by rw [leadingCoeff_neg, leadingCoeff_X]
    have hd1 : (Q.comp (-X)).natDegree = Q.natDegree := by
      rw [natDegree_comp, natDegree_neg, natDegree_X, mul_one]
    have hd2 : (P.comp (-X)).natDegree = P.natDegree := by
      rw [natDegree_comp, natDegree_neg, natDegree_X, mul_one]
    have hc := congrArg (fun p : ℝ[X] => p.coeff (P.natDegree + Q.natDegree)) hH
    simp only [coeff_add, coeff_zero] at hc
    have e1 : (P * Q.comp (-X)).coeff (P.natDegree + Q.natDegree)
        = P.leadingCoeff * (Q.leadingCoeff * (-1) ^ Q.natDegree) := by
      have h1 := coeff_mul_degree_add_degree P (Q.comp (-X))
      rw [hd1, leadingCoeff_comp hnX, hlX] at h1
      exact h1
    have e2 : (P.comp (-X) * Q).coeff (P.natDegree + Q.natDegree)
        = (P.leadingCoeff * (-1) ^ P.natDegree) * Q.leadingCoeff := by
      have h1 := coeff_mul_degree_add_degree (P.comp (-X)) Q
      rw [hd2, leadingCoeff_comp hnX, hlX] at h1
      exact h1
    rw [e1, e2, heq] at hc
    have h2 : 2 * (P.leadingCoeff * Q.leadingCoeff * (-1) ^ Q.natDegree) = 0 := by
      linear_combination hc
    have h3 : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP0
    have h4 : Q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hQ0
    have h5 : ((-1 : ℝ)) ^ Q.natDegree ≠ 0 := pow_ne_zero _ (by norm_num)
    exact mul_ne_zero two_ne_zero (mul_ne_zero (mul_ne_zero h3 h4) h5) h2
  · have hdeg := degree_lt_degree hgt
    rcases le_or_gt 0 (P.leadingCoeff / Q.leadingCoeff) with hs | hs
    · have ht := Polynomial.div_tendsto_atTop_of_degree_gt hdeg hQ0 hs
      obtain ⟨z, hz⟩ := (ht.eventually_gt_atTop (π / 2)).exists
      rw [← hval z] at hz
      linarith [Real.arctan_lt_pi_div_two z]
    · have ht := Polynomial.div_tendsto_atTop_of_degree_gt (P := -P) (Q := Q)
        (by rwa [degree_neg]) hQ0 (by rw [leadingCoeff_neg, neg_div]; linarith)
      obtain ⟨z, hz⟩ := (ht.eventually_gt_atTop (π / 2)).exists
      rw [eval_neg, neg_div, ← hval z] at hz
      linarith [Real.neg_pi_div_two_lt_arctan z]

theorem ratDeriv_arctan : RatDeriv Real.arctan := by
  refine ⟨![-1, 0, 1 + X ^ 2], ?_, rfl, ?_⟩
  · intro h
    have h1 := congrArg (fun P : Fin 3 → ℝ[X] => (P 0).eval 0) h
    simp at h1
  · refine Eventually.of_forall fun z => ?_
    have hz : (1 + z ^ 2 : ℝ) ≠ 0 := by positivity
    simp only [Fin.sum_univ_three, f3, Real.deriv_arctan, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, eval_neg,
      eval_one, eval_zero, eval_add, eval_pow, eval_X]
    field_simp
    ring

end Dilation

open _root_.ConservationLaws.Dilation in
/-- Section `an-dilation`, "When the derivative alone is rational", for `σ = arctan`: full Lie
rank at some parameter, for every architecture with scalar input and output, with biases
(`wb = True`) or without. -/
theorem AnalyticStatement.fullRankScalar_arctan (wb : Prop) :
    AnalyticStatement.FullRankScalar wb Real.arctan := by
  obtain ⟨A⟩ := ratDerivData_of analyticOnNhd_arctan not_isRat_arctan ratDeriv_arctan
  exact AnalyticStatement.fullRankScalar_of_ratDerivData analyticOnNhd_arctan A wb

end ConservationLaws
