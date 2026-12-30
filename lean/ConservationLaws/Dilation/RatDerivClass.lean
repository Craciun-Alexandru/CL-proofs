/-
The class "`σ'` rational, `σ` not rational" of Section `an-dilation` of Appendix
`sec:appendix-analytic` (sections/appendix/c2-analytic.tex, "When the derivative alone is
rational") has the normal form `Dilation.RatDerivData`. Hence the two class statements
`ratDerivBiased` and `ratDerivUnbiased` hold.

The paper derives the transcendence of `σ` over `ℂ(z)` from the monodromy of a logarithm. Here
it is proved algebraically: a relation of least degree `n ≥ 1` in `σ`, differentiated, gives
`(p_{n-1}/p_n)' = -n σ'`, so `σ` is rational.
-/
import ConservationLaws.Dilation.RatDeriv
import ConservationLaws.Dilation.Split
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Module.Cardinality

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ConservationLaws

namespace Dilation

open scoped Topology Classical
open Finset Polynomial Filter Module

/-- If `A f = B` with polynomials `A ≠ 0`, `B` and `f` continuous, then `f = b/a` with `a`
without real zeros and `b x + a y = 1`. -/
theorem ratio_normal {f : ℝ → ℝ} (hf : Continuous f) {A B : ℝ[X]} (hA : A ≠ 0)
    (h : ∀ z, A.eval z * f z = B.eval z) :
    ∃ a b x y : ℝ[X], b * x + a * y = 1 ∧ (∀ z : ℝ, a.eval z ≠ 0) ∧
      ∀ z, f z = b.eval z / a.eval z := by
  set d := EuclideanDomain.gcd B A with hd
  have hd0 : d ≠ 0 := fun h0 => hA (EuclideanDomain.gcd_eq_zero_iff.mp h0).2
  have hB : d * (B / d) = B :=
    EuclideanDomain.mul_div_cancel' hd0 (EuclideanDomain.gcd_dvd_left B A)
  have hA' : d * (A / d) = A :=
    EuclideanDomain.mul_div_cancel' hd0 (EuclideanDomain.gcd_dvd_right B A)
  have hbez : (B / d) * EuclideanDomain.gcdA B A + (A / d) * EuclideanDomain.gcdB B A = 1 := by
    have h1 : d = B * EuclideanDomain.gcdA B A + A * EuclideanDomain.gcdB B A :=
      EuclideanDomain.gcd_eq_gcd_ab B A
    have h2 : d * ((B / d) * EuclideanDomain.gcdA B A + (A / d) * EuclideanDomain.gcdB B A)
        = d * 1 := by
      rw [mul_add, ← mul_assoc, ← mul_assoc, hB, hA', mul_one]
      exact h1.symm
    exact mul_left_cancel₀ hd0 h2
  have hmain : ∀ z, (A / d).eval z * f z = (B / d).eval z := by
    have hc1 : Continuous fun z => (A / d).eval z * f z := (Polynomial.continuous _).mul hf
    have hc2 : Continuous fun z => (B / d).eval z := Polynomial.continuous _
    have hdense : Dense {z : ℝ | IsRoot d z}ᶜ :=
      (finite_setOfPred_isRoot hd0).countable.dense_compl ℝ
    have h3 := Continuous.ext_on hdense hc1 hc2 (fun z hz => by
      have hz' : d.eval z ≠ 0 := hz
      have h1 := h z
      rw [← hA', ← hB, eval_mul, eval_mul] at h1
      exact mul_left_cancel₀ hz' (by linear_combination h1))
    exact fun z => congrFun h3 z
  have hane : ∀ z : ℝ, (A / d).eval z ≠ 0 := by
    intro z hz
    have h1 := hmain z
    rw [hz, zero_mul] at h1
    have h2 := congrArg (eval z) hbez
    simp only [eval_add, eval_mul, eval_one, hz, ← h1, zero_mul, add_zero] at h2
    exact zero_ne_one h2
  exact ⟨A / d, B / d, _, _, hbez, hane, fun z => by
    rw [eq_div_iff (hane z), mul_comm]
    exact hmain z⟩

theorem isRat_of_mul_eq {σ : ℝ → ℝ} (hσ : Continuous σ) {A B : ℝ[X]} (hA : A ≠ 0)
    (h : ∀ z, A.eval z * σ z = B.eval z) : AnalyticStatement.IsRat σ := by
  obtain ⟨a, b, -, -, -, ha, hf⟩ := ratio_normal hσ hA h
  exact ⟨b, a, ha, funext hf⟩

theorem exists_antideriv (R : ℝ[X]) : ∃ S : ℝ[X], derivative S = R := by
  refine ⟨∑ i ∈ range (R.natDegree + 1), C (R.coeff i / ((i : ℝ) + 1)) * X ^ (i + 1), ?_⟩
  rw [derivative_sum]
  conv_rhs => rw [R.as_sum_range_C_mul_X_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [derivative_C_mul, derivative_X_pow, Nat.add_sub_cancel, ← mul_assoc, ← C_mul]
  congr 2
  have : ((i : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp

/-- **`σ` is transcendental over the polynomials** if `σ'` is rational and `σ` is not. -/
theorem transcendental_aux {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ)
    (hnr : ¬ AnalyticStatement.IsRat σ) {P Q : ℝ[X]} (hQ : ∀ z : ℝ, Q.eval z ≠ 0)
    (hd : ∀ z : ℝ, deriv σ z = P.eval z / Q.eval z) :
    ∀ (N : ℕ) (p : ℕ → ℝ[X]),
      (∀ᶠ z in 𝓝 (0 : ℝ), ∑ i ∈ range (N + 1), (p i).eval z * σ z ^ i = 0) →
      ∀ i ≤ N, p i = 0 := by
  have hσd : ∀ z, HasDerivAt σ (deriv σ z) z := fun z =>
    (hσ z (Set.mem_univ _)).differentiableAt.hasDerivAt
  have hσc : Continuous σ := by
    have := hσ.continuousOn
    rwa [continuousOn_univ] at this
  intro N
  induction N with
  | zero =>
    intro p hrel i hi
    obtain rfl : i = 0 := by omega
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine infinite_of_mem_nhds (0 : ℝ) ?_
    filter_upwards [hrel] with z hz
    simpa using hz
  | succ N ih =>
    intro p hrel
    by_cases hp : p (N + 1) = 0
    · have h1 := ih p (hrel.mono fun z hz => by
        rw [Finset.sum_range_succ, hp, eval_zero, zero_mul, add_zero] at hz
        exact hz)
      intro i hi
      rcases Nat.lt_or_ge N i with hlt | hge
      · obtain rfl : i = N + 1 := by omega
        exact hp
      · exact h1 i hge
    · exfalso
      apply hnr
      set a := p (N + 1) with ha
      -- the derivative of the relation
      have hR : ∀ z, HasDerivAt (fun z => ∑ i ∈ range (N + 1 + 1), (p i).eval z * σ z ^ i)
          (∑ i ∈ range (N + 1 + 1), ((derivative (p i)).eval z * σ z ^ i
            + (p i).eval z * ((i : ℝ) * σ z ^ (i - 1) * deriv σ z))) z := fun z =>
        HasDerivAt.fun_sum fun i _ => ((p i).hasDerivAt z).mul ((hσd z).fun_pow i)
      have hder : ∀ᶠ z in 𝓝 (0 : ℝ), ∑ i ∈ range (N + 1 + 1),
          ((derivative (p i)).eval z * σ z ^ i
            + (p i).eval z * ((i : ℝ) * σ z ^ (i - 1) * deriv σ z)) = 0 := by
        have h1 : (fun z => ∑ i ∈ range (N + 1 + 1), (p i).eval z * σ z ^ i)
            =ᶠ[𝓝 (0 : ℝ)] fun _ => 0 := hrel
        have h2 := h1.deriv
        filter_upwards [h2] with z hz
        rw [(hR z).deriv] at hz
        simpa using hz
      set q : ℕ → ℝ[X] := fun i =>
        a * (Q * derivative (p i) + C ((i : ℝ) + 1) * p (i + 1) * P)
          - Q * derivative a * p i with hq
      have hrelq : ∀ᶠ z in 𝓝 (0 : ℝ), ∑ i ∈ range (N + 1), (q i).eval z * σ z ^ i = 0 := by
        filter_upwards [hrel, hder] with z h1 h2
        have hQz := hQ z
        set s := σ z with hs
        set S0 := ∑ i ∈ range (N + 1), (p i).eval z * s ^ i with hS0
        set S1 := ∑ i ∈ range (N + 1), Q.eval z * (derivative (p i)).eval z * s ^ i with hS1
        set S2 := ∑ i ∈ range (N + 1),
          ((i : ℝ) + 1) * (p (i + 1)).eval z * P.eval z * s ^ i with hS2
        have hL : ∑ i ∈ range (N + 1), (q i).eval z * s ^ i
            = a.eval z * S1 + a.eval z * S2 - Q.eval z * (derivative a).eval z * S0 := by
          simp only [hq, hS0, hS1, hS2, eval_sub, eval_mul, eval_add, eval_C, Finset.mul_sum,
            ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
        have hR0 : S0 + a.eval z * s ^ (N + 1) = 0 := by
          rw [← h1, Finset.sum_range_succ]
        have hD1 : ∑ i ∈ range (N + 1 + 1), Q.eval z * (derivative (p i)).eval z * s ^ i
            = S1 + Q.eval z * (derivative a).eval z * s ^ (N + 1) :=
          Finset.sum_range_succ _ _
        have hD2 : ∑ i ∈ range (N + 1 + 1),
            (p i).eval z * (i : ℝ) * s ^ (i - 1) * P.eval z = S2 := by
          rw [Finset.sum_range_succ']
          have h0 : (p 0).eval z * ((0 : ℕ) : ℝ) * s ^ (0 - 1) * P.eval z = 0 := by simp
          rw [h0, add_zero]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Nat.add_sub_cancel]
          push_cast
          ring
        have hD : Q.eval z * ∑ i ∈ range (N + 1 + 1),
            ((derivative (p i)).eval z * s ^ i
              + (p i).eval z * ((i : ℝ) * s ^ (i - 1) * deriv σ z))
            = (∑ i ∈ range (N + 1 + 1), Q.eval z * (derivative (p i)).eval z * s ^ i)
              + ∑ i ∈ range (N + 1 + 1), (p i).eval z * (i : ℝ) * s ^ (i - 1) * P.eval z := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hd z]
          have hq' : Q.eval z * (P.eval z / Q.eval z) = P.eval z := mul_div_cancel₀ _ hQz
          linear_combination ((p i).eval z * (i : ℝ) * s ^ (i - 1)) * hq'
        rw [h2, mul_zero, hD1, hD2] at hD
        rw [hL]
        linear_combination (-(a.eval z)) * hD - (Q.eval z * (derivative a).eval z) * hR0
      have hqN := ih q hrelq N le_rfl
      -- `u = (N + 1) a σ + p_N` satisfies `u' a = u a'`
      set u : ℝ → ℝ := fun z => ((N : ℝ) + 1) * a.eval z * σ z + (p N).eval z with hu
      have hud : ∀ z, HasDerivAt u (((N : ℝ) + 1) * ((derivative a).eval z * σ z
          + a.eval z * deriv σ z) + (derivative (p N)).eval z) z := fun z => by
        have h1 := ((a.hasDerivAt z).mul (hσd z)).const_mul ((N : ℝ) + 1)
        have h2 := h1.add ((p N).hasDerivAt z)
        refine h2.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
        simp only [hu, Pi.add_apply, Pi.mul_apply]
        ring
      have hW : ∀ z, (((N : ℝ) + 1) * ((derivative a).eval z * σ z + a.eval z * deriv σ z)
          + (derivative (p N)).eval z) * a.eval z - u z * (derivative a).eval z = 0 := by
        intro z
        have hQz := hQ z
        have h1 := congrArg (eval z) hqN
        simp only [hq, eval_sub, eval_mul, eval_add, eval_C, eval_zero] at h1
        have hq' : Q.eval z * deriv σ z = P.eval z := by
          rw [hd z]
          exact mul_div_cancel₀ _ hQz
        have h2 : Q.eval z * ((((N : ℝ) + 1) * ((derivative a).eval z * σ z
            + a.eval z * deriv σ z) + (derivative (p N)).eval z) * a.eval z
            - u z * (derivative a).eval z) = 0 := by
          simp only [hu]
          linear_combination h1 + (((N : ℝ) + 1) * a.eval z ^ 2) * hq'
        exact (mul_eq_zero.mp h2).resolve_left hQz
      obtain ⟨z1, hz1⟩ : ∃ z1 : ℝ, a.eval z1 ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact hp (Polynomial.funext fun z => by rw [hcon z, eval_zero])
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp
        (a.continuous.continuousAt.eventually_ne hz1)
      have hφd : ∀ z ∈ Metric.ball z1 ε, HasDerivAt (fun z => u z / a.eval z) 0 z := by
        intro z hz
        have h1 := (hud z).fun_div (a.hasDerivAt z) (hball z hz)
        rw [hW z, zero_div] at h1
        exact h1
      have hconst : ∀ z ∈ Metric.ball z1 ε, u z / a.eval z = u z1 / a.eval z1 := fun z hz =>
        IsOpen.is_const_of_deriv_eq_zero Metric.isOpen_ball (convex_ball z1 ε).isPreconnected
          (fun y hy => (hφd y hy).differentiableAt.differentiableWithinAt)
          (fun y hy => (hφd y hy).deriv) hz (Metric.mem_ball_self hε)
      set c := u z1 / a.eval z1 with hc
      have hw : AnalyticOnNhd ℝ (fun z => u z - c * a.eval z) Set.univ := by
        have e := fun r : ℝ[X] => AnalyticOnNhd.eval_polynomial (𝕜 := ℝ) r
        have h1 : AnalyticOnNhd ℝ (fun z => ((N : ℝ) + 1) * a.eval z * σ z + (p N).eval z
            - c * a.eval z) Set.univ :=
          (((analyticOnNhd_const.mul (e a)).mul hσ).add (e (p N))).sub
            (analyticOnNhd_const.mul (e a))
        exact h1
      have hw0 : (fun z => u z - c * a.eval z) =ᶠ[𝓝 z1] 0 := by
        filter_upwards [Metric.ball_mem_nhds z1 hε] with z hz
        have h1 := hconst z hz
        have h2 := hball z hz
        rw [div_eq_iff h2] at h1
        simp only [Pi.zero_apply]
        linarith
      have hall := hw.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
        (Set.mem_univ z1) hw0
      have hA : C ((N : ℝ) + 1) * a ≠ 0 :=
        mul_ne_zero (C_ne_zero.mpr (by positivity)) hp
      refine isRat_of_mul_eq (A := C ((N : ℝ) + 1) * a) (B := C c * a - p N) hσc hA
        (fun z => ?_)
      have h1 := hall (Set.mem_univ z)
      simp only [hu, Pi.zero_apply] at h1
      simp only [eval_mul, eval_C, eval_sub]
      linarith

/-- **The normal form** of an analytic `σ` with rational derivative which is not rational. -/
theorem ratDerivData_of {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ)
    (hnr : ¬ AnalyticStatement.IsRat σ) (hrd : RatDeriv σ) : Nonempty (RatDerivData σ) := by
  obtain ⟨Pf, hP0, hP1, hrel⟩ := hrd
  have hσ'c : Continuous (deriv σ) := by
    have := hσ.deriv.continuousOn
    rwa [continuousOn_univ] at this
  have hσdiff : Differentiable ℝ σ := fun z => (hσ z (Set.mem_univ _)).differentiableAt
  -- the relation holds on the line
  have hF : AnalyticOnNhd ℝ (fun z => (Pf 0).eval z + (Pf 2).eval z * deriv σ z) Set.univ := by
    have e := fun i => AnalyticOnNhd.eval_polynomial (𝕜 := ℝ) (Pf i)
    exact (e 0).add ((e 2).mul hσ.deriv)
  have h0 : (fun z => (Pf 0).eval z + (Pf 2).eval z * deriv σ z) =ᶠ[𝓝 (0 : ℝ)] 0 := by
    filter_upwards [hrel] with z hz
    simpa [Fin.sum_univ_three, f3, hP1] using hz
  have hall := hF.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ 0) h0
  have hglob : ∀ z, (Pf 2).eval z * deriv σ z = (-(Pf 0)).eval z := by
    intro z
    have h1 := hall (Set.mem_univ z)
    simp only [Pi.zero_apply] at h1
    rw [eval_neg]
    linarith
  have hP2 : Pf 2 ≠ 0 := by
    intro h2
    apply hP0
    have h3 : Pf 0 = 0 := Polynomial.funext fun z => by
      have h1 := hglob z
      rw [h2, eval_zero, zero_mul, eval_neg] at h1
      rw [eval_zero]
      linarith
    funext i
    fin_cases i
    · exact h3
    · exact hP1
    · exact h2
  obtain ⟨a, b, x, y, hbez, ha, hf⟩ := ratio_normal hσ'c hP2 hglob
  -- `a` is not constant
  have hdeg : 0 < a.degree := by
    by_contra hcon
    have hC := eq_C_of_degree_le_zero (not_lt.mp hcon)
    apply hnr
    have hc0 : a.coeff 0 ≠ 0 := by
      have := ha 0
      rw [hC, eval_C] at this
      exact this
    obtain ⟨S, hS⟩ := exists_antideriv (C (a.coeff 0)⁻¹ * b)
    have hconst : ∀ z, σ z - S.eval z = σ 0 - S.eval 0 := fun z =>
      is_const_of_deriv_eq_zero (f := fun z => σ z - S.eval z)
        (hσdiff.sub S.differentiable) (fun z => by
          have h1 : deriv (fun z => σ z - S.eval z) z
              = deriv σ z - (derivative S).eval z :=
            ((hσdiff z).hasDerivAt.sub (S.hasDerivAt z)).deriv
          have hae : a.eval z = a.coeff 0 := by
            conv_lhs => rw [hC]
            exact eval_C
          rw [h1, hS, hf z, hae]
          simp only [eval_mul, eval_C]
          rw [div_eq_inv_mul, sub_self]) z 0
    refine ⟨S + C (σ 0 - S.eval 0), 1, fun z => by simp, funext fun z => ?_⟩
    have := hconst z
    simp only [eval_add, eval_C, eval_one, div_one]
    linarith
  have hdeg' : 0 < (a.map (algebraMap ℝ ℂ)).degree := by rwa [degree_map]
  obtain ⟨ζ, hζ⟩ := Complex.exists_root hdeg'
  have hζa : aeval ζ a = 0 := by
    rw [aeval_def, eval₂_eq_eval_map]
    exact hζ
  have hζb : aeval ζ b ≠ 0 := by
    intro hb
    have h1 := congrArg (aeval ζ) hbez
    simp only [map_add, map_mul, map_one, hζa, hb, zero_mul, add_zero] at h1
    exact zero_ne_one h1
  refine ⟨⟨b, a, ha, hf, ζ, hζa, hζb, ?_⟩⟩
  intro N p hp
  have haux := transcendental_aux hσ hnr ha hf N
    (fun i => if h : i < N + 1 then p ⟨i, h⟩ else 0)
    (by
      filter_upwards [hp] with z hz
      rw [← hz, ← Fin.sum_univ_eq_sum_range
        (fun i => (if h : i < N + 1 then p ⟨i, h⟩ else 0).eval z * σ z ^ i) (N + 1)]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [i.2, dite_true, Fin.eta])
  funext i
  have h1 := haux i (by have := i.2; omega)
  simpa [i.2] using h1

end Dilation

namespace AnalyticStatement

open _root_.ConservationLaws.Dilation

/-- **Section `an-dilation`, "When the derivative alone is rational", with biases.** -/
theorem ratDerivBiased_holds : ratDerivBiased := fun σ hσ h1 _ _ hrd => by
  obtain ⟨A⟩ := ratDerivData_of hσ h1 hrd
  exact fullRankScalar_of_ratDerivData hσ A True

/-- **Section `an-dilation`, "When the derivative alone is rational", without biases.** -/
theorem ratDerivUnbiased_holds : ratDerivUnbiased := fun σ hσ h1 hrd => by
  obtain ⟨A⟩ := ratDerivData_of hσ h1 hrd
  exact fullRankScalar_of_ratDerivData hσ A False

/-- **Theorem `an-main` with biases**, given the four remaining class statements. -/
theorem withBiases_of_four (h1 : polyBiased) (h2 : ratBiased) (h3 : polyExpBiased)
    (h4 : ratRelBiased) : withBiases :=
  withBiases_of_cases'' h1 h2 h3 ratDerivBiased_holds h4

/-- **Theorem `an-main` without biases**, given the four remaining class statements. -/
theorem withoutBiases_of_four (h1 : polyTwoPowers) (h2 : onePower) (h3 : ratUnbiased)
    (h4 : ratRelUnbiased) : withoutBiases :=
  withoutBiases_of_cases'' h1 h2 h3 ratDerivUnbiased_holds h4

end AnalyticStatement

end ConservationLaws
