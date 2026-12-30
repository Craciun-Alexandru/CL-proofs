/-
The hypothesis of "Separating neurons" (Section `an-dilation` of Appendix
`sec:appendix-analytic`, sections/appendix/c2-analytic.tex) for three activations: for `sin`,
`tanh` and the logistic sigmoid the functions `1, σ, σ'` are independent over the polynomials.
With `AnalyticStatement.fullRankScalar_of_indep3` the Lie rank is full for these activations, for
every architecture with scalar input and scalar output, with or without biases.

The paper does not treat these three functions separately (they are instances of its last
class). The proofs here are elementary: for `sin`, evaluation along `a + 2πn`; for `tanh` and the
sigmoid, a relation becomes `A + B e^{-kz} + C e^{-2kz} = 0` with polynomials `A, B, C`, and the
limit `z → +∞` gives `A = 0`, then `B = 0`, then `C = 0`.
-/
import ConservationLaws.Dilation.Descent
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Topology.Algebra.Order.Polynomial

namespace ConservationLaws

namespace Dilation

open scoped Topology
open Polynomial Filter Real

/-- For a real-analytic `σ`, independence of `1, σ, σ'` near `0` follows from
independence on the whole line (identity theorem). -/
theorem indep3_of_global {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ)
    (h : ∀ P0 P1 P2 : ℝ[X],
      (∀ z, P0.eval z + P1.eval z * σ z + P2.eval z * deriv σ z = 0) →
        P0 = 0 ∧ P1 = 0 ∧ P2 = 0) : Indep3 σ := by
  intro P hP
  have hF : AnalyticOnNhd ℝ
      (fun z => (P 0).eval z + (P 1).eval z * σ z + (P 2).eval z * deriv σ z) Set.univ := by
    have e := fun i => AnalyticOnNhd.eval_polynomial (𝕜 := ℝ) (P i)
    exact ((e 0).add ((e 1).mul hσ)).add ((e 2).mul hσ.deriv)
  have h0 : (fun z => (P 0).eval z + (P 1).eval z * σ z + (P 2).eval z * deriv σ z)
      =ᶠ[𝓝 0] 0 := by
    filter_upwards [hP] with z hz
    simpa [Fin.sum_univ_three, f3] using hz
  have hall := hF.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ 0) h0
  obtain ⟨a, b, c⟩ := h _ _ _ (fun z => hall (Set.mem_univ z))
  funext i
  fin_cases i
  · exact a
  · exact b
  · exact c

/-! ### The sine -/

/-- A polynomial which vanishes at all points `a + 2πn` is zero. -/
theorem poly_zero_of_seq (Q : ℝ[X]) (a : ℝ) (h : ∀ n : ℕ, Q.eval (a + n * (2 * π)) = 0) :
    Q = 0 := by
  apply Polynomial.eq_zero_of_infinite_isRoot
  have hinj : Function.Injective (fun n : ℕ => a + n * (2 * π)) := by
    intro m n hmn
    have hpi : (0 : ℝ) < 2 * π := by positivity
    have : (m : ℝ) = n := mul_right_cancel₀ hpi.ne' (add_left_cancel hmn)
    exact_mod_cast this
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨n, rfl⟩
  exact h n

/-- `1, sin, cos` are independent over the polynomials. -/
theorem indep3_sin : Indep3 Real.sin := by
  refine indep3_of_global Real.analyticOnNhd_sin ?_
  intro P0 P1 P2 h
  simp only [Real.deriv_sin] at h
  have h1 : P0 + P2 = 0 := poly_zero_of_seq _ 0 (fun n => by
    have := h (0 + n * (2 * π))
    rw [Real.sin_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi, Real.sin_zero,
      Real.cos_zero] at this
    rw [eval_add]; linarith)
  have h2 : P0 - P2 = 0 := poly_zero_of_seq _ π (fun n => by
    have := h (π + n * (2 * π))
    rw [Real.sin_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi, Real.sin_pi,
      Real.cos_pi] at this
    rw [eval_sub]; linarith)
  have h3 : P1 + P0 = 0 := poly_zero_of_seq _ (π / 2) (fun n => by
    have := h (π / 2 + n * (2 * π))
    rw [Real.sin_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi, Real.sin_pi_div_two,
      Real.cos_pi_div_two] at this
    rw [eval_add]; linarith)
  have key : ∀ z, P0.eval z = 0 ∧ P1.eval z = 0 ∧ P2.eval z = 0 := fun z => by
    have a := congrArg (eval z) h1
    have b := congrArg (eval z) h2
    have c := congrArg (eval z) h3
    simp only [eval_add, eval_sub, eval_zero] at a b c
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  exact ⟨Polynomial.funext fun z => by simpa using (key z).1,
    Polynomial.funext fun z => by simpa using (key z).2.1,
    Polynomial.funext fun z => by simpa using (key z).2.2⟩

/-! ### Polynomials against decaying exponentials -/

/-- `A(z) e^{-kz} → 0` as `z → +∞`, for a polynomial `A` and `k > 0`. -/
theorem tendsto_eval_mul_exp (A : ℝ[X]) {k : ℝ} (hk : 0 < k) :
    Tendsto (fun z => A.eval z * Real.exp (-(k * z))) atTop (𝓝 0) := by
  induction A using Polynomial.induction_on' with
  | add p q hp hq => simpa [add_mul] using hp.add hq
  | monomial n a =>
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
      (tendsto_id.const_mul_atTop hk)
    have h2 := h1.const_mul (a * (k ^ n)⁻¹)
    simp only [mul_zero] at h2
    refine h2.congr (fun z => ?_)
    have hkn : k ^ n ≠ 0 := by positivity
    simp only [Function.comp, id, eval_monomial, mul_pow]
    field_simp

/-- A polynomial which tends to `0` at `+∞` is zero. -/
theorem eq_zero_of_tendsto (A : ℝ[X]) (h : Tendsto (fun z => A.eval z) atTop (𝓝 0)) : A = 0 := by
  simpa using Polynomial.tendsto_atTop_nhds_iff.mp h

/-- `A + B e^{-kz} + C e^{-2kz} = 0` on the line, with polynomials `A, B, C` and `k > 0`, forces
`A = B = C = 0`. -/
theorem exp_poly_zero {k : ℝ} (hk : 0 < k) (A B C : ℝ[X])
    (h : ∀ z, A.eval z + B.eval z * Real.exp (-(k * z))
      + C.eval z * Real.exp (-(2 * k * z)) = 0) : A = 0 ∧ B = 0 ∧ C = 0 := by
  have hA : A = 0 := by
    apply eq_zero_of_tendsto
    have t := ((tendsto_eval_mul_exp B hk).add
      (tendsto_eval_mul_exp C (by positivity : 0 < 2 * k))).neg
    simp only [add_zero, neg_zero] at t
    refine t.congr (fun z => ?_)
    have := h z
    linarith
  have h' : ∀ z, B.eval z + C.eval z * Real.exp (-(k * z)) = 0 := by
    intro z
    have hz := h z
    have e : Real.exp (-(2 * k * z)) = Real.exp (-(k * z)) * Real.exp (-(k * z)) := by
      rw [← Real.exp_add]; ring_nf
    have hAz : A.eval z = 0 := by simp [hA]
    rw [e] at hz
    have hpos := Real.exp_pos (-(k * z))
    have : (B.eval z + C.eval z * Real.exp (-(k * z))) * Real.exp (-(k * z)) = 0 := by
      linear_combination hz - hAz
    exact (mul_eq_zero.mp this).resolve_right hpos.ne'
  have hB : B = 0 := by
    apply eq_zero_of_tendsto
    have t := (tendsto_eval_mul_exp C hk).neg
    simp only [neg_zero] at t
    refine t.congr (fun z => ?_)
    have := h' z
    linarith
  refine ⟨hA, hB, Polynomial.funext fun z => ?_⟩
  have hz := h' z
  have hBz : B.eval z = 0 := by simp [hB]
  have hpos := Real.exp_pos (-(k * z))
  have : C.eval z * Real.exp (-(k * z)) = 0 := by linarith
  simpa using (mul_eq_zero.mp this).resolve_right hpos.ne'

/-! ### The logistic sigmoid -/

/-- `1, σ, σ'` are independent over the polynomials for the logistic sigmoid. -/
theorem indep3_sigmoid : Indep3 Real.sigmoid := by
  refine indep3_of_global _root_.analyticOnNhd_sigmoid ?_
  intro P0 P1 P2 h
  have hE := exp_poly_zero one_pos (P0 + P1) (C 2 * P0 + P1 + P2) P0 (fun z => by
    have hz := h z
    simp only [Real.deriv_sigmoid, Real.sigmoid_def] at hz
    set u := Real.exp (-z) with hu
    have hu0 : 0 < u := Real.exp_pos _
    have e1 : Real.exp (-(1 * z)) = u := by rw [one_mul]
    have e2 : Real.exp (-(2 * 1 * z)) = u * u := by
      rw [hu, ← Real.exp_add]; ring_nf
    rw [e1, e2]
    simp only [eval_add, eval_mul, eval_C]
    have h1u : (1 + u) ≠ 0 := by positivity
    have : (P0.eval z + P1.eval z * (1 + u)⁻¹ + P2.eval z * ((1 + u)⁻¹ * (1 - (1 + u)⁻¹)))
        * (1 + u) ^ 2 = 0 := by rw [hz, zero_mul]
    field_simp at this
    linear_combination this)
  obtain ⟨a, b, c⟩ := hE
  have key : ∀ z, P0.eval z = 0 ∧ P1.eval z = 0 ∧ P2.eval z = 0 := fun z => by
    have a' := congrArg (eval z) a
    have b' := congrArg (eval z) b
    have c' := congrArg (eval z) c
    simp only [eval_add, eval_mul, eval_C, eval_zero] at a' b' c'
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  exact ⟨Polynomial.funext fun z => by simpa using (key z).1,
    Polynomial.funext fun z => by simpa using (key z).2.1,
    Polynomial.funext fun z => by simpa using (key z).2.2⟩

/-! ### The hyperbolic tangent -/

theorem analyticOnNhd_tanh : AnalyticOnNhd ℝ Real.tanh Set.univ := by
  have e : Real.tanh = fun x => Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
  rw [e]
  intro z _
  exact Real.analyticAt_sinh.div Real.analyticAt_cosh (Real.cosh_pos z).ne'

theorem deriv_tanh (z : ℝ) : deriv Real.tanh z = 1 / Real.cosh z ^ 2 := by
  have hc : Real.cosh z ≠ 0 := (Real.cosh_pos z).ne'
  have h : HasDerivAt (fun x => Real.sinh x / Real.cosh x)
      ((Real.cosh z * Real.cosh z - Real.sinh z * Real.sinh z) / Real.cosh z ^ 2) z :=
    (Real.hasDerivAt_sinh z).div (Real.hasDerivAt_cosh z) hc
  have e : Real.tanh = fun x => Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
  rw [e, h.deriv]
  congr 1
  linear_combination Real.cosh_sq z

/-- `1, tanh, tanh'` are independent over the polynomials. -/
theorem indep3_tanh : Indep3 Real.tanh := by
  refine indep3_of_global analyticOnNhd_tanh ?_
  intro P0 P1 P2 h
  have hE := exp_poly_zero two_pos (P0 + P1) (C 2 * P0 + C 4 * P2) (P0 - P1) (fun z => by
    have hz := h z
    rw [deriv_tanh, Real.tanh_eq_sinh_div_cosh] at hz
    have hc0 : Real.cosh z ≠ 0 := (Real.cosh_pos z).ne'
    have hyp : P0.eval z * Real.cosh z ^ 2 + P1.eval z * Real.sinh z * Real.cosh z
        + P2.eval z = 0 := by
      have : (P0.eval z + P1.eval z * (Real.sinh z / Real.cosh z)
          + P2.eval z * (1 / Real.cosh z ^ 2)) * Real.cosh z ^ 2 = 0 := by rw [hz, zero_mul]
      field_simp at this
      linear_combination this
    set b := Real.exp (-z) with hb
    have hab : Real.exp z * b = 1 := by rw [hb, ← Real.exp_add]; simp
    have hX : Real.cosh z * (2 * b) = 1 + b * b := by
      rw [Real.cosh_eq]; linear_combination hab
    have hY : Real.sinh z * (2 * b) = 1 - b * b := by
      rw [Real.sinh_eq]; linear_combination hab
    have e1 : Real.exp (-(2 * z)) = b * b := by
      rw [hb, ← Real.exp_add]; ring_nf
    have e2 : Real.exp (-(2 * 2 * z)) = b * b * (b * b) := by
      rw [hb]; simp only [← Real.exp_add]; ring_nf
    have main : P0.eval z * (Real.cosh z * (2 * b)) ^ 2
        + P1.eval z * (Real.sinh z * (2 * b)) * (Real.cosh z * (2 * b))
        + 4 * P2.eval z * (b * b) = 0 := by
      linear_combination (4 * b ^ 2) * hyp
    rw [hX, hY] at main
    rw [e1, e2]
    simp only [eval_add, eval_sub, eval_mul, eval_C]
    linear_combination main)
  obtain ⟨a, b, c⟩ := hE
  have key : ∀ z, P0.eval z = 0 ∧ P1.eval z = 0 ∧ P2.eval z = 0 := fun z => by
    have a' := congrArg (eval z) a
    have b' := congrArg (eval z) b
    have c' := congrArg (eval z) c
    simp only [eval_add, eval_sub, eval_mul, eval_C, eval_zero] at a' b' c'
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  exact ⟨Polynomial.funext fun z => by simpa using (key z).1,
    Polynomial.funext fun z => by simpa using (key z).2.1,
    Polynomial.funext fun z => by simpa using (key z).2.2⟩

end Dilation

namespace AnalyticStatement

open _root_.ConservationLaws.Dilation

/-- Section `an-dilation`, "Separating neurons", for `σ = sin`: full Lie rank at some parameter,
for every architecture with scalar input and output, with biases (`wb = True`) or without. -/
theorem fullRankScalar_sin (wb : Prop) : FullRankScalar wb Real.sin :=
  fullRankScalar_of_indep3 Real.analyticOnNhd_sin indep3_sin wb

/-- Section `an-dilation`, "Separating neurons", for `σ = tanh`. -/
theorem fullRankScalar_tanh (wb : Prop) : FullRankScalar wb Real.tanh :=
  fullRankScalar_of_indep3 analyticOnNhd_tanh indep3_tanh wb

/-- Section `an-dilation`, "Separating neurons", for the logistic sigmoid. -/
theorem fullRankScalar_sigmoid (wb : Prop) : FullRankScalar wb Real.sigmoid :=
  fullRankScalar_of_indep3 _root_.analyticOnNhd_sigmoid indep3_sigmoid wb

end AnalyticStatement

end ConservationLaws
