import Mathlib.Analysis.SpecialFunctions.PolynomialExp
import Mathlib.Topology.Algebra.Order.Polynomial
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Algebra.Polynomial.Roots

/-!
# Polynomials against the exponential on a half-line

If `e^z L(z) = Q(z)` for all `z < a`, with real polynomials `L` and `Q`, then `L = 0` and `Q = 0`.

* `Polynomial.tendsto_eval_mul_exp_neg_atTop`: `P(t) e^{-t} → 0` as `t → +∞` (a restatement of
  Mathlib's `Polynomial.tendsto_div_exp_atTop`).
* `Polynomial.eq_zero_of_exp_mul_eval_eq_eval`: the statement above.
-/

open Filter Topology

namespace Polynomial

/-- For a real polynomial `P`, `P(t) e^{-t} → 0` as `t → +∞`. -/
theorem tendsto_eval_mul_exp_neg_atTop (P : ℝ[X]) :
    Tendsto (fun t => P.eval t * Real.exp (-t)) atTop (𝓝 0) := by
  refine (tendsto_div_exp_atTop P).congr fun t => ?_
  rw [Real.exp_neg, div_eq_mul_inv]

/-- If `e^z L(z) = Q(z)` for all `z < a`, with real polynomials `L` and `Q`, then `L = 0` and
`Q = 0`. -/
theorem eq_zero_of_exp_mul_eval_eq_eval {L Q : ℝ[X]} {a : ℝ}
    (h : ∀ z < a, Real.exp z * L.eval z = Q.eval z) : L = 0 ∧ Q = 0 := by
  have hQ : Q = 0 := by
    have ht : Tendsto (Q.comp (-X)).eval atTop (𝓝 0) := by
      refine (tendsto_eval_mul_exp_neg_atTop (L.comp (-X))).congr' ?_
      filter_upwards [eventually_gt_atTop (-a)] with t ht
      simp only [eval_comp, eval_neg, eval_X]
      rw [← h (-t) (by linarith)]
      ring
    have h0 : Q.comp (-X) = 0 := by
      simpa using (tendsto_atTop_nhds_iff (P := Q.comp (-X)) (c := (0 : ℝ))).mp ht
    have e : Q = (Q.comp (-X)).comp (-X) := by
      rw [comp_assoc]; simp
    rw [e, h0, zero_comp]
  refine ⟨eq_zero_of_infinite_isRoot L ((Set.Iio_infinite a).mono fun z hz => ?_), hQ⟩
  have hz' := h z hz
  rw [hQ, eval_zero] at hz'
  exact (mul_eq_zero.mp hz').resolve_left (Real.exp_pos z).ne'

end Polynomial
