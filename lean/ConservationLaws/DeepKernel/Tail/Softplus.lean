/-
**Softplus has a regular tail** (Corollary `app-s-cor:list`, proof: "Softplus:
`log(1+e^z) = z + ∑_{n≥1} (-1)^{n+1}/n · e^{-nz}`").

With `E = e^{-z}`: `log(1+e^z) = z + log(1+E)`, and the Taylor remainder of `log(1+E)`
(`Real.abs_log_sub_add_sum_range_le`) is at most `E^{N+1}/(1-E)`; the derivative is
`1/(1+E)`, expanded by the finite geometric sum. Data: `A = 1`, `B = 0`, `κ = 1`, `p = 1`,
`a_n = (-1)^{n+1}/n`, `b_n = -n a_n = (-1)^n` (constants); (T3) from `a_1 = 1`, `a_2 = -1/2`.
-/
import ConservationLaws.DeepKernel.Tail.Swish
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace DeepKernel

open Filter Asymptotics Set Polynomial Finset
open scoped Topology
open ConservationLaws.Dilation (softplus analyticOnNhd_softplus)

/-- The coefficients `a_n = (-1)^{n+1}/n` of softplus. -/
noncomputable def softplusCoeff (n : ℕ) : ℝ[X] := Polynomial.C ((-1) ^ (n + 1) / n)

theorem softplus_eq (z : ℝ) : softplus z = z + Real.log (1 + Real.exp (-1 * z)) := by
  rw [softplus, neg_one_mul, Real.exp_neg]
  have h : 1 + Real.exp z = Real.exp z * (1 + (Real.exp z)⁻¹) := by
    field_simp
    ring
  rw [h, Real.log_mul (Real.exp_pos z).ne' (by positivity), Real.log_exp]

theorem hasDerivAt_softplus (z : ℝ) :
    HasDerivAt softplus (1 / (1 + Real.exp (-1 * z))) z := by
  have h := ((Real.hasDerivAt_exp z).const_add 1).log (by positivity)
  have e : softplus = fun y => Real.log (1 + Real.exp y) := rfl
  rw [e]
  convert h using 1
  rw [neg_one_mul, Real.exp_neg]
  field_simp
  ring

theorem softplus_expansion (N : ℕ) :
    (fun z => softplus z - (1 * z + 0 +
        ∑ n ∈ Finset.Icc 1 N, (softplusCoeff n).eval z * Real.exp (-1 * z) ^ n)) =O[atTop]
      (fun z => z ^ 0 * Real.exp (-1 * z) ^ (N + 1)) := by
  have hE := tendsto_exp_neg_mul_atTop (κ := 1) one_pos
  refine IsBigO.of_bound 2 ?_
  filter_upwards [hE.eventually (Iic_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with z hz
  set E := Real.exp (-1 * z)
  have hE0 : 0 < E := Real.exp_pos _
  have hz' : E ≤ 1 / 2 := hz
  have habs : |-E| < 1 := by rw [abs_neg, abs_of_pos hE0]; linarith
  have hlog := Real.abs_log_sub_add_sum_range_le habs N
  rw [abs_neg, abs_of_pos hE0, sub_neg_eq_add] at hlog
  have hsum : ∑ i ∈ range N, (-E) ^ (i + 1) / (i + 1) =
      -∑ n ∈ Finset.Icc 1 N, (softplusCoeff n).eval z * E ^ n := by
    rw [sum_Icc_one_eq_sum_range, ← Finset.sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [softplusCoeff, eval_C, neg_pow E, pow_succ]
    push_cast
    ring
  rw [hsum] at hlog
  rw [softplus_eq, Real.norm_eq_abs, Real.norm_eq_abs, pow_zero, one_mul (E ^ (N + 1)),
    abs_of_pos (pow_pos hE0 _)]
  calc |z + Real.log (1 + E) - (1 * z + 0 + ∑ n ∈ Finset.Icc 1 N, (softplusCoeff n).eval z * E ^ n)|
      = |-∑ n ∈ Finset.Icc 1 N, (softplusCoeff n).eval z * E ^ n + Real.log (1 + E)| := by
        congr 1; ring
    _ ≤ E ^ (N + 1) / (1 - E) := hlog
    _ ≤ 2 * E ^ (N + 1) := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith [pow_pos hE0 (N + 1)]

theorem softplus_expansion_deriv (N : ℕ) :
    (fun z => deriv softplus z - (1 +
        ∑ n ∈ Finset.Icc 1 N, (expTailDeriv 1 softplusCoeff n).eval z * Real.exp (-1 * z) ^ n))
      =O[atTop] (fun z => z ^ 0 * Real.exp (-1 * z) ^ (N + 1)) := by
  refine IsBigO.of_bound 1 (Eventually.of_forall fun z => ?_)
  set E := Real.exp (-1 * z)
  have hE0 : 0 < E := Real.exp_pos _
  have hcoef : ∑ n ∈ Finset.Icc 1 N, (expTailDeriv 1 softplusCoeff n).eval z * E ^ n =
      ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ n * E ^ n := by
    refine sum_congr rfl fun n hn => ?_
    have hn0 : (n : ℝ) ≠ 0 := by
      have := (Finset.mem_Icc.mp hn).1; exact_mod_cast (by omega : n ≠ 0)
    simp only [expTailDeriv, softplusCoeff, derivative_C, eval_sub, eval_mul, eval_C, eval_zero]
    field_simp
    ring
  rw [(hasDerivAt_softplus z).deriv, hcoef, inv_one_add_eq_geom hE0.le N, Real.norm_eq_abs,
    Real.norm_eq_abs, pow_zero, abs_of_pos (show (0 : ℝ) < 1 * E ^ (N + 1) by positivity)]
  have h1 : 0 < 1 + E := by linarith
  calc |1 + ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ n * E ^ n + E ^ (N + 1) * ((-1) ^ (N + 1) / (1 + E))
        - (1 + ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ n * E ^ n)|
      = E ^ (N + 1) / (1 + E) := by
        rw [show 1 + ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ n * E ^ n +
          E ^ (N + 1) * ((-1) ^ (N + 1) / (1 + E)) - (1 + ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ n *
            E ^ n) = (-1) ^ (N + 1) * (E ^ (N + 1) / (1 + E)) by ring, abs_mul, abs_pow,
          abs_neg, abs_one, one_pow, one_mul, abs_of_pos (by positivity)]
    _ ≤ 1 * E ^ (N + 1) := by
        rw [one_mul, div_le_iff₀ h1]
        nlinarith [pow_pos hE0 (N + 1)]
    _ = 1 * (1 * E ^ (N + 1)) := by ring

/-- **Softplus has a regular tail**: `A = 1`, `B = 0`, `κ = 1`, `p = 1`,
`a_n = (-1)^{n+1}/n`, `b_n = (-1)^n` (Corollary `app-s-cor:list`). -/
theorem tailHyp_softplus :
    TailHyp softplus 1 0 1 1 (fun n z => (softplusCoeff n).eval z)
      (fun n z => (expTailDeriv 1 softplusCoeff n).eval z) :=
  tailHyp_of_polyExp softplusCoeff analyticOnNhd_softplus.contDiff one_ne_zero one_pos
    (fun N => ⟨0, softplus_expansion N⟩) (fun N => ⟨0, softplus_expansion_deriv N⟩)
    ⟨1, 2, le_rfl, by norm_num, by norm_num, by simp [softplusCoeff], by
      simp [softplusCoeff]⟩

/-- **Softplus has a regular tail** (Corollary `app-s-cor:list`). -/
theorem hasRegularTail_softplus : HasRegularTail softplus :=
  ⟨_, _, _, _, _, _, tailHyp_softplus⟩

end DeepKernel

end ConservationLaws
