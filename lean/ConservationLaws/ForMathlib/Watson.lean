/-
**The leading term of a Laplace transform** (the first term of Watson's lemma), and the
dichotomy for Laplace transforms of real-analytic functions.

* `Real.tendsto_pow_smul_laplace`: if `k(s) → a` as `s → 0⁺`, `k` is continuous on `(0, ∞)` and
  `‖k(s)‖ ≤ M e^{b s}`, then `x^{n+1} 𝓛(s ↦ s^n k(s))(x) → n! a` as `x → +∞`.
* `Real.laplace_dichotomy_of_analyticAt`: if `H` is real-analytic on `ℝ` and `‖H(s)‖ ≤ M e^{b s}`
  on `(0, ∞)`, then either `H = 0`, or `x^{n+1} 𝓛H(x) → a` for some `n` and some `a ≠ 0`. The
  second case uses the factorisation `H(s) = s^n h(s)`, `h(0) ≠ 0`, of an analytic function
  that does not vanish near `0`, and the first case the identity theorem.

The full Watson lemma (the whole asymptotic series `∑ H^{(i)}(0) x^{-i-1}`) is not needed for
this dichotomy and is not proved here.
-/
import ConservationLaws.ForMathlib.Laplace
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Set Filter
open scoped Topology Nat

namespace Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- `∫_0^∞ e^{-u} u^n du = n!`. -/
theorem integral_exp_neg_mul_pow (n : ℕ) : ∫ u in Ioi (0 : ℝ), exp (-u) * u ^ n = n ! := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi (a := (n : ℝ) + 1) (r := 1) (by positivity) one_pos
  rw [div_one, one_rpow, one_mul, Gamma_nat_eq_factorial] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  simp only [add_sub_cancel_right, one_mul, rpow_natCast]
  ring

theorem integrableOn_pow_mul_exp_neg_half (n : ℕ) :
    IntegrableOn (fun u : ℝ => u ^ n * exp (-(1 / 2) * u)) (Ioi 0) := by
  refine (integrableOn_rpow_mul_exp_neg_mul_rpow (s := n) (p := 1) (b := 1 / 2)
    (by have := Nat.cast_nonneg (α := ℝ) n; linarith) one_pos (by norm_num)).congr_fun
    (fun u _ => ?_) measurableSet_Ioi
  simp only [rpow_natCast, rpow_one]

omit [CompleteSpace E] in
/-- The rescaled form `x^{n+1} 𝓛(s ↦ s^n k(s))(x) = ∫_0^∞ e^{-u} u^n k(u/x) du`. -/
theorem pow_smul_laplace_eq {k : ℝ → E} (n : ℕ) {x : ℝ} (hx : 0 < x) :
    x ^ (n + 1) • laplace (fun s => s ^ n • k s) x =
      ∫ u in Ioi 0, (exp (-u) * u ^ n) • k (x⁻¹ * u) := by
  have h := integral_comp_mul_left_Ioi (fun s => exp (-(x * s)) • s ^ n • k s) 0 (inv_pos.mpr hx)
  rw [mul_zero, inv_inv] at h
  have h' : laplace (fun s => s ^ n • k s) x =
      x⁻¹ • ∫ u in Ioi 0, exp (-(x * (x⁻¹ * u))) • (x⁻¹ * u) ^ n • k (x⁻¹ * u) := by
    rw [laplace, h, smul_smul, inv_mul_cancel₀ hx.ne', one_smul]
  rw [h', smul_smul, ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  simp only [smul_smul]
  congr 1
  rw [← mul_assoc x, mul_inv_cancel₀ hx.ne', one_mul, mul_pow, inv_pow]
  have : x ^ n ≠ 0 := pow_ne_zero _ hx.ne'
  field_simp
  ring

/-- **The leading term of a Laplace transform.** If `k(s) → a` as `s → 0⁺`, `k` is continuous
on `(0, ∞)` and `‖k(s)‖ ≤ M e^{b s}` there, then `x^{n+1} 𝓛(s ↦ s^n k(s))(x) → n! a`. -/
theorem tendsto_pow_smul_laplace {k : ℝ → E} {a : E} (n : ℕ) (hk : Tendsto k (𝓝[>] 0) (𝓝 a))
    (hkc : ContinuousOn k (Ioi 0)) {M b : ℝ} (hb : ∀ s ∈ Ioi (0 : ℝ), ‖k s‖ ≤ M * exp (b * s)) :
    Tendsto (fun x : ℝ => x ^ (n + 1) • laplace (fun s => s ^ n • k s) x) atTop
      (𝓝 ((n ! : ℝ) • a)) := by
  have hlim : ∫ u in Ioi 0, (exp (-u) * u ^ n) • a = (n ! : ℝ) • a := by
    rw [integral_smul_const, integral_exp_neg_mul_pow]
  rw [← hlim]
  refine (tendsto_integral_filter_of_dominated_convergence
    (F := fun x u => (exp (-u) * u ^ n) • k (x⁻¹ * u))
    (fun u => |M| * (u ^ n * exp (-(1 / 2) * u))) ?_ ?_
    ((integrableOn_pow_mul_exp_neg_half n).const_mul |M|) ?_).congr' ?_
  · filter_upwards [eventually_gt_atTop 0] with x hx
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine ContinuousOn.smul (by fun_prop) (hkc.comp (by fun_prop) fun u hu => ?_)
    exact mul_pos (inv_pos.mpr hx) hu
  · filter_upwards [eventually_ge_atTop (2 * |b| + 1)] with x hx
    have hx0 : 0 < x := by have := abs_nonneg b; linarith
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := hu
    have hxu : 0 < x⁻¹ * u := mul_pos (inv_pos.mpr hx0) hu0
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have h1 : ‖k (x⁻¹ * u)‖ ≤ |M| * exp (b * (x⁻¹ * u)) :=
      (hb _ hxu).trans (mul_le_mul_of_nonneg_right (le_abs_self M) (exp_pos _).le)
    have h2 : b * (x⁻¹ * u) ≤ u / 2 := by
      have : b * x⁻¹ ≤ 1 / 2 := by
        rw [← div_eq_mul_inv, div_le_iff₀ hx0]
        have := le_abs_self b
        linarith
      nlinarith
    calc exp (-u) * u ^ n * ‖k (x⁻¹ * u)‖ ≤ exp (-u) * u ^ n * (|M| * exp (u / 2)) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr h2)
            (abs_nonneg M))) (by positivity)
      _ = |M| * (u ^ n * exp (-(1 / 2) * u)) := by
          rw [show -(1 / 2) * u = -u + u / 2 by ring, exp_add]; ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    refine tendsto_const_nhds.smul (hk.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩))
    · simpa using tendsto_inv_atTop_zero.mul_const u
    · filter_upwards [eventually_gt_atTop 0] with x hx
      exact mul_pos (inv_pos.mpr hx) hu
  · filter_upwards [eventually_gt_atTop 0] with x hx
    exact (pow_smul_laplace_eq n hx).symm

/-- **Laplace transforms of real-analytic functions.** If `H` is real-analytic on `ℝ` and
`‖H(s)‖ ≤ M e^{b s}` for `s > 0`, then `H = 0`, or `x^{n+1} 𝓛H(x) → a` as `x → +∞` for some `n`
and some `a ≠ 0`. -/
theorem laplace_dichotomy_of_analyticAt {H : ℝ → E} (hH : ∀ s, AnalyticAt ℝ H s) {M b : ℝ}
    (hb : ∀ s ∈ Ioi (0 : ℝ), ‖H s‖ ≤ M * exp (b * s)) :
    (∀ s, H s = 0) ∨ ∃ (n : ℕ) (a : E), a ≠ 0 ∧
      Tendsto (fun x : ℝ => x ^ (n + 1) • laplace H x) atTop (𝓝 a) := by
  by_cases h0 : ∀ᶠ s in 𝓝 (0 : ℝ), H s = 0
  · left
    have := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (U := univ)
      (fun s _ => hH s) isPreconnected_univ (mem_univ 0) h0
    exact fun s => this (mem_univ s)
  right
  obtain ⟨n, g, hg, hg0, hHg⟩ := (hH 0).exists_eventuallyEq_pow_smul_ne_zero_iff.mpr h0
  set k : ℝ → E := fun s => (s ^ n)⁻¹ • H s with hkdef
  have hloc : ∀ᶠ s in 𝓝 (0 : ℝ), H s = s ^ n • g s ∧ ‖g s‖ < ‖g 0‖ + 1 := by
    refine hHg.mono (fun s hs => by simpa using hs) |>.and ?_
    exact hg.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨ε, hε, hεs⟩ := Metric.eventually_nhds_iff.mp hloc
  have hkg : ∀ s, 0 < s → s < ε → k s = g s := by
    intro s hs hsε
    have := (hεs (by rw [Real.dist_eq, sub_zero, abs_of_pos hs]; exact hsε)).1
    rw [hkdef]; simp only
    rw [this, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hs.ne'), one_smul]
  have hk : Tendsto k (𝓝[>] 0) (𝓝 (g 0)) := by
    refine (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hε] with s hs
    exact (hkg s hs.1 hs.2).symm
  have hkc : ContinuousOn k (Ioi 0) := by
    intro s hs
    refine ContinuousAt.continuousWithinAt ?_
    exact ((continuousAt_id.pow n).inv₀ (pow_ne_zero _ (ne_of_gt hs))).smul (hH s).continuousAt
  have hb' : ∀ s ∈ Ioi (0 : ℝ), ‖k s‖ ≤ (‖g 0‖ + 1 + (ε ^ n)⁻¹ * |M|) * exp (max b 0 * s) := by
    intro s hs
    have hs0 : 0 < s := hs
    have he1 : 1 ≤ exp (max b 0 * s) := one_le_exp (mul_nonneg (le_max_right _ _) hs0.le)
    have hP : 0 ≤ (ε ^ n)⁻¹ * |M| := by positivity
    rcases lt_or_ge s ε with hsε | hsε
    · rw [hkg s hs0 hsε]
      have := (hεs (by rw [Real.dist_eq, sub_zero, abs_of_pos hs0]; exact hsε)).2
      nlinarith [norm_nonneg (g 0)]
    · have h1 : ‖k s‖ ≤ (ε ^ n)⁻¹ * (|M| * exp (max b 0 * s)) := by
        rw [hkdef]; simp only
        rw [norm_smul, norm_inv, norm_pow, Real.norm_eq_abs, abs_of_pos hs0]
        refine mul_le_mul (inv_anti₀ (pow_pos hε _) (pow_le_pow_left₀ hε.le hsε _))
          ((hb s hs).trans (mul_le_mul (le_abs_self M) (exp_le_exp.mpr
            (mul_le_mul_of_nonneg_right (le_max_left _ _) hs0.le)) (exp_pos _).le (abs_nonneg _)))
          (norm_nonneg _) (by positivity)
      have : 0 ≤ (‖g 0‖ + 1) * exp (max b 0 * s) := by positivity
      nlinarith
  have hHk : ∀ s ∈ Ioi (0 : ℝ), H s = s ^ n • k s := fun s hs => by
    rw [hkdef]; simp only
    rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero _ (ne_of_gt hs)), one_smul]
  have hL : laplace H = laplace (fun s => s ^ n • k s) := funext fun x =>
    setIntegral_congr_fun measurableSet_Ioi fun s hs => by simp only [hHk s hs]
  refine ⟨n, (n ! : ℝ) • g 0, smul_ne_zero (by positivity) hg0, ?_⟩
  rw [hL]
  exact tendsto_pow_smul_laplace n hk hkc hb'

end Real
