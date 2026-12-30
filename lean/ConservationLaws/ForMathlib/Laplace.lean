/-
**The Laplace transform on the half-line**: definition and three basic facts.

For `f : ℝ → E` the Laplace transform is `laplace f x = ∫_{s > 0} e^{-x s} f(s) ds`.

* `Real.integrableOn_exp_smul`: if `‖f(s)‖ ≤ M e^{b s}` for `s > 0` and `x > b`, then
  `s ↦ e^{-x s} f(s)` is integrable on `(0, ∞)`.
* `Real.laplace_mul_laplace`: the Laplace transform of the forward convolution
  `(f ⋆ g)(u) = ∫_0^u f(t) g(u - t) dt` is the product of the Laplace transforms
  (from Mathlib's `MeasureTheory.integral_posConvolution`).
* `Real.smul_laplace_eq`: integration by parts, `x 𝓛f(x) = f(0) + 𝓛f'(x)`.

Mathlib has no Laplace transform (it has the Mellin transform and `posConvolution`).
-/
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.ExpDecay

open MeasureTheory Set Filter
open scoped Topology

namespace Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **Laplace transform** `𝓛f(x) = ∫_{s > 0} e^{-x s} f(s) ds` of `f : ℝ → E`. -/
noncomputable def laplace (f : ℝ → E) (x : ℝ) : E := ∫ s in Ioi 0, exp (-(x * s)) • f s

theorem exp_mul_exp_bound {M b x s : ℝ} :
    exp (-(x * s)) * (M * exp (b * s)) = M * exp (-(x - b) * s) := by
  rw [mul_left_comm, ← exp_add]; ring_nf

/-- Under an exponential bound `‖f(s)‖ ≤ M e^{b s}` on `(0, ∞)`, the integrand of the Laplace
transform at `x > b` is integrable. -/
theorem integrableOn_exp_smul {f : ℝ → E} {M b x : ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hb : ∀ s ∈ Ioi (0 : ℝ), ‖f s‖ ≤ M * exp (b * s)) (hx : b < x) :
    IntegrableOn (fun s => exp (-(x * s)) • f s) (Ioi 0) := by
  refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 (sub_pos.mpr hx)).const_mul M) ?_ ?_
  · exact (continuous_exp.comp (continuous_const.mul continuous_id).neg).aestronglyMeasurable.smul
      hf
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    calc exp (-(x * s)) * ‖f s‖ ≤ exp (-(x * s)) * (M * exp (b * s)) :=
          mul_le_mul_of_nonneg_left (hb s hs) (exp_pos _).le
      _ = M * exp (-(x - b) * s) := exp_mul_exp_bound

/-- `‖e^{-xs} f(s)‖ ≤ M e^{-(x-b)s}` tends to `0` at `+∞` when `x > b`. -/
theorem tendsto_exp_smul_atTop {f : ℝ → E} {M b x : ℝ}
    (hb : ∀ s ∈ Ioi (0 : ℝ), ‖f s‖ ≤ M * exp (b * s)) (hx : b < x) :
    Tendsto (fun s => exp (-(x * s)) • f s) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h : Tendsto (fun s => M * exp (-(x - b) * s)) atTop (𝓝 (M * 0)) := by
    refine tendsto_const_nhds.mul (tendsto_exp_atBot.comp ?_)
    exact tendsto_id.const_mul_atTop_of_neg (by linarith)
  rw [mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [eventually_gt_atTop 0] with s hs
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos _), ← exp_mul_exp_bound]
  exact mul_le_mul_of_nonneg_left (hb s hs) (exp_pos _).le

section Mul

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- **The Laplace transform turns forward convolution into multiplication**: if `f`, `g` are
bounded by `M e^{b s}` on `(0, ∞)` and `x > b`, then
`𝓛f(x) 𝓛g(x) = 𝓛(u ↦ ∫_0^u f(t) g(u - t) dt)(x)`. -/
theorem laplace_mul_laplace {f g : ℝ → A} {M b x : ℝ}
    (hfm : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hgm : AEStronglyMeasurable g (volume.restrict (Ioi 0)))
    (hf : ∀ s ∈ Ioi (0 : ℝ), ‖f s‖ ≤ M * exp (b * s))
    (hg : ∀ s ∈ Ioi (0 : ℝ), ‖g s‖ ≤ M * exp (b * s)) (hx : b < x) :
    laplace f x * laplace g x = laplace (fun u => ∫ t in (0 : ℝ)..u, f t * g (u - t)) x := by
  have h := integral_posConvolution (μ := volume) (ν := volume) (integrableOn_exp_smul hfm hf hx)
    (integrableOn_exp_smul hgm hg hx) (ContinuousLinearMap.mul ℝ A)
  rw [show laplace f x * laplace g x = ContinuousLinearMap.mul ℝ A (laplace f x) (laplace g x)
    from rfl, laplace, laplace, ← h, laplace]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  rw [← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  change (exp (-(x * t)) • f t) * (exp (-(x * (u - t))) • g (u - t)) = _
  rw [smul_mul_smul_comm, ← exp_add]
  congr 2
  ring

end Mul

/-- **Integration by parts for the Laplace transform**: if `f` has derivative `f'` on
`[0, ∞)`, both are bounded by `M e^{b s}` on `(0, ∞)`, `f'` is measurable there and `x > b`,
then `x 𝓛f(x) = f(0) + 𝓛f'(x)`. -/
theorem smul_laplace_eq [CompleteSpace E] {f f' : ℝ → E} {M b x : ℝ}
    (hd : ∀ s ∈ Ici (0 : ℝ), HasDerivAt f (f' s) s)
    (hf'm : AEStronglyMeasurable f' (volume.restrict (Ioi 0)))
    (hf : ∀ s ∈ Ioi (0 : ℝ), ‖f s‖ ≤ M * exp (b * s))
    (hf' : ∀ s ∈ Ioi (0 : ℝ), ‖f' s‖ ≤ M * exp (b * s)) (hx : b < x) :
    x • laplace f x = f 0 + laplace f' x := by
  have hfm : AEStronglyMeasurable f (volume.restrict (Ioi 0)) :=
    (ContinuousOn.aestronglyMeasurable (fun s hs => (hd s (mem_Ici.mpr (le_of_lt hs))).continuousAt
      |>.continuousWithinAt) measurableSet_Ioi)
  have i1 := integrableOn_exp_smul hfm hf hx
  have i2 := integrableOn_exp_smul hf'm hf' hx
  have hD : ∀ s ∈ Ici (0 : ℝ), HasDerivAt (fun s => exp (-(x * s)) • f s)
      ((-x) • (exp (-(x * s)) • f s) + exp (-(x * s)) • f' s) s := by
    intro s hs
    have he : HasDerivAt (fun s => exp (-(x * s))) (exp (-(x * s)) * (-x)) s := by
      have h1 : HasDerivAt (fun s => -(x * s)) (-x) s := by
        convert (hasDerivAt_id' s).const_mul (-x) using 1
        · funext y; ring
        · ring
      exact h1.exp
    convert he.smul (hd s hs) using 1
    rw [add_comm, smul_smul, mul_comm (-x)]
  have hint := integral_Ioi_of_hasDerivAt_of_tendsto' hD ((i1.smul (-x)).add i2)
    (tendsto_exp_smul_atTop hf hx)
  have hsplit : ∫ s in Ioi 0, ((-x) • (exp (-(x * s)) • f s) + exp (-(x * s)) • f' s) =
      (-x) • laplace f x + laplace f' x := by
    rw [laplace, laplace, ← integral_smul]
    exact integral_add (i1.smul (-x)) i2
  rw [hsplit] at hint
  simp only [mul_zero, neg_zero, exp_zero, one_smul, zero_sub, neg_smul] at hint
  have := congrArg (fun v => -v) hint
  simp only [neg_add, neg_neg] at this
  rw [← sub_eq_iff_eq_add', ← this]
  abel

end Real
