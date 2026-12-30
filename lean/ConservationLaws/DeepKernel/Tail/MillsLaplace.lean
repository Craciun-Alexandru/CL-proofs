/-
**The Mills ratio as a Laplace transform**, and the Laplace transforms of the class
`StripExp` (proof of Lemma `app-s-lem:mills`, sections/appendix/c-no-laws.tex).

* `millsR_eq_integral`: `R(z) = ∫_0^∞ e^{-z s - s²/2} ds` (the first sentence of the proof).
* `ofReal_millsR_eq_lapC`: for `C > 0`, `R(C x + D) = 𝓛g(x)` with
  `g(s) = C⁻¹ e^{-D s / C - s² / (2 C²)}` (`millsKernel`, as an entire function), as in the
  paper.
* `lapC F x = 𝓛(F|_ℝ)(x)` for `F : ℂ → ℂ`; for `F, G` in `StripExp` and all large `x`:
  `lapC_add`, `lapC_const_mul`, `ofReal_mul_lapC` (`x 𝓛F = F(0) + 𝓛F'`), `lapC_mul_lapC`
  (`𝓛F 𝓛G = 𝓛(F ⋆ G)`).
-/
import ConservationLaws.DeepKernel.Tail.MillsClass
import ConservationLaws.DeepKernel.Tail.Mills
import Mathlib.MeasureTheory.Group.Integral

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace DeepKernel

open Filter Set MeasureTheory
open scoped Topology
open ConservationLaws.Dilation (normPDF normCDF integrable_normPDF)

/-! ### The Mills ratio as a Laplace transform -/

/-- `1 - Φ(z) = ∫_z^∞ φ`. -/
theorem one_sub_normCDF_eq (z : ℝ) : 1 - normCDF z = ∫ t in Ioi z, normPDF t := by
  have h := intervalIntegral.integral_Iic_add_Ioi (b := z) (μ := volume)
    integrable_normPDF.integrableOn integrable_normPDF.integrableOn
  rw [integral_normPDF] at h
  rw [← h, normCDF]
  ring

/-- `φ(z + s) = φ(z) e^{-z s} e^{-s²/2}`. -/
theorem normPDF_add (z s : ℝ) :
    normPDF (z + s) = normPDF z * (Real.exp (-(z * s)) * Real.exp (-(s ^ 2 / 2))) := by
  unfold normPDF
  rw [← mul_div_right_comm, ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

/-- **`R(z) = ∫_0^∞ e^{-z s} e^{-s²/2} ds`.** -/
theorem millsR_eq_integral (z : ℝ) :
    millsR z = ∫ s in Ioi 0, Real.exp (-(z * s)) * Real.exp (-(s ^ 2 / 2)) := by
  have h1 : ∫ t in Ioi z, normPDF t = ∫ s in Ioi 0, normPDF (z + s) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
      ← integral_add_left_eq_self _ z]
    congr 1
    funext s
    simp only [indicator, mem_Ioi, lt_add_iff_pos_right]
  rw [millsR, one_sub_normCDF_eq, h1]
  simp_rw [normPDF_add]
  rw [integral_const_mul, mul_div_cancel_left₀ _ (normPDF_pos z).ne']

/-- The kernel `g(w) = C⁻¹ e^{-(D/C) w - w² / (2 C²)}` of `R(C x + D)`, an entire function. -/
noncomputable def millsKernel (C D : ℝ) (w : ℂ) : ℂ :=
  ((C⁻¹ : ℝ) : ℂ) * Complex.exp (-((D / C : ℝ) : ℂ) * w - ((1 / (2 * C ^ 2) : ℝ) : ℂ) * w ^ 2)

theorem millsKernel_ofReal (C D s : ℝ) :
    millsKernel C D s = ((C⁻¹ * Real.exp (-(D / C) * s - 1 / (2 * C ^ 2) * s ^ 2) : ℝ) : ℂ) := by
  rw [millsKernel]
  push_cast
  ring_nf

/-- The kernel is in the class `StripExp`: on `|Im w| ≤ W`,
`|g(w)| ≤ C⁻¹ e^{W²/(2C²)} e^{|D/C| |w|}`. -/
theorem stripExp_millsKernel {C : ℝ} (hC : 0 < C) (D : ℝ) : StripExp (millsKernel C D) := by
  refine ⟨by unfold millsKernel; fun_prop, fun W => ?_⟩
  set a : ℝ := D / C
  set k : ℝ := 1 / (2 * C ^ 2)
  have hk : 0 ≤ k := by positivity
  refine ⟨C⁻¹ * Real.exp (k * W ^ 2), |a|, fun w hw => ?_⟩
  rw [millsKernel, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hC),
    Complex.norm_exp, mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (inv_pos.mpr hC).le
  have hre : (-(a : ℂ) * w - (k : ℂ) * w ^ 2).re = -(a * w.re) - k * (w.re ^ 2 - w.im ^ 2) := by
    simp [pow_two, Complex.mul_re]
  rw [hre]
  have h1 : -(a * w.re) ≤ |a| * ‖w‖ := by
    have := Complex.abs_re_le_norm w
    have h2 : |a * w.re| ≤ |a| * ‖w‖ := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left this (abs_nonneg a)
    linarith [neg_abs_le (a * w.re)]
  have h3 : w.im ^ 2 ≤ W ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hw 2
  nlinarith [sq_nonneg w.re]

/-- **`R(C x + D) = 𝓛g(x)`** for `C > 0` (real form). -/
theorem millsR_affine_eq_integral {C : ℝ} (hC : 0 < C) (D x : ℝ) :
    millsR (C * x + D) = ∫ s in Ioi 0, Real.exp (-(x * s)) *
      (C⁻¹ * Real.exp (-(D / C) * s - 1 / (2 * C ^ 2) * s ^ 2)) := by
  rw [millsR_eq_integral]
  have h := integral_comp_mul_left_Ioi (fun s => Real.exp (-((C * x + D) * s)) *
    Real.exp (-(s ^ 2 / 2))) 0 (inv_pos.mpr hC)
  rw [mul_zero, inv_inv] at h
  have h' : ∫ s in Ioi 0, Real.exp (-((C * x + D) * s)) * Real.exp (-(s ^ 2 / 2)) =
      C⁻¹ • ∫ u in Ioi 0, Real.exp (-((C * x + D) * (C⁻¹ * u))) *
        Real.exp (-((C⁻¹ * u) ^ 2 / 2)) := by
    rw [h, smul_smul, inv_mul_cancel₀ hC.ne', one_smul]
  rw [h', smul_eq_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  have e : -((C * x + D) * (C⁻¹ * u)) + -((C⁻¹ * u) ^ 2 / 2) =
      -(x * u) + (-(D / C) * u - 1 / (2 * C ^ 2) * u ^ 2) := by
    field_simp
    ring
  rw [mul_left_comm (Real.exp _) C⁻¹ (Real.exp _), ← Real.exp_add, e, Real.exp_add]

/-! ### Laplace transforms of the class `StripExp` -/

/-- The Laplace transform of the restriction of `F : ℂ → ℂ` to `[0, ∞)`. -/
noncomputable def lapC (F : ℂ → ℂ) (x : ℝ) : ℂ := Real.laplace (fun s : ℝ => F s) x

/-- **`R(C x + D) = 𝓛g(x)`** for `C > 0`. -/
theorem ofReal_millsR_eq_lapC {C : ℝ} (hC : 0 < C) (D x : ℝ) :
    (millsR (C * x + D) : ℂ) = lapC (millsKernel C D) x := by
  rw [millsR_affine_eq_integral hC, lapC, Real.laplace, ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
  rw [millsKernel_ofReal, Complex.real_smul]
  push_cast
  ring

theorem bound_mono {f : ℝ → ℂ} {M b M' b' : ℝ}
    (h : ∀ s ∈ Ioi (0 : ℝ), ‖f s‖ ≤ M * Real.exp (b * s)) (hM : |M| ≤ M') (hb : b ≤ b') :
    ∀ s ∈ Ioi (0 : ℝ), ‖f s‖ ≤ M' * Real.exp (b' * s) := fun s hs =>
  (h s hs).trans (mul_le_mul ((le_abs_self M).trans hM)
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hb (le_of_lt hs))) (Real.exp_pos _).le
    ((abs_nonneg M).trans hM))

/-- A common exponential bound for two functions of the class. -/
theorem StripExp.common_bound {F G : ℂ → ℂ} (hF : StripExp F) (hG : StripExp G) :
    ∃ M b : ℝ, (∀ s ∈ Ioi (0 : ℝ), ‖F s‖ ≤ M * Real.exp (b * s)) ∧
      ∀ s ∈ Ioi (0 : ℝ), ‖G s‖ ≤ M * Real.exp (b * s) := by
  obtain ⟨M₁, b₁, h₁⟩ := hF.real_bound
  obtain ⟨M₂, b₂, h₂⟩ := hG.real_bound
  exact ⟨|M₁| + |M₂|, max b₁ b₂,
    bound_mono h₁ (by linarith [abs_nonneg M₂]) (le_max_left _ _),
    bound_mono h₂ (by linarith [abs_nonneg M₁]) (le_max_right _ _)⟩

theorem lapC_zero (x : ℝ) : lapC 0 x = 0 := by simp [lapC, Real.laplace]

theorem lapC_const_mul (F : ℂ → ℂ) (a : ℂ) (x : ℝ) :
    lapC (fun w => a * F w) x = a * lapC F x := by
  rw [lapC, lapC, Real.laplace, Real.laplace, ← integral_const_mul]
  congr 1
  funext s
  rw [Complex.real_smul, Complex.real_smul]
  ring

theorem lapC_add {F G : ℂ → ℂ} (hF : StripExp F) (hG : StripExp G) :
    ∀ᶠ x in atTop, lapC (F + G) x = lapC F x + lapC G x := by
  obtain ⟨M, b, hFb, hGb⟩ := hF.common_bound hG
  filter_upwards [eventually_gt_atTop b] with x hx
  rw [lapC, lapC, lapC, Real.laplace, Real.laplace, Real.laplace, ← integral_add
    (Real.integrableOn_exp_smul hF.aestronglyMeasurable hFb hx)
    (Real.integrableOn_exp_smul hG.aestronglyMeasurable hGb hx)]
  congr 1
  funext s
  simp [smul_add]

/-- **`x 𝓛F(x) = F(0) + 𝓛F'(x)`** for large `x`. -/
theorem ofReal_mul_lapC {F : ℂ → ℂ} (hF : StripExp F) :
    ∀ᶠ x : ℝ in atTop, (x : ℂ) * lapC F x = F 0 + lapC (deriv F) x := by
  obtain ⟨M, b, hFb, hF'b⟩ := hF.common_bound hF.deriv
  filter_upwards [eventually_gt_atTop b] with x hx
  have h := Real.smul_laplace_eq (f := fun s : ℝ => F s) (f' := fun s : ℝ => deriv F s)
    (fun s _ => (hF.diff s).hasDerivAt.comp_ofReal) hF.deriv.aestronglyMeasurable hFb hF'b hx
  rw [Complex.real_smul] at h
  simpa [lapC] using h

/-- For real `u`, `(F ⋆ G)(u) = ∫_0^u F(t) G(u - t) dt`. -/
theorem conv_ofReal (F G : ℂ → ℂ) {u : ℝ} (hu : u ≠ 0) :
    conv F G u = ∫ t in (0 : ℝ)..u, F t * G ((u - t : ℝ) : ℂ) := by
  rw [conv]
  have h := intervalIntegral.integral_comp_mul_left
    (fun t : ℝ => F t * G ((u - t : ℝ) : ℂ)) (a := 0) (b := 1) hu
  simp only [mul_zero, mul_one] at h
  have e : (∫ θ in (0 : ℝ)..1, F (↑u * ↑θ) * G (↑u * (1 - (θ : ℂ)))) =
      ∫ θ in (0 : ℝ)..1, F ((u * θ : ℝ) : ℂ) * G ((u - u * θ : ℝ) : ℂ) := by
    congr 1
    funext θ
    push_cast
    ring_nf
  rw [e, h, Complex.real_smul, ← mul_assoc, Complex.ofReal_inv,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hu), one_mul]

/-- **`𝓛F 𝓛G = 𝓛(F ⋆ G)`** for large `x`. -/
theorem lapC_mul_lapC {F G : ℂ → ℂ} (hF : StripExp F) (hG : StripExp G) :
    ∀ᶠ x in atTop, lapC F x * lapC G x = lapC (conv F G) x := by
  obtain ⟨M, b, hFb, hGb⟩ := hF.common_bound hG
  filter_upwards [eventually_gt_atTop b] with x hx
  rw [lapC, lapC, Real.laplace_mul_laplace hF.aestronglyMeasurable hG.aestronglyMeasurable hFb
    hGb hx, lapC, Real.laplace, Real.laplace]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  rw [conv_ofReal F G (ne_of_gt hu)]

end DeepKernel

end ConservationLaws
