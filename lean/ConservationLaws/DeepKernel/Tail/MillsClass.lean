/-
**The class `𝒢` of the proof of Lemma `app-s-lem:mills`** (sections/appendix/c-no-laws.tex).

The paper takes the smallest vector space of functions on `[0, ∞)` containing
`s^i e^{-a s² + b s}` and closed under convolution, and uses that its elements are restrictions
of entire functions, are bounded by `c e^{c s}`, and that the space is closed under
differentiation. Here the class is described by properties instead of generators:
`StripExp F` says that `F : ℂ → ℂ` is entire and on every horizontal strip `|Im w| ≤ W` it is
bounded by `M e^{b |w|}`. This class

* contains the kernels `g(w) = C⁻¹ e^{-D w / C - w² / (2 C²)}` of the Mills ratios
  (`stripExp_millsKernel`),
* is closed under `+`, scalar multiples, differentiation (Cauchy's estimate on a circle of
  radius `1`: `StripExp.deriv`) and the convolution
  `(F ⋆ G)(w) = w ∫_0^1 F(wθ) G(w(1-θ)) dθ` (`StripExp.conv`; holomorphic by differentiation
  under the integral sign; the strips are star-shaped with respect to `0`).

The derivative formula `(G₁ * G₂)' = G₁(0) G₂ + G₁' * G₂` of the paper is not needed: closure
under differentiation comes from Cauchy's estimate.
-/
import ConservationLaws.ForMathlib.Laplace
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace DeepKernel

open Filter Set MeasureTheory Metric
open scoped Topology

/-- `F` is entire and bounded by `M e^{b |w|}` on every horizontal strip `|Im w| ≤ W`. -/
structure StripExp (F : ℂ → ℂ) : Prop where
  diff : Differentiable ℂ F
  bound : ∀ W : ℝ, ∃ M b : ℝ, ∀ w : ℂ, |w.im| ≤ W → ‖F w‖ ≤ M * Real.exp (b * ‖w‖)

namespace StripExp

/-- The bound with `M, b ≥ 0`. -/
theorem bound' {F : ℂ → ℂ} (hF : StripExp F) (W : ℝ) :
    ∃ M b : ℝ, 0 ≤ M ∧ 0 ≤ b ∧ ∀ w : ℂ, |w.im| ≤ W → ‖F w‖ ≤ M * Real.exp (b * ‖w‖) := by
  obtain ⟨M, b, h⟩ := hF.bound W
  refine ⟨|M|, max b 0, abs_nonneg _, le_max_right _ _, fun w hw => (h w hw).trans ?_⟩
  exact mul_le_mul (le_abs_self M) (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))) (Real.exp_pos _).le
    (abs_nonneg _)

theorem zero : StripExp 0 :=
  ⟨differentiable_const 0, fun _ => ⟨0, 0, fun w _ => by simp⟩⟩

theorem add {F G : ℂ → ℂ} (hF : StripExp F) (hG : StripExp G) : StripExp (F + G) := by
  refine ⟨hF.diff.add hG.diff, fun W => ?_⟩
  obtain ⟨M₁, b₁, hM₁, hb₁, h₁⟩ := hF.bound' W
  obtain ⟨M₂, b₂, hM₂, hb₂, h₂⟩ := hG.bound' W
  refine ⟨M₁ + M₂, max b₁ b₂, fun w hw => ?_⟩
  have e1 := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left b₁ b₂) (norm_nonneg w))
  have e2 := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right b₁ b₂) (norm_nonneg w))
  calc ‖(F + G) w‖ ≤ ‖F w‖ + ‖G w‖ := norm_add_le _ _
    _ ≤ M₁ * Real.exp (b₁ * ‖w‖) + M₂ * Real.exp (b₂ * ‖w‖) := add_le_add (h₁ w hw) (h₂ w hw)
    _ ≤ (M₁ + M₂) * Real.exp (max b₁ b₂ * ‖w‖) := by
        have f1 := mul_le_mul_of_nonneg_left e1 hM₁
        have f2 := mul_le_mul_of_nonneg_left e2 hM₂
        linarith

theorem const_mul {F : ℂ → ℂ} (hF : StripExp F) (a : ℂ) : StripExp (fun w => a * F w) := by
  refine ⟨(differentiable_const a).mul hF.diff, fun W => ?_⟩
  obtain ⟨M, b, h⟩ := hF.bound W
  refine ⟨‖a‖ * M, b, fun w hw => ?_⟩
  rw [norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h w hw) (norm_nonneg a)

/-- **Closure under differentiation** (Cauchy's estimate on the circle of radius `1`). -/
theorem deriv {F : ℂ → ℂ} (hF : StripExp F) : StripExp (deriv F) := by
  refine ⟨hF.diff.deriv, fun W => ?_⟩
  obtain ⟨M, b, hM, hb, h⟩ := hF.bound' (W + 1)
  refine ⟨M * Real.exp b, b, fun w hw => ?_⟩
  have hC : ∀ z ∈ sphere w 1, ‖F z‖ ≤ M * Real.exp b * Real.exp (b * ‖w‖) := by
    intro z hz
    rw [mem_sphere_iff_norm] at hz
    have h1 : |z.im| ≤ W + 1 := by
      have := Complex.abs_im_le_norm (z - w)
      rw [hz, Complex.sub_im] at this
      have := abs_sub_abs_le_abs_sub z.im w.im
      linarith
    have h2 : ‖z‖ ≤ ‖w‖ + 1 := by
      have := norm_sub_norm_le z w
      linarith
    calc ‖F z‖ ≤ M * Real.exp (b * ‖z‖) := h z h1
      _ ≤ M * Real.exp (b * (‖w‖ + 1)) := mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h2 hb)) hM
      _ = M * Real.exp b * Real.exp (b * ‖w‖) := by
          rw [mul_assoc, ← Real.exp_add]; ring_nf
  have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le one_pos hF.diff.diffContOnCl hC
  rwa [div_one] at this

/-- The norm of `w θ` for `θ ∈ [0, 1]`. -/
theorem norm_mul_ofReal_le {w : ℂ} {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : ‖w * θ‖ ≤ ‖w‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
  exact mul_le_of_le_one_right (norm_nonneg w) h1

theorem abs_im_mul_ofReal_le {w : ℂ} {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    |(w * θ).im| ≤ |w.im| := by
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, abs_mul,
    abs_of_nonneg h0]
  exact mul_le_of_le_one_right (abs_nonneg _) h1

end StripExp

/-- **Convolution in the complex form** `(F ⋆ G)(w) = w ∫_0^1 F(wθ) G(w(1-θ)) dθ`; for real
`s ≥ 0` this is `∫_0^s F(t) G(s - t) dt` (`conv_ofReal`). -/
noncomputable def conv (F G : ℂ → ℂ) (w : ℂ) : ℂ :=
  w * ∫ θ in (0 : ℝ)..1, F (w * θ) * G (w * (1 - (θ : ℂ)))

theorem one_sub_ofReal (θ : ℝ) : (1 - (θ : ℂ)) = ((1 - θ : ℝ) : ℂ) := by push_cast; ring

/-- The parameter integral of `conv` is holomorphic. -/
theorem differentiable_conv_integral {F G : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hG : Differentiable ℂ G) :
    Differentiable ℂ fun w : ℂ => ∫ θ in (0 : ℝ)..1, F (w * θ) * G (w * (1 - (θ : ℂ))) := by
  intro w₀
  set F' : ℂ → ℝ → ℂ := fun w θ => (θ : ℂ) * deriv F (w * θ) * G (w * (1 - (θ : ℂ))) +
    F (w * θ) * ((1 - (θ : ℂ)) * deriv G (w * (1 - (θ : ℂ)))) with hF'
  have hcF := hF.continuous
  have hcG := hG.continuous
  have hcF' := hF.deriv.continuous
  have hcG' := hG.deriv.continuous
  have hcont : Continuous fun p : ℂ × ℝ => F' p.1 p.2 := by
    simp only [hF']
    fun_prop
  obtain ⟨B, hB⟩ := ((isCompact_closedBall w₀ 1).prod isCompact_Icc).exists_bound_of_continuousOn
    hcont.continuousOn
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (a := 0) (b := 1) (F := fun w θ => F (w * θ) * G (w * (1 - (θ : ℂ)))) (F' := F')
    (x₀ := w₀) (bound := fun _ => B) (ball_mem_nhds w₀ one_pos)
    (Eventually.of_forall fun w => (by fun_prop : Continuous fun θ : ℝ =>
      F (w * θ) * G (w * (1 - (θ : ℂ)))).aestronglyMeasurable)
    ((by fun_prop : Continuous fun θ : ℝ =>
      F (w₀ * θ) * G (w₀ * (1 - (θ : ℂ)))).intervalIntegrable 0 1)
    ((hcont.comp (Continuous.prodMk continuous_const continuous_id)).aestronglyMeasurable)
    (Eventually.of_forall fun θ hθ w hw => ?_) intervalIntegrable_const
    (Eventually.of_forall fun θ _ w _ => ?_)
  · exact h.2.differentiableAt
  · rw [uIoc_of_le zero_le_one] at hθ
    exact hB (w, θ) ⟨ball_subset_closedBall hw, Ioc_subset_Icc_self hθ⟩
  · have h1 : HasDerivAt (fun w : ℂ => F (w * θ)) (deriv F (w * θ) * θ) w :=
      (hF (w * θ)).hasDerivAt.comp w ((hasDerivAt_id w).mul_const _ |>.congr_deriv (one_mul _))
    have h2 : HasDerivAt (fun w : ℂ => G (w * (1 - (θ : ℂ)))) (deriv G (w * (1 - (θ : ℂ))) *
        (1 - (θ : ℂ))) w :=
      (hG _).hasDerivAt.comp w ((hasDerivAt_id w).mul_const _ |>.congr_deriv (one_mul _))
    convert h1.mul h2 using 1
    simp only [hF']
    ring

namespace StripExp

/-- **Closure under convolution.** -/
theorem conv {F G : ℂ → ℂ} (hF : StripExp F) (hG : StripExp G) : StripExp (conv F G) := by
  refine ⟨differentiable_id.mul (differentiable_conv_integral hF.diff hG.diff), fun W => ?_⟩
  obtain ⟨M₁, b₁, hM₁, hb₁, h₁⟩ := hF.bound' W
  obtain ⟨M₂, b₂, hM₂, hb₂, h₂⟩ := hG.bound' W
  refine ⟨M₁ * M₂, b₁ + b₂ + 1, fun w hw => ?_⟩
  have hint : ‖∫ θ in (0 : ℝ)..1, F (w * θ) * G (w * (1 - (θ : ℂ)))‖ ≤
      M₁ * M₂ * Real.exp ((b₁ + b₂) * ‖w‖) := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (C := M₁ * M₂ * Real.exp ((b₁ + b₂) * ‖w‖))
      (f := fun θ : ℝ => F (w * θ) * G (w * (1 - (θ : ℂ)))) ?_
    · simpa using this
    intro θ hθ
    rw [uIoc_of_le zero_le_one] at hθ
    have hθ0 : 0 ≤ θ := hθ.1.le
    have hθ1 : 0 ≤ 1 - θ := by linarith [hθ.2]
    rw [one_sub_ofReal, norm_mul]
    have e1 := h₁ _ ((abs_im_mul_ofReal_le hθ0 hθ.2).trans hw)
    have e2 := h₂ _ ((abs_im_mul_ofReal_le hθ1 (by linarith)).trans hw)
    have n1 := mul_le_mul_of_nonneg_left (StripExp.norm_mul_ofReal_le hθ0 hθ.2 (w := w)) hb₁
    have n2 := mul_le_mul_of_nonneg_left (StripExp.norm_mul_ofReal_le hθ1 (by linarith)
      (w := w)) hb₂
    calc ‖F (w * θ)‖ * ‖G (w * ((1 - θ : ℝ) : ℂ))‖
        ≤ (M₁ * Real.exp (b₁ * ‖w‖)) * (M₂ * Real.exp (b₂ * ‖w‖)) :=
          mul_le_mul (e1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr n1) hM₁))
            (e2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr n2) hM₂)) (norm_nonneg _)
            (by positivity)
      _ = M₁ * M₂ * Real.exp ((b₁ + b₂) * ‖w‖) := by
          rw [add_mul, Real.exp_add]; ring
  rw [DeepKernel.conv, norm_mul]
  have hw1 : ‖w‖ ≤ Real.exp ‖w‖ := by linarith [Real.add_one_le_exp ‖w‖]
  calc ‖w‖ * ‖∫ θ in (0 : ℝ)..1, F (w * θ) * G (w * (1 - (θ : ℂ)))‖
      ≤ Real.exp ‖w‖ * (M₁ * M₂ * Real.exp ((b₁ + b₂) * ‖w‖)) :=
        mul_le_mul hw1 hint (norm_nonneg _) (Real.exp_pos _).le
    _ = M₁ * M₂ * Real.exp ((b₁ + b₂ + 1) * ‖w‖) := by
        rw [show (b₁ + b₂ + 1) * ‖w‖ = ‖w‖ + (b₁ + b₂) * ‖w‖ by ring, Real.exp_add]; ring

/-- On the real half-line, `‖F(s)‖ ≤ M e^{b s}`. -/
theorem real_bound {F : ℂ → ℂ} (hF : StripExp F) :
    ∃ M b : ℝ, ∀ s ∈ Ioi (0 : ℝ), ‖F s‖ ≤ M * Real.exp (b * s) := by
  obtain ⟨M, b, h⟩ := hF.bound 0
  refine ⟨M, b, fun s hs => ?_⟩
  have := h s (by simp)
  rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs] at this

theorem continuous_ofReal_comp {F : ℂ → ℂ} (hF : StripExp F) :
    Continuous fun s : ℝ => F s := hF.diff.continuous.comp Complex.continuous_ofReal

theorem aestronglyMeasurable {F : ℂ → ℂ} (hF : StripExp F) :
    AEStronglyMeasurable (fun s : ℝ => F s) (volume.restrict (Ioi 0)) :=
  hF.continuous_ofReal_comp.aestronglyMeasurable

end StripExp

end DeepKernel

end ConservationLaws
