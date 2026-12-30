/-
The defects of GELU and SiLU, and the defect of a rescaled activation.
Paper: Proposition `prop:drift` and the remark after its proof.

For the triple `(p, q, r) = (1, 0, 1)` the defect `Δ(z) = z σ'(z) - σ(z)` is
* `z² φ(z)` for GELU `σ(z) = z Φ(z)`, with maximum `√(2/π) e^{-1}` attained at `z² = 2`;
* `z² s (1 - s)`, `s = 1/(1 + e^{-z})`, for SiLU `σ(z) = z s`; it equals `z²/(2 (1 + cosh z))` and
  lies in `[0, 0.44]`;
* `β⁻¹ Δ(βz)` for the rescaled activation `β⁻¹ σ(βz)`. For a general triple the rescaled
  activation has the defect `β⁻¹ Δ'(βz)`, with `Δ'` the defect of `σ` for `(p, β q, r)`.
-/
import ConservationLaws.Drift.Softplus
import ConservationLaws.Dilation.KnownActivations
import ConservationLaws.Dilation.Gelu
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

namespace ConservationLaws

namespace Drift

open Real

/-! ### Rescaling -/

/-- **The defect of a rescaled activation**: for `β ≠ 0` and `σ` differentiable at `βz`, the
defect of `z ↦ β⁻¹ σ(βz)` for `(p, q, r)` at `z` is `β⁻¹` times the defect of `σ` for
`(p, β q, r)` at `βz`. -/
theorem defect_rescale {σ : ℝ → ℝ} {β : ℝ} (hβ : β ≠ 0) (p q r : ℝ) {z : ℝ}
    (hσ : DifferentiableAt ℝ σ (β * z)) :
    defect (fun z => σ (β * z) / β) p q r z = defect σ p (β * q) r (β * z) / β := by
  have h1 : HasDerivAt (fun z => β * z) β z := by simpa using (hasDerivAt_id z).const_mul β
  have h : HasDerivAt (fun z => σ (β * z) / β) (deriv σ (β * z) * β / β) z :=
    (hσ.hasDerivAt.comp z h1).div_const β
  rw [defect, defect, h.deriv]
  field_simp

/-- For the triple `(1, 0, 1)`: the defect of `β⁻¹ σ(βz)` is `β⁻¹ Δ(βz)`. -/
theorem defect_rescale_one {σ : ℝ → ℝ} {β : ℝ} (hβ : β ≠ 0) {z : ℝ}
    (hσ : DifferentiableAt ℝ σ (β * z)) :
    defect (fun z => σ (β * z) / β) 1 0 1 z = defect σ 1 0 1 (β * z) / β := by
  rw [defect_rescale hβ 1 0 1 hσ, mul_zero]

/-- Softplus with sharpness `β` is the rescaled softplus. -/
theorem softplusβ_eq_rescale (β : ℝ) :
    softplusβ β = fun z => Dilation.softplus (β * z) / β := rfl

/-! ### GELU -/

/-- **The defect of GELU** `z Φ(z)` for `(1, 0, 1)` is `z² φ(z)`. -/
theorem defect_gelu (z : ℝ) : defect Dilation.gelu 1 0 1 z = z ^ 2 * Dilation.normPDF z := by
  rw [defect, Dilation.deriv_gelu, Dilation.gelu]
  ring

theorem sqrt_two_div_pi_eq : Real.sqrt (2 / π) = 2 / Real.sqrt (2 * π) := by
  have hπ : 0 < 2 * π := by positivity
  rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity), div_mul_div_comm,
    Real.mul_self_sqrt hπ.le]
  field_simp

/-- **The maximum of the defect of GELU**: `0 ≤ z² φ(z) ≤ √(2/π) e^{-1}`. -/
theorem defect_gelu_mem (z : ℝ) :
    0 ≤ defect Dilation.gelu 1 0 1 z
      ∧ defect Dilation.gelu 1 0 1 z ≤ Real.sqrt (2 / π) * Real.exp (-1) := by
  rw [defect_gelu, Dilation.normPDF, sqrt_two_div_pi_eq]
  have hπ : 0 < Real.sqrt (2 * π) := Real.sqrt_pos.mpr (by positivity)
  refine ⟨by positivity, ?_⟩
  have key : z ^ 2 * Real.exp (-(z ^ 2 / 2)) ≤ 2 * Real.exp (-1) := by
    have h := Real.add_one_le_exp (z ^ 2 / 2 - 1)
    have h2 : Real.exp (z ^ 2 / 2 - 1) * Real.exp (-(z ^ 2 / 2)) = Real.exp (-1) := by
      rw [← Real.exp_add]; ring_nf
    have he := Real.exp_pos (-(z ^ 2 / 2))
    nlinarith
  rw [mul_div_assoc', div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by linarith) hπ.le

/-- The maximum of the defect of GELU is attained at `z = √2`. -/
theorem defect_gelu_sqrt_two :
    defect Dilation.gelu 1 0 1 (Real.sqrt 2) = Real.sqrt (2 / π) * Real.exp (-1) := by
  rw [defect_gelu, Dilation.normPDF, sqrt_two_div_pi_eq, Real.sq_sqrt (by norm_num)]
  ring_nf

/-! ### SiLU -/

/-- **The defect of SiLU** `z s(z)`, `s(z) = 1/(1 + e^{-z})`, for `(1, 0, 1)` is
`z² s (1 - s)`. -/
theorem defect_silu (z : ℝ) :
    defect Dilation.silu 1 0 1 z = z ^ 2 * (sigmoid z * (1 - sigmoid z)) := by
  rw [defect, Dilation.silu, Dilation.deriv_swish, Dilation.swish]
  simp only [one_mul]
  ring

/-- `s (1 - s) = 1/(2 (1 + cosh z))` for `s = 1/(1 + e^{-z})`. -/
theorem sigmoid_mul_one_sub (z : ℝ) :
    sigmoid z * (1 - sigmoid z) = 1 / (2 * (1 + Real.cosh z)) := by
  rw [← sigmoid_neg, sigmoid_def, sigmoid_def, neg_neg, Real.cosh_eq]
  have h1 := Real.exp_pos z
  have h2 : Real.exp z * Real.exp (-z) = 1 := by rw [← Real.exp_add]; simp
  field_simp
  linear_combination (-1 : ℝ) * h2

/-- The first five terms of the series of `cosh`. -/
theorem cosh_ge_partial (z : ℝ) :
    1 + z ^ 2 / 2 + z ^ 4 / 24 + z ^ 6 / 720 + z ^ 8 / 40320 ≤ Real.cosh z := by
  have h := sum_le_hasSum (Finset.range 5)
    (fun n _ => div_nonneg (by rw [pow_mul]; positivity) (by positivity)) (Real.hasSum_cosh z)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num [Nat.factorial] at h
  linarith

/-- **The bound for the defect of SiLU**: `0 ≤ z² s (1 - s) ≤ 0.44`. (The maximum lies
between `0.439` and `0.44`: `Appendix.SiluMax.exists_max_defect_silu`.) -/
theorem defect_silu_mem (z : ℝ) :
    0 ≤ defect Dilation.silu 1 0 1 z ∧ defect Dilation.silu 1 0 1 z ≤ 11 / 25 := by
  rw [defect_silu, sigmoid_mul_one_sub]
  have hc := cosh_ge_partial z
  have hpos : 0 < 2 * (1 + Real.cosh z) := by have := Real.cosh_pos z; positivity
  refine ⟨by positivity, ?_⟩
  rw [mul_one_div, div_le_iff₀ hpos]
  set u := z ^ 2 with hu
  have hu0 : 0 ≤ u := sq_nonneg z
  have h4 : z ^ 4 = u ^ 2 := by rw [hu]; ring
  have h6 : z ^ 6 = u ^ 3 := by rw [hu]; ring
  have h8 : z ^ 8 = u ^ 4 := by rw [hu]; ring
  rw [h4, h6, h8] at hc
  have hpoly : 25 * u ≤ 22 * (2 + u / 2 + u ^ 2 / 24 + u ^ 3 / 720 + u ^ 4 / 40320) := by
    nlinarith [sq_nonneg (u - 23 / 4), mul_nonneg hu0 (sq_nonneg (u - 23 / 4)),
      sq_nonneg (u ^ 2 - 33), mul_nonneg (mul_nonneg hu0 hu0) (sq_nonneg (u - 23 / 4))]
  nlinarith

end Drift

end ConservationLaws
