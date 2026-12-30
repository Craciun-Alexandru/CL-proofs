/-
The defect of softplus.
Paper: Proposition `prop:drift`, second part (equation `eq:softplus`).

For `β > 0` let `σ_β(z) = β⁻¹ log(1 + e^{βz})` and `s = σ_β'(z) = 1/(1 + e^{-βz}) ∈ (0, 1)`. For the
triple `(p, q, r) = (1, 0, 1)` the defect is
`Δ(z) = z s - σ_β(z) = β⁻¹ (s log s + (1 - s) log(1 - s)) = -β⁻¹ H(s)`
with the binary entropy `H`, so `-(log 2)/β ≤ Δ(z) < 0`, with equality on the left at `z = 0`.
-/
import ConservationLaws.Drift.Shared
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Sigmoid

namespace ConservationLaws

namespace Drift

open Real

/-- **Softplus with sharpness `β`**: `σ_β(z) = β⁻¹ log(1 + e^{βz})`. -/
noncomputable def softplusβ (β z : ℝ) : ℝ := Real.log (1 + Real.exp (β * z)) / β

theorem hasDerivAt_softplusβ {β : ℝ} (hβ : β ≠ 0) (z : ℝ) :
    HasDerivAt (softplusβ β) (sigmoid (β * z)) z := by
  have h1 : HasDerivAt (fun z => β * z) β z := by simpa using (hasDerivAt_id z).const_mul β
  have h := ((h1.exp.const_add 1).log (by positivity)).div_const β
  refine h.congr_deriv ?_
  rw [sigmoid_def, Real.exp_neg]
  have := Real.exp_pos (β * z)
  field_simp
  ring

theorem deriv_softplusβ {β : ℝ} (hβ : β ≠ 0) (z : ℝ) :
    deriv (softplusβ β) z = sigmoid (β * z) :=
  (hasDerivAt_softplusβ hβ z).deriv

/-- **The defect of softplus** for the triple `(1, 0, 1)`:
`Δ(z) = β⁻¹ (s log s + (1 - s) log(1 - s))` with `s = 1/(1 + e^{-βz})`. -/
theorem defect_softplusβ {β : ℝ} (hβ : β ≠ 0) (z : ℝ) :
    defect (softplusβ β) 1 0 1 z
      = (sigmoid (β * z) * Real.log (sigmoid (β * z))
          + (1 - sigmoid (β * z)) * Real.log (1 - sigmoid (β * z))) / β := by
  set e := Real.exp (β * z) with he
  have he0 : 0 < e := Real.exp_pos _
  have hs : sigmoid (β * z) = e / (1 + e) := by
    rw [sigmoid_def, Real.exp_neg, ← he]
    field_simp
    ring
  have h1s : 1 - sigmoid (β * z) = (1 + e)⁻¹ := by
    rw [hs]
    field_simp
    ring
  have hlog : Real.log (sigmoid (β * z)) = β * z - Real.log (1 + e) := by
    rw [hs, Real.log_div he0.ne' (by positivity), he, Real.log_exp]
  have hlog1 : Real.log (1 - sigmoid (β * z)) = -Real.log (1 + e) := by
    rw [h1s, Real.log_inv]
  rw [defect, deriv_softplusβ hβ, hlog, hlog1, softplusβ, ← he]
  field_simp
  ring

/-- The defect of softplus is `-β⁻¹ H(s)`, `H` the binary entropy and `s = 1/(1 + e^{-βz})`. -/
theorem defect_softplusβ_eq_neg_binEntropy {β : ℝ} (hβ : β ≠ 0) (z : ℝ) :
    defect (softplusβ β) 1 0 1 z = -binEntropy (sigmoid (β * z)) / β := by
  rw [defect_softplusβ hβ, binEntropy, Real.log_inv, Real.log_inv]
  ring

/-- **Proposition `prop:drift`, the bound for softplus**: `-(log 2)/β ≤ Δ(z) < 0`. -/
theorem defect_softplusβ_mem {β : ℝ} (hβ : 0 < β) (z : ℝ) :
    -(Real.log 2 / β) ≤ defect (softplusβ β) 1 0 1 z ∧ defect (softplusβ β) 1 0 1 z < 0 := by
  rw [defect_softplusβ_eq_neg_binEntropy hβ.ne']
  have hpos := binEntropy_pos (sigmoid_pos (β * z)) (sigmoid_lt_one (β * z))
  have hle : binEntropy (sigmoid (β * z)) ≤ Real.log 2 := binEntropy_le_log_two
  refine ⟨?_, ?_⟩
  · rw [neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_right hle hβ.le
  · rw [neg_div, neg_neg_iff_pos]
    exact div_pos hpos hβ

/-- **Proposition `prop:drift`, the bound for softplus**: `|Δ(z)| ≤ (log 2)/β`. -/
theorem abs_defect_softplusβ_le {β : ℝ} (hβ : 0 < β) (z : ℝ) :
    |defect (softplusβ β) 1 0 1 z| ≤ Real.log 2 / β := by
  obtain ⟨h1, h2⟩ := defect_softplusβ_mem hβ z
  rw [abs_of_neg h2]
  linarith

/-- The bound is attained at `z = 0`: `Δ(0) = -(log 2)/β`. -/
theorem defect_softplusβ_zero {β : ℝ} (hβ : β ≠ 0) :
    defect (softplusβ β) 1 0 1 0 = -(Real.log 2 / β) := by
  rw [defect_softplusβ_eq_neg_binEntropy hβ, mul_zero, sigmoid_zero, binEntropy_two_inv,
    neg_div]

end Drift

end ConservationLaws
