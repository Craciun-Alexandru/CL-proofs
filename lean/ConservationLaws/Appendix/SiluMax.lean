/-
The maximum of the defect of SiLU.
Paper: the remark after the proof of Proposition `prop:drift` (`arch-sec:shared`).

For the triple `(1, 0, 1)` the defect of SiLU `σ(z) = z ς(z)`, `ς(z) = 1/(1 + e^{-z})`, is
`Δ(z) = z² ς(z) (1 - ς(z))` (`Drift.defect_silu`). It has a maximum, and the maximum lies in
`[0.439, 0.44]`: the value at `z = 2.4` is at least `0.439`, and `Δ ≤ 0.44` everywhere
(`Drift.defect_silu_mem`).
-/
import ConservationLaws.Drift.Defects

namespace ConservationLaws

namespace Appendix

namespace SiluMax

open Real Finset

/-- Bounds for `exp (3/5)` from the first seven terms of its series. -/
theorem exp_three_fifths_mem :
    (1822106 / 1000000 : ℝ) ≤ Real.exp (3 / 5) ∧ Real.exp (3 / 5) ≤ 182212 / 100000 := by
  have h := Real.exp_bound (x := 3 / 5) (by rw [abs_of_pos (by norm_num)]; norm_num)
    (n := 7) (by norm_num)
  rw [abs_le] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num [abs_of_pos] at h
  constructor <;> linarith [h.1, h.2]

/-- `cosh (12/5) ≤ 5.5603`. -/
theorem cosh_twelve_fifths_le : Real.cosh (12 / 5) ≤ 55603 / 10000 := by
  obtain ⟨hlo, hhi⟩ := exp_three_fifths_mem
  have he : Real.exp (12 / 5) = Real.exp (3 / 5) ^ 4 := by
    rw [← Real.exp_natCast_mul]; norm_num
  have hb_lo : (1822106 / 1000000 : ℝ) ^ 4 ≤ Real.exp (12 / 5) := by
    rw [he]; exact pow_le_pow_left₀ (by norm_num) hlo 4
  have hb_hi : Real.exp (12 / 5) ≤ (182212 / 100000 : ℝ) ^ 4 := by
    rw [he]; exact pow_le_pow_left₀ (by positivity) hhi 4
  have hpos : 0 < Real.exp (12 / 5) := Real.exp_pos _
  have hinv : Real.exp (-(12 / 5)) ≤ 1 / (1822106 / 1000000 : ℝ) ^ 4 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) hb_lo
  rw [Real.cosh_eq]
  have : (182212 / 100000 : ℝ) ^ 4 + 1 / (1822106 / 1000000 : ℝ) ^ 4 ≤ 2 * (55603 / 10000) := by
    norm_num
  linarith

/-- The defect of SiLU as `z² / (2 (1 + cosh z))`. -/
theorem defect_silu_eq (z : ℝ) :
    Drift.defect Dilation.silu 1 0 1 z = z ^ 2 / (2 * (1 + Real.cosh z)) := by
  rw [Drift.defect_silu, Drift.sigmoid_mul_one_sub, mul_one_div]

/-- The defect of SiLU at `z = 2.4` is at least `0.439`. -/
theorem defect_silu_twelve_fifths : 439 / 1000 ≤ Drift.defect Dilation.silu 1 0 1 (12 / 5) := by
  rw [defect_silu_eq, le_div_iff₀ (by have := Real.cosh_pos (12 / 5 : ℝ); positivity)]
  have := cosh_twelve_fifths_le
  nlinarith

/-- For `|z| ≥ 10` the defect of SiLU is at most `0.12`. -/
theorem defect_silu_le_of_large {z : ℝ} (hz : 100 ≤ z ^ 2) :
    Drift.defect Dilation.silu 1 0 1 z ≤ 12 / 100 := by
  rw [defect_silu_eq, div_le_iff₀ (by have := Real.cosh_pos z; positivity)]
  have hc := Drift.cosh_ge_partial z
  have h4 : z ^ 4 = (z ^ 2) ^ 2 := by ring
  have h6 : 0 ≤ z ^ 6 := by positivity
  have h8 : 0 ≤ z ^ 8 := by positivity
  rw [h4] at hc
  nlinarith

theorem continuous_defect_silu : Continuous (Drift.defect Dilation.silu 1 0 1) := by
  have : Drift.defect Dilation.silu 1 0 1 = fun z => z ^ 2 / (2 * (1 + Real.cosh z)) :=
    funext defect_silu_eq
  rw [this]
  exact (continuous_pow 2).div (continuous_const.mul (continuous_const.add Real.continuous_cosh))
    fun z => (by have := Real.cosh_pos z; linarith : (0 : ℝ) < 2 * (1 + Real.cosh z)).ne'

/-- **The maximum of the defect of SiLU** (the remark after the proof of Proposition
`prop:drift`). For the triple `(1, 0, 1)`, the defect `Δ(z) = z² ς(z) (1 - ς(z))` of SiLU has a
maximum, and its value lies in `[0.439, 0.44]`. -/
theorem exists_max_defect_silu :
    ∃ z₀ : ℝ, (∀ z, Drift.defect Dilation.silu 1 0 1 z ≤ Drift.defect Dilation.silu 1 0 1 z₀) ∧
      439 / 1000 ≤ Drift.defect Dilation.silu 1 0 1 z₀ ∧
      Drift.defect Dilation.silu 1 0 1 z₀ ≤ 11 / 25 := by
  set Δ := Drift.defect Dilation.silu 1 0 1
  obtain ⟨z₀, hz₀, hmax⟩ := (isCompact_Icc (a := (-10 : ℝ)) (b := 10)).exists_isMaxOn
    ⟨12 / 5, by norm_num, by norm_num⟩ continuous_defect_silu.continuousOn
  have h24 : Δ (12 / 5) ≤ Δ z₀ := hmax ⟨by norm_num, by norm_num⟩
  have hlo : 439 / 1000 ≤ Δ z₀ := defect_silu_twelve_fifths.trans h24
  refine ⟨z₀, fun z => ?_, hlo, (Drift.defect_silu_mem z₀).2⟩
  by_cases hz : z ∈ Set.Icc (-10 : ℝ) 10
  · exact hmax hz
  · have h100 : 100 ≤ z ^ 2 := by
      simp only [Set.mem_Icc, not_and_or, not_le] at hz
      rcases hz with hz | hz <;> nlinarith
    linarith [defect_silu_le_of_large h100]

end SiluMax

end Appendix

end ConservationLaws
