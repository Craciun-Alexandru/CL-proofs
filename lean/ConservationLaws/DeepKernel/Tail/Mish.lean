/-
**Mish has a regular tail** (Corollary `app-s-cor:list`, proof: "with `E = e^{-z}`,
`tanh(log(1+e^z)) = 1 - 2E²/(1+2E+2E²)`, so `σ(z) = z - 2z e^{-2z} + 4z e^{-3z} - ⋯`").

With `E = e^{-z}` and `D(E) = 1 + 2E + 2E²`, `mish z = z (1+2E)/D(E)` (`Dilation.mish_eq`).
The coefficients `m_n` of `(1+2E)/D(E) = ∑ m_n E^n` satisfy `m_0 = 1`, `m_1 = 0`,
`m_{n+2} = -2 m_{n+1} - 2 m_n` (`mishSeq`), and the finite identity
`D(E) ∑_{n ≤ N+1} m_n E^n = 1 + 2E + (2m_{N+1} + 2m_N) E^{N+2} + 2 m_{N+1} E^{N+3}` gives the
exact remainder, of the form of `polyExp_expansions`.

Data: `A = 1`, `B = 0`, `κ = 1`, `p = 1`, `a_n = m_n z`, `b_n = m_n (1 - n z)`; (T3) from
`m_2 = -2`, `m_3 = 4`.

About the radius of convergence (point raised in the task): the roots of `D` are
`E = (-1 ± i)/2`, `|E| = 1/√2`, so the series `∑ m_n E^n` converges only for
`z > log √2`, and `|m_n|` grows like `(√2)^n`; this agrees with the corollary's hypothesis
`|P_n(z)| ≤ C^n (1+|z|)^C` "for large `z`". The formalization never uses the infinite series:
for each `N` the remainder is the exact rational function above, which is bounded as `E → 0`.
-/
import ConservationLaws.DeepKernel.Tail.Swish
import ConservationLaws.Dilation.Mish

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace DeepKernel

open Filter Asymptotics Set Polynomial Finset
open ConservationLaws.Dilation (mish mish_eq analyticOnNhd_mish)

/-- The coefficients of `(1+2E)/(1+2E+2E²) = ∑ m_n E^n`. -/
noncomputable def mishSeq : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | n + 2 => -2 * mishSeq (n + 1) - 2 * mishSeq n

/-- The coefficients `a_n = m_n z` of Mish. -/
noncomputable def mishCoeff (n : ℕ) : ℝ[X] := Polynomial.C (mishSeq n) * X

/-- The finite power-series identity for `(1+2E)/(1+2E+2E²)`. -/
theorem mish_geom (E : ℝ) (N : ℕ) :
    (1 + 2 * E + 2 * E ^ 2) * ∑ n ∈ range (N + 2), mishSeq n * E ^ n =
      1 + 2 * E + E ^ (N + 2) * (2 * mishSeq (N + 1) + 2 * mishSeq N) +
        2 * mishSeq (N + 1) * E ^ (N + 3) := by
  induction N with
  | zero => simp [sum_range_succ, mishSeq]; ring
  | succ N ih =>
    rw [sum_range_succ, mul_add, ih, show N + 1 + 2 = N + 3 by ring,
      show N + 1 + 1 = N + 2 by ring, show N + 1 + 3 = N + 4 by ring]
    simp only [mishSeq]
    ring

/-- The remainder function for `N + 1`. -/
noncomputable def mishRem (N : ℕ) (e : ℝ) : ℝ :=
  -((2 * mishSeq (N + 1) + 2 * mishSeq N) + 2 * mishSeq (N + 1) * e) / (1 + 2 * e + 2 * e ^ 2)

theorem analyticAt_mishRem (N : ℕ) : AnalyticAt ℝ (mishRem N) 0 := by
  unfold mishRem
  fun_prop (disch := norm_num)

theorem mish_rep_zero (z : ℝ) :
    mish z = 1 * z + 0 + ∑ n ∈ Icc 1 0, (mishCoeff n).eval z * Real.exp (-1 * z) ^ n +
      Real.exp (-1 * z) ^ (0 + 1) * ((fun _ : ℝ => (0 : ℝ)) (Real.exp (-1 * z)) +
        z * (fun e : ℝ => -2 * e / (1 + 2 * e + 2 * e ^ 2)) (Real.exp (-1 * z))) := by
  have hE := (Real.exp_pos (-1 * z)).le
  have hD : 0 < 1 + 2 * Real.exp (-1 * z) + 2 * Real.exp (-1 * z) ^ 2 := by positivity
  rw [mish_eq, neg_one_mul]
  simp only [Finset.Icc_eq_empty_of_lt one_pos, sum_empty]
  field_simp
  ring

theorem mish_rep_succ (N : ℕ) (z : ℝ) :
    mish z = 1 * z + 0 + ∑ n ∈ Icc 1 (N + 1), (mishCoeff n).eval z * Real.exp (-1 * z) ^ n +
      Real.exp (-1 * z) ^ (N + 1 + 1) * ((fun _ : ℝ => (0 : ℝ)) (Real.exp (-1 * z)) +
        z * mishRem N (Real.exp (-1 * z))) := by
  set E := Real.exp (-1 * z) with hE_def
  have hE := (Real.exp_pos (-1 * z)).le
  have hD : 0 < 1 + 2 * E + 2 * E ^ 2 := by positivity
  have hg := mish_geom E N
  rw [sum_range_succ', show N + 2 = N + 1 + 1 by ring] at hg
  rw [mish_eq, ← neg_one_mul, ← hE_def, sum_Icc_one_eq_sum_range]
  simp only [mishCoeff, eval_mul, eval_C, eval_X, mishRem]
  have e : ∑ i ∈ range (N + 1), mishSeq (i + 1) * z * E ^ (i + 1) =
      z * ∑ i ∈ range (N + 1), mishSeq (i + 1) * E ^ (i + 1) := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [e]
  simp only [pow_zero, mul_one, mishSeq] at hg
  field_simp
  linear_combination -z * hg

theorem mishCoeff_two : mishCoeff 2 ≠ 0 := by
  simp [mishCoeff, mishSeq]

theorem mishCoeff_three : mishCoeff 3 ≠ 0 := by
  simp [mishCoeff, mishSeq]

/-- The expansions (T1) of Mish and of its derivative, with remainders `O(z E^{N+1})`. -/
theorem mish_expansions (N : ℕ) :
    (fun z => mish z - (1 * z + 0 +
        ∑ n ∈ Finset.Icc 1 N, (mishCoeff n).eval z * Real.exp (-1 * z) ^ n)) =O[atTop]
      (fun z => z ^ 1 * Real.exp (-1 * z) ^ (N + 1)) ∧
    (fun z => deriv mish z - (1 +
        ∑ n ∈ Finset.Icc 1 N, (expTailDeriv 1 mishCoeff n).eval z * Real.exp (-1 * z) ^ n))
      =O[atTop] (fun z => z ^ 1 * Real.exp (-1 * z) ^ (N + 1)) := by
  cases N with
  | zero =>
    exact polyExp_expansions (σ := mish) (A := 1) (B := 0) one_pos mishCoeff 0
      (h₀ := fun _ => 0) (h₁ := fun e : ℝ => -2 * e / (1 + 2 * e + 2 * e ^ 2))
      analyticAt_const (by fun_prop (disch := norm_num)) 0 fun z _ => mish_rep_zero z
  | succ N =>
    exact polyExp_expansions (σ := mish) (A := 1) (B := 0) one_pos mishCoeff (N + 1)
      (h₀ := fun _ => 0) (h₁ := mishRem N) analyticAt_const (analyticAt_mishRem N) 0
      fun z _ => mish_rep_succ N z

/-- **Mish has a regular tail**: `A = 1`, `B = 0`, `κ = 1`, `p = 1`, `a_n = m_n z`,
`b_n = m_n (1 - n z)` (Corollary `app-s-cor:list`). -/
theorem tailHyp_mish :
    TailHyp mish 1 0 1 1 (fun n z => (mishCoeff n).eval z)
      (fun n z => (expTailDeriv 1 mishCoeff n).eval z) :=
  tailHyp_of_polyExp mishCoeff analyticOnNhd_mish.contDiff one_ne_zero one_pos
    (fun N => ⟨1, (mish_expansions N).1⟩) (fun N => ⟨1, (mish_expansions N).2⟩)
    ⟨2, 3, by norm_num, by norm_num, by norm_num, mishCoeff_two, mishCoeff_three⟩

/-- **Mish has a regular tail** (Corollary `app-s-cor:list`). -/
theorem hasRegularTail_mish : HasRegularTail mish :=
  ⟨_, _, _, _, _, _, tailHyp_mish⟩

end DeepKernel

end ConservationLaws
