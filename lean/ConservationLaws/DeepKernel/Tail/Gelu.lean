/-
**GELU has a regular tail, given Lemma `app-s-lem:mills`** (Corollary `app-s-cor:list`,
proof, paragraph "GELU", sections/appendix/c-no-laws.tex).

With `φ = Φ'`, `R = (1 - Φ)/φ` (the Mills ratio, `Tail/Mills.lean`) and `𝔢(z) = e^{-z²/2}`:
`z Φ(z) = z - z R(z) φ(z)` and `(z Φ)' = 1 + (z - R(z)) φ(z)`, so (T1) holds with `A = 1`,
`B = 0`, `p = 2`, `κ = 1/2`, `a_1 = -zR/√(2π)`, `b_1 = (z - R)/√(2π)`, `a_n = b_n = 0` for
`n ≥ 2` (exactly for `N ≥ 1`; for `N = 0` the remainder `a_1 𝔢` is `O(𝔢^{1/2})` because
`0 < zR ≤ 1`, and `b_1 𝔢 = O(𝔢^{1/2})` because `z 𝔢(z) ≤ e^{-z²/4}`).

(T3) uses only `0 < R(z) ≤ 1/z` (`millsR_pos`, `millsR_le`): dividing
`-α zR + (γ₁ z + γ₀)(z - R) = 0` by `z²` and letting `z → ∞` gives `γ₁ = 0`, then dividing by
`z` gives `γ₀ = 0`, then `α zR = 0` gives `α = 0`. (The paper uses the expansion
`R = z^{-1} - z^{-3} + O(z^{-5})`; the two-sided bound suffices.)

(T2): all derivatives of `a_1`, `b_1` lie in `ℝ[z, R]` (`R' = zR - 1`), so the algebra `𝒞` is
contained in `ℝ[x, R(C_1 x + D_1), …, R(C_S x + D_S)]` (`tailAlgebra_gelu_le`). The moderation
of this algebra is Lemma `app-s-lem:mills`, whose proof in the paper uses Laplace transforms,
convolution of entire functions and Watson's lemma; here it enters as the named hypothesis
`MillsModerate` (in the weak form "power-tame" that (T2) needs; the paper's lemma says more:
`c(x) ~ c_* x^i`), which is proved in `Tail/MillsModerate.lean` (`millsModerate_holds`,
`hasRegularTail_gelu_holds`).
-/
import ConservationLaws.DeepKernel.Tail.Mills

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace DeepKernel

open Filter Asymptotics Set
open scoped Topology ContDiff
open ConservationLaws.Dilation (normPDF normCDF gelu normPDF_eq analyticOnNhd_gelu deriv_gelu)

/-- **Lemma `app-s-lem:mills`, as needed for (T2)** (named hypothesis; proved as
`millsModerate_holds` in `Tail/MillsModerate.lean`): for
`C_ν > 0`, `D_ν ∈ ℝ`, every element of `ℝ[x, R(C_1 x + D_1), …, R(C_S x + D_S)]` vanishes near
`+∞` or is bounded above and below by powers of `x` there. The paper proves the stronger
statement that every nonzero element is asymptotic to `c_* x^i`, `c_* ≠ 0`, `i ∈ ℤ`. -/
def MillsModerate : Prop :=
  ∀ (S : ℕ) (C D : Fin S → ℝ), (∀ ν, 0 < C ν) → Moderate (millsAlgebra C D)

/-- `a_1 = -zR/√(2π)`. -/
noncomputable def geluA1 (z : ℝ) : ℝ := -(z * millsR z) / Real.sqrt (2 * Real.pi)

/-- `b_1 = (z - R)/√(2π)`. -/
noncomputable def geluB1 (z : ℝ) : ℝ := (z - millsR z) / Real.sqrt (2 * Real.pi)

/-- The coefficients `a_n` of GELU: `a_1`, and `0` for `n ≠ 1`. -/
noncomputable def geluA (n : ℕ) : ℝ → ℝ := if n = 1 then geluA1 else 0

/-- The coefficients `b_n` of GELU: `b_1`, and `0` for `n ≠ 1`. -/
noncomputable def geluB (n : ℕ) : ℝ → ℝ := if n = 1 then geluB1 else 0

theorem sqrt_two_pi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)

theorem normPDF_eq_exp (z : ℝ) :
    normPDF z = Real.exp (-(1 / 2) * z ^ 2) / Real.sqrt (2 * Real.pi) := by
  rw [show -(1 / 2) * z ^ 2 = -(z ^ 2 / 2) by ring]
  rfl

/-- `z Φ(z) = z + a_1(z) 𝔢(z)`. -/
theorem gelu_eq_tail (z : ℝ) : gelu z = z + geluA1 z * Real.exp (-(1 / 2) * z ^ 2) := by
  have h2 : geluA1 z * Real.exp (-(1 / 2) * z ^ 2) = -z * (normPDF z * millsR z) := by
    rw [normPDF_eq_exp, geluA1]; ring
  rw [gelu, h2, normPDF_mul_millsR]
  ring

/-- `(z Φ)'(z) = 1 + b_1(z) 𝔢(z)`. -/
theorem deriv_gelu_eq_tail (z : ℝ) :
    deriv gelu z = 1 + geluB1 z * Real.exp (-(1 / 2) * z ^ 2) := by
  have h2 : geluB1 z * Real.exp (-(1 / 2) * z ^ 2) = z * normPDF z - normPDF z * millsR z := by
    rw [normPDF_eq_exp, geluB1]; ring
  rw [deriv_gelu, h2, normPDF_mul_millsR]
  ring

theorem sum_geluA {N : ℕ} (hN : 1 ≤ N) (f : ℕ → ℝ → ℝ) (hf : ∀ n, n ≠ 1 → f n = 0) (g : ℝ)
    (z : ℝ) : ∑ n ∈ Finset.Icc 1 N, f n z * g ^ n = f 1 z * g := by
  rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩)
    fun n _ hn => by rw [hf n hn]; simp, pow_one]

theorem exp_quarter_eq (N : ℕ) (hN : N = 0) (z : ℝ) :
    Real.exp (-((N : ℝ) + 1 / 2) * (1 / 2) * z ^ 2) = Real.exp (-(1 / 4) * z ^ 2) := by
  subst hN; congr 1; push_cast; ring

/-- `z e^{-z²/2} ≤ e^{-z²/4}` (from `z ≤ 1 + z²/4 ≤ e^{z²/4}`). -/
theorem mul_exp_half_le (z : ℝ) :
    z * Real.exp (-(1 / 2) * z ^ 2) ≤ Real.exp (-(1 / 4) * z ^ 2) := by
  have h1 : z ≤ Real.exp (z ^ 2 / 4) := by
    have := Real.add_one_le_exp (z ^ 2 / 4)
    nlinarith [sq_nonneg (z - 2)]
  calc z * Real.exp (-(1 / 2) * z ^ 2) ≤ Real.exp (z ^ 2 / 4) * Real.exp (-(1 / 2) * z ^ 2) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = Real.exp (-(1 / 4) * z ^ 2) := by rw [← Real.exp_add]; congr 1; ring

theorem exp_half_le_quarter (z : ℝ) :
    Real.exp (-(1 / 2) * z ^ 2) ≤ Real.exp (-(1 / 4) * z ^ 2) :=
  Real.exp_le_exp.mpr (by nlinarith [sq_nonneg z])

theorem abs_geluA1_le {z : ℝ} (hz : 0 < z) : |geluA1 z| ≤ 1 / Real.sqrt (2 * Real.pi) := by
  have hR := millsR_le hz
  have hR0 := millsR_pos z
  have hzR : z * millsR z ≤ 1 := by
    rw [le_div_iff₀ hz] at hR; linarith
  rw [geluA1, abs_div, abs_neg, abs_of_pos sqrt_two_pi_pos, abs_of_pos (mul_pos hz hR0)]
  exact div_le_div_of_nonneg_right hzR sqrt_two_pi_pos.le

theorem abs_geluB1_le {z : ℝ} (hz : 1 ≤ z) : |geluB1 z| ≤ z / Real.sqrt (2 * Real.pi) := by
  have hz0 : 0 < z := by linarith
  have hR := millsR_le hz0
  have hR0 := millsR_pos z
  have h1z : 1 / z ≤ z := by rw [div_le_iff₀ hz0]; nlinarith
  rw [geluB1, abs_div, abs_of_pos sqrt_two_pi_pos, abs_of_nonneg (by linarith)]
  exact div_le_div_of_nonneg_right (by linarith) sqrt_two_pi_pos.le

/-- **The core of (T3) for GELU**: `-α zR + (γ₁ z + γ₀)(z - R) = 0` near `+∞` forces
`α = γ₁ = γ₀ = 0`. -/
theorem gelu_nonres_core {α γ₁ γ₀ : ℝ}
    (h : ∀ᶠ z in atTop, -α * (z * millsR z) + (γ₁ * z + γ₀) * (z - millsR z) = 0) :
    α = 0 ∧ γ₁ = 0 ∧ γ₀ = 0 := by
  have hR := tendsto_millsR
  have hinv : Tendsto (fun z : ℝ => z⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hRz : Tendsto (fun z => millsR z * z⁻¹) atTop (𝓝 0) := by simpa using hR.mul hinv
  have hγ₁ : γ₁ = 0 := by
    have hf : Tendsto (fun z => -α * (millsR z * z⁻¹) + (γ₁ + γ₀ * z⁻¹) *
        (1 - millsR z * z⁻¹)) atTop (𝓝 (-α * 0 + (γ₁ + γ₀ * 0) * (1 - 0))) :=
      (hRz.const_mul _).add ((tendsto_const_nhds.add (hinv.const_mul _)).mul
        (tendsto_const_nhds.sub hRz))
    simp only [mul_zero, add_zero, sub_zero, mul_one, zero_add] at hf
    refine tendsto_nhds_unique hf (tendsto_const_nhds.congr' ?_)
    filter_upwards [h, eventually_gt_atTop 0] with z hz hz0
    have : -α * (millsR z * z⁻¹) + (γ₁ + γ₀ * z⁻¹) * (1 - millsR z * z⁻¹) =
        (-α * (z * millsR z) + (γ₁ * z + γ₀) * (z - millsR z)) / z ^ 2 := by
      field_simp
    rw [this, hz, zero_div]
  subst hγ₁
  have hγ₀ : γ₀ = 0 := by
    have hf : Tendsto (fun z => -α * millsR z + γ₀ * (1 - millsR z * z⁻¹)) atTop
        (𝓝 (-α * 0 + γ₀ * (1 - 0))) :=
      (hR.const_mul _).add ((tendsto_const_nhds.sub hRz).const_mul _)
    simp only [mul_zero, sub_zero, mul_one, zero_add] at hf
    refine tendsto_nhds_unique hf (tendsto_const_nhds.congr' ?_)
    filter_upwards [h, eventually_gt_atTop 0] with z hz hz0
    have : -α * millsR z + γ₀ * (1 - millsR z * z⁻¹) =
        (-α * (z * millsR z) + (0 * z + γ₀) * (z - millsR z)) / z := by
      field_simp; ring
    rw [this, hz, zero_div]
  subst hγ₀
  obtain ⟨z, hz, hz0⟩ := (h.and (eventually_gt_atTop 0)).exists
  have hzR : z * millsR z ≠ 0 := (mul_pos hz0 (millsR_pos z)).ne'
  refine ⟨?_, rfl, rfl⟩
  have : -α * (z * millsR z) = 0 := by linear_combination hz
  rcases mul_eq_zero.mp this with h | h
  · linarith
  · exact absurd h hzR

theorem geluA1_mem : geluA1 ∈ millsPolyAlg := by
  have e : geluA1 = algebraMap ℝ (ℝ → ℝ) (-(1 / Real.sqrt (2 * Real.pi))) *
      ((fun x : ℝ => x) * millsR) := by
    funext z; simp [geluA1]; ring
  rw [e]
  exact mul_mem (Subalgebra.algebraMap_mem _ _) (mul_mem id_mem_millsPolyAlg millsR_mem_millsPolyAlg)

theorem geluB1_mem : geluB1 ∈ millsPolyAlg := by
  have e : geluB1 = algebraMap ℝ (ℝ → ℝ) (1 / Real.sqrt (2 * Real.pi)) *
      ((fun x : ℝ => x) - millsR) := by
    funext z; simp [geluB1]; ring
  rw [e]
  exact mul_mem (Subalgebra.algebraMap_mem _ _) (sub_mem id_mem_millsPolyAlg millsR_mem_millsPolyAlg)

theorem geluA_mem (n : ℕ) : geluA n ∈ millsPolyAlg := by
  unfold geluA; split_ifs
  · exact geluA1_mem
  · exact zero_mem _

theorem geluB_mem (n : ℕ) : geluB n ∈ millsPolyAlg := by
  unfold geluB; split_ifs
  · exact geluB1_mem
  · exact zero_mem _

/-- **(T2) for GELU, reduced to Lemma `app-s-lem:mills`**: the algebra `𝒞` of GELU is contained
in `ℝ[x, R(C_1 x + D_1), …, R(C_S x + D_S)]`. -/
theorem tailAlgebra_gelu_le {S : ℕ} (C D : Fin S → ℝ) :
    tailAlgebra geluA geluB C D ≤ millsAlgebra C D :=
  tailAlgebra_le (Algebra.subset_adjoin (mem_insert _ _))
    (fun n _ i ν => comp_affine_mem_millsAlgebra C D ν
      (iteratedDeriv_mem_millsPolyAlg (geluA_mem n) i))
    (fun n _ i ν => comp_affine_mem_millsAlgebra C D ν
      (iteratedDeriv_mem_millsPolyAlg (geluB_mem n) i))

theorem contDiff_geluA1 : ContDiff ℝ ∞ geluA1 := by
  unfold geluA1
  exact ((contDiff_id.mul contDiff_millsR).neg).div_const _

theorem contDiff_geluB1 : ContDiff ℝ ∞ geluB1 := by
  unfold geluB1
  exact (contDiff_id.sub contDiff_millsR).div_const _

/-- **GELU has a regular tail, given Lemma `app-s-lem:mills`** (`MillsModerate`): `A = 1`,
`B = 0`, `κ = 1/2`, `p = 2`, `a_1 = -zR/√(2π)`, `b_1 = (z - R)/√(2π)`, `a_n = b_n = 0` for
`n ≥ 2` (Corollary `app-s-cor:list`). -/
theorem tailHyp_gelu (hM : MillsModerate) : TailHyp gelu 1 0 (1 / 2) 2 geluA geluB where
  contDiff := analyticOnNhd_gelu.contDiff
  A_ne := one_ne_zero
  κ_pos := by norm_num
  p_mem := Or.inr rfl
  smooth := ⟨0, fun n _ => by
    unfold geluA geluB
    split_ifs
    · exact ⟨contDiff_geluA1.contDiffOn, contDiff_geluB1.contDiffOn⟩
    · exact ⟨contDiff_const.contDiffOn, contDiff_const.contDiffOn⟩⟩
  expand N := by
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN
      refine IsBigO.of_bound (1 / Real.sqrt (2 * Real.pi)) ?_
      filter_upwards [eventually_gt_atTop 0] with z hz
      rw [exp_quarter_eq 0 rfl]
      simp only [Finset.Icc_eq_empty_of_lt one_pos, Finset.sum_empty, add_zero, one_mul,
        gelu_eq_tail, add_sub_cancel_left, Real.norm_eq_abs, abs_mul,
        abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (abs_geluA1_le hz) (exp_half_le_quarter z) (Real.exp_pos _).le
        (by positivity)
    · refine IsBigO.of_bound 1 (Eventually.of_forall fun z => ?_)
      rw [sum_geluA hN geluA (fun n hn => by simp [geluA, hn]) _ z]
      simp only [geluA, ↓reduceIte, gelu_eq_tail, one_mul, add_zero, sub_self, norm_zero]
      positivity
  expand_deriv N := by
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN
      refine IsBigO.of_bound (1 / Real.sqrt (2 * Real.pi)) ?_
      filter_upwards [eventually_ge_atTop 1] with z hz
      rw [exp_quarter_eq 0 rfl]
      simp only [Finset.Icc_eq_empty_of_lt one_pos, Finset.sum_empty, add_zero,
        deriv_gelu_eq_tail, add_sub_cancel_left, Real.norm_eq_abs, abs_mul,
        abs_of_pos (Real.exp_pos _)]
      calc |geluB1 z| * Real.exp (-(1 / 2) * z ^ 2)
          ≤ z / Real.sqrt (2 * Real.pi) * Real.exp (-(1 / 2) * z ^ 2) :=
            mul_le_mul_of_nonneg_right (abs_geluB1_le hz) (Real.exp_pos _).le
        _ = 1 / Real.sqrt (2 * Real.pi) * (z * Real.exp (-(1 / 2) * z ^ 2)) := by ring
        _ ≤ 1 / Real.sqrt (2 * Real.pi) * Real.exp (-(1 / 4) * z ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_exp_half_le z)
              (div_pos one_pos sqrt_two_pi_pos).le
    · refine IsBigO.of_bound 1 (Eventually.of_forall fun z => ?_)
      rw [sum_geluA hN geluB (fun n hn => by simp [geluB, hn]) _ z]
      simp only [geluB, ↓reduceIte, deriv_gelu_eq_tail, sub_self, norm_zero]
      positivity
  moderate S C D hC := Moderate.mono (tailAlgebra_gelu_le C D) (hM S C D hC)
  nonres α γ₁ γ₀ h := by
    refine gelu_nonres_core ((h 1 le_rfl).mono fun z hz => ?_)
    simp only [geluA, geluB, ↓reduceIte, geluA1, geluB1] at hz
    have hc := sqrt_two_pi_pos.ne'
    field_simp at hz
    linear_combination hz

/-- **GELU has a regular tail, given Lemma `app-s-lem:mills`** (Corollary `app-s-cor:list`). -/
theorem hasRegularTail_gelu (hM : MillsModerate) : HasRegularTail gelu :=
  ⟨_, _, _, _, _, _, tailHyp_gelu hM⟩

end DeepKernel

end ConservationLaws
