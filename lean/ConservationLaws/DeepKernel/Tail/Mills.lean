/-
**The Mills ratio** `R(z) = Φ(-z)/φ(z) = (1 - Φ(z))/φ(z)` of the standard normal law (proof of
Corollary `app-s-cor:list`, paragraph "GELU", sections/appendix/c-no-laws.tex).

Facts proved here (all used for GELU in `Tail/Gelu.lean`):
* `integral_normPDF`: `∫ φ = 1`; `tendsto_normCDF_atTop`: `Φ(z) → 1`.
* `millsR_pos`: `R > 0`; `millsR_le`: `R(z) ≤ 1/z` for `z > 0` (the paper's `R(z) < 1/z`);
  `tendsto_millsR`: `R(z) → 0`.
* `hasDerivAt_millsR`: `R' = zR - 1`; `contDiff_millsR`.
* `deriv_mem_millsPolyAlg`: the algebra `ℝ[z, R]` is closed under differentiation, so all
  derivatives of `a_1 = -zR/√(2π)` and `b_1 = (z - R)/√(2π)` lie in `ℝ[z, R]`, and after the
  substitution `z = Cx + D` in `ℝ[x, R(Cx + D)]` (`comp_affine_mem_millsAlgebra`).

The paper writes `R = Φ(-z)/φ(z)`; here `1 - Φ(z)` is used, which is the same function by the
symmetry of `φ` (not needed, so not proved).
-/
import ConservationLaws.DeepKernel.Tail.PolyExp
import ConservationLaws.Dilation.Gelu
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Set

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace DeepKernel

open Filter Asymptotics Set MeasureTheory
open scoped Topology ContDiff
open ConservationLaws.Dilation (normPDF normCDF normPDF_eq continuous_normPDF integrable_normPDF
  hasDerivAt_normCDF analyticOnNhd_normCDF)

/-- **The Mills ratio** `R(z) = (1 - Φ(z))/φ(z)`. -/
noncomputable def millsR (z : ℝ) : ℝ := (1 - normCDF z) / normPDF z

theorem normPDF_pos (z : ℝ) : 0 < normPDF z := by
  unfold normPDF
  have : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  positivity

theorem contDiff_normPDF : ContDiff ℝ ∞ normPDF := by
  unfold normPDF
  fun_prop

theorem hasDerivAt_normPDF (z : ℝ) : HasDerivAt normPDF (-z * normPDF z) z := by
  have h := (((hasDerivAt_pow 2 z).div_const 2).neg.exp).div_const
    (Real.sqrt (2 * Real.pi))
  unfold normPDF
  convert h using 1
  simp only [Nat.cast_ofNat, Pi.neg_apply]
  ring

/-- `∫ φ = 1`. -/
theorem integral_normPDF : ∫ z, normPDF z = 1 := by
  have e : (fun z => normPDF z) = fun z => (Real.sqrt (2 * Real.pi))⁻¹ *
      Real.exp (-(1 / 2) * z ^ 2) := by
    funext z; rw [normPDF_eq]; ring_nf
  rw [e, integral_const_mul, integral_gaussian, show Real.pi / (1 / 2) = 2 * Real.pi by ring]
  exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne'

/-- `Φ(z) → 1` as `z → +∞`. -/
theorem tendsto_normCDF_atTop : Tendsto normCDF atTop (𝓝 1) := by
  have h := tendsto_setIntegral_of_monotone (μ := volume) (f := normPDF)
    (s := fun z : ℝ => Iic z) (fun _ => measurableSet_Iic)
    (fun _ _ hab => Iic_subset_Iic.mpr hab) (by rw [iUnion_Iic]; exact integrable_normPDF.integrableOn)
  rw [iUnion_Iic, Measure.restrict_univ, integral_normPDF] at h
  exact h

theorem strictMono_normCDF : StrictMono normCDF :=
  strictMono_of_deriv_pos fun z => by rw [(hasDerivAt_normCDF z).deriv]; exact normPDF_pos z

theorem one_sub_normCDF_pos (z : ℝ) : 0 < 1 - normCDF z := by
  have h1 := strictMono_normCDF (lt_add_one z)
  have h2 := strictMono_normCDF.monotone.ge_of_tendsto tendsto_normCDF_atTop (z + 1)
  linarith

theorem millsR_pos (z : ℝ) : 0 < millsR z := div_pos (one_sub_normCDF_pos z) (normPDF_pos z)

theorem normPDF_mul_millsR (z : ℝ) : normPDF z * millsR z = 1 - normCDF z := by
  rw [millsR, mul_div_cancel₀ _ (normPDF_pos z).ne']

theorem tendsto_normPDF_atTop : Tendsto normPDF atTop (𝓝 0) := by
  have h : Tendsto (fun z : ℝ => -(z ^ 2 / 2)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop two_ne_zero).atTop_div_const two_pos)
  have := (Real.tendsto_exp_atBot.comp h).div_const (Real.sqrt (2 * Real.pi))
  rw [zero_div] at this
  exact this

/-- **`R(z) ≤ 1/z` for `z > 0`**: `u = 1 - Φ - φ/z` has `u' = φ/z² > 0` on `(0, ∞)` and tends
to `0`, so `u ≤ 0`. -/
theorem millsR_le {z : ℝ} (hz : 0 < z) : millsR z ≤ 1 / z := by
  set u : ℝ → ℝ := fun z => 1 - normCDF z - normPDF z / z with hu
  have hder : ∀ x, 0 < x → HasDerivAt u (normPDF x / x ^ 2) x := by
    intro x hx
    have h := ((hasDerivAt_normCDF x).const_sub 1).sub ((hasDerivAt_normPDF x).div
      (hasDerivAt_id' x) hx.ne')
    convert h using 1
    field_simp
    ring
  have hmono : StrictMonoOn u (Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0) (fun x hx => (hder x hx).continuousAt
      |>.continuousWithinAt) fun x hx => ?_
    rw [interior_Ioi] at hx
    rw [(hder x hx).deriv]
    exact div_pos (normPDF_pos x) (pow_pos hx 2)
  have hlim : Tendsto u atTop (𝓝 0) := by
    have h1 := tendsto_normCDF_atTop.const_sub 1
    have h2 := tendsto_normPDF_atTop.mul tendsto_inv_atTop_zero
    rw [sub_self] at h1
    rw [mul_zero] at h2
    have := h1.sub h2
    rw [sub_zero] at this
    exact this.congr fun x => by simp [hu, div_eq_mul_inv]
  have hle : u z ≤ 0 := ge_of_tendsto hlim ((eventually_gt_atTop z).mono fun w hw =>
    (hmono hz (hz.trans hw) hw).le)
  rw [millsR, div_le_div_iff₀ (normPDF_pos z) hz]
  have : 1 - normCDF z ≤ normPDF z / z := by simp only [hu] at hle; linarith
  rw [le_div_iff₀ hz] at this
  linarith

theorem tendsto_millsR : Tendsto millsR atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_inv_atTop_zero (𝕜 := ℝ)) (Eventually.of_forall fun z => (millsR_pos z).le) ?_
  filter_upwards [eventually_gt_atTop 0] with z hz
  rw [← one_div]
  exact millsR_le hz

/-- `R' = zR - 1`. -/
theorem hasDerivAt_millsR (z : ℝ) : HasDerivAt millsR (z * millsR z - 1) z := by
  have h := ((hasDerivAt_normCDF z).const_sub 1).div (hasDerivAt_normPDF z) (normPDF_pos z).ne'
  have hp := (normPDF_pos z).ne'
  have e : millsR = fun x => (1 - normCDF x) / normPDF x := rfl
  rw [e]
  convert h using 1
  field_simp
  ring

theorem contDiff_normCDF : ContDiff ℝ ∞ normCDF := analyticOnNhd_normCDF.contDiff

theorem contDiff_millsR : ContDiff ℝ ∞ millsR :=
  (contDiff_const.sub contDiff_normCDF).div contDiff_normPDF fun z => (normPDF_pos z).ne'

/-! ### The algebras `ℝ[z, R]` and `ℝ[x, R(C_ν x + D_ν)]` -/

/-- The algebra `ℝ[z, R(z)]` of functions. -/
noncomputable def millsPolyAlg : Subalgebra ℝ (ℝ → ℝ) :=
  Algebra.adjoin ℝ {fun x : ℝ => x, millsR}

/-- **The algebra of Lemma `app-s-lem:mills`**: `ℝ[x, R(C_1 x + D_1), …, R(C_S x + D_S)]`. -/
noncomputable def millsAlgebra {S : ℕ} (C D : Fin S → ℝ) : Subalgebra ℝ (ℝ → ℝ) :=
  Algebra.adjoin ℝ (insert (fun x : ℝ => x) (range fun ν => fun x => millsR (C ν * x + D ν)))

theorem id_mem_millsPolyAlg : (fun x : ℝ => x) ∈ millsPolyAlg :=
  Algebra.subset_adjoin (by simp)

theorem millsR_mem_millsPolyAlg : millsR ∈ millsPolyAlg :=
  Algebra.subset_adjoin (by simp)

/-- `ℝ[z, R]` is closed under differentiation (`R' = zR - 1`), and its elements are
differentiable. -/
theorem deriv_mem_millsPolyAlg {f : ℝ → ℝ} (hf : f ∈ millsPolyAlg) :
    Differentiable ℝ f ∧ deriv f ∈ millsPolyAlg := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · refine ⟨differentiable_id, ?_⟩
      rw [deriv_id'']
      exact one_mem _
    · refine ⟨fun z => (hasDerivAt_millsR z).differentiableAt, ?_⟩
      have e : deriv millsR = (fun x : ℝ => x) * millsR - 1 := by
        funext z; rw [(hasDerivAt_millsR z).deriv]; rfl
      rw [e]
      exact sub_mem (mul_mem id_mem_millsPolyAlg millsR_mem_millsPolyAlg) (one_mem _)
  | algebraMap r =>
    refine ⟨differentiable_const _, ?_⟩
    have e : deriv (algebraMap ℝ (ℝ → ℝ) r) = 0 := by
      funext z; exact deriv_const z r
    rw [e]
    exact zero_mem _
  | add f g hf hg ihf ihg =>
    refine ⟨ihf.1.add ihg.1, ?_⟩
    have e : deriv (f + g) = deriv f + deriv g := by
      funext z; exact deriv_add (ihf.1 z) (ihg.1 z)
    rw [e]
    exact add_mem ihf.2 ihg.2
  | mul f g hf hg ihf ihg =>
    refine ⟨ihf.1.mul ihg.1, ?_⟩
    have e : deriv (f * g) = deriv f * g + f * deriv g := by
      funext z; exact deriv_mul (ihf.1 z) (ihg.1 z)
    rw [e]
    exact add_mem (mul_mem ihf.2 hg) (mul_mem hf ihg.2)

theorem iteratedDeriv_mem_millsPolyAlg {f : ℝ → ℝ} (hf : f ∈ millsPolyAlg) (i : ℕ) :
    iteratedDeriv i f ∈ millsPolyAlg := by
  induction i with
  | zero => simpa using hf
  | succ i ih =>
    rw [iteratedDeriv_succ]
    exact (deriv_mem_millsPolyAlg ih).2

/-- The substitution `z = C_ν x + D_ν` maps `ℝ[z, R]` into `ℝ[x, R(C_ν x + D_ν)]`. -/
theorem comp_affine_mem_millsAlgebra {S : ℕ} (C D : Fin S → ℝ) (ν : Fin S) {f : ℝ → ℝ}
    (hf : f ∈ millsPolyAlg) : (fun x => f (C ν * x + D ν)) ∈ millsAlgebra C D := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · have hx : (fun x : ℝ => x) ∈ millsAlgebra C D := Algebra.subset_adjoin (by simp)
      have : (fun x : ℝ => C ν * x + D ν) =
          algebraMap ℝ (ℝ → ℝ) (C ν) * (fun x : ℝ => x) + algebraMap ℝ (ℝ → ℝ) (D ν) := by
        funext x; simp
      rw [this]
      exact add_mem (mul_mem (Subalgebra.algebraMap_mem _ _) hx) (Subalgebra.algebraMap_mem _ _)
    · exact Algebra.subset_adjoin (Or.inr ⟨ν, rfl⟩)
  | algebraMap r => exact Subalgebra.algebraMap_mem _ r
  | add f g _ _ ihf ihg => exact add_mem ihf ihg
  | mul f g _ _ ihf ihg => exact mul_mem ihf ihg

end DeepKernel

end ConservationLaws
