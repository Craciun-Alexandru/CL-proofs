/-
The key computation in the proof of the theorem of Frobenius by flows: along a solution of
`x' = Y(x) p`, where the vector fields `Y(·) a` commute, the solution `M` of the variational
equation with initial value `0` and inhomogeneity `Y(x) b / T` is `M(s) = (s / T) Y(x s) b`.

Project-independent; a candidate for Mathlib (as part of a proof of the theorem of Frobenius).

Proof: `Z(s) = M(s) - (s / T) Y(x s) b` satisfies `Z(0) = 0` and, by the commutation
`DY(x)(Y(x) p) b = DY(x)(Y(x) b) p`, the linear equation `Z' = DY(x)(Z) p`; Gronwall.
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.ContDiff.Operations

open Set Filter Topology

namespace Frobenius

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Variation of a solution along commuting fields.** Let `Y : E → (V →L E)` be `C¹`, let `x`
solve `x' = Y(x) p` and `M` solve `M' = DY(x)(M) p + Y(x) (T⁻¹ b)`, `M 0 = 0`, on `[0, T]` (in
integral form). If `DY(x)(Y(x) p) b = DY(x)(Y(x) b) p` along `x` (the fields `Y(·) p` and
`Y(·) b` commute), then `M s = (s / T) Y(x s) b` on `[0, T]`. -/
theorem variation_eq_of_commute {Y : E → V →L[ℝ] E} (hY : ContDiff ℝ 1 Y) {T C : ℝ}
    {p b : V} {x M : ℝ → E} (hx : Continuous x) (hM : Continuous M)
    (hxeq : ∀ s ∈ Icc 0 T, x s = x 0 + ∫ σ in (0 : ℝ)..s, Y (x σ) p)
    (hMeq : ∀ s ∈ Icc 0 T,
      M s = ∫ σ in (0 : ℝ)..s, (fderiv ℝ Y (x σ) (M σ) p + Y (x σ) (T⁻¹ • b)))
    (hcomm : ∀ s ∈ Icc 0 T, fderiv ℝ Y (x s) (Y (x s) p) b = fderiv ℝ Y (x s) (Y (x s) b) p)
    (hC : ∀ s ∈ Icc 0 T, ‖fderiv ℝ Y (x s)‖ * ‖p‖ ≤ C) :
    ∀ s ∈ Icc 0 T, M s = (s * T⁻¹) • Y (x s) b := by
  have hYd : Differentiable ℝ Y := hY.differentiable one_ne_zero
  have hDYc : Continuous (fderiv ℝ Y) := hY.continuous_fderiv one_ne_zero
  set DY := fderiv ℝ Y with hDY
  let f1 : ℝ → E := fun σ => Y (x σ) p
  have hf1 : Continuous f1 := (hY.continuous.comp hx).clm_apply continuous_const
  let f2 : ℝ → E := fun σ => DY (x σ) (M σ) p + Y (x σ) (T⁻¹ • b)
  have hf2 : Continuous f2 :=
    (((hDYc.comp hx).clm_apply hM).clm_apply continuous_const).add
      ((hY.continuous.comp hx).clm_apply continuous_const)
  let xF : ℝ → E := fun s => x 0 + ∫ σ in (0 : ℝ)..s, f1 σ
  let MF : ℝ → E := fun s => ∫ σ in (0 : ℝ)..s, f2 σ
  have hxF : ∀ s, HasDerivAt xF (f1 s) s := fun s =>
    ((hf1.integral_hasStrictDerivAt 0 s).hasDerivAt).const_add _
  have hMF : ∀ s, HasDerivAt MF (f2 s) s := fun s =>
    (hf2.integral_hasStrictDerivAt 0 s).hasDerivAt
  have hYxF : ∀ s, HasDerivAt (fun s => Y (xF s) b) (DY (xF s) (f1 s) b) s := fun s =>
    (ContinuousLinearMap.apply ℝ E b).hasFDerivAt.comp_hasDerivAt s
      ((hYd (xF s)).hasFDerivAt.comp_hasDerivAt s (hxF s))
  let Z : ℝ → E := fun s => MF s - (s * T⁻¹) • Y (xF s) b
  let Z' : ℝ → E := fun s =>
    f2 s - ((s * T⁻¹) • DY (xF s) (f1 s) b + (1 * T⁻¹) • Y (xF s) b)
  have hZ : ∀ s, HasDerivAt Z (Z' s) s := fun s =>
    (hMF s).sub (((hasDerivAt_id s).mul_const T⁻¹).smul (hYxF s))
  have hxs : ∀ s ∈ Icc 0 T, xF s = x s := fun s hs => (hxeq s hs).symm
  have hMs : ∀ s ∈ Icc 0 T, MF s = M s := fun s hs => (hMeq s hs).symm
  have hZ'eq : ∀ s ∈ Icc 0 T, Z' s = DY (x s) (Z s) p := by
    intro s hs
    simp only [Z', Z, f1, f2, hxs s hs, hMs s hs]
    rw [hcomm s hs]
    simp only [map_sub, map_smul, sub_apply, smul_apply, one_mul]
    abel
  have hZ0 : Z 0 = 0 := by simp [Z, MF]
  have hZzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := C)
    (f := Z) (f' := Z') (a := 0) (b := T)
    (fun s _ => (hZ s).continuousAt.continuousWithinAt)
    (fun s _ => (hZ s).hasDerivWithinAt) hZ0 (by
      intro s hs
      have hs' : s ∈ Icc 0 T := Ico_subset_Icc_self hs
      rw [hZ'eq s hs']
      calc ‖DY (x s) (Z s) p‖ ≤ ‖DY (x s) (Z s)‖ * ‖p‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖DY (x s)‖ * ‖Z s‖ * ‖p‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ = (‖DY (x s)‖ * ‖p‖) * ‖Z s‖ := by ring
        _ ≤ C * ‖Z s‖ := mul_le_mul_of_nonneg_right (hC s hs') (norm_nonneg _))
  intro s hs
  have h := hZzero s hs
  simp only [Z, sub_eq_zero, hxs s hs, hMs s hs] at h
  exact h

end Frobenius
