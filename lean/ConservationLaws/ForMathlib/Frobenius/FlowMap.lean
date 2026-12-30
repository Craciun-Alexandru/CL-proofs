/-
The flow map of a commuting family of vector fields, for the theorem of Frobenius.

Project-independent; a candidate for Mathlib (as part of a proof of the theorem of Frobenius).

Let `Y : E → (V →L E)` be `C^n` (`n ≥ 1`) on a real Banach space, such that the fields `Y(·) a`,
`a ∈ V`, commute near `x₀` (in the form `DY(x)(Y(x) a) b = DY(x)(Y(x) b) a`). Let `Φ (a, x)` be the
point at time `1` of the solution of `x' = Y(x) a` starting at `x` (constructed via
`exists_contDiffAt_flow_of_eq_zero` for the field `(a, x) ↦ (0, Y(x) a)`, which vanishes at
`(0, x₀)`). Then `Φ` is `C^n` near `(0, x₀)`, `Φ (0, x) = x`, and
`DΦ (a, x) (b, 0) = Y(Φ (a, x)) b`.
-/
import ConservationLaws.ForMathlib.ODE.FlowContDiff
import ConservationLaws.ForMathlib.Frobenius.Variation

open Set Filter Topology
open scoped ContDiff

namespace Frobenius

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- **The flow map of a commuting family of vector fields.** -/
theorem exists_flowMap {n : ℕ∞} (hn : n ≠ 0) {Y : E → V →L[ℝ] E} (hY : ContDiff ℝ n Y)
    {x₀ : E} (hcomm : ∀ᶠ x in 𝓝 x₀, ∀ a b, fderiv ℝ Y x (Y x a) b = fderiv ℝ Y x (Y x b) a) :
    ∃ Φ : V × E → E, Φ (0, x₀) = x₀ ∧ (∀ᶠ q in 𝓝 (0, x₀), ContDiffAt ℝ n Φ q) ∧
      (∀ᶠ x in 𝓝 x₀, Φ (0, x) = x) ∧
      (∀ᶠ q in 𝓝 (0, x₀), ∀ b, fderiv ℝ Φ q (b, 0) = Y (Φ q) b) := by
  have hn0 : (n : WithTop ℕ∞) ≠ 0 := by exact_mod_cast hn
  have hY1 : ContDiff ℝ 1 Y := hY.of_le (ENat.one_le_iff_ne_zero_withTop.2 hn0)
  have hYd : Differentiable ℝ Y := hY1.differentiable one_ne_zero
  -- the field on `V × E`
  let Xh : V × E → V × E := fun w => (0, Y w.2 w.1)
  have hXh : ContDiff ℝ n Xh :=
    contDiff_const.prodMk ((hY.comp contDiff_snd).clm_apply contDiff_fst)
  have hXd : ∀ w dw : V × E, fderiv ℝ Xh w dw = (0, fderiv ℝ Y w.2 dw.2 w.1 + Y w.2 dw.1) := by
    intro w dw
    have h1 : HasFDerivAt (fun w : V × E => Y w.2 w.1)
        ((Y w.2).comp (ContinuousLinearMap.fst ℝ V E) +
          ((fderiv ℝ Y w.2).comp (ContinuousLinearMap.snd ℝ V E)).flip w.1) w :=
      ((hYd w.2).hasFDerivAt.comp w hasFDerivAt_snd).clm_apply hasFDerivAt_fst
    have h2 : HasFDerivAt Xh ((0 : V × E →L[ℝ] V).prod
        ((Y w.2).comp (ContinuousLinearMap.fst ℝ V E) +
          ((fderiv ℝ Y w.2).comp (ContinuousLinearMap.snd ℝ V E)).flip w.1)) w :=
      (hasFDerivAt_const (0 : V) w).prodMk h1
    rw [h2.fderiv]
    simp [add_comm]
  obtain ⟨T, hT, ψ, hψ0, hψcd, hψint, hψconst, hψvar⟩ :=
    exists_contDiffAt_flow_of_eq_zero hn hXh (x₀ := ((0 : V), x₀)) (by simp [Xh])
  let I := Icc (0 : ℝ) T
  let tT : I := ⟨T, hT.le, le_rfl⟩
  let ι : V × E →L[ℝ] V × E :=
    (T⁻¹ • ContinuousLinearMap.fst ℝ V E).prod (ContinuousLinearMap.snd ℝ V E)
  have hι : ∀ q : V × E, ι q = (T⁻¹ • q.1, q.2) := fun q => rfl
  have hι0 : ι ((0 : V), x₀) = ((0 : V), x₀) := by simp [hι]
  let ev : C(I, V × E) →L[ℝ] V × E := ContinuousMap.evalCLM ℝ tT
  let Φ : V × E → E := fun q => (ψ (ι q) tT).2
  have hΦ : Φ = (ContinuousLinearMap.snd ℝ V E) ∘ ev ∘ ψ ∘ ι := rfl
  have hιt : Tendsto ι (𝓝 ((0 : V), x₀)) (𝓝 ((0 : V), x₀)) := by
    have := ι.continuous.tendsto ((0 : V), x₀)
    rwa [hι0] at this
  refine ⟨Φ, ?_, ?_, ?_, ?_⟩
  · simp [Φ, hι0, hψ0]
  · filter_upwards [hιt.eventually hψcd] with q hq
    rw [hΦ]
    exact (ContinuousLinearMap.snd ℝ V E).contDiff.contDiffAt.comp q
      (ev.contDiff.contDiffAt.comp q (hq.comp q ι.contDiff.contDiffAt))
  · have ht : Tendsto (fun x : E => ((0 : V), x)) (𝓝 x₀) (𝓝 ((0 : V), x₀)) :=
      (continuous_const.prodMk continuous_id).tendsto x₀
    filter_upwards [ht.eventually hψconst] with x hx
    simp [Φ, hι, hx (by simp [Xh])]
  · -- the main property: `DΦ q (b, 0) = Y (Φ q) b`, by `variation_eq_of_commute`
    have hDYc := hY1.continuous_fderiv one_ne_zero
    set C := ‖fderiv ℝ Y x₀‖ + 1 with hCdef
    have hgood : ∀ᶠ y in 𝓝 x₀, (∀ a b, fderiv ℝ Y y (Y y a) b = fderiv ℝ Y y (Y y b) a) ∧
        ‖fderiv ℝ Y y‖ < C :=
      hcomm.and (by
        have h := hDYc.norm
        exact (h.tendsto x₀).eventually (gt_mem_nhds (lt_add_one _)))
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hgood
    have hψc : ContinuousAt ψ ((0 : V), x₀) := hψcd.self_of_nhds.continuousAt
    have hclose : ∀ᶠ q in 𝓝 ((0 : V), x₀), dist (ψ (ι q)) (ψ ((0 : V), x₀)) < δ :=
      (hψc.tendsto.comp hιt).eventually (Metric.ball_mem_nhds _ hδ)
    have hp : ∀ᶠ q in 𝓝 ((0 : V), x₀), ‖T⁻¹ • q.1‖ < 1 := by
      have hc : Continuous fun q : V × E => ‖T⁻¹ • q.1‖ := (continuous_fst.const_smul _).norm
      have := hc.tendsto ((0 : V), x₀)
      simp only [smul_zero, norm_zero] at this
      exact this.eventually (gt_mem_nhds one_pos)
    filter_upwards [hιt.eventually hψcd, hιt.eventually hψint, hιt.eventually hψvar, hclose, hp]
      with q hqcd hqint hqvar hqclose hqp b
    set z := ι q with hz
    set γ := ψ z with hγ
    set J := fderiv ℝ ψ z (ι (b, 0)) with hJ
    have hder : fderiv ℝ Φ q (b, 0) = (J tT).2 := by
      have hd : HasFDerivAt Φ ((ContinuousLinearMap.snd ℝ V E).comp
          (ev.comp ((fderiv ℝ ψ z).comp ι))) q :=
        (ContinuousLinearMap.snd ℝ V E).hasFDerivAt.comp q (ev.hasFDerivAt.comp q
          ((hqcd.differentiableAt hn0).hasFDerivAt.comp q ι.hasFDerivAt))
      rw [hd.fderiv]
      rfl
    let γe : ℝ → V × E := IccExtend hT.le γ
    let Je : ℝ → V × E := IccExtend hT.le J
    have hγc : Continuous γe := γ.continuous.Icc_extend'
    have hJc : Continuous Je := J.continuous.Icc_extend'
    have hXc : Continuous fun σ => Xh (γe σ) := hXh.continuous.comp hγc
    have hXJc : Continuous fun σ => fderiv ℝ Xh (γe σ) (Je σ) :=
      ((hXh.continuous_fderiv hn0).comp hγc).clm_apply hJc
    have hγe : ∀ σ, γe σ = γ (projIcc 0 T hT.le σ) := fun σ => rfl
    have hJe : ∀ σ, Je σ = J (projIcc 0 T hT.le σ) := fun σ => rfl
    have hγmem : ∀ s (hs : s ∈ Icc 0 T), γe s = γ ⟨s, hs⟩ := fun s hs =>
      IccExtend_of_mem hT.le γ hs
    have hJmem : ∀ s (hs : s ∈ Icc 0 T), Je s = J ⟨s, hs⟩ := fun s hs =>
      IccExtend_of_mem hT.le J hs
    have hqint' : ∀ t : I, γ t = z + ∫ σ in (0 : ℝ)..t, Xh (γe σ) := hqint
    have hqvar' : ∀ t : I, J t = ι (b, 0) + ∫ σ in (0 : ℝ)..t, fderiv ℝ Xh (γe σ) (Je σ) :=
      hqvar (ι (b, 0))
    -- components of the integral equations
    have hfst : ∀ σ, (γe σ).1 = T⁻¹ • q.1 := by
      intro σ
      rw [hγe, hqint', Prod.fst_add]
      have h := ((ContinuousLinearMap.fst ℝ V E).intervalIntegral_comp_comm
        (hXc.intervalIntegrable (μ := MeasureTheory.volume) 0 (projIcc 0 T hT.le σ : ℝ))).symm
      simp only [ContinuousLinearMap.coe_fst'] at h
      rw [h]
      simp [Xh, hz, hι]
    have hJfst : ∀ σ, (Je σ).1 = T⁻¹ • b := by
      intro σ
      rw [hJe, hqvar', Prod.fst_add]
      have h := ((ContinuousLinearMap.fst ℝ V E).intervalIntegral_comp_comm
        (hXJc.intervalIntegrable (μ := MeasureTheory.volume) 0 (projIcc 0 T hT.le σ : ℝ))).symm
      simp only [ContinuousLinearMap.coe_fst'] at h
      rw [h]
      simp [hXd, hι]
    have hx0 : (γe 0).2 = q.2 := by
      rw [hγmem 0 ⟨le_rfl, hT.le⟩, hqint']
      simp [hz, hι]
    have hxeq : ∀ s ∈ Icc 0 T, (γe s).2 =
        (γe 0).2 + ∫ σ in (0 : ℝ)..s, Y (γe σ).2 (T⁻¹ • q.1) := by
      intro s hs
      rw [hγmem s hs, hqint', Prod.snd_add, hx0]
      have h := ((ContinuousLinearMap.snd ℝ V E).intervalIntegral_comp_comm
        (hXc.intervalIntegrable (μ := MeasureTheory.volume) 0 s)).symm
      simp only [ContinuousLinearMap.coe_snd'] at h
      rw [h]
      simp only [Xh, hfst]
      rfl
    have hMeq : ∀ s ∈ Icc 0 T, (Je s).2 = ∫ σ in (0 : ℝ)..s,
        (fderiv ℝ Y (γe σ).2 (Je σ).2 (T⁻¹ • q.1) + Y (γe σ).2 (T⁻¹ • b)) := by
      intro s hs
      rw [hJmem s hs, hqvar', Prod.snd_add]
      have h := ((ContinuousLinearMap.snd ℝ V E).intervalIntegral_comp_comm
        (hXJc.intervalIntegrable (μ := MeasureTheory.volume) 0 s)).symm
      simp only [ContinuousLinearMap.coe_snd'] at h
      rw [h]
      simp only [hXd, hfst, hJfst, hι, zero_add]
    have hnear : ∀ s, dist (γe s).2 x₀ < δ := by
      intro s
      have h1 : dist (γe s) ((0 : V), x₀) < δ := by
        rw [hγe]
        calc dist (γ (projIcc 0 T hT.le s)) ((0 : V), x₀)
            = dist (γ (projIcc 0 T hT.le s)) (ψ ((0 : V), x₀) (projIcc 0 T hT.le s)) := by
              rw [hψ0]; rfl
          _ ≤ dist γ (ψ ((0 : V), x₀)) := ContinuousMap.dist_apply_le_dist _
          _ < δ := hqclose
      exact ((le_max_right _ _).trans_eq Prod.dist_eq.symm).trans_lt h1
    have hvar := variation_eq_of_commute (C := C) hY1 (T := T) (p := T⁻¹ • q.1) (b := b)
      (x := fun s => (γe s).2) (M := fun s => (Je s).2)
      (continuous_snd.comp hγc) (continuous_snd.comp hJc) hxeq hMeq
      (fun s _ => ((hball _ (hnear s)).1 _ _))
      (fun s _ => by
        calc ‖fderiv ℝ Y (γe s).2‖ * ‖T⁻¹ • q.1‖ ≤ C * 1 :=
              mul_le_mul (hball _ (hnear s)).2.le hqp.le (norm_nonneg _) (by positivity)
          _ = C := mul_one C)
      T ⟨hT.le, le_rfl⟩
    rw [hder]
    simp only [mul_inv_cancel₀ hT.ne', one_smul] at hvar
    rw [← hJmem T ⟨hT.le, le_rfl⟩]
    rw [hvar, hγmem T ⟨hT.le, le_rfl⟩]

end Frobenius
