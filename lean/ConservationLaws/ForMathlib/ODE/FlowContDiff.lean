/-
Smooth dependence of the solutions of an autonomous ODE on the initial point, near an
equilibrium.

Project-independent; a candidate for Mathlib.

Let `X : E → E` be a `C^n` vector field (`n ≥ 1`) on a real Banach space with `X x₀ = 0`.
For `T > 0` small, the implicit function theorem on the Banach space `C([0, T], E)`, applied to
`(x, γ) ↦ γ - x - ∫₀^· X ∘ γ` at `(x₀, const x₀)`, gives for `x` near `x₀` a solution
`ψ x : C([0, T], E)` of `γ t = x + ∫₀ᵗ X (γ s) ds`, depending `C^n` on `x`, together with the
variational equation for its derivative.

(Solutions near an equilibrium are enough for the general case: the field `(λ, x) ↦ (0, λ X x)`
on `ℝ × E` vanishes at `(0, x₀)`, and its solutions are the solutions of `X` with time scaled by
`λ`.)

* `ContDiffAt.eventually_contDiffAt_implicitFunction`: the implicit function of a `C^n` equation
  is `C^n` on a neighbourhood (also for `n = ∞`).
* `ContinuousMap.primitive`: `γ ↦ (t ↦ ∫₀ᵗ γ)` as a continuous linear map on `C([0, T], E)`.
* `exists_contDiffAt_flow_of_eq_zero`: the main theorem.
-/
import ConservationLaws.ForMathlib.ODE.CompLeft
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Set Filter Topology
open scoped ContDiff

section implicit

variable {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The implicit function of an equation which is `C^n` near the base point is `C^n` on a
neighbourhood of the base point (not only at the base point; this matters for `n = ∞`). -/
theorem ContDiffAt.eventually_contDiffAt_implicitFunction {u : E₁ × E₂} {f : E₁ × E₂ → F}
    {n : WithTop ℕ∞} (hf : ∀ᶠ v in 𝓝 u, ContDiffAt ℝ n f v) (cdf : ContDiffAt ℝ n f u)
    (pn : n ≠ 0) (if₂ : (fderiv ℝ f u ∘L .inr ℝ E₁ E₂).IsInvertible) :
    ∀ᶠ x in 𝓝 u.1, ContDiffAt ℝ n (cdf.implicitFunction pn if₂) x := by
  set ψ := cdf.implicitFunction pn if₂
  have h1n : 1 ≤ n := ENat.one_le_iff_ne_zero_withTop.2 pn
  have hcont : ContinuousAt (fun v => fderiv ℝ f v ∘L ContinuousLinearMap.inr ℝ E₁ E₂) u :=
    ((cdf.fderiv_right (m := 0) (by simpa using h1n)).continuousAt).clm_comp continuousAt_const
  have hinv : ∀ᶠ v in 𝓝 u, (fderiv ℝ f v ∘L .inr ℝ E₁ E₂).IsInvertible :=
    hcont.eventually (ContinuousLinearMap.isOpen_setOfPred_isInvertible.mem_nhds if₂)
  have huniq := (cdf.eventually_apply_eq_iff_implicitFunction pn if₂).eventually_nhds
  have hψc : ContinuousAt ψ u.1 := (cdf.contDiffAt_implicitFunction pn if₂).continuousAt
  have hψu : ψ u.1 = u.2 := cdf.implicitFunction_apply_self pn if₂
  have htend : Tendsto (fun x => (x, ψ x)) (𝓝 u.1) (𝓝 u) := by
    have := (continuousAt_id.prodMk hψc).tendsto
    simpa [hψu] using this
  filter_upwards [htend.eventually (hf.and (hinv.and huniq)),
    cdf.eventually_apply_implicitFunction pn if₂] with x1 ⟨hcd1, hinv1, huniq1⟩ hfx1
  set ψ1 := hcd1.implicitFunction pn hinv1
  have h1 : ψ1 x1 = ψ x1 := hcd1.implicitFunction_apply_self pn hinv1
  have hψ1c : ContinuousAt ψ1 x1 := (hcd1.contDiffAt_implicitFunction pn hinv1).continuousAt
  have htend1 : Tendsto (fun x => (x, ψ1 x)) (𝓝 x1) (𝓝 (x1, ψ x1)) := by
    have := (continuousAt_id.prodMk hψ1c).tendsto
    simpa [h1] using this
  have heq : ψ1 =ᶠ[𝓝 x1] ψ := by
    filter_upwards [htend1.eventually huniq1, hcd1.eventually_apply_implicitFunction pn hinv1]
      with x hx hfx
    exact (hx.1 (hfx.trans hfx1)).symm
  exact (hcd1.contDiffAt_implicitFunction pn hinv1).congr_of_eventuallyEq heq.symm

end implicit

namespace ContinuousMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {T : ℝ}

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem intervalIntegrable_IccExtend (hT : 0 ≤ T) (γ : C(Icc (0 : ℝ) T, E)) (a b : ℝ) :
    IntervalIntegrable (IccExtend hT γ) MeasureTheory.volume a b :=
  (γ.continuous.Icc_extend' (h := hT)).intervalIntegrable a b

/-- The primitive `γ ↦ (t ↦ ∫₀ᵗ γ)` on `C([0, T], E)`, as a continuous linear map of norm
at most `T`. -/
noncomputable def primitive (hT : 0 ≤ T) : C(Icc (0 : ℝ) T, E) →L[ℝ] C(Icc (0 : ℝ) T, E) :=
  LinearMap.mkContinuous
    ({ toFun := fun γ => (⟨fun t => ∫ s in (0 : ℝ)..t, IccExtend hT γ s,
          (intervalIntegral.continuous_primitive (intervalIntegrable_IccExtend hT γ) 0).comp
            continuous_subtypeVal⟩ : C(Icc (0 : ℝ) T, E))
       map_add' := fun γ η => by
         ext t
         simp only [coe_mk, add_apply]
         rw [← intervalIntegral.integral_add (intervalIntegrable_IccExtend hT γ 0 t)
           (intervalIntegrable_IccExtend hT η 0 t)]
         rfl
       map_smul' := fun c γ => by
         ext t
         simp only [coe_mk, smul_apply, RingHom.id_apply]
         rw [← intervalIntegral.integral_smul]
         rfl } : C(Icc (0 : ℝ) T, E) →ₗ[ℝ] C(Icc (0 : ℝ) T, E)) T
    (fun γ => by
      refine (ContinuousMap.norm_le _ (by positivity)).2 fun t => ?_
      simp only [LinearMap.coe_mk, AddHom.coe_mk, coe_mk]
      calc ‖∫ s in (0 : ℝ)..t, IccExtend hT γ s‖ ≤ ‖γ‖ * |(t : ℝ) - 0| :=
            intervalIntegral.norm_integral_le_of_norm_le_const fun s _ =>
              γ.norm_coe_le_norm _
        _ ≤ T * ‖γ‖ := by
          rw [sub_zero, abs_of_nonneg t.2.1, mul_comm]
          exact mul_le_mul_of_nonneg_right t.2.2 (norm_nonneg _))

omit [CompleteSpace E] in
theorem primitive_apply (hT : 0 ≤ T) (γ : C(Icc (0 : ℝ) T, E)) (t : Icc (0 : ℝ) T) :
    primitive hT γ t = ∫ s in (0 : ℝ)..t, IccExtend hT γ s := rfl

omit [CompleteSpace E] in
theorem norm_primitive_le (hT : 0 ≤ T) : ‖(primitive hT : C(Icc (0 : ℝ) T, E) →L[ℝ] _)‖ ≤ T :=
  LinearMap.mkContinuous_norm_le _ hT _

end ContinuousMap


section flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Smooth dependence of solutions on the initial point, near an equilibrium.** Let
`X : E → E` be `C^n` (`n ≥ 1`, possibly `∞`) on a real Banach space, with `X x₀ = 0`. Then there
are `T > 0` and `ψ : E → C([0, T], E)` with `ψ x₀ = const x₀`, `C^n` on a neighbourhood of `x₀`,
such that for `x` near `x₀` the curve `ψ x` is a solution of `γ' = X ∘ γ` with `γ 0 = x` (in
integral form), `ψ x` is constant if `X x = 0`, and the derivative of `ψ` satisfies the
variational equation `J t = h + ∫₀ᵗ DX (ψ x s) (J s) ds`. -/
theorem exists_contDiffAt_flow_of_eq_zero {n : ℕ∞} (hn : n ≠ 0) {X : E → E}
    (hX : ContDiff ℝ n X) {x₀ : E} (h₀ : X x₀ = 0) :
    ∃ T : ℝ, ∃ hT : 0 < T, ∃ ψ : E → C(Icc (0 : ℝ) T, E),
      ψ x₀ = ContinuousMap.const _ x₀ ∧
      (∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ n ψ x) ∧
      (∀ᶠ x in 𝓝 x₀, ∀ t : Icc (0 : ℝ) T,
        ψ x t = x + ∫ s in (0 : ℝ)..t, X (IccExtend hT.le (ψ x) s)) ∧
      (∀ᶠ x in 𝓝 x₀, X x = 0 → ψ x = ContinuousMap.const _ x) ∧
      (∀ᶠ x in 𝓝 x₀, ∀ (h : E) (t : Icc (0 : ℝ) T),
        fderiv ℝ ψ x h t = h + ∫ s in (0 : ℝ)..t,
          fderiv ℝ X (IccExtend hT.le (ψ x) s) (IccExtend hT.le (fderiv ℝ ψ x h) s)) := by
  have hn0 : (n : WithTop ℕ∞) ≠ 0 := by exact_mod_cast hn
  have hn1 : (1 : WithTop ℕ∞) ≤ n := ENat.one_le_iff_ne_zero_withTop.2 hn0
  set L := ‖fderiv ℝ X x₀‖ with hL
  set T : ℝ := 1 / (2 * (L + 1)) with hTdef
  have hT : 0 < T := by positivity
  refine ⟨T, hT, ?_⟩
  let I := Icc (0 : ℝ) T
  let N : C(I, E) → C(I, E) := fun γ => (⟨X, hX.continuous⟩ : C(E, E)).comp γ
  have hN : ContDiff ℝ n N := ContinuousMap.contDiff_postcomp hX
  let P : C(I, E) →L[ℝ] C(I, E) := ContinuousMap.primitive hT.le
  let c : E →L[ℝ] C(I, E) := ContinuousLinearMap.const ℝ I
  let f : E × C(I, E) → C(I, E) := fun p => p.2 - c p.1 - P (N p.2)
  have hf : ContDiff ℝ n f :=
    (contDiff_snd.sub (c.contDiff.comp contDiff_fst)).sub (P.contDiff.comp (hN.comp contDiff_snd))
  let γ₀ : C(I, E) := ContinuousMap.const I x₀
  let u : E × C(I, E) := (x₀, γ₀)
  have hX1 : ContDiff ℝ 1 X := hX.of_le hn1
  have hXd : ∀ x, HasFDerivAt X (fderiv ℝ X x) x := fun x =>
    (hX1.differentiable one_ne_zero x).hasFDerivAt
  have hXc : Continuous (fderiv ℝ X) := hX1.continuous_fderiv one_ne_zero
  let A : C(I, E) → C(I, E) →L[ℝ] C(I, E) := fun γ =>
    ContinuousMap.applyCLM ((⟨fderiv ℝ X, hXc⟩ : C(E, E →L[ℝ] E)).comp γ)
  have hNd : ∀ γ, HasFDerivAt N (A γ) γ := fun γ =>
    ContinuousMap.hasFDerivAt_postcomp hX.continuous hXd hXc γ
  have hfd : ∀ p : E × C(I, E), HasFDerivAt f (ContinuousLinearMap.snd ℝ E _ -
      c ∘L ContinuousLinearMap.fst ℝ E _ - P ∘L A p.2 ∘L ContinuousLinearMap.snd ℝ E _) p := by
    intro p
    exact (hasFDerivAt_snd.sub (c.hasFDerivAt.comp p hasFDerivAt_fst)).sub
      (P.hasFDerivAt.comp p ((hNd p.2).comp p hasFDerivAt_snd))
  have hinr : fderiv ℝ f u ∘L ContinuousLinearMap.inr ℝ E _ = 1 - P ∘L A γ₀ := by
    rw [(hfd u).fderiv]
    ext γ t
    simp [u]
  have hAle : ‖A γ₀‖ ≤ L := by
    refine (ContinuousMap.norm_applyCLM_le _).trans ?_
    refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun t => ?_
    simp [γ₀]
  have hsmall : ‖P ∘L A γ₀‖ < 1 := by
    calc ‖P ∘L A γ₀‖ ≤ ‖P‖ * ‖A γ₀‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ T * L := mul_le_mul (ContinuousMap.norm_primitive_le _) hAle (norm_nonneg (A γ₀)) hT.le
      _ < 1 := by
        rw [hTdef, one_div, inv_mul_lt_iff₀ (by positivity)]
        nlinarith [norm_nonneg (fderiv ℝ X x₀)]
  have if₂ : (fderiv ℝ f u ∘L ContinuousLinearMap.inr ℝ E _).IsInvertible := by
    rw [hinr]
    let w : (C(I, E) →L[ℝ] C(I, E))ˣ := Units.oneSub (P ∘L A γ₀) hsmall
    exact ⟨ContinuousLinearEquiv.unitsEquiv ℝ _ w, by ext; simp [w]⟩
  have cdf : ContDiffAt ℝ n f u := hf.contDiffAt
  have hfu : f u = 0 := by
    ext t
    simp [f, u, γ₀, N, P, c, h₀]
  set ψ := cdf.implicitFunction hn0 if₂ with hψ
  -- the integral equation in `C([0, T], E)`
  have heq : ∀ x, f (x, ψ x) = 0 → ψ x = c x + P (N (ψ x)) := by
    intro x hx
    have : ψ x - c x - P (N (ψ x)) = 0 := hx
    rw [sub_sub, sub_eq_zero] at this
    exact this
  have hev : ∀ᶠ x in 𝓝 x₀, f (x, ψ x) = 0 := by
    filter_upwards [cdf.eventually_apply_implicitFunction hn0 if₂] with x hx
    rw [hx, hfu]
  refine ⟨ψ, cdf.implicitFunction_apply_self hn0 if₂,
    ContDiffAt.eventually_contDiffAt_implicitFunction (Eventually.of_forall fun v => hf.contDiffAt)
      cdf hn0 if₂, ?_, ?_, ?_⟩
  · filter_upwards [hev] with x hx t
    conv_lhs => rw [heq x hx]
    rfl
  · have htend : Tendsto (fun x => (x, c x)) (𝓝 x₀) (𝓝 u) :=
      ((continuous_id.prodMk c.continuous).tendsto x₀)
    filter_upwards [htend.eventually (cdf.eventually_apply_eq_iff_implicitFunction hn0 if₂)]
      with x hx hX0
    refine hx.1 ?_
    rw [hfu]
    ext t
    show c x t - c x t - P (N (c x)) t = 0
    rw [sub_self, zero_sub, neg_eq_zero, ContinuousMap.primitive_apply]
    show ∫ s in (0 : ℝ)..t, X x = 0
    simp [hX0]
  · filter_upwards [hev.eventually_nhds,
      ContDiffAt.eventually_contDiffAt_implicitFunction (Eventually.of_forall fun v => hf.contDiffAt)
        cdf hn0 if₂] with x hx hcd h t
    have hψd : HasFDerivAt ψ (fderiv ℝ ψ x) x := (hcd.differentiableAt hn0).hasFDerivAt
    have h2 : HasFDerivAt (fun x' => c x' + P (N (ψ x')))
        (c + P ∘L A (ψ x) ∘L fderiv ℝ ψ x) x :=
      c.hasFDerivAt.add (P.hasFDerivAt.comp x ((hNd (ψ x)).comp x hψd))
    have h3 : ψ =ᶠ[𝓝 x] fun x' => c x' + P (N (ψ x')) := by
      filter_upwards [hx] with x' hx'
      exact heq x' hx'
    have h4 := (h2.congr_of_eventuallyEq h3).unique hψd
    conv_lhs => rw [← h4]
    show c h t + P (A (ψ x) (fderiv ℝ ψ x h)) t = _
    rw [ContinuousMap.primitive_apply]
    congr 1

end flow
