/-
Smoothness of the superposition operator `γ ↦ f ∘ γ` on the Banach space `C(K, E)` of continuous
maps on a compact space.

Project-independent; a candidate for Mathlib.

* `ContinuousMap.applyCLM`: the pointwise application `(Λ, γ) ↦ (t ↦ Λ t (γ t))`, as a
  continuous bilinear map `C(K, E →L F) →L C(K, E) →L C(K, F)`.
* `ContinuousMap.hasFDerivAt_postcomp`: if `f` is differentiable with continuous derivative `f'`,
  then `γ ↦ f ∘ γ` has derivative `h ↦ (t ↦ f' (γ t) (h t))` at every `γ`.
* `ContinuousMap.contDiff_postcomp`: if `f` is `C^n` (`n : ℕ∞`), so is `γ ↦ f ∘ γ`.
-/
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.UniformSpace.HeineCantor

open Set Filter Topology Metric
open scoped ContDiff

universe uK uE uF

namespace ContinuousMap

variable {K : Type uK} [TopologicalSpace K] [CompactSpace K]
  {E : Type uE} {F : Type uF} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- Pointwise application of a fixed `Λ : C(K, E →L F)`, as a linear map (auxiliary). -/
noncomputable def applyₗ (Λ : C(K, E →L[ℝ] F)) : C(K, E) →ₗ[ℝ] C(K, F) where
  toFun γ := ⟨fun t => Λ t (γ t), Λ.continuous.clm_apply γ.continuous⟩
  map_add' γ η := by ext t; simp
  map_smul' c γ := by ext t; simp

theorem norm_applyₗ_le (Λ : C(K, E →L[ℝ] F)) (γ : C(K, E)) :
    ‖applyₗ Λ γ‖ ≤ ‖Λ‖ * ‖γ‖ := by
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun t => ?_
  calc ‖Λ t (γ t)‖ ≤ ‖Λ t‖ * ‖γ t‖ := (Λ t).le_opNorm _
    _ ≤ ‖Λ‖ * ‖γ‖ := mul_le_mul (Λ.norm_coe_le_norm t) (γ.norm_coe_le_norm t)
        (norm_nonneg (γ t)) (norm_nonneg Λ)

/-- Pointwise application of a fixed `Λ : C(K, E →L F)`, as a continuous linear map. -/
noncomputable def applyL (Λ : C(K, E →L[ℝ] F)) : C(K, E) →L[ℝ] C(K, F) :=
  (applyₗ Λ).mkContinuous ‖Λ‖ (norm_applyₗ_le Λ)

/-- Pointwise application of a continuous family of continuous linear maps to a continuous
family of vectors, as a continuous bilinear map. -/
noncomputable def applyCLM : C(K, E →L[ℝ] F) →L[ℝ] C(K, E) →L[ℝ] C(K, F) :=
  LinearMap.mkContinuous
    ({ toFun := fun Λ : C(K, E →L[ℝ] F) => applyL Λ
       map_add' := fun Λ Λ' => by ext γ t; simp [applyL, applyₗ]
       map_smul' := fun c Λ => by ext γ t; simp [applyL, applyₗ] } :
      C(K, E →L[ℝ] F) →ₗ[ℝ] C(K, E) →L[ℝ] C(K, F)) 1
    (fun Λ : C(K, E →L[ℝ] F) => by
      rw [one_mul]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Λ) fun γ => norm_applyₗ_le Λ γ)

@[simp]
theorem applyCLM_apply (Λ : C(K, E →L[ℝ] F)) (γ : C(K, E)) (t : K) :
    applyCLM Λ γ t = Λ t (γ t) := by
  simp [applyCLM, applyL, applyₗ]

theorem norm_applyCLM_le (Λ : C(K, E →L[ℝ] F)) : ‖applyCLM Λ‖ ≤ ‖Λ‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Λ) fun γ => by
    simpa [applyCLM, applyL] using norm_applyₗ_le Λ γ

/-- The superposition operator `γ ↦ f ∘ γ` has the derivative `h ↦ f' ∘ γ · h`. -/
theorem hasFDerivAt_postcomp {f : E → F} {f' : E → E →L[ℝ] F} (hf : Continuous f)
    (hd : ∀ x, HasFDerivAt f (f' x) x) (hf' : Continuous f') (γ : C(K, E)) :
    HasFDerivAt (fun η : C(K, E) => (⟨f, hf⟩ : C(E, F)).comp η)
      (applyCLM ((⟨f', hf'⟩ : C(E, E →L[ℝ] F)).comp γ)) γ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have hu := (isCompact_range γ.continuous).uniformContinuousAt_of_continuousAt f'
    (fun x _ => hf'.continuousAt) (Metric.dist_mem_uniformity hc)
  obtain ⟨δ, hδ, hδu⟩ := Metric.mem_uniformity_dist.1 hu
  filter_upwards [Metric.ball_mem_nhds (0 : C(K, E)) hδ] with h hh
  rw [mem_ball_zero_iff] at hh
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun t => ?_
  simp only [add_apply, sub_apply, ContinuousMap.comp_apply,
    ContinuousMap.coe_mk, applyCLM_apply]
  -- the mean value inequality for `y ↦ f y - f' (γ t) y` on the ball of radius `δ`
  have hbound : ∀ y ∈ ball (γ t) δ, ‖f' y - f' (γ t)‖ ≤ c := by
    intro y hy
    have := @hδu (γ t) y (by rw [dist_comm]; exact hy) ⟨t, rfl⟩
    simp only [mem_ofPred_eq, dist_eq_norm] at this
    rw [← norm_neg, neg_sub]
    exact this.le
  have hmv := (convex_ball (γ t) δ).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun y => f y - f' (γ t) y) (f' := fun y => f' y - f' (γ t))
    (fun y _ => ((hd y).sub (f' (γ t)).hasFDerivAt).hasFDerivWithinAt) hbound
    (mem_ball_self hδ) (y := γ t + h t)
    (by rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
        exact (h.norm_coe_le_norm t).trans_lt hh)
  rw [add_sub_cancel_left] at hmv
  calc ‖f (γ t + h t) - f (γ t) - f' (γ t) (h t)‖
      = ‖f (γ t + h t) - f' (γ t) (γ t + h t) - (f (γ t) - f' (γ t) (γ t))‖ := by
        rw [map_add]; congr 1; abel
    _ ≤ c * ‖h t‖ := hmv
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_left (h.norm_coe_le_norm t) hc.le

omit [CompactSpace K] [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem continuous_postcomp' {f : E → F} (hf : Continuous f) :
    Continuous fun η : C(K, E) => (⟨f, hf⟩ : C(E, F)).comp η :=
  ContinuousMap.continuous_postcomp _

/-- The superposition operator is `C^n`, for `n` a natural number (auxiliary version with a
universe restriction, for the induction). -/
theorem contDiff_postcomp_nat_aux (n : ℕ) :
    ∀ {F : Type (max uE uF)} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : ContDiff ℝ n f),
      ContDiff ℝ n fun η : C(K, E) => (⟨f, hf.continuous⟩ : C(E, F)).comp η := by
  induction n with
  | zero =>
    intro F _ _ f hf
    exact contDiff_zero.2 (continuous_postcomp' hf.continuous)
  | succ n ih =>
    intro F _ _ f hf
    have hf1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast Nat.le_add_left 1 n)
    have hcd : Continuous (fderiv ℝ f) := hf1.continuous_fderiv one_ne_zero
    have hd : ∀ x, HasFDerivAt f (fderiv ℝ f x) x := fun x =>
      (hf1.differentiable one_ne_zero x).hasFDerivAt
    have hD := fun γ : C(K, E) => hasFDerivAt_postcomp (K := K) hf.continuous hd hcd γ
    have hfd : ContDiff ℝ n (fderiv ℝ f) := by
      have := (contDiff_succ_iff_fderiv (n := (n : WithTop ℕ∞))).1 (by exact_mod_cast hf)
      exact this.2.2
    have heq : fderiv ℝ (fun η : C(K, E) => (⟨f, hf.continuous⟩ : C(E, F)).comp η) =
        fun γ => applyCLM ((⟨fderiv ℝ f, hcd⟩ : C(E, E →L[ℝ] F)).comp γ) :=
      funext fun γ => (hD γ).fderiv
    have := (contDiff_succ_iff_fderiv (n := (n : WithTop ℕ∞))).2
      ⟨fun γ => (hD γ).differentiableAt, by simp, by
        rw [heq]
        exact applyCLM.contDiff.comp (ih hfd)⟩
    exact_mod_cast this

/-- **The superposition operator is `C^n`**, for `n` a natural number. -/
theorem contDiff_postcomp_nat (n : ℕ) {f : E → F} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n fun η : C(K, E) => (⟨f, hf.continuous⟩ : C(E, F)).comp η := by
  let e : ULift.{uE} F ≃L[ℝ] F := ContinuousLinearEquiv.ulift
  have hf' : ContDiff ℝ n (e.symm ∘ f) := e.symm.contDiff.comp hf
  have h := contDiff_postcomp_nat_aux.{uK, uE, uF} (K := K) n hf'
  have := (ContinuousLinearMap.compLeftContinuous ℝ K (e : ULift.{uE} F →L[ℝ] F)).contDiff (n := n) |>.comp h
  convert this using 1
  funext η
  ext t
  simp

/-- **The superposition operator is `C^n`**: if `f : E → F` is `C^n` (`n : ℕ∞`), then so is
`γ ↦ f ∘ γ` on `C(K, E)`, `K` compact. -/
theorem contDiff_postcomp {n : ℕ∞} {f : E → F} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n fun η : C(K, E) => (⟨f, hf.continuous⟩ : C(E, F)).comp η := by
  induction n using ENat.recTopCoe with
  | top =>
    refine contDiff_infty.2 fun m => ?_
    exact contDiff_postcomp_nat m (hf.of_le (by exact_mod_cast le_top))
  | coe m => exact contDiff_postcomp_nat m hf

end ContinuousMap
