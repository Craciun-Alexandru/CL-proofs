/-
Conservation laws along absolutely continuous trajectories.
Paper: `app-sec:setting` (sections/appendix/a-setting.tex), the paragraph after Definition
`app-def:law`: "For absolutely continuous trajectories the same conclusion holds if admissibility
and the flow equation hold almost everywhere in time"; and the first paragraph of the
introduction: for a positively homogeneous activation of degree `r`, `Λ = ‖w‖² - r ‖a‖²` (`w`
with the bias) "remains constant along trajectories that avoid kinks almost everywhere in time".

A curve `γ` on `[a, b]` is an *absolutely continuous solution* of the gradient flow
`θ' = -∇L(θ)` in `U` if it is absolutely continuous on `[a, b]`, stays in `U`, and for almost
every `t ∈ [a, b]` all training inputs are admissible at `γ(t)` and `γ'(t) = -∇L(γ(t))`.

* `FlowAC.constAlongACFlows_of_isLaw`: a law `H` on `U` is constant along every such solution.
  The composite `H ∘ γ` is absolutely continuous, since `H` is Lipschitz on the compact set
  `γ([a, b]) ⊆ U`, and its derivative vanishes almost everywhere by the chain rule at the times
  where `γ` is differentiable; Mathlib's
  `AbsolutelyContinuousOnInterval.const_of_ae_hasDerivAt_zero` concludes.
* `FlowAC.isLaw_iff_constAlongACFlows`: for a regular family the converse holds as well (the
  `C¹` solutions given by Peano's theorem are Lipschitz, hence absolutely continuous).
* `FlowAC.isLaw_iff_constAlongACFlows_graph`: the statement for networks with an activation which is
  continuous and `C¹` off finitely many kinks.
* `FlowAC.Lambda_const_of_posHomogeneous`: the statement of the introduction.
-/
import ConservationLaws.Appendix.FlowLaw
import ConservationLaws.Drift.Shared
import ConservationLaws.ForMathlib.PosHomogeneous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Appendix

namespace FlowAC

open scoped RealInnerProductSpace Gradient Topology NNReal
open Set Filter MeasureTheory FlowLaw

variable {E X ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype ι]

/-- `γ` is an **absolutely continuous solution of the gradient flow** `θ' = -∇L(θ)` in `U` on
`[a, b]`: it is absolutely continuous on `[a, b]` and stays in `U`, and for almost every
`t ∈ [a, b]` the training inputs are admissible at `γ(t)` and `γ'(t) = -∇L(γ(t))`. -/
def IsACFlow (F : Family E X ι) (U : Set E) {N : ℕ} (xs : Fin N → X) (ys : Fin N → ι → ℝ)
    (ℓ : (ι → ℝ) → (ι → ℝ) → ℝ) (a b : ℝ) (γ : ℝ → E) : Prop :=
  AbsolutelyContinuousOnInterval γ a b ∧ (∀ t ∈ uIcc a b, γ t ∈ U) ∧
    ∀ᵐ t, t ∈ uIcc a b → (∀ j, xs j ∈ F.dom (γ t)) ∧
      HasDerivAt γ (-(∇ (loss F xs ys ℓ) (γ t))) t

/-- `H` is **constant along every absolutely continuous solution** of the gradient flow in `U`,
for all finite data sets, all labels and all losses `ℓ(ŷ, y)` differentiable in `ŷ`. -/
def ConstAlongACFlows (F : Family E X ι) (U : Set E) (H : E → ℝ) : Prop :=
  ∀ (N : ℕ) (xs : Fin N → X) (ys : Fin N → ι → ℝ) (ℓ : (ι → ℝ) → (ι → ℝ) → ℝ),
    (∀ y, Differentiable ℝ fun ŷ => ℓ ŷ y) →
    ∀ (a b : ℝ) (γ : ℝ → E), IsACFlow F U xs ys ℓ a b γ →
      ∀ s ∈ uIcc a b, ∀ t ∈ uIcc a b, H (γ s) = H (γ t)

variable {F : Family E X ι}

/-- A `C¹` function on an open set is Lipschitz on every compact subset. -/
theorem exists_lipschitzOnWith_of_isCompact {U K : Set E} (hU : IsOpen U) {H : E → ℝ}
    (hH : ContDiffOn ℝ 1 H U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C, LipschitzOnWith C H K := by
  refine LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK fun x hx => ?_
  obtain ⟨C, t, ht, hC⟩ := (hH.contDiffAt (hU.mem_nhds (hKU hx))).exists_lipschitzOnWith
  exact ⟨C, t, nhdsWithin_le_nhds ht, hC⟩

/-- **A conservation law is constant along absolutely continuous gradient flows**
(`app-sec:setting`). Let the network functions be differentiable at admissible parameters, and let
`H` be a conservation law on `U`. Then `H` is constant along every absolutely continuous curve in
`U` along which, for almost every time, the training inputs are admissible and the gradient flow
equation `γ' = -∇L(γ)` holds, for all finite data sets and losses differentiable in `ŷ`. -/
theorem constAlongACFlows_of_isLaw
    (hdiff : ∀ θ, ∀ x ∈ F.dom θ, ∀ i, DifferentiableAt ℝ (fun θ' => F.f θ' x i) θ)
    {U : Set E} {H : E → ℝ} (hH : F.IsLaw U H) : ConstAlongACFlows F U H := by
  intro N xs ys ℓ hℓ a b γ ⟨hac, hU, hae⟩ s hs t ht
  have hHd : ∀ θ ∈ U, DifferentiableAt ℝ H θ := fun θ hθ =>
    (hH.contDiffOn.differentiableOn one_ne_zero).differentiableAt (hH.isOpen.mem_nhds hθ)
  -- `H ∘ γ` is absolutely continuous
  have hK : IsCompact (γ '' uIcc a b) := isCompact_uIcc.image_of_continuousOn hac.continuousOn
  obtain ⟨C, hC⟩ := exists_lipschitzOnWith_of_isCompact hH.isOpen hH.contDiffOn hK
    (image_subset_iff.2 hU)
  have hac' : AbsolutelyContinuousOnInterval (H ∘ γ) a b :=
    hC.comp_absolutelyContinuousOnInterval (mapsTo_image γ _) hac
  -- its derivative vanishes almost everywhere
  have hd0 : ∀ᵐ u, u ∈ uIcc a b → HasDerivAt (H ∘ γ) 0 u := by
    filter_upwards [hae] with u hu hmem
    obtain ⟨hx, hγd⟩ := hu hmem
    have h1 := (hHd _ (hU u hmem)).hasFDerivAt.comp_hasDerivAt u hγd
    refine h1.congr_deriv ?_
    rw [← inner_gradient_eq_fderiv, inner_neg_left, real_inner_comm,
      inner_gradient_loss_eq_zero hdiff (hH.gradient_mem_kernel (hU u hmem)) hℓ hx, neg_zero]
  obtain ⟨c, hc⟩ := hac'.const_of_ae_hasDerivAt_zero hd0
  exact (hc s hs).trans (hc t ht).symm

/-- **Conservation laws are the functions constant along all absolutely continuous gradient
flows** (`app-sec:setting`). For a regular family, an open set `U` and `H ∈ C¹(U)`: `H` is a
conservation law on `U` if and only if it is constant along every absolutely continuous curve in
`U` along which, for almost every time, the training inputs are admissible and `γ' = -∇L(γ)`,
for all finite data sets and all losses differentiable in `ŷ`. -/
theorem isLaw_iff_constAlongACFlows (hreg : F.IsRegular)
    (hdiff : ∀ θ, ∀ x ∈ F.dom θ, ∀ i, DifferentiableAt ℝ (fun θ' => F.f θ' x i) θ)
    {U : Set E} (hU : IsOpen U) {H : E → ℝ} (hH : ContDiffOn ℝ 1 H U) :
    F.IsLaw U H ↔ ConstAlongACFlows F U H := by
  refine ⟨constAlongACFlows_of_isLaw hdiff, fun hc => ?_⟩
  have hHd : ∀ θ ∈ U, DifferentiableAt ℝ H θ := fun θ hθ =>
    (hH.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hθ)
  refine ⟨hU, hH, fun θ₀ hθ₀ x hx i => ?_⟩
  set W := U ∩ {θ | x ∈ F.dom θ} with hW
  have hWo : IsOpen W := hU.inter (hreg.isOpen_dom x)
  set Vf : E → E := fun θ => -(F.field θ x i) with hVf
  have hVc : ContinuousOn Vf W :=
    ((hreg.continuousOn_field x i).mono inter_subset_right).neg
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hWo θ₀ ⟨hθ₀, hx⟩
  have hsub : Metric.closedBall θ₀ (ε / 2) ⊆ W :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  obtain ⟨T, hT, γ, hγ0, hγ⟩ :=
    exists_forall_mem_Icc_hasDerivAt_of_continuousOn (by linarith) (hVc.mono hsub)
  obtain ⟨M, hM⟩ := (isCompact_closedBall θ₀ (ε / 2)).exists_bound_of_continuousOn
    (hVc.mono hsub)
  -- one datum `x` and the coordinate loss `ℓ(ŷ, y) = ŷ_i`
  let xs : Fin 1 → X := fun _ => x
  let ys : Fin 1 → ι → ℝ := fun _ => 0
  let ℓ : (ι → ℝ) → (ι → ℝ) → ℝ := fun ŷ _ => ŷ i
  have hℓ : ∀ y, Differentiable ℝ fun ŷ => ℓ ŷ y := fun y =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).differentiable
  have hloss : loss F xs ys ℓ = fun θ => F.f θ x i := by
    funext θ; simp [loss, xs, ys, ℓ]
  -- the solution is Lipschitz, hence absolutely continuous
  have hlip : LipschitzOnWith (Real.toNNReal M) γ (Icc 0 T) := by
    refine (convex_Icc 0 T).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun t ht => (hγ t ht).2.hasDerivWithinAt) fun t ht => ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    exact (hM _ (hγ t ht).1).trans (Real.le_coe_toNNReal M)
  have hflow : IsACFlow F U xs ys ℓ 0 T γ := by
    refine ⟨(uIcc_of_le hT.le ▸ hlip).absolutelyContinuousOnInterval, fun t ht => ?_,
      Eventually.of_forall fun t ht => ?_⟩
    · rw [uIcc_of_le hT.le] at ht
      exact (hsub (hγ t ht).1).1
    · rw [uIcc_of_le hT.le] at ht
      refine ⟨fun _ => (hsub (hγ t ht).1).2, ?_⟩
      rw [hloss]
      exact (hγ t ht).2
  have hconst := hc 1 xs ys ℓ hℓ 0 T γ hflow
  -- the derivative of `H ∘ γ` at `0`
  have hd0 : HasDerivAt (fun t => H (γ t)) (fderiv ℝ H θ₀ (Vf θ₀)) 0 := by
    have h1 : HasDerivAt γ (Vf θ₀) 0 := by
      have := (hγ 0 ⟨le_rfl, hT.le⟩).2; rwa [hγ0] at this
    have h2 : HasFDerivAt H (fderiv ℝ H θ₀) (γ 0) := by
      rw [hγ0]; exact (hHd θ₀ hθ₀).hasFDerivAt
    exact h2.comp_hasDerivAt 0 h1
  have hd0' : HasDerivWithinAt (fun t => H (γ t)) 0 (Icc 0 T) 0 := by
    refine (hasDerivWithinAt_const (0 : ℝ) (Icc 0 T) (H (γ 0))).congr (fun t ht => ?_) rfl
    exact (hconst 0 (by rw [uIcc_of_le hT.le]; exact ⟨le_rfl, hT.le⟩) t
      (by rw [uIcc_of_le hT.le]; exact ht)).symm
  have huniq := (uniqueDiffOn_Icc hT 0 ⟨le_rfl, hT.le⟩).eq_deriv _
    hd0.hasDerivWithinAt hd0'
  rw [← inner_gradient_eq_fderiv] at huniq
  simp only [hVf, inner_neg_left, neg_eq_zero] at huniq
  rw [real_inner_comm]
  exact huniq

/-! ### Networks -/

section Networks

open Graph
open scoped Classical

variable {V : Type*} [Fintype V] {G : Graph V}

/-- **A conservation law of a network is a function constant along every absolutely continuous
gradient flow** (`app-sec:setting`). For an activation `σ` which is continuous and `C¹` off the
finite set `K` of kinks, an open set `U` and `H ∈ C¹(U)`: `H` is a conservation law on `U` if and
only if it is constant along every absolutely continuous curve in `U` along which, for almost
every time, the training inputs are admissible and `γ' = -∇L(γ)`, for all finite data sets and
all losses `ℓ(ŷ, y)` differentiable in `ŷ`. -/
theorem isLaw_iff_constAlongACFlows_graph {σ : ℝ → ℝ} {K : Set ℝ} (hσ : IsActivation σ K)
    {U : Set G.Param} (hU : IsOpen U) {H : G.Param → ℝ} (hH : ContDiffOn ℝ 1 H U) :
    (G.family σ K).IsLaw U H ↔ ConstAlongACFlows (G.family σ K) U H :=
  isLaw_iff_constAlongACFlows (G.isRegular_family hσ)
    (fun _ _ hx o => differentiableAt_pre (fun _ hz => hσ.differentiableAt hz) hx (o : V)) hU hH

/-- **The neuron laws of a positively homogeneous activation along trajectories that avoid kinks
almost everywhere in time** (the introduction). Let `σ` be positively homogeneous of degree `r`,
`σ(t z) = t^r σ(z)` for `t > 0`, so that its only kink is `0`, and let `v` be a hidden neuron.
Then `Λ_v = ½ (‖w_v‖² + b_v²) - r/2 ‖a_v‖²` is constant along every absolutely continuous curve
along which, for almost every time, no hidden pre-activation at a training input vanishes and
`γ' = -∇L(γ)`, for all finite data sets and all losses differentiable in `ŷ`. -/
theorem Lambda_const_of_posHomogeneous {σ : ℝ → ℝ} {r : ℝ} (hσ : IsPosHomogeneous σ r)
    {v : V} (hv : G.IsHidden v) :
    ConstAlongACFlows (G.family σ {0}) Set.univ (Lambda 1 0 r v) := by
  have hK : ∀ z, z ∉ ({0} : Set ℝ) → DifferentiableAt ℝ σ z := fun z hz =>
    hσ.differentiableAt (by simpa using hz)
  refine constAlongACFlows_of_isLaw (F := G.family σ {0})
    (fun _ _ hx o => differentiableAt_pre hK hx (o : V)) ?_
  refine ⟨isOpen_univ, (contDiff_Lambda 1 0 r v).contDiffOn, fun θ _ x hx o => ?_⟩
  rw [gradient_Lambda, Drift.inner_zeta_field_eq 1 0 r hK hv (Or.inr rfl) hx o]
  have hu : G.pre σ θ x v ≠ 0 := by simpa using hx v hv
  have : Drift.defect σ 1 0 r (G.pre σ θ x v) = 0 := by
    rw [Drift.defect, one_mul, add_zero, hσ.euler hu, sub_self]
  rw [this, mul_zero]

end Networks

end FlowAC

end Appendix

end ConservationLaws
