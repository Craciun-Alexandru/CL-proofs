/-
Conservation laws are the functions constant along all gradient flows.
Paper: `app-sec:setting` (sections/appendix/a-setting.tex), the paragraph after Definition
`app-def:law`, and `subsec:setting` (sections/results.tex); Lemma `app-s-lem:kernel` (b).

For a finite data set `x_1, …, x_N` with labels `y_1, …, y_N` and a loss `ℓ(ŷ, y)` which is
differentiable in `ŷ`, let `L(θ) = ∑_j ℓ(f_θ(x_j), y_j)`. A solution of the preconditioned
gradient flow `θ' = -P(θ) ∇L(θ)` in `U` on an interval `I` is a curve in `U` along which all
training inputs are admissible and which satisfies the equation on `I` (one-sided at the end
points of `I`). For a `C¹` function `H` on an open set `U`:

* `H` is constant along every such solution, for all data sets and losses, if and only if
  `P(θ)ᵀ ∇H(θ) ∈ N(θ)` for all `θ ∈ U` (`constAlongFlows_iff`). "If" is the chain rule.
  "Only if" uses one datum and the coordinate loss `ℓ(ŷ, y) = ŷ_i`, for which the vector field
  `-P(θ) X^i_x(θ)` is continuous near any admissible pair, and a solution through `θ` given by
  Peano's theorem (`exists_forall_mem_Icc_hasDerivAt_of_continuousOn`).
* With `P = 1`: `H` is a conservation law on `U` if and only if it is constant along the
  gradient flow of every such loss, for all finite data sets (`isLaw_iff_constAlongFlows`).
* Lemma `app-s-lem:kernel` (b): if `N(θ) = 0` on a dense subset of `U`, every `C¹` function
  constant along all flows `θ' = -P(θ) ∇L(θ)` with continuous, invertible `P(θ)` is locally
  constant (`eventually_eq_of_constAlongFlows`).

The family is required to be regular in the sense of the paper: the admissible parameters of
an input form an open set, on which `f_θ(x)` is differentiable in `θ` with continuous gradient.
Networks with an activation which is continuous and `C¹` off finitely many kinks are regular
(`Graph.isLaw_iff_constAlongFlows`).
-/
import ConservationLaws.ForMathlib.ODE.Peano
import ConservationLaws.NetworkRegularity

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Appendix

namespace FlowLaw

open scoped RealInnerProductSpace Gradient Topology
open Set Filter

variable {E X ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype ι]

/-- **The loss** `L(θ) = ∑_j ℓ(f_θ(x_j), y_j)` of a finite data set. -/
noncomputable def loss (F : Family E X ι) {N : ℕ} (xs : Fin N → X) (ys : Fin N → ι → ℝ)
    (ℓ : (ι → ℝ) → (ι → ℝ) → ℝ) (θ : E) : ℝ :=
  ∑ j, ℓ (F.f θ (xs j)) (ys j)

/-- `γ` is a **solution of the flow** `θ' = -P(θ) ∇L(θ)` in `U` on the interval `I`, along which
all training inputs are admissible. At the end points of `I` the derivative is one-sided. -/
def IsFlow (F : Family E X ι) (P : E → E →L[ℝ] E) (U : Set E) {N : ℕ} (xs : Fin N → X)
    (ys : Fin N → ι → ℝ) (ℓ : (ι → ℝ) → (ι → ℝ) → ℝ) (I : Set ℝ) (γ : ℝ → E) : Prop :=
  ∀ t ∈ I, γ t ∈ U ∧ (∀ j, xs j ∈ F.dom (γ t)) ∧
    HasDerivWithinAt γ (-(P (γ t) (∇ (loss F xs ys ℓ) (γ t)))) I t

/-- `H` is **constant along every solution** of `θ' = -P(θ) ∇L(θ)` in `U`, for all finite data
sets, all labels and all losses `ℓ(ŷ, y)` differentiable in `ŷ`. -/
def ConstAlongFlows (F : Family E X ι) (P : E → E →L[ℝ] E) (U : Set E) (H : E → ℝ) : Prop :=
  ∀ (N : ℕ) (xs : Fin N → X) (ys : Fin N → ι → ℝ) (ℓ : (ι → ℝ) → (ι → ℝ) → ℝ),
    (∀ y, Differentiable ℝ fun ŷ => ℓ ŷ y) →
    ∀ (I : Set ℝ) (γ : ℝ → E), I.OrdConnected → IsFlow F P U xs ys ℓ I γ →
      ∀ s ∈ I, ∀ t ∈ I, H (γ s) = H (γ t)

variable {F : Family E X ι}

/-- A vector of `N(θ)` is orthogonal to the gradient of every loss, at a parameter at which
the training inputs are admissible. -/
theorem inner_gradient_loss_eq_zero
    (hdiff : ∀ θ, ∀ x ∈ F.dom θ, ∀ i, DifferentiableAt ℝ (fun θ' => F.f θ' x i) θ)
    {θ w : E} (hw : w ∈ F.kernel θ) {N : ℕ} {xs : Fin N → X} {ys : Fin N → ι → ℝ}
    {ℓ : (ι → ℝ) → (ι → ℝ) → ℝ} (hℓ : ∀ y, Differentiable ℝ fun ŷ => ℓ ŷ y)
    (hx : ∀ j, xs j ∈ F.dom θ) : ⟪w, ∇ (loss F xs ys ℓ) θ⟫ = 0 := by
  rw [inner_gradient_eq_fderiv]
  have hΦ : ∀ j, HasFDerivAt (fun θ' => F.f θ' (xs j))
      (ContinuousLinearMap.pi fun i => fderiv ℝ (fun θ' => F.f θ' (xs j) i) θ) θ :=
    fun j => hasFDerivAt_pi.2 fun i => (hdiff θ (xs j) (hx j) i).hasFDerivAt
  have hL := HasFDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    ((hℓ (ys j)) (F.f θ (xs j))).hasFDerivAt.comp θ (hΦ j)
  have hfun : loss F xs ys ℓ = fun θ' => ∑ j, ℓ (F.f θ' (xs j)) (ys j) := rfl
  have hL' := hL.fderiv
  simp only [Function.comp_def] at hL'
  rw [hfun, hL']
  have hz : ∀ j, (ContinuousLinearMap.pi fun i => fderiv ℝ (fun θ' => F.f θ' (xs j) i) θ) w
      = 0 := fun j => by
    funext i
    exact (Family.mem_kernel_iff_fderiv F).mp hw (xs j) (hx j) i
  simp [hz]

/-- **The functions constant along all flows** `θ' = -P(θ) ∇L(θ)`. For a regular family, a
continuous `P`, an open set `U` and `H ∈ C¹(U)`: `H` is constant along every solution in `U`, for
all finite data sets and all differentiable losses, if and only if `P(θ)ᵀ ∇H(θ) ∈ N(θ)` for all
`θ ∈ U`. -/
theorem constAlongFlows_iff (hreg : F.IsRegular)
    (hdiff : ∀ θ, ∀ x ∈ F.dom θ, ∀ i, DifferentiableAt ℝ (fun θ' => F.f θ' x i) θ)
    {P : E → E →L[ℝ] E} (hP : Continuous P) {U : Set E} (hU : IsOpen U) {H : E → ℝ}
    (hH : ContDiffOn ℝ 1 H U) :
    ConstAlongFlows F P U H ↔
      ∀ θ ∈ U, ContinuousLinearMap.adjoint (P θ) (∇ H θ) ∈ F.kernel θ := by
  have hHd : ∀ θ ∈ U, DifferentiableAt ℝ H θ := fun θ hθ =>
    (hH.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hθ)
  constructor
  · intro hc θ₀ hθ₀ x hx i
    set W := U ∩ {θ | x ∈ F.dom θ} with hW
    have hWo : IsOpen W := hU.inter (hreg.isOpen_dom x)
    set Vf : E → E := fun θ => -(P θ (F.field θ x i)) with hVf
    have hVc : ContinuousOn Vf W :=
      ((hP.continuousOn.clm_apply ((hreg.continuousOn_field x i).mono
        inter_subset_right)).neg)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hWo θ₀ ⟨hθ₀, hx⟩
    have hsub : Metric.closedBall θ₀ (ε / 2) ⊆ W :=
      (Metric.closedBall_subset_ball (by linarith)).trans hball
    obtain ⟨T, hT, γ, hγ0, hγ⟩ :=
      exists_forall_mem_Icc_hasDerivAt_of_continuousOn (by linarith) (hVc.mono hsub)
    -- one datum `x` and the coordinate loss `ℓ(ŷ, y) = ŷ_i`
    let xs : Fin 1 → X := fun _ => x
    let ys : Fin 1 → ι → ℝ := fun _ => 0
    let ℓ : (ι → ℝ) → (ι → ℝ) → ℝ := fun ŷ _ => ŷ i
    have hℓ : ∀ y, Differentiable ℝ fun ŷ => ℓ ŷ y := fun y =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).differentiable
    have hloss : loss F xs ys ℓ = fun θ => F.f θ x i := by
      funext θ; simp [loss, xs, ys, ℓ]
    have hflow : IsFlow F P U xs ys ℓ (Icc 0 T) γ := by
      intro t ht
      obtain ⟨hmem, hd⟩ := hγ t ht
      refine ⟨(hsub hmem).1, fun _ => (hsub hmem).2, ?_⟩
      rw [hloss]
      exact hd.hasDerivWithinAt
    have hconst := hc 1 xs ys ℓ hℓ (Icc 0 T) γ ordConnected_Icc hflow
    -- the derivative of `H ∘ γ` at `0`
    have hd0 : HasDerivAt (fun t => H (γ t)) (fderiv ℝ H θ₀ (Vf θ₀)) 0 := by
      have h1 : HasDerivAt γ (Vf θ₀) 0 := by
        have := (hγ 0 ⟨le_rfl, hT.le⟩).2; rwa [hγ0] at this
      have h2 : HasFDerivAt H (fderiv ℝ H θ₀) (γ 0) := by
        rw [hγ0]; exact (hHd θ₀ hθ₀).hasFDerivAt
      exact h2.comp_hasDerivAt 0 h1
    have hd0' : HasDerivWithinAt (fun t => H (γ t)) 0 (Icc 0 T) 0 := by
      refine (hasDerivWithinAt_const (0 : ℝ) (Icc 0 T) (H (γ 0))).congr (fun t ht => ?_) rfl
      exact (hconst 0 ⟨le_rfl, hT.le⟩ t ht).symm
    have huniq := (uniqueDiffOn_Icc hT 0 ⟨le_rfl, hT.le⟩).eq_deriv _
      hd0.hasDerivWithinAt hd0'
    rw [← inner_gradient_eq_fderiv] at huniq
    simp only [hVf, inner_neg_left, neg_eq_zero] at huniq
    rw [real_inner_comm, ContinuousLinearMap.adjoint_inner_right]
    simpa [real_inner_comm] using huniq
  · intro hker N xs ys ℓ hℓ I γ hI hflow s hs t ht
    -- the derivative of `H ∘ γ` vanishes on `I`
    have hd : ∀ u ∈ I, HasDerivWithinAt (fun t => H (γ t)) 0 I u := by
      intro u hu
      obtain ⟨hmem, hx, hγd⟩ := hflow u hu
      have h1 := (hHd _ hmem).hasFDerivAt.comp_hasDerivWithinAt u hγd
      refine h1.congr_deriv ?_
      rw [← inner_gradient_eq_fderiv, inner_neg_left, real_inner_comm,
        ← ContinuousLinearMap.adjoint_inner_left, inner_gradient_loss_eq_zero hdiff (hker _ hmem) hℓ hx, neg_zero]
    -- constancy on `[s, t]`
    have key : ∀ a ∈ I, ∀ b ∈ I, a ≤ b → H (γ b) = H (γ a) := by
      intro a ha b hb hab
      have hsub : Icc a b ⊆ I := hI.out ha hb
      refine constant_of_has_deriv_right_zero (f := fun t => H (γ t)) ?_ ?_ b ⟨hab, le_rfl⟩
      · exact fun u hu => ((hd u (hsub hu)).continuousWithinAt).mono hsub
      · intro u hu
        refine (hd u (hsub (Ico_subset_Icc_self hu))).mono_of_mem_nhdsWithin ?_
        exact mem_of_superset (Icc_mem_nhdsGE hu.2) fun v hv =>
          hsub ⟨(Ico_subset_Icc_self hu).1.trans hv.1, hv.2⟩
    rcases le_total s t with hst | hts
    · exact (key s hs t ht hst).symm
    · exact key t ht s hs hts

/-- **A conservation law is a function constant along every gradient flow** (`app-sec:setting`,
`subsec:setting`). For a regular family, an open set `U` and `H ∈ C¹(U)`: `H` is a conservation
law on `U` if and only if it is constant along every solution of `θ' = -∇L(θ)` in `U`, for all
finite data sets and all losses `ℓ(ŷ, y)` differentiable in `ŷ`. -/
theorem isLaw_iff_constAlongFlows (hreg : F.IsRegular)
    (hdiff : ∀ θ, ∀ x ∈ F.dom θ, ∀ i, DifferentiableAt ℝ (fun θ' => F.f θ' x i) θ)
    {U : Set E} (hU : IsOpen U) {H : E → ℝ} (hH : ContDiffOn ℝ 1 H U) :
    F.IsLaw U H ↔ ConstAlongFlows F (fun _ => ContinuousLinearMap.id ℝ E) U H := by
  rw [constAlongFlows_iff hreg hdiff continuous_const hU hH, Family.isLaw_iff]
  simp [hU, hH, ContinuousLinearMap.adjoint_id]

/-- **Lemma `app-s-lem:kernel` (b).** For a regular family, let `P` be continuous with `P(θ)`
invertible for `θ ∈ U`, and let `N(θ) = 0` for all `θ` in a subset `S` of `U` which is dense in
`U`. Then every `H ∈ C¹(U)` which is constant along every solution of `θ' = -P(θ) ∇L(θ)` in `U`,
for all finite data sets and differentiable losses, is locally constant on `U`. -/
theorem eventually_eq_of_constAlongFlows (hreg : F.IsRegular)
    (hdiff : ∀ θ, ∀ x ∈ F.dom θ, ∀ i, DifferentiableAt ℝ (fun θ' => F.f θ' x i) θ)
    {P : E → E →L[ℝ] E} (hP : Continuous P) {U S : Set E} (hU : IsOpen U)
    (hPinv : ∀ θ ∈ U, Function.Bijective (P θ)) {H : E → ℝ} (hH : ContDiffOn ℝ 1 H U)
    (hc : ConstAlongFlows F P U H) (hS : U ⊆ closure S)
    (hN : ∀ θ ∈ S, θ ∈ U → F.kernel θ = ⊥) {θ : E} (hθ : θ ∈ U) :
    ∀ᶠ θ' in 𝓝 θ, H θ' = H θ := by
  have hker := (constAlongFlows_iff hreg hdiff hP hU hH).mp hc
  refine Family.eventually_eq_of_adjoint_gradient_mem_kernel hU hH P (fun θ₁ h₁ => ?_) hker hS
    hN hθ
  intro w w' hww'
  rw [← sub_eq_zero]
  have h0 : ContinuousLinearMap.adjoint (P θ₁) (w - w') = 0 := by rw [map_sub, hww', sub_self]
  obtain ⟨v, hv⟩ := (hPinv θ₁ h₁).2 (w - w')
  have := congrArg (fun z => ⟪z, v⟫) h0
  simp only [ContinuousLinearMap.adjoint_inner_left, inner_zero_left, hv] at this
  exact inner_self_eq_zero.mp this

end FlowLaw

end Appendix

/-! ### Networks -/

namespace Graph

open Appendix.FlowLaw
open scoped Classical Topology

variable {V : Type*} [Fintype V] {G : Graph V}

/-- **A conservation law of a network is a function constant along every gradient flow**
(`app-sec:setting`, `subsec:setting`). For an activation `σ` which is continuous and `C¹` off
the finite set `K` of kinks, an open set `U` and `H ∈ C¹(U)`: `H` is a conservation law on `U` if
and only if it is constant along every solution of `θ' = -∇L(θ)` in `U` along which the
training inputs are admissible, for all finite data sets and all losses `ℓ(ŷ, y)`
differentiable in `ŷ`. -/
theorem isLaw_iff_constAlongFlows {σ : ℝ → ℝ} {K : Set ℝ} (hσ : IsActivation σ K)
    {U : Set G.Param} (hU : IsOpen U) {H : G.Param → ℝ} (hH : ContDiffOn ℝ 1 H U) :
    (G.family σ K).IsLaw U H ↔
      ConstAlongFlows (G.family σ K) (fun _ => ContinuousLinearMap.id ℝ G.Param) U H :=
  Appendix.FlowLaw.isLaw_iff_constAlongFlows (G.isRegular_family hσ)
    (fun _ _ hx o => differentiableAt_pre (fun _ hz => hσ.differentiableAt hz) hx (o : V)) hU hH

/-- **Lemma `app-s-lem:kernel` (b) for networks.** Let `σ` be continuous and `C¹` off the finite
set `K`, let `P` be continuous with `P(θ)` invertible on `U`, and let `N(θ) = 0` on a subset of
`U` dense in `U`. Then every `H ∈ C¹(U)` constant along every solution of
`θ' = -P(θ) ∇L(θ)` in `U`, for all finite data sets and differentiable losses, is locally
constant on `U`. -/
theorem eventually_eq_of_constAlongFlows {σ : ℝ → ℝ} {K : Set ℝ} (hσ : IsActivation σ K)
    {P : G.Param → G.Param →L[ℝ] G.Param} (hP : Continuous P) {U S : Set G.Param}
    (hU : IsOpen U) (hPinv : ∀ θ ∈ U, Function.Bijective (P θ)) {H : G.Param → ℝ}
    (hH : ContDiffOn ℝ 1 H U) (hc : ConstAlongFlows (G.family σ K) P U H)
    (hS : U ⊆ closure S) (hN : ∀ θ ∈ S, θ ∈ U → (G.family σ K).kernel θ = ⊥) {θ : G.Param}
    (hθ : θ ∈ U) : ∀ᶠ θ' in 𝓝 θ, H θ' = H θ :=
  Appendix.FlowLaw.eventually_eq_of_constAlongFlows (G.isRegular_family hσ)
    (fun _ _ hx o => differentiableAt_pre (fun _ hz => hσ.differentiableAt hz) hx (o : V)) hP hU
    hPinv hH hc hS hN hθ

end Graph

end ConservationLaws
