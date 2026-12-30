/-
The abstract setting: conservation laws of a parametrized family of functions, and the
kernel of the tangent map.
Paper: `subsec:setting` (sections/results.tex) and Appendix A
(sections/appendix/a-setting.tex): Definition `app-def:law`, the kernel `N(θ)`,
Lemma `app-s-lem:kernel`, Lemma `app-s-lem:sub`.

Design decision D1: everything in Appendix A holds for any family `f : Θ → X → (ι → ℝ)` with
`Θ` a finite-dimensional real inner product space, and is formalized at that level. A network
is an instance (`Network.lean`). The set `dom θ ⊆ X` is the set `𝒳_θ` of the admissible inputs
at the parameter `θ` (for a network: the inputs at which no pre-activation is a kink).
-/
import ConservationLaws.Euclidean
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

namespace ConservationLaws

open scoped RealInnerProductSpace Gradient Topology
open Set Filter

/-- A parametrized family of functions `f_θ : X → ℝ^ι`, `θ ∈ E`, together with the set
`dom θ = 𝒳_θ` of admissible inputs at each parameter. -/
structure Family (E X ι : Type*) where
  /-- The function `f_θ(x)`, with components `f^i_θ(x)`. -/
  f : E → X → ι → ℝ
  /-- The set `𝒳_θ` of inputs for which statements about `∇_θ f_θ(x)` are meant. -/
  dom : E → Set X

namespace Family

variable {E X ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable (F : Family E X ι)

/-- The vector `X^i_x(θ) = ∇_θ f^i_θ(x)`. -/
noncomputable def field (θ : E) (x : X) (i : ι) : E := ∇ (fun θ' => F.f θ' x i) θ

/-- The set of the vectors `X^i_x(θ)`, `x ∈ 𝒳_θ`. -/
def fields (θ : E) : Set E := {w | ∃ x ∈ F.dom θ, ∃ i, w = F.field θ x i}

/-- **The kernel of the tangent map**, `N(θ) = {v : ⟨v, X^i_x(θ)⟩ = 0 for all x ∈ 𝒳_θ, i}`
(`subsec:setting`, Appendix A). -/
noncomputable def kernel (θ : E) : Submodule ℝ E where
  carrier := {v | ∀ x ∈ F.dom θ, ∀ i, ⟪v, F.field θ x i⟫ = 0}
  add_mem' := by
    intro a b ha hb x hx i
    rw [inner_add_left, ha x hx i, hb x hx i, add_zero]
  zero_mem' := fun x _ i => inner_zero_left _
  smul_mem' := by
    intro c a ha x hx i
    rw [inner_smul_left, ha x hx i, mul_zero]

theorem mem_kernel_iff {θ v : E} :
    v ∈ F.kernel θ ↔ ∀ x ∈ F.dom θ, ∀ i, ⟪v, F.field θ x i⟫ = 0 := Iff.rfl

/-- `N(θ)` is the orthogonal complement of the span of the vectors `X^i_x(θ)`. -/
theorem kernel_eq_orthogonal (θ : E) : F.kernel θ = (Submodule.span ℝ (F.fields θ))ᗮ := by
  ext v
  rw [Submodule.mem_orthogonal, mem_kernel_iff]
  constructor
  · intro h u hu
    induction hu using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨x, hx, i, rfl⟩ := hw
      rw [real_inner_comm]; exact h x hx i
    | zero => exact inner_zero_left _
    | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
    | smul c a _ ha => rw [inner_smul_left, ha, mul_zero]
  · intro h x hx i
    rw [real_inner_comm]
    exact h _ (Submodule.subset_span ⟨x, hx, i, rfl⟩)

/-- If `f` is differentiable in `θ`, then `v ∈ N(θ)` means that the derivative of
`θ ↦ f^i_θ(x)` in the direction `v` vanishes: `N(θ)` is the kernel of the tangent map
`T_θ(v) = (d/ds) f_{θ + s v}|_{s = 0}`. -/
theorem mem_kernel_iff_fderiv {θ v : E} :
    v ∈ F.kernel θ ↔ ∀ x ∈ F.dom θ, ∀ i, fderiv ℝ (fun θ' => F.f θ' x i) θ v = 0 := by
  have key : ∀ x i, ⟪v, F.field θ x i⟫ = fderiv ℝ (fun θ' => F.f θ' x i) θ v := by
    intro x i
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply
  simp only [mem_kernel_iff, key]

/-- **Conservation law** (Definition `app-def:law`, `subsec:setting`): `U` is open,
`H ∈ C¹(U)`, and `⟨∇H(θ), X^i_x(θ)⟩ = 0` for all `θ ∈ U`, all `x ∈ 𝒳_θ` and all `i`. -/
structure IsLaw (U : Set E) (H : E → ℝ) : Prop where
  isOpen : IsOpen U
  contDiffOn : ContDiffOn ℝ 1 H U
  orth : ∀ θ ∈ U, ∀ x ∈ F.dom θ, ∀ i, ⟪∇ H θ, F.field θ x i⟫ = 0

variable {F}

/-- **Lemma `app-s-lem:kernel`, first statement.** `H ∈ C¹(U)` is a conservation law on `U` if
and only if `∇H(θ) ∈ N(θ)` for all `θ ∈ U`. -/
theorem isLaw_iff {U : Set E} {H : E → ℝ} :
    F.IsLaw U H ↔ IsOpen U ∧ ContDiffOn ℝ 1 H U ∧ ∀ θ ∈ U, ∇ H θ ∈ F.kernel θ :=
  ⟨fun h => ⟨h.isOpen, h.contDiffOn, h.orth⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

theorem IsLaw.gradient_mem_kernel {U : Set E} {H : E → ℝ} (h : F.IsLaw U H) {θ : E}
    (hθ : θ ∈ U) : ∇ H θ ∈ F.kernel θ := h.orth θ hθ

/-- The gradient of a `C¹` function on an open set is continuous. -/
theorem continuousOn_gradient {U : Set E} {H : E → ℝ} (hU : IsOpen U)
    (hH : ContDiffOn ℝ 1 H U) : ContinuousOn (∇ H) U :=
  (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
    (hH.continuousOn_fderiv_of_isOpen hU le_rfl)

theorem fderiv_eq_zero_of_gradient_eq_zero {H : E → ℝ} {θ : E} (h : ∇ H θ = 0) :
    fderiv ℝ H θ = 0 := by
  have : (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ H θ) = 0 := h
  simpa using this

/-- A `C¹` function on an open set whose gradient vanishes there is locally constant. -/
theorem eventually_eq_of_gradient_eq_zero {U : Set E} {H : E → ℝ} (hU : IsOpen U)
    (hH : ContDiffOn ℝ 1 H U) (h0 : ∀ θ ∈ U, ∇ H θ = 0) {θ : E} (hθ : θ ∈ U) :
    ∀ᶠ θ' in 𝓝 θ, H θ' = H θ := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU θ hθ
  filter_upwards [Metric.ball_mem_nhds θ hε] with θ' hθ'
  refine (convex_ball θ ε).is_const_of_fderivWithin_eq_zero
    ((hH.differentiableOn one_ne_zero).mono hball) ?_ hθ' (Metric.mem_ball_self hε)
  intro y hy
  rw [fderivWithin_of_isOpen Metric.isOpen_ball hy]
  exact fderiv_eq_zero_of_gradient_eq_zero (h0 y (hball hy))

/-- A `C¹` function on a connected open set whose gradient vanishes there is constant. -/
theorem eq_of_gradient_eq_zero_of_isPreconnected {U : Set E} {H : E → ℝ} (hU : IsOpen U)
    (hconn : IsPreconnected U) (hH : ContDiffOn ℝ 1 H U) (h0 : ∀ θ ∈ U, ∇ H θ = 0)
    {θ θ' : E} (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' :=
  hU.is_const_of_fderiv_eq_zero hconn (hH.differentiableOn one_ne_zero)
    (fun y hy => fderiv_eq_zero_of_gradient_eq_zero (h0 y hy)) hθ hθ'

/-- If the gradient of a law lies in a subspace which vanishes on a dense subset, the
gradient vanishes. Common part of Lemma `app-s-lem:kernel` (a) and (b). -/
theorem gradient_eq_zero_of_dense {U S : Set E} {H : E → ℝ} (hU : IsOpen U)
    (hH : ContDiffOn ℝ 1 H U) (hS : U ⊆ closure S)
    (h : ∀ θ ∈ S, θ ∈ U → ∇ H θ = 0) {θ : E} (hθ : θ ∈ U) : ∇ H θ = 0 := by
  by_contra hne
  have hcont : ContinuousAt (∇ H) θ :=
    (continuousOn_gradient hU hH).continuousAt (hU.mem_nhds hθ)
  have hev : ∀ᶠ θ' in 𝓝 θ, θ' ∈ U ∧ ∇ H θ' ≠ 0 :=
    (hU.eventually_mem hθ).and (hcont.eventually_ne hne)
  obtain ⟨θ', hθ'S, hθ'U, hθ'ne⟩ :=
    ((mem_closure_iff_frequently.mp (hS hθ)).and_eventually hev).exists
  exact hθ'ne (h θ' hθ'S hθ'U)

/-- **Lemma `app-s-lem:kernel` (a).** If `N(θ) = 0` for all `θ` in a dense subset of `U`, then
every conservation law on `U` is locally constant. -/
theorem IsLaw.eventually_eq_of_kernel_eq_bot {U S : Set E} {H : E → ℝ} (hH : F.IsLaw U H)
    (hS : U ⊆ closure S) (hN : ∀ θ ∈ S, θ ∈ U → F.kernel θ = ⊥) {θ : E} (hθ : θ ∈ U) :
    ∀ᶠ θ' in 𝓝 θ, H θ' = H θ := by
  refine eventually_eq_of_gradient_eq_zero hH.isOpen hH.contDiffOn (fun θ₁ hθ₁ => ?_) hθ
  refine gradient_eq_zero_of_dense hH.isOpen hH.contDiffOn hS (fun θ₂ h₂S h₂U => ?_) hθ₁
  have := hH.gradient_mem_kernel h₂U
  rwa [hN θ₂ h₂S h₂U, Submodule.mem_bot] at this

/-- Lemma `app-s-lem:kernel` (a) on a connected open set: the law is constant. -/
theorem IsLaw.eq_of_kernel_eq_bot {U S : Set E} {H : E → ℝ} (hH : F.IsLaw U H)
    (hconn : IsPreconnected U) (hS : U ⊆ closure S)
    (hN : ∀ θ ∈ S, θ ∈ U → F.kernel θ = ⊥) {θ θ' : E} (hθ : θ ∈ U) (hθ' : θ' ∈ U) :
    H θ = H θ' := by
  refine eq_of_gradient_eq_zero_of_isPreconnected hH.isOpen hconn hH.contDiffOn
    (fun θ₁ hθ₁ => ?_) hθ hθ'
  refine gradient_eq_zero_of_dense hH.isOpen hH.contDiffOn hS (fun θ₂ h₂S h₂U => ?_) hθ₁
  have := hH.gradient_mem_kernel h₂U
  rwa [hN θ₂ h₂S h₂U, Submodule.mem_bot] at this

/-- **Lemma `app-s-lem:kernel` (b).** The same holds for the functions which are constant
along every flow `θ' = -P(θ) ∇L(θ)` with invertible `P(θ)`: by the paper these are the `C¹`
functions `H` with `P(θ)ᵀ ∇H(θ) ∈ N(θ)`, and this is the hypothesis `hP` here. (The flows
themselves are not formalized.) -/
theorem eventually_eq_of_adjoint_gradient_mem_kernel {U S : Set E} {H : E → ℝ} (hU : IsOpen U)
    (hH : ContDiffOn ℝ 1 H U) (P : E → E →L[ℝ] E)
    (hPinj : ∀ θ ∈ U, Function.Injective (ContinuousLinearMap.adjoint (P θ)))
    (hP : ∀ θ ∈ U, ContinuousLinearMap.adjoint (P θ) (∇ H θ) ∈ F.kernel θ)
    (hS : U ⊆ closure S) (hN : ∀ θ ∈ S, θ ∈ U → F.kernel θ = ⊥) {θ : E} (hθ : θ ∈ U) :
    ∀ᶠ θ' in 𝓝 θ, H θ' = H θ := by
  refine eventually_eq_of_gradient_eq_zero hU hH (fun θ₁ hθ₁ => ?_) hθ
  refine gradient_eq_zero_of_dense hU hH hS (fun θ₂ h₂S h₂U => ?_) hθ₁
  have := hP θ₂ h₂U
  rw [hN θ₂ h₂S h₂U, Submodule.mem_bot] at this
  exact hPinj θ₂ h₂U (this.trans (map_zero _).symm)

/-! ### Semicontinuity of the dimension of the kernel -/

section finite

variable [FiniteDimensional ℝ E]

open Module

/-- The regularity which the paper uses for networks in the proof of
Lemma `app-s-lem:kernel` (c): for every input `x` the set of parameters `θ` with `x ∈ 𝒳_θ`
is open, and `θ ↦ X^i_x(θ)` is continuous on it. -/
structure IsRegular (F : Family E X ι) : Prop where
  isOpen_dom : ∀ x, IsOpen {θ | x ∈ F.dom θ}
  continuousOn_field : ∀ x i, ContinuousOn (fun θ => F.field θ x i) {θ | x ∈ F.dom θ}

/-- Finitely many of the vectors `X^i_x(θ₀)` which form a basis of their span. -/
theorem exists_basis_fields (F : Family E X ι) (θ₀ : E) :
    ∃ (k : ℕ) (xs : Fin k → X) (is : Fin k → ι), (∀ j, xs j ∈ F.dom θ₀) ∧
      LinearIndependent ℝ (fun j => F.field θ₀ (xs j) (is j)) ∧
      k + finrank ℝ (F.kernel θ₀) = finrank ℝ E := by
  obtain ⟨b, hbsub, hbspan, hbli⟩ := exists_linearIndependent ℝ (F.fields θ₀)
  have hfin : b.Finite := hbli.setFinite
  have : Fintype b := hfin.fintype
  choose xw hxw iw hiw using fun w : b => hbsub w.2
  let e := Fintype.equivFin b
  refine ⟨Fintype.card b, fun j => xw (e.symm j), fun j => iw (e.symm j),
    fun j => hxw _, ?_, ?_⟩
  · have : (fun j => F.field θ₀ (xw (e.symm j)) (iw (e.symm j))) = (fun w : b => (w : E)) ∘ e.symm := by
      funext j; exact (hiw (e.symm j)).symm
    rw [this]
    exact hbli.comp _ e.symm.injective
  · have h1 : finrank ℝ (Submodule.span ℝ (F.fields θ₀)) = Fintype.card b := by
      rw [← hbspan]
      have := finrank_span_eq_card hbli
      rwa [Subtype.range_coe] at this
    have h2 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ (F.fields θ₀))
    rw [← kernel_eq_orthogonal, h1] at h2
    exact h2

/-- If `k` of the vectors `X^i_x(θ)` are linearly independent, then `dim N(θ) ≤ D - k`. -/
theorem finrank_kernel_add_le (F : Family E X ι) {θ : E} {k : ℕ} {xs : Fin k → X}
    {is : Fin k → ι} (hdom : ∀ j, xs j ∈ F.dom θ)
    (hli : LinearIndependent ℝ (fun j => F.field θ (xs j) (is j))) :
    k + finrank ℝ (F.kernel θ) ≤ finrank ℝ E := by
  have h1 : finrank ℝ (Submodule.span ℝ (range fun j => F.field θ (xs j) (is j))) = k := by
    simpa using finrank_span_eq_card hli
  have hle : Submodule.span ℝ (range fun j => F.field θ (xs j) (is j))
      ≤ Submodule.span ℝ (F.fields θ) := by
    refine Submodule.span_mono ?_
    rintro _ ⟨j, rfl⟩
    exact ⟨xs j, hdom j, is j, rfl⟩
  have h2 := Submodule.finrank_mono hle
  have h3 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ (F.fields θ))
  rw [← kernel_eq_orthogonal] at h3
  omega

/-- **Lemma `app-s-lem:kernel` (c).** Every `θ₀` has a neighbourhood on which
`dim N(θ) ≤ dim N(θ₀)`. -/
theorem IsRegular.eventually_finrank_kernel_le (hF : F.IsRegular) (θ₀ : E) :
    ∀ᶠ θ in 𝓝 θ₀, finrank ℝ (F.kernel θ) ≤ finrank ℝ (F.kernel θ₀) := by
  obtain ⟨k, xs, is, hdom, hli, hk⟩ := F.exists_basis_fields θ₀
  have hdom' : ∀ᶠ θ in 𝓝 θ₀, ∀ j, xs j ∈ F.dom θ :=
    eventually_all.mpr fun j => (hF.isOpen_dom (xs j)).eventually_mem (hdom j)
  have hcont : ContinuousAt (fun θ => fun j => F.field θ (xs j) (is j)) θ₀ :=
    continuousAt_pi.mpr fun j => (hF.continuousOn_field (xs j) (is j)).continuousAt
      ((hF.isOpen_dom (xs j)).mem_nhds (hdom j))
  have hli' : ∀ᶠ θ in 𝓝 θ₀, LinearIndependent ℝ (fun j => F.field θ (xs j) (is j)) :=
    hcont.eventually (isOpen_setOfPred_linearIndependent.mem_nhds hli)
  filter_upwards [hdom', hli'] with θ h1 h2
  have := F.finrank_kernel_add_le h1 h2
  omega

/-- In particular the set `{θ : N(θ) = 0}` is open (Lemma `app-s-lem:kernel` (c)). -/
theorem IsRegular.isOpen_kernel_eq_bot (hF : F.IsRegular) : IsOpen {θ | F.kernel θ = ⊥} := by
  rw [isOpen_iff_mem_nhds]
  intro θ₀ hθ₀
  have h0 : finrank ℝ (F.kernel θ₀) = 0 := by
    rw [show F.kernel θ₀ = ⊥ from hθ₀]; exact finrank_bot ℝ E
  filter_upwards [hF.eventually_finrank_kernel_le θ₀] with θ hθ
  exact Submodule.finrank_eq_zero.mp (by omega)

/-! ### Analytic families: Lemma `app-s-lem:generic` -/

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- The complement of the zero set of an analytic function `g ≠ 0` on `E` is dense: a property
which holds where `g ≠ 0` holds *for generic `θ`* ("outside of a proper analytic subset"). -/
theorem dense_ne_zero_of_analytic {g : E → ℝ} (hg : AnalyticOnNhd ℝ g univ) {θ₀ : E}
    (h0 : g θ₀ ≠ 0) : Dense {θ | g θ ≠ 0} := by
  rw [dense_iff_inter_open]
  intro V hV hVne
  by_contra hempty
  obtain ⟨θ₁, hθ₁⟩ := hVne
  have hz : g =ᶠ[𝓝 θ₁] 0 := by
    filter_upwards [hV.mem_nhds hθ₁] with θ hθ
    by_contra hne
    exact hempty ⟨θ, hθ, hne⟩
  exact h0 (hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (mem_univ θ₁) hz (mem_univ θ₀))

/-- **Lemma `app-s-lem:generic`, abstract form.** Let all inputs be admissible at all
parameters and let the vectors `X^i_x(θ)` be analytic functions of `θ` (for a network: `σ`
real-analytic). If `dim N(θ₀) ≤ n` for one `θ₀`, then there is an analytic function `g` on `E`
with `g(θ₀) ≠ 0` such that `dim N(θ) ≤ n` wherever `g(θ) ≠ 0`, that is, outside of a proper
analytic subset. -/
theorem exists_analytic_finrank_kernel_le (F : Family E X ι) (hdom : ∀ θ x, x ∈ F.dom θ)
    (han : ∀ x i, AnalyticOnNhd ℝ (fun θ => F.field θ x i) univ) {θ₀ : E} {n : ℕ}
    (hn : finrank ℝ (F.kernel θ₀) ≤ n) :
    ∃ g : E → ℝ, AnalyticOnNhd ℝ g univ ∧ g θ₀ ≠ 0 ∧
      ∀ θ, g θ ≠ 0 → finrank ℝ (F.kernel θ) ≤ n := by
  classical
  obtain ⟨k, xs, is, -, hli, hk⟩ := F.exists_basis_fields θ₀
  set v : E → Fin k → E := fun θ j => F.field θ (xs j) (is j) with hv
  set M : E → Matrix (Fin k) (Fin k) ℝ := fun θ => Matrix.of fun a b => ⟪v θ₀ a, v θ b⟫ with hM
  refine ⟨fun θ => (M θ).det, ?_, ?_, ?_⟩
  · intro θ _
    have hent : ∀ a b, AnalyticAt ℝ (fun θ => M θ a b) θ := by
      intro a b
      exact ((innerSL ℝ (v θ₀ a)).analyticAt _).comp (han (xs b) (is b) θ (mem_univ θ))
    simp only [Matrix.det_apply']
    refine Finset.analyticAt_fun_sum _ fun τ _ => ?_
    have hprod : AnalyticAt ℝ (fun θ => ∏ a, M θ (τ a) a) θ :=
      Finset.analyticAt_fun_prod _ fun a _ => hent _ _
    exact analyticAt_const.fun_mul hprod
  · have : M θ₀ = Matrix.gram ℝ (v θ₀) := by
      ext a b; simp [hM, Matrix.gram]
    simp only [this]
    exact Matrix.det_gram_ne_zero_iff_linearIndependent.mpr hli
  · intro θ hθ
    have hli' : LinearIndependent ℝ (v θ) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hmul : (M θ).mulVec c = 0 := by
        funext a
        have : (M θ).mulVec c a = ⟪v θ₀ a, ∑ b, c b • v θ b⟫ := by
          simp [Matrix.mulVec, dotProduct, hM, inner_sum, inner_smul_right, mul_comm]
        rw [this, hc, inner_zero_right]; rfl
      have := Matrix.eq_zero_of_mulVec_eq_zero hθ hmul
      exact fun j => congrFun this j
    have := F.finrank_kernel_add_le (fun j => hdom θ (xs j)) hli'
    omega

/-- **Lemma `app-s-lem:generic`, last statement.** For an analytic family, if `N(θ₀) = 0` for
one `θ₀`, then every conservation law on a connected open set is constant. -/
theorem IsLaw.eq_of_kernel_eq_bot_of_analytic {U : Set E} {H : E → ℝ} (hH : F.IsLaw U H)
    (hconn : IsPreconnected U) (hdom : ∀ θ x, x ∈ F.dom θ)
    (han : ∀ x i, AnalyticOnNhd ℝ (fun θ => F.field θ x i) univ) {θ₀ : E}
    (h0 : F.kernel θ₀ = ⊥) {θ θ' : E} (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' := by
  have hn : finrank ℝ (F.kernel θ₀) ≤ 0 := by rw [h0, finrank_bot]
  obtain ⟨g, hg, hg0, hgn⟩ := F.exists_analytic_finrank_kernel_le hdom han hn
  refine hH.eq_of_kernel_eq_bot hconn (S := {θ | g θ ≠ 0}) ?_ ?_ hθ hθ'
  · rw [(dense_ne_zero_of_analytic hg hg0).closure_eq]; exact subset_univ U
  · intro θ₁ h₁ _
    exact Submodule.finrank_eq_zero.mp (Nat.le_zero.mp (hgn θ₁ h₁))

end finite

/-! ### Subfamilies: Lemma `app-s-lem:sub` -/

section sub

variable {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [CompleteSpace E']

/-- The family `f'_{θ'} = f_{Φ(θ')}`. -/
def comap (F : Family E X ι) (Φ : E' → E) : Family E' X ι where
  f := fun θ' => F.f (Φ θ')
  dom := fun θ' => F.dom (Φ θ')

/-- `T'_{θ'} = T_{Φ(θ')} ∘ DΦ(θ')`: a vector `v` lies in the kernel of the family
`f'_{θ'} = f_{Φ(θ')}` if and only if `DΦ(θ') v` lies in `N(Φ(θ'))`. -/
theorem mem_kernel_comap_iff (F : Family E X ι) {Φ : E' → E} {θ' : E'}
    (hΦ : DifferentiableAt ℝ Φ θ')
    (hf : ∀ x ∈ F.dom (Φ θ'), ∀ i, DifferentiableAt ℝ (fun θ => F.f θ x i) (Φ θ')) {v : E'} :
    v ∈ (F.comap Φ).kernel θ' ↔ fderiv ℝ Φ θ' v ∈ F.kernel (Φ θ') := by
  rw [mem_kernel_iff_fderiv, mem_kernel_iff_fderiv]
  refine forall₂_congr fun x hx => forall_congr' fun i => ?_
  have h := ((hf x hx i).hasFDerivAt.comp θ' hΦ.hasFDerivAt).fderiv
  have h' : fderiv ℝ (fun θ'' => (F.comap Φ).f θ'' x i) θ'
      = (fderiv ℝ (fun θ => F.f θ x i) (Φ θ')).comp (fderiv ℝ Φ θ') := h
  rw [h']
  rfl

/-- **Lemma `app-s-lem:sub` (b).** Let `Φ` be differentiable at `θ'` with injective
differential, and let `f'_{θ'} = f_{Φ(θ')}`. If `N(Φ(θ')) = 0`, then `N'(θ') = 0`. (The paper
asks for `Φ ∈ C¹`; differentiability at `θ'` is enough.) -/
theorem kernel_comap_eq_bot (F : Family E X ι) {Φ : E' → E} {θ' : E'}
    (hΦ : DifferentiableAt ℝ Φ θ') (hinj : Function.Injective (fderiv ℝ Φ θ'))
    (hf : ∀ x ∈ F.dom (Φ θ'), ∀ i, DifferentiableAt ℝ (fun θ => F.f θ x i) (Φ θ'))
    (h0 : F.kernel (Φ θ') = ⊥) : (F.comap Φ).kernel θ' = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  have := (F.mem_kernel_comap_iff hΦ hf).mp hv
  rw [h0, Submodule.mem_bot] at this
  rw [Submodule.mem_bot]
  exact hinj (this.trans (map_zero _).symm)

end sub

end Family

end ConservationLaws
