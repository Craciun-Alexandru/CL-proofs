/-
A front `h(α, x)` followed by a network on a graph: the composition, the truncated network,
and the first-order changes of both.
Paper: Proposition `prop:glue` (c) (the setting).

The front is a function `h : ℝ^a × X → ℝ^{inputs}`, `(α, x) ↦ h(α, x)`, real analytic in
`(α, x)`; in the paper it is the composition of the blocks `F_1, …, F_{L-1}`, and `α` collects
their parameters. The tail is a network on a graph `G` (in the paper: a fully connected network
`F_L`) with parameter `η`. The parameter of the composition is `θ = (α, η)` in
`EuclideanSpace ℝ (ιA ⊕ G.Index)`.

* `compFamily G σ h`: the composition `x ↦ G_η(h(α, x))`, with all inputs admissible.
* `truncFamily G h`: the *truncated network* `x ↦ (∑_{a input} w_{av} h_a(α, x) + b_v)_v`, `v` in
  the first layer of `G` (the vertices with an input antecedent): in the paper `B h(α, x) + b`.
  It is a family on the same parameter space; it depends only on `α` and the rows of the first
  layer.
* `later G ιA`: the parameter directions whose entries at the later layers (weights out of
  non-inputs, biases off the first layer) vanish. `N^tr(α, B)` *extended by zero* is
  `(truncFamily G h).kernel θ ⊓ later G ιA`.
-/
import ConservationLaws.Blocks.Lift
import ConservationLaws.Blocks.Points
import Mathlib.Analysis.Calculus.FDeriv.Analytic

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Blocks

open Graph
open scoped RealInnerProductSpace Gradient Topology Classical
open Set

variable {V : Type*} [Fintype V] {G : Graph V} {ιA : Type*} [Fintype ιA]

variable (G ιA) in
/-- The parameter space `θ = (α, η)` of the composition. -/
abbrev CParam : Type _ := EuclideanSpace ℝ (ιA ⊕ G.Index)

/-- The front part `α` of a parameter, as a linear map. -/
noncomputable def cAlphaₗ : CParam G ιA →ₗ[ℝ] EuclideanSpace ℝ ιA where
  toFun θ := WithLp.toLp 2 fun i => θ (Sum.inl i)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- The tail part `η` of a parameter, as a linear map. -/
noncomputable def cEtaₗ : CParam G ιA →ₗ[ℝ] G.Param where
  toFun θ := WithLp.toLp 2 fun i => θ (Sum.inr i)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- The front part `α` of a parameter. -/
noncomputable def cAlpha : CParam G ιA →L[ℝ] EuclideanSpace ℝ ιA :=
  LinearMap.toContinuousLinearMap cAlphaₗ

/-- The tail part `η` of a parameter. -/
noncomputable def cEta : CParam G ιA →L[ℝ] G.Param := LinearMap.toContinuousLinearMap cEtaₗ

@[simp] theorem cAlpha_apply (θ : CParam G ιA) (i : ιA) : cAlpha θ i = θ (Sum.inl i) := rfl

@[simp] theorem cEta_apply (θ : CParam G ιA) (i : G.Index) : cEta θ i = θ (Sum.inr i) := rfl

/-- The parameter `(α, η)`. -/
noncomputable def cMk (α : EuclideanSpace ℝ ιA) (η : G.Param) : CParam G ιA :=
  WithLp.toLp 2 (Sum.elim (fun i => α i) fun j => η j)

@[simp] theorem cAlpha_cMk (α : EuclideanSpace ℝ ιA) (η : G.Param) :
    cAlpha (cMk (G := G) α η) = α := by ext; simp [cMk]

@[simp] theorem cEta_cMk (α : EuclideanSpace ℝ ιA) (η : G.Param) :
    cEta (cMk (G := G) α η) = η := by ext; simp [cMk]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable (G) in
/-- **The composition** `x ↦ G_η(h(α, x))` of the front `h` and the network `G`, with all
inputs admissible (the activation has no kinks). -/
noncomputable def compFamily (σ : ℝ → ℝ) (h : EuclideanSpace ℝ ιA → X → G.Input → ℝ) :
    Family (CParam G ιA) X G.Output where
  f θ x o := G.pre σ (cEta θ) (h (cAlpha θ) x) o
  dom _ := univ

variable (G) in
/-- **The truncated network** `x ↦ B h(α, x) + b`: the pre-activations of the first layer of
`G`, `∑_{a input} w_{av} h_a(α, x) + b_v`, for the vertices `v` with an input antecedent. -/
noncomputable def truncFamily (h : EuclideanSpace ℝ ιA → X → G.Input → ℝ) :
    Family (CParam G ιA) X {v // IsFirst G v} where
  f θ x v := inPart (cEta θ) (h (cAlpha θ) x) v.1 + bias (cEta θ) v.1
  dom _ := univ

variable (G ιA) in
/-- The parameter directions whose entries at the later layers vanish: zero weights on the
edges out of non-inputs, and zero biases at the vertices outside the first layer. -/
def later : Submodule ℝ (CParam G ιA) where
  carrier := {dθ | (∀ a v, ¬ G.IsInput a → weight (cEta dθ) a v = 0) ∧
    ∀ v, ¬ IsFirst G v → bias (cEta dθ) v = 0}
  add_mem' := by
    rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    refine ⟨fun a v ha => ?_, fun v hv => ?_⟩
    · rw [map_add, weight_add, hx1 a v ha, hy1 a v ha, add_zero]
    · rw [map_add, bias_add, hx2 v hv, hy2 v hv, add_zero]
  zero_mem' := ⟨fun _ _ _ => by simp, fun _ _ => by simp⟩
  smul_mem' := by
    rintro c x ⟨hx1, hx2⟩
    refine ⟨fun a v ha => ?_, fun v hv => ?_⟩
    · rw [map_smul, weight_smul, hx1 a v ha, mul_zero]
    · rw [map_smul, bias_smul, hx2 v hv, mul_zero]

/-- The derivative of the front in the direction `e` of `α`: `D_α h_a(α, x)[e]`. -/
noncomputable def dfront (h : EuclideanSpace ℝ ιA → X → G.Input → ℝ) (α : EuclideanSpace ℝ ιA)
    (x : X) (e : EuclideanSpace ℝ ιA) (a : G.Input) : ℝ :=
  fderiv ℝ (fun α' => h α' x a) α e

/-! ### Regularity of the front -/

section Front

variable {h : EuclideanSpace ℝ ιA → X → G.Input → ℝ}
  (hh : ∀ a, AnalyticOnNhd ℝ (fun p : EuclideanSpace ℝ ιA × X => h p.1 p.2 a) univ)
include hh

theorem analyticAt_front_alpha (x : X) (a : G.Input) (α : EuclideanSpace ℝ ιA) :
    AnalyticAt ℝ (fun α' => h α' x a) α := by
  have := (hh a (α, x) (mem_univ _)).comp (f := fun α' => (α', x)) (analyticAt_id.prod analyticAt_const)
  simpa [Function.comp_def] using this

theorem analyticAt_front (x : X) (a : G.Input) (θ : CParam G ιA) :
    AnalyticAt ℝ (fun θ' : CParam G ιA => h (cAlpha θ') x a) θ := by
  have := (analyticAt_front_alpha hh x a (cAlpha θ)).comp (cAlpha.analyticAt θ)
  simpa [Function.comp_def] using this

theorem fderiv_front (x : X) (a : G.Input) (θ dθ : CParam G ιA) :
    fderiv ℝ (fun θ' : CParam G ιA => h (cAlpha θ') x a) θ dθ
      = dfront h (cAlpha θ) x (cAlpha dθ) a := by
  have hd := (analyticAt_front_alpha hh x a (cAlpha θ)).differentiableAt
  have := (hd.hasFDerivAt.comp θ cAlpha.hasFDerivAt).fderiv
  rw [show (fun θ' : CParam G ιA => h (cAlpha θ') x a) = (fun α' => h α' x a) ∘ cAlpha from rfl,
    this]
  rfl

/-- The derivative of the front in a fixed direction of `α` is analytic in `x`. -/
theorem analyticAt_dfront (α e : EuclideanSpace ℝ ιA) (a : G.Input) (x : X) :
    AnalyticAt ℝ (fun x' => dfront h α x' e a) x := by
  set F : EuclideanSpace ℝ ιA × X → ℝ := fun p => h p.1 p.2 a with hF
  have hFd : AnalyticOnNhd ℝ (fderiv ℝ F) univ := (hh a).fderiv
  have e1 : ∀ x', dfront h α x' e a = fderiv ℝ F (α, x') (e, 0) := by
    intro x'
    have hd : DifferentiableAt ℝ F (α, x') := ((hh a) (α, x') (mem_univ _)).differentiableAt
    have H : HasFDerivAt (fun α' => h α' x' a)
        ((fderiv ℝ F (α, x')).comp ((ContinuousLinearMap.id ℝ _).prod 0)) α :=
      by
        have H0 := hd.hasFDerivAt.comp α ((hasFDerivAt_id α).prodMk (hasFDerivAt_const x' α))
        exact H0
    unfold dfront
    rw [H.fderiv]
    simp
  simp only [e1]
  have h1 : AnalyticAt ℝ (fun x' => fderiv ℝ F (α, x')) x :=
    (hFd (α, x) (mem_univ _)).comp (f := fun x' => (α, x')) (analyticAt_const.prod analyticAt_id)
  exact ((ContinuousLinearMap.apply ℝ ℝ (e, (0 : X))).analyticAt _).comp h1

end Front

/-! ### The derivative of the pre-activations of a network with moving parameter and input -/

section Deriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The first-order change of the pre-activations** of `G` when the parameter `p θ` and the
input `y θ` depend on `θ`: the derivative in the direction `dθ` is the total variation `tvar`
with `η̇ = p dθ` and `ẏ = D y[dθ]`. -/
theorem fderiv_pre_comp {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (p : E →L[ℝ] G.Param)
    (y : E → G.Input → ℝ) (θ : E) (hy : ∀ a, DifferentiableAt ℝ (fun θ' => y θ' a) θ)
    (v : V) :
    DifferentiableAt ℝ (fun θ' => G.pre σ (p θ') (y θ') v) θ ∧ ∀ dθ,
      fderiv ℝ (fun θ' => G.pre σ (p θ') (y θ') v) θ dθ
        = tvar G σ (p θ) (y θ) (p dθ) (fun a => fderiv ℝ (fun θ' => y θ' a) θ dθ) v := by
  induction v using G.acyclic.induction with
  | _ v ih =>
    have hact : ∀ a, G.adj a v →
        HasFDerivAt (fun θ' => G.act σ (p θ') (y θ') a)
          (fderiv ℝ (fun θ' => G.act σ (p θ') (y θ') a) θ) θ ∧ ∀ dθ,
          fderiv ℝ (fun θ' => G.act σ (p θ') (y θ') a) θ dθ
            = if ha : G.IsInput a then fderiv ℝ (fun θ' => y θ' ⟨a, ha⟩) θ dθ
              else deriv σ (G.pre σ (p θ) (y θ) a)
                * tvar G σ (p θ) (y θ) (p dθ) (fun a => fderiv ℝ (fun θ' => y θ' a) θ dθ) a := by
      intro a hav
      by_cases ha : G.IsInput a
      · have e : (fun θ' => G.act σ (p θ') (y θ') a) = fun θ' => y θ' ⟨a, ha⟩ :=
          funext fun θ' => act_of_isInput σ _ _ ha
        rw [e]
        exact ⟨(hy _).hasFDerivAt, fun dθ => by simp [ha]⟩
      · have e : (fun θ' => G.act σ (p θ') (y θ') a) = fun θ' => σ (G.pre σ (p θ') (y θ') a) :=
          funext fun θ' => act_of_not_isInput σ _ _ ha
        obtain ⟨hd, hf⟩ := ih a hav
        have H := (hσ (G.pre σ (p θ) (y θ) a)).hasDerivAt.comp_hasFDerivAt θ hd.hasFDerivAt
        rw [e]
        refine ⟨H.differentiableAt.hasFDerivAt, fun dθ => ?_⟩
        rw [show (fun θ' => σ (G.pre σ (p θ') (y θ') a)) = σ ∘ (fun θ' => G.pre σ (p θ') (y θ') a)
          from rfl, H.fderiv]
        simp [ha, hf dθ]
    have hfun : (fun θ' => G.pre σ (p θ') (y θ') v) = fun θ' =>
        (∑ a, if G.adj a v then weight (p θ') a v * G.act σ (p θ') (y θ') a else 0)
          + bias (p θ') v :=
      funext fun θ' => pre_eq_sum_ite σ _ _ v
    have hterm : ∀ a, HasFDerivAt
        (fun θ' => if G.adj a v then weight (p θ') a v * G.act σ (p θ') (y θ') a else 0)
        (if G.adj a v then weight (p θ) a v • fderiv ℝ (fun θ' => G.act σ (p θ') (y θ') a) θ
          + G.act σ (p θ) (y θ) a • (weightL a v).comp p else 0) θ := by
      intro a
      by_cases hav : G.adj a v
      · simp only [hav, ↓reduceIte]
        exact ((hasFDerivAt_weight a v (p θ)).comp θ p.hasFDerivAt).mul (hact a hav).1
      · simp only [hav, ↓reduceIte]
        exact hasFDerivAt_const _ _
    have hb := (hasFDerivAt_bias v (p θ)).comp θ p.hasFDerivAt
    have hall : HasFDerivAt (fun θ' =>
        (∑ a, if G.adj a v then weight (p θ') a v * G.act σ (p θ') (y θ') a else 0)
          + bias (p θ') v)
        ((∑ a, if G.adj a v then weight (p θ) a v • fderiv ℝ (fun θ' => G.act σ (p θ') (y θ') a) θ
          + G.act σ (p θ) (y θ) a • (weightL a v).comp p else 0) + (biasL v).comp p) θ :=
      (HasFDerivAt.fun_sum (u := Finset.univ) fun a _ => hterm a).add hb
    rw [hfun]
    refine ⟨hall.differentiableAt, fun dθ => ?_⟩
    rw [hall.fderiv, tvar_eq]
    simp only [add_apply, sum_apply,
      ContinuousLinearMap.comp_apply, biasL_apply]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hav : G.adj a v
    · simp only [hav, ↓reduceIte, add_apply,
        smul_apply, ContinuousLinearMap.comp_apply, weightL_apply,
        smul_eq_mul, (hact a hav).2 dθ]
      ring
    · simp [hav, weight_of_not_adj _ hav]

/-- The pre-activations are analytic in `θ` when the parameter and the input are. -/
theorem analyticAt_pre_comp {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ) (p : E →L[ℝ] G.Param)
    (y : E → G.Input → ℝ) (θ : E) (hy : ∀ a, AnalyticAt ℝ (fun θ' => y θ' a) θ) (v : V) :
    AnalyticAt ℝ (fun θ' => G.pre σ (p θ') (y θ') v) θ := by
  induction v using G.acyclic.induction with
  | _ v ih =>
    have hfun : (fun θ' => G.pre σ (p θ') (y θ') v) = fun θ' =>
        (∑ a, if G.adj a v then weight (p θ') a v * G.act σ (p θ') (y θ') a else 0)
          + bias (p θ') v :=
      funext fun θ' => pre_eq_sum_ite σ _ _ v
    rw [hfun]
    refine AnalyticAt.fun_add (Finset.analyticAt_fun_sum _ fun a _ => ?_) ?_
    · by_cases hav : G.adj a v
      · simp only [hav, ↓reduceIte]
        refine AnalyticAt.fun_mul ?_ ?_
        · have e : (fun θ' => weight (p θ') a v) = ⇑((weightL (G := G) a v).comp p) :=
            funext fun θ' => by simp
          rw [e]
          exact ((weightL (G := G) a v).comp p).analyticAt θ
        · by_cases ha : G.IsInput a
          · simp only [act_of_isInput σ _ _ ha]
            exact hy _
          · simp only [act_of_not_isInput σ _ _ ha]
            exact (hσ _ (mem_univ _)).comp (ih a hav)
      · simp only [hav, ↓reduceIte]
        exact analyticAt_const
    · have e : (fun θ' => bias (p θ') v) = ⇑((biasL (G := G) v).comp p) :=
        funext fun θ' => by simp
      rw [e]
      exact ((biasL (G := G) v).comp p).analyticAt θ

end Deriv

/-! ### The kernels of the two families -/

section Kernels

variable {σ : ℝ → ℝ} {h : EuclideanSpace ℝ ιA → X → G.Input → ℝ}
  (hh : ∀ a, AnalyticOnNhd ℝ (fun p : EuclideanSpace ℝ ιA × X => h p.1 p.2 a) univ)
include hh

theorem fderiv_compFamily (hσ : Differentiable ℝ σ) (θ : CParam G ιA) (x : X) (v : V)
    (dθ : CParam G ιA) :
    fderiv ℝ (fun θ' => G.pre σ (cEta θ') (h (cAlpha θ') x) v) θ dθ
      = tvar G σ (cEta θ) (h (cAlpha θ) x) (cEta dθ) (dfront h (cAlpha θ) x (cAlpha dθ)) v := by
  rw [(fderiv_pre_comp hσ cEta (fun θ' => h (cAlpha θ') x) θ
    (fun a => (analyticAt_front hh x a θ).differentiableAt) v).2 dθ]
  congr 1
  funext a
  exact fderiv_front hh x a θ dθ

/-- **The kernel of the composition**: `θ̇ ∈ N(θ)` if and only if the total variation of every
output vanishes at every input, the input of `G` moving with `D_α h(α, x)[α̇]`. -/
theorem mem_kernel_compFamily (hσ : Differentiable ℝ σ) (θ dθ : CParam G ιA) :
    dθ ∈ (compFamily G σ h).kernel θ ↔ ∀ x (o : G.Output),
      tvar G σ (cEta θ) (h (cAlpha θ) x) (cEta dθ) (dfront h (cAlpha θ) x (cAlpha dθ)) o = 0 := by
  rw [Family.mem_kernel_iff_fderiv]
  refine ⟨fun H x o => ?_, fun H x _ o => ?_⟩
  · rw [← fderiv_compFamily hh hσ]
    exact H x (mem_univ _) o
  · show fderiv ℝ (fun θ' => G.pre σ (cEta θ') (h (cAlpha θ') x) o) θ dθ = 0
    rw [fderiv_compFamily hh hσ]
    exact H x o

theorem hasFDerivAt_truncFamily (θ : CParam G ιA) (x : X) (v : V) :
    HasFDerivAt (fun θ' : CParam G ιA => inPart (cEta θ') (h (cAlpha θ') x) v + bias (cEta θ') v)
      ((∑ a : G.Input, (weight (cEta θ) a.1 v • fderiv ℝ (fun θ' => h (cAlpha θ') x a) θ
        + h (cAlpha θ) x a • (weightL a.1 v).comp cEta)) + (biasL v).comp cEta) θ := by
  refine HasFDerivAt.add (HasFDerivAt.fun_sum (u := Finset.univ) fun a _ => ?_)
    ((hasFDerivAt_bias v (cEta θ)).comp θ cEta.hasFDerivAt)
  exact ((hasFDerivAt_weight a.1 v (cEta θ)).comp θ cEta.hasFDerivAt).mul
    (analyticAt_front hh x a θ).differentiableAt.hasFDerivAt

/-- **The kernel of the truncated network**: `θ̇ ∈ N^tr(θ)` if and only if
`∑_{a input} (ẇ_{av} h_a + w_{av} D_α h_a[α̇]) + ḃ_v = 0` for every input `x` and every vertex
`v` of the first layer. -/
theorem mem_kernel_truncFamily (θ dθ : CParam G ιA) :
    dθ ∈ (truncFamily G h).kernel θ ↔ ∀ x (v : {v // IsFirst G v}),
      inPartVar (cEta θ) (h (cAlpha θ) x) (cEta dθ) (dfront h (cAlpha θ) x (cAlpha dθ)) v.1
        + bias (cEta dθ) v.1 = 0 := by
  rw [Family.mem_kernel_iff_fderiv]
  have key : ∀ x (v : {v // IsFirst G v}),
      fderiv ℝ (fun θ' => (truncFamily G h).f θ' x v) θ dθ
        = inPartVar (cEta θ) (h (cAlpha θ) x) (cEta dθ) (dfront h (cAlpha θ) x (cAlpha dθ)) v.1
          + bias (cEta dθ) v.1 := by
    intro x v
    show fderiv ℝ (fun θ' : CParam G ιA =>
      inPart (cEta θ') (h (cAlpha θ') x) v.1 + bias (cEta θ') v.1) θ dθ = _
    rw [(hasFDerivAt_truncFamily hh θ x v.1).fderiv]
    simp only [add_apply, sum_apply,
      smul_apply, ContinuousLinearMap.comp_apply, weightL_apply, biasL_apply,
      smul_eq_mul, inPartVar, fderiv_front hh]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  refine ⟨fun H x v => ?_, fun H x _ v => ?_⟩
  · rw [← key]; exact H x (mem_univ _) v
  · rw [key]; exact H x v

theorem analyticOnNhd_field_compFamily (hσ : AnalyticOnNhd ℝ σ univ) (x : X) (o : G.Output) :
    AnalyticOnNhd ℝ (fun θ => (compFamily G σ h).field θ x o) univ := by
  have H : AnalyticOnNhd ℝ (fun θ' => G.pre σ (cEta θ') (h (cAlpha θ') x) o.1) univ :=
    fun θ _ => analyticAt_pre_comp (E := CParam G ιA) (G := G) hσ cEta
      (fun θ' => h (cAlpha θ') x) θ (fun a => analyticAt_front hh x a θ) o.1
  exact analyticOnNhd_gradient H

theorem analyticAt_truncFamily (x : X) (v : V) (θ : CParam G ιA) :
    AnalyticAt ℝ (fun θ' : CParam G ιA => inPart (cEta θ') (h (cAlpha θ') x) v + bias (cEta θ') v)
      θ := by
  refine AnalyticAt.fun_add (Finset.analyticAt_fun_sum _ fun a _ => ?_) ?_
  · refine AnalyticAt.fun_mul ?_ (analyticAt_front hh x a θ)
    have e : (fun θ' : CParam G ιA => weight (cEta θ') a.1 v) = ⇑((weightL (G := G) a.1 v).comp cEta) :=
      funext fun θ' => by simp
    rw [e]
    exact ((weightL (G := G) a.1 v).comp cEta).analyticAt θ
  · have e : (fun θ' : CParam G ιA => bias (cEta θ') v) = ⇑((biasL (G := G) v).comp cEta) :=
      funext fun θ' => by simp
    rw [e]
    exact ((biasL (G := G) v).comp cEta).analyticAt θ

theorem analyticOnNhd_field_truncFamily (x : X) (v : {v // IsFirst G v}) :
    AnalyticOnNhd ℝ (fun θ => (truncFamily G h).field θ x v) univ :=
  analyticOnNhd_gradient (g := fun θ' => (truncFamily G h).f θ' x v) fun θ _ =>
    analyticAt_truncFamily hh x v.1 θ

/-- **The extension by zero of `N^tr` lies in `N(θ)`**, at every parameter: a direction which
does not move the pre-activations of the first layer and has zero entries at the later layers
does not move any output. -/
theorem kernel_trunc_inf_later_le (hσ : Differentiable ℝ σ) (θ : CParam G ιA) :
    (truncFamily G h).kernel θ ⊓ later G ιA ≤ (compFamily G σ h).kernel θ := by
  rintro dθ ⟨htr, hl1, hl2⟩
  have htr := (mem_kernel_truncFamily hh θ dθ).mp htr
  rw [mem_kernel_compFamily hh hσ]
  intro x o
  set η := cEta θ
  set y := h (cAlpha θ) x
  set dy := dfront h (cAlpha θ) x (cAlpha dθ)
  have key : ∀ v, ¬ G.IsInput v → tvar G σ η y (cEta dθ) dy v = 0 := by
    intro v
    induction v using G.acyclic.induction with
    | _ v ih =>
      intro hv
      rw [tvar_eq_inPartVar]
      have hhid : ∑ a : {a : V // ¬ G.IsInput a}, (weight (cEta dθ) a.1 v * σ (G.pre σ η y a.1)
          + weight η a.1 v * (deriv σ (G.pre σ η y a.1) * tvar G σ η y (cEta dθ) dy a.1)) = 0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [hl1 a.1 v a.2]
        by_cases hav : G.adj a.1 v
        · rw [ih a.1 hav a.2]; ring
        · rw [weight_of_not_adj η hav]; ring
      rw [hhid, add_zero]
      by_cases hf : IsFirst G v
      · exact htr x ⟨v, hf⟩
      · rw [inPartVar_of_not_isFirst y dy hf, hl2 v hf, add_zero]
  obtain ⟨⟨a, ha⟩, -⟩ := o.2
  exact key o.1 (G.not_isInput_of_adj ha)

end Kernels

end Blocks

end ConservationLaws
