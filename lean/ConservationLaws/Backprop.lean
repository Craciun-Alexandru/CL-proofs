/-
The backward pass: the gradient of a network on a graph with respect to its parameters.
Paper: equations `app-eq:backward` and `app-eq:Xx` (sections/appendix/d-monomial.tex), stated
there for the layered architecture without biases; here for every network on a finite
directed acyclic graph, with or without biases, and every differentiable activation.

For a fixed vertex `o` (in the applications an output), `G.back σ θ x o v` is the number
`g_v = ∂ u_o / ∂ u_v`, defined by the recursion against the direction of the edges

  `g_o = 1`,   `g_v = σ'(u_v) ∑_t w_{vt} g_t`  for `v ≠ o`

(`back_self`, `back_eq`). Proved:

* `fderiv_pre_eq`: the forward recursion for the derivative of `u_v` in a direction `ξ`;
* `fderiv_pre_output`: `D_θ u_o [ξ] = ∑_v g_v (∑_a ξ_{av} a_a + ξ_{b_v})`;
* `weight_field`, `bias_field`: **the gradient formula** `app-eq:Xx`. The entry of
  `X_x(θ) = ∇_θ f^o_θ(x)` at the edge `a → v` is `g_v a_a`, and its entry at the bias of `v` is
  `g_v`;
* `contDiff_pre`, `contDiff_act`, `contDiff_back`: for a smooth activation, `u_v`, `a_v` and
  `g_v` are smooth functions of the parameter.

For an input `v` the number `g_v` has no meaning (it is defined by the same formula with the
junk value `u_v = 0`); it does not occur in the gradient formula.
-/
import ConservationLaws.NetworkRegularity

set_option linter.unusedSectionVars false

namespace ConservationLaws

open scoped RealInnerProductSpace Gradient Topology Classical ContDiff
open Finset

namespace Graph

variable {V : Type*} [Fintype V] {G : Graph V}

/-- On a finite acyclic graph the reversed edge relation is well-founded as well. -/
theorem wf_flip (G : Graph V) : WellFounded (flip G.adj) := by
  have h1 : WellFounded (Relation.TransGen G.adj) := G.acyclic.transGen
  have hirr : ∀ a, ¬ Relation.TransGen (flip G.adj) a a := by
    intro a h
    have h' : Relation.TransGen G.adj a a := Relation.transGen_swap.mp h
    exact h1.asymmetric a a h' h'
  have : IsTrans V (Relation.TransGen (flip G.adj)) := ⟨fun _ _ _ => Relation.TransGen.trans⟩
  have : Std.Irrefl (Relation.TransGen (flip G.adj)) := ⟨hirr⟩
  have h2 : WellFounded (Relation.TransGen (flip G.adj)) :=
    Finite.wellFounded_of_trans_of_irrefl _
  exact Subrelation.wf (fun h => Relation.TransGen.single h) h2

variable (G) in
/-- **The backward pass** (equation `app-eq:backward`): `g_v = ∂ u_o / ∂ u_v`, defined by
`g_o = 1` and `g_v = σ'(u_v) ∑_{t ∈ suc(v)} w_{vt} g_t` for `v ≠ o`. -/
noncomputable def back (σ : ℝ → ℝ) (θ : G.Param) (x : G.Input → ℝ) (o : V) : V → ℝ :=
  G.wf_flip.fix fun v rec =>
    if v = o then 1
    else deriv σ (G.pre σ θ x v) * ∑ t, if h : G.adj v t then weight θ v t * rec t h else 0

theorem back_eq_ite (σ : ℝ → ℝ) (θ : G.Param) (x : G.Input → ℝ) (o v : V) :
    G.back σ θ x o v = if v = o then 1
      else deriv σ (G.pre σ θ x v)
        * ∑ t, if G.adj v t then weight θ v t * G.back σ θ x o t else 0 := by
  rw [back, WellFounded.fix_eq]
  rfl

/-- `g_o = 1`. -/
@[simp] theorem back_self (σ : ℝ → ℝ) (θ : G.Param) (x : G.Input → ℝ) (o : V) :
    G.back σ θ x o o = 1 := by
  rw [back_eq_ite]; simp

/-- **The backward recursion** (equation `app-eq:backward`):
`g_v = σ'(u_v) ∑_t w_{vt} g_t` for `v ≠ o`. The sum is over all vertices; `w_{vt} = 0` if `t` is
not a successor of `v`. -/
theorem back_eq (σ : ℝ → ℝ) (θ : G.Param) (x : G.Input → ℝ) {o v : V} (hv : v ≠ o) :
    G.back σ θ x o v
      = deriv σ (G.pre σ θ x v) * ∑ t, weight θ v t * G.back σ θ x o t := by
  rw [back_eq_ite]
  simp only [hv, ↓reduceIte]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs with h
  · rfl
  · rw [weight_of_not_adj θ h, zero_mul]

/-! ### Derivatives of the forward pass -/

theorem differentiableAt_pre' {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (θ : G.Param)
    (x : G.Input → ℝ) (v : V) : DifferentiableAt ℝ (fun θ' : G.Param => G.pre σ θ' x v) θ :=
  differentiableAt_pre (K := ∅) (fun z _ => hσ z) (fun _ _ => Set.notMem_empty _) v

/-- The derivative of the activation `a_a` in the direction `ξ`: zero for an input, and
`σ'(u_a) D u_a[ξ]` otherwise. -/
theorem hasFDerivAt_act {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (θ : G.Param)
    (x : G.Input → ℝ) (a : V) :
    HasFDerivAt (fun θ' : G.Param => G.act σ θ' x a)
      (if G.IsInput a then 0
        else deriv σ (G.pre σ θ x a) • fderiv ℝ (fun θ' : G.Param => G.pre σ θ' x a) θ) θ := by
  by_cases ha : G.IsInput a
  · simp only [ha, ↓reduceIte, act_of_isInput σ _ x ha]
    exact hasFDerivAt_const _ _
  · simp only [ha, ↓reduceIte, act_of_not_isInput σ _ x ha]
    exact (hσ _).hasDerivAt.comp_hasFDerivAt θ (differentiableAt_pre' hσ θ x a).hasFDerivAt

/-- **The forward recursion for the derivative** of the pre-activation `u_v` in a direction
`ξ` of the parameter space:
`D u_v[ξ] = ∑_a (ξ_{av} a_a + w_{av} D a_a[ξ]) + ξ_{b_v}`, where `D a_a[ξ] = 0` for an input `a`
and `D a_a[ξ] = σ'(u_a) D u_a[ξ]` otherwise. -/
theorem fderiv_pre_eq {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (θ : G.Param) (x : G.Input → ℝ)
    (v : V) (ξ : G.Param) :
    fderiv ℝ (fun θ' : G.Param => G.pre σ θ' x v) θ ξ
      = ∑ a, (weight ξ a v * G.act σ θ x a
          + weight θ a v * (if G.IsInput a then 0
              else deriv σ (G.pre σ θ x a)
                * fderiv ℝ (fun θ' : G.Param => G.pre σ θ' x a) θ ξ))
        + bias ξ v := by
  have hfun : (fun θ' : G.Param => G.pre σ θ' x v)
      = fun θ' => ∑ a, weight θ' a v * G.act σ θ' x a + bias θ' v :=
    funext fun θ' => pre_eq σ θ' x v
  have hd : HasFDerivAt (fun θ' : G.Param => ∑ a, weight θ' a v * G.act σ θ' x a + bias θ' v)
      (∑ a, (weight θ a v • (if G.IsInput a then 0
          else deriv σ (G.pre σ θ x a) • fderiv ℝ (fun θ' : G.Param => G.pre σ θ' x a) θ)
        + G.act σ θ x a • weightL a v) + biasL v) θ :=
    (HasFDerivAt.fun_sum (u := Finset.univ) fun a _ =>
      (hasFDerivAt_weight a v θ).mul (hasFDerivAt_act hσ θ x a)).add (hasFDerivAt_bias v θ)
  rw [hfun, hd.fderiv]
  simp
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> simp <;> ring

/-- The pre-activation of an input does not move. -/
theorem fderiv_pre_of_isInput {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (θ : G.Param)
    (x : G.Input → ℝ) {v : V} (hv : G.IsInput v) (ξ : G.Param) :
    fderiv ℝ (fun θ' : G.Param => G.pre σ θ' x v) θ ξ = 0 := by
  rw [fderiv_pre_eq hσ]
  have hb : ¬ G.biased v := fun h => by
    obtain ⟨a, ha⟩ := G.biased_not_input v h
    exact hv a ha
  rw [bias_of_not_biased ξ hb, add_zero]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [weight_of_not_adj ξ (hv a), weight_of_not_adj θ (hv a)]
  simp

/-- **The derivative of the output in terms of the backward pass**: for a vertex `o` without
outgoing edge which is not an input,
`D u_o[ξ] = ∑_v g_v (∑_a ξ_{av} a_a + ξ_{b_v})`. -/
theorem fderiv_pre_output {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (θ : G.Param)
    (x : G.Input → ℝ) {o : V} (ho : G.IsOutput o) (ξ : G.Param) :
    fderiv ℝ (fun θ' : G.Param => G.pre σ θ' x o) θ ξ
      = ∑ v, G.back σ θ x o v * (∑ a, weight ξ a v * G.act σ θ x a + bias ξ v) := by
  set d : V → ℝ := fun v => fderiv ℝ (fun θ' : G.Param => G.pre σ θ' x v) θ ξ with hd
  set s : V → ℝ := fun v => ∑ a, weight ξ a v * G.act σ θ x a + bias ξ v with hs
  set c : V → ℝ := fun a => if G.IsInput a then 0 else deriv σ (G.pre σ θ x a) * d a with hc
  set g : V → ℝ := G.back σ θ x o with hg
  have hrec : ∀ v, d v = s v + ∑ a, weight θ a v * c a := by
    intro v
    simp only [hd, hs, hc]
    rw [fderiv_pre_eq hσ, Finset.sum_add_distrib]
    ring
  have hoin : ¬ G.IsInput o := fun h => by
    obtain ⟨a, ha⟩ := ho.1
    exact h a ha
  -- the two pointwise identities
  have h1 : ∀ a, c a * ∑ v, weight θ a v * g v
      = if a = o ∨ G.IsInput a then 0 else g a * d a := by
    intro a
    by_cases hao : a = o
    · subst hao
      have : ∑ v, weight θ a v * g v = 0 :=
        Finset.sum_eq_zero fun v _ => by rw [weight_of_not_adj θ (ho.2 v), zero_mul]
      simp [this]
    · by_cases hin : G.IsInput a
      · simp [hc, hin]
      · have hb : g a = deriv σ (G.pre σ θ x a) * ∑ t, weight θ a t * g t := back_eq σ θ x hao
        simp only [hao, hin, or_self, ↓reduceIte, hc]
        rw [hb]; ring
  have h2 : ∀ v, g v * d v
      = (if v = o then d o else 0) + (if v = o ∨ G.IsInput v then 0 else g v * d v) := by
    intro v
    by_cases hvo : v = o
    · subst hvo
      simp [hg]
    · by_cases hin : G.IsInput v
      · have : d v = 0 := fderiv_pre_of_isInput hσ θ x hin ξ
        simp [hvo, hin, this]
      · simp [hvo, hin]
  have h3 : ∑ v, g v * s v = ∑ v, g v * d v - ∑ a, c a * ∑ v, weight θ a v * g v := by
    have : ∀ v, g v * s v = g v * d v - ∑ a, g v * (weight θ a v * c a) := by
      intro v
      have e : ∑ a, g v * (weight θ a v * c a) = g v * ∑ a, weight θ a v * c a :=
        (Finset.mul_sum _ _ _).symm
      rw [e, hrec v]
      ring
    simp only [this, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  show d o = ∑ v, g v * s v
  rw [h3]
  simp only [h1]
  rw [Finset.sum_congr rfl fun v _ => h2 v, Finset.sum_add_distrib]
  simp

/-! ### The gradient formula -/

theorem weight_single_edge (e : G.Edge) (a v : V) :
    weight (EuclideanSpace.single (Sum.inl e : G.Index) (1 : ℝ)) a v
      = if (a, v) = e.1 then 1 else 0 := by
  unfold weight
  split_ifs with h h' h'
  · have : (⟨(a, v), h⟩ : G.Edge) = e := Subtype.ext h'
    simp [this]
  · have : (⟨(a, v), h⟩ : G.Edge) ≠ e := fun he => h' (congrArg Subtype.val he)
    simp [this]
  · exact absurd (by have := e.2; rw [← h'] at this; exact this) h
  · rfl

theorem bias_single_edge (e : G.Edge) (v : V) :
    bias (EuclideanSpace.single (Sum.inl e : G.Index) (1 : ℝ)) v = 0 := by
  unfold bias
  split_ifs <;> simp

theorem weight_single_bias (u : G.Bias) (a v : V) :
    weight (EuclideanSpace.single (Sum.inr u : G.Index) (1 : ℝ)) a v = 0 := by
  unfold weight
  split_ifs <;> simp

theorem bias_single_bias (u : G.Bias) (v : V) :
    bias (EuclideanSpace.single (Sum.inr u : G.Index) (1 : ℝ)) v = if v = u.1 then 1 else 0 := by
  unfold bias
  split_ifs with h h' h'
  · have : (⟨v, h⟩ : G.Bias) = u := Subtype.ext h'
    simp [this]
  · have : (⟨v, h⟩ : G.Bias) ≠ u := fun he => h' (congrArg Subtype.val he)
    simp [this]
  · exact absurd (by have := u.2; rw [← h'] at this; exact this) h
  · rfl

/-- A coordinate of the gradient is a partial derivative. -/
theorem field_apply (σ : ℝ → ℝ) (θ : G.Param) (x : G.Input → ℝ) (o : G.Output) (i : G.Index) :
    (G.family σ ∅).field θ x o i
      = fderiv ℝ (fun θ' : G.Param => G.pre σ θ' x o) θ (EuclideanSpace.single i 1) := by
  rw [← inner_gradient_eq_fderiv, EuclideanSpace.inner_single_left]
  simp [Family.field, family]

/-- **The gradient formula** (equation `app-eq:Xx`) at an edge: the entry of
`X_x(θ) = ∇_θ f^o_θ(x)` at the edge `a → v` is `g_v a_a`. -/
theorem field_apply_edge {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (θ : G.Param)
    (x : G.Input → ℝ) (o : G.Output) (e : G.Edge) :
    (G.family σ ∅).field θ x o (Sum.inl e)
      = G.back σ θ x o e.1.2 * G.act σ θ x e.1.1 := by
  rw [field_apply, fderiv_pre_output hσ θ x o.2]
  simp only [weight_single_edge, bias_single_edge, add_zero]
  rw [Finset.sum_eq_single e.1.2]
  · rw [Finset.sum_eq_single e.1.1]
    · simp
    · intro a _ ha
      have : (a, e.1.2) ≠ e.1 := fun h => ha (congrArg Prod.fst h)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro v _ hv
    have : ∀ a, (a, v) ≠ e.1 := fun a h => hv (congrArg Prod.snd h)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **The gradient formula** (equation `app-eq:Xx`), in terms of `weight`: the weight of the
vector `X_x(θ) = ∇_θ f^o_θ(x)` at the pair `(a, v)` is `g_v a_a` if `a → v` is an edge. -/
theorem weight_field {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (θ : G.Param) (x : G.Input → ℝ)
    (o : G.Output) (a v : V) :
    weight ((G.family σ ∅).field θ x o) a v
      = if G.adj a v then G.back σ θ x o v * G.act σ θ x a else 0 := by
  unfold weight
  split_ifs with h
  · exact field_apply_edge hσ θ x o ⟨(a, v), h⟩
  · rfl

/-- **The gradient formula at a bias**: the entry of `X_x(θ)` at the bias of `v` is `g_v`. -/
theorem bias_field {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (θ : G.Param) (x : G.Input → ℝ)
    (o : G.Output) (v : V) :
    bias ((G.family σ ∅).field θ x o) v = if G.biased v then G.back σ θ x o v else 0 := by
  unfold bias
  split_ifs with h
  · rw [field_apply, fderiv_pre_output hσ θ x o.2]
    simp only [weight_single_bias, bias_single_bias, zero_mul, Finset.sum_const_zero, zero_add]
    simp
  · rfl

/-! ### Smoothness in the parameter -/

theorem contDiff_weight (a v : V) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun θ : G.Param => weight θ a v) := by
  rw [weight_eq_weightL]; exact (weightL (G := G) a v).contDiff

theorem contDiff_bias (v : V) {n : WithTop ℕ∞} : ContDiff ℝ n (fun θ : G.Param => bias θ v) := by
  rw [bias_eq_biasL]; exact (biasL (G := G) v).contDiff

/-- For a smooth activation every pre-activation is a smooth function of the parameter. -/
theorem contDiff_pre {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (x : G.Input → ℝ) (v : V) :
    ContDiff ℝ ∞ (fun θ : G.Param => G.pre σ θ x v) := by
  induction v using G.acyclic.induction with
  | _ v ih =>
    have hfun : (fun θ' : G.Param => G.pre σ θ' x v) = fun θ' =>
        (∑ a, if G.adj a v then weight θ' a v * G.act σ θ' x a else 0) + bias θ' v :=
      funext fun θ' => pre_eq_sum_ite σ θ' x v
    rw [hfun]
    refine ContDiff.add (ContDiff.sum fun a _ => ?_) (contDiff_bias v)
    by_cases h : G.adj a v
    · simp only [h, ↓reduceIte]
      refine (contDiff_weight a v).mul ?_
      by_cases ha : G.IsInput a
      · simp only [act_of_isInput σ _ x ha]
        exact contDiff_const
      · simp only [act_of_not_isInput σ _ x ha]
        exact hσ.comp (ih a h)
    · simp only [h, ↓reduceIte]
      exact contDiff_const

theorem contDiff_act {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (x : G.Input → ℝ) (v : V) :
    ContDiff ℝ ∞ (fun θ : G.Param => G.act σ θ x v) := by
  by_cases hv : G.IsInput v
  · simp only [act_of_isInput σ _ x hv]
    exact contDiff_const
  · simp only [act_of_not_isInput σ _ x hv]
    exact hσ.comp (contDiff_pre hσ x v)

/-- **For a smooth activation the backward pass is a smooth function of the parameter.** -/
theorem contDiff_back {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (x : G.Input → ℝ) (o v : V) :
    ContDiff ℝ ∞ (fun θ : G.Param => G.back σ θ x o v) := by
  have hσ' : ContDiff ℝ ∞ (deriv σ) := (contDiff_infty_iff_deriv.mp hσ).2
  induction v using G.wf_flip.induction with
  | _ v ih =>
    have hfun : (fun θ : G.Param => G.back σ θ x o v) = fun θ =>
        if v = o then 1 else deriv σ (G.pre σ θ x v)
          * ∑ t, if G.adj v t then weight θ v t * G.back σ θ x o t else 0 :=
      funext fun θ => back_eq_ite σ θ x o v
    rw [hfun]
    by_cases hvo : v = o
    · simp only [hvo, ↓reduceIte]
      exact contDiff_const
    · simp only [hvo, ↓reduceIte]
      refine (hσ'.comp (contDiff_pre hσ x v)).mul (ContDiff.sum fun t _ => ?_)
      by_cases h : G.adj v t
      · simp only [h, ↓reduceIte]
        exact (contDiff_weight v t).mul (ih t h)
      · simp only [h, ↓reduceIte]
        exact contDiff_const

end Graph

end ConservationLaws
