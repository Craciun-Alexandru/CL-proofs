/-
A hidden neuron of a network on a directed acyclic graph is a unit in the sense of
`arch-sec:shared`, with one place.
Paper: Appendix J (`appendix/j-architectures.tex`), Section `arch-sec:shared`: "A neuron of a fully
connected network has one place."

For the network on the graph `G` at the input `x`, and a hidden neuron `v`, the network with the
activation of `v` as a free variable `α` is `freePre`: the pre-activations of the network in
which the activation of `v` is replaced by `α` in the pre-activations of its successors. The unit
network (`unitNet`) has the pre-activation `u_v` (which does not depend on `α`) and the outputs
`freePre α o`. Its directions are `ζ_in = ζ_v` for `(p, q, 0)` and `ζ_out = ζ_v` for `(0, 0, r)`,
whose sum is `ζ_v` for `(p, q, r)`.

* `isUnit`: the conditions of `SharedUnit.IsUnit` hold;
* `f_eq`: the outputs of the unit network are the outputs of the network;
* `inner_zeta_gradient_comp`: Lemma `arch-lem:shared` for the neuron, as a consequence of the
  abstract lemma `SharedUnit.UnitNet.inner_zeta_gradient_comp`;
* `unitPartial_eq_gPartial`: the total derivative of the abstract lemma is the derivative of the
  perturbed forward pass `Drift.preShift`, so that `inner_zeta_gradient_comp_gPartial` is
  `Drift.inner_zeta_gradient_comp` for a differentiable activation.
-/
import ConservationLaws.Appendix.SharedUnit

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Appendix

namespace SharedDag

open scoped RealInnerProductSpace Gradient Topology Classical
open Finset Graph SharedUnit

variable {V : Type*} [Fintype V] {G : Graph V}

variable (G) in
/-- **The network with the activation of `v` as a free variable `α`**. -/
noncomputable def freePre (σ : ℝ → ℝ) (x : G.Input → ℝ) (v : V) (θ : G.Param) (α : ℝ) :
    V → ℝ :=
  G.acyclic.fix fun t rec =>
    (∑ a, if h : G.adj a t then weight θ a t * (if a = v then α
        else if ha : G.IsInput a then x ⟨a, ha⟩ else σ (rec a h)) else 0) + bias θ t

variable (G) in
/-- The activations of `freePre`: `α` at `v`. -/
noncomputable def freeAct (σ : ℝ → ℝ) (x : G.Input → ℝ) (v : V) (θ : G.Param) (α : ℝ)
    (a : V) : ℝ :=
  if a = v then α else if ha : G.IsInput a then x ⟨a, ha⟩ else σ (freePre G σ x v θ α a)

theorem freePre_eq (σ : ℝ → ℝ) (x : G.Input → ℝ) (v : V) (θ : G.Param) (α : ℝ) (t : V) :
    freePre G σ x v θ α t
      = (∑ a, if G.adj a t then weight θ a t * freeAct G σ x v θ α a else 0) + bias θ t := by
  rw [freePre, WellFounded.fix_eq]
  rfl

/-- With `α = σ(u_v)` the network with the free activation is the network. -/
theorem freePre_act (σ : ℝ → ℝ) (x : G.Input → ℝ) (v : V) (hv : ¬ G.IsInput v)
    (θ : G.Param) : freePre G σ x v θ (σ (G.pre σ θ x v)) = G.pre σ θ x := by
  funext t
  induction t using G.acyclic.induction with
  | _ t ih =>
    rw [freePre_eq, pre_eq_sum_ite σ θ x t]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hat : G.adj a t
    · simp only [hat, ↓reduceIte, freeAct]
      by_cases hav : a = v
      · subst hav; simp [act_of_not_isInput σ θ x hv]
      · by_cases ha : G.IsInput a
        · simp [hav, ha, act_of_isInput σ θ x ha]
        · simp [hav, ha, ih a hat, act_of_not_isInput σ θ x ha]
    · simp [hat]

/-- `freePre` is differentiable in the parameter and the free activation together. -/
theorem differentiable_freePre {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (x : G.Input → ℝ) (v : V)
    (t : V) : Differentiable ℝ fun z : G.Param × (Fin 1 → ℝ) => freePre G σ x v z.1 (z.2 0) t := by
  induction t using G.acyclic.induction with
  | _ t ih =>
    have hfun : (fun z : G.Param × (Fin 1 → ℝ) => freePre G σ x v z.1 (z.2 0) t) = fun z =>
        (∑ a, if G.adj a t then weight z.1 a t * freeAct G σ x v z.1 (z.2 0) a else 0)
          + bias z.1 t := funext fun z => freePre_eq σ x v _ _ t
    rw [hfun]
    intro z
    have hw : ∀ a, DifferentiableAt ℝ (fun z : G.Param × (Fin 1 → ℝ) => weight z.1 a t) z :=
      fun a => (differentiableAt_weight a t z.1).comp z differentiableAt_fst
    refine DifferentiableAt.add (DifferentiableAt.fun_sum fun a _ => ?_)
      ((differentiableAt_bias t z.1).comp z differentiableAt_fst)
    by_cases hat : G.adj a t
    · simp only [hat, ↓reduceIte]
      refine (hw a).mul ?_
      unfold freeAct
      by_cases hav : a = v
      · simp only [hav, ↓reduceIte]
        exact (differentiableAt_apply 0 z.2).comp z differentiableAt_snd
      · by_cases ha : G.IsInput a
        · simp only [hav, ha, ↓reduceIte, ↓reduceDIte]
          exact differentiableAt_const _
        · simp only [hav, ha, ↓reduceIte, ↓reduceDIte]
          exact (hσ _).comp z (ih a hat z)
    · simp only [hat, ↓reduceIte]
      exact differentiableAt_const _

/-! ### The conditions on the unit -/

/-- Along `ζ_in` (`ζ_v` for `(p, q, 0)`) at a fixed free activation, the pre-activations move by
`[t = v] (p u_v + q)`. -/
theorem hasDerivAt_freePre_in {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (p q : ℝ) (x : G.Input → ℝ)
    {v : V} (hvin : ¬ G.IsInput v) (hbias : G.biased v ∨ q = 0) (θ : G.Param) (α : ℝ) (t : V) :
    HasDerivAt (fun τ : ℝ => freePre G σ x v (θ + τ • zeta p q 0 v θ) α t)
      (if t = v then p * freePre G σ x v θ α v + q else 0) 0 := by
  set ζ := zeta p q 0 v θ with hζ
  induction t using G.acyclic.induction with
  | _ t ih =>
    have hact : ∀ a, G.adj a t → a ≠ v →
        HasDerivAt (fun τ : ℝ => freeAct G σ x v (θ + τ • ζ) α a) 0 0 := by
      intro a hat hav
      unfold freeAct
      by_cases ha : G.IsInput a
      · simp only [hav, ha, ↓reduceIte, ↓reduceDIte]
        exact hasDerivAt_const _ _
      · simp only [hav, ha, ↓reduceIte, ↓reduceDIte]
        have := (hσ (freePre G σ x v θ α a)).hasDerivAt.comp_of_eq (0 : ℝ) (ih a hat) (by simp)
        simp only [hav, ↓reduceIte, mul_zero] at this
        exact this
    have hterm : ∀ a, HasDerivAt
        (fun τ : ℝ => if G.adj a t then weight (θ + τ • ζ) a t * freeAct G σ x v (θ + τ • ζ) α a
          else 0)
        (if G.adj a t then weight ζ a t * freeAct G σ x v θ α a else 0) 0 := by
      intro a
      by_cases hat : G.adj a t
      · simp only [hat, ↓reduceIte]
        have hwt : HasDerivAt (fun τ : ℝ => weight (θ + τ • ζ) a t) (weight ζ a t) 0 := by
          simp only [weight_add, weight_smul]
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (weight ζ a t)).const_add
            (weight θ a t)
        by_cases hav : a = v
        · have hc : (fun τ : ℝ => weight (θ + τ • ζ) a t * freeAct G σ x v (θ + τ • ζ) α a)
              = fun τ => weight (θ + τ • ζ) a t * α := by
            funext τ; simp [freeAct, hav]
          rw [hc]
          simpa [freeAct, hav] using hwt.mul_const α
        · have := hwt.fun_mul (hact a hat hav)
          simpa using this
      · simp only [hat, ↓reduceIte]
        exact hasDerivAt_const _ _
    have hbt : HasDerivAt (fun τ : ℝ => bias (θ + τ • ζ) t) (bias ζ t) 0 := by
      simp only [bias_add, bias_smul]
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (bias ζ t)).const_add (bias θ t)
    have hsum := (HasDerivAt.fun_sum fun a (_ : a ∈ (univ : Finset V)) => hterm a).add hbt
    have hfun : (fun τ : ℝ => freePre G σ x v (θ + τ • ζ) α t) = fun τ : ℝ =>
        (∑ a, if G.adj a t then weight (θ + τ • ζ) a t * freeAct G σ x v (θ + τ • ζ) α a
          else 0) + bias (θ + τ • ζ) t :=
      funext fun τ => freePre_eq σ x v _ α t
    rw [hfun]
    refine hsum.congr_deriv ?_
    by_cases htv : t = v
    · subst htv
      have hb : bias ζ t = p * bias θ t + q := by
        rw [hζ, bias_zeta]
        simp only [↓reduceIte]
        rcases hbias with hb | hq
        · simp only [hb, ↓reduceIte]
        · by_cases hb : G.biased t
          · simp only [hb, ↓reduceIte]
          · simp only [hb, ↓reduceIte, bias_of_not_biased θ hb, hq]; ring
      have hw : ∀ a, weight ζ a t = p * weight θ a t := by
        intro a; rw [hζ, weight_zeta]; simp
      simp only [hw, hb, ↓reduceIte]
      rw [freePre_eq σ x t θ α t]
      have e : (∑ a, if G.adj a t then p * weight θ a t * freeAct G σ x t θ α a else 0)
          = p * ∑ a, if G.adj a t then weight θ a t * freeAct G σ x t θ α a else 0 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
      rw [e]; ring
    · have hb : bias ζ t = 0 := by rw [hζ, bias_zeta]; simp [htv]
      have hw : ∀ a, weight ζ a t = 0 := by
        intro a; rw [hζ, weight_zeta]; simp [htv]
      simp [hw, hb, htv]

/-- Along `ζ_out` (`ζ_v` for `(0, 0, r)`), with the free activation moving by `r α`, no
pre-activation moves. -/
theorem hasDerivAt_freePre_out {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (r : ℝ) (x : G.Input → ℝ)
    (v : V) (θ : G.Param) (α : ℝ) (t : V) :
    HasDerivAt (fun τ : ℝ => freePre G σ x v (θ + τ • zeta 0 0 r v θ) (α + τ * (r * α)) t) 0 0 := by
  set ζ := zeta 0 0 r v θ with hζ
  induction t using G.acyclic.induction with
  | _ t ih =>
    have hact : ∀ a, G.adj a t → a ≠ v →
        HasDerivAt (fun τ : ℝ => freeAct G σ x v (θ + τ • ζ) (α + τ * (r * α)) a) 0 0 := by
      intro a hat hav
      unfold freeAct
      by_cases ha : G.IsInput a
      · simp only [hav, ha, ↓reduceIte, ↓reduceDIte]
        exact hasDerivAt_const _ _
      · simp only [hav, ha, ↓reduceIte, ↓reduceDIte]
        have := (hσ (freePre G σ x v θ α a)).hasDerivAt.comp_of_eq (0 : ℝ) (ih a hat) (by simp)
        simp only [mul_zero] at this
        exact this
    have hterm : ∀ a, HasDerivAt
        (fun τ : ℝ => if G.adj a t then weight (θ + τ • ζ) a t
          * freeAct G σ x v (θ + τ • ζ) (α + τ * (r * α)) a else 0) 0 0 := by
      intro a
      by_cases hat : G.adj a t
      · simp only [hat, ↓reduceIte]
        have hwt : HasDerivAt (fun τ : ℝ => weight (θ + τ • ζ) a t) (weight ζ a t) 0 := by
          simp only [weight_add, weight_smul]
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (weight ζ a t)).const_add
            (weight θ a t)
        by_cases hav : a = v
        · have hc : (fun τ : ℝ => weight (θ + τ • ζ) a t
                * freeAct G σ x v (θ + τ • ζ) (α + τ * (r * α)) a)
              = fun τ => weight (θ + τ • ζ) a t * (α + τ * (r * α)) := by
            funext τ; simp [freeAct, hav]
          rw [hc]
          have hl : HasDerivAt (fun τ : ℝ => α + τ * (r * α)) (r * α) 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (r * α)).const_add α
          refine (hwt.fun_mul hl).congr_deriv ?_
          have hw : weight ζ a t = -(r * weight θ a t) := by
            rw [hζ, weight_zeta]; simp [hav]
          simp only [hw, zero_smul, add_zero, zero_mul]
          ring
        · refine (hwt.fun_mul (hact a hat hav)).congr_deriv ?_
          have hw : weight ζ a t = 0 := by
            rw [hζ, weight_zeta]; simp [hav]
          simp [hw]
      · simp only [hat, ↓reduceIte]
        exact hasDerivAt_const _ _
    have hbt : HasDerivAt (fun τ : ℝ => bias (θ + τ • ζ) t) 0 0 := by
      have hb : bias ζ t = 0 := by rw [hζ, bias_zeta]; split_ifs <;> simp
      simp only [bias_add, bias_smul, hb, mul_zero, add_zero]
      exact hasDerivAt_const _ _
    have hsum := (HasDerivAt.fun_sum fun a (_ : a ∈ (univ : Finset V)) => hterm a).add hbt
    have hfun : (fun τ : ℝ => freePre G σ x v (θ + τ • ζ) (α + τ * (r * α)) t) = fun τ : ℝ =>
        (∑ a, if G.adj a t then weight (θ + τ • ζ) a t
          * freeAct G σ x v (θ + τ • ζ) (α + τ * (r * α)) a else 0) + bias (θ + τ • ζ) t :=
      funext fun τ => freePre_eq σ x v _ _ t
    rw [hfun]
    exact hsum.congr_deriv (by simp)

/-- `∂u_t/∂a_v = 0` unless `t` is a successor of `v`; in particular `∂u_v/∂a_v = 0`. -/
theorem actPartial_eq_zero_of_not_transGen {σ : ℝ → ℝ} {K : Set ℝ}
    (hK : ∀ z, z ∉ K → DifferentiableAt ℝ σ z) {θ : G.Param} {x : G.Input → ℝ}
    (hx : x ∈ G.admissible σ K θ) (v t : V) (ht : ¬ Relation.TransGen G.adj v t) :
    Drift.actPartial G σ θ x v t = 0 := by
  induction t using G.acyclic.induction with
  | _ t ih =>
    rw [Drift.actPartial_eq hK hx]
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases hat : G.adj a t
    · have hav : a ≠ v := fun h => ht (h ▸ Relation.TransGen.single hat)
      have hva : ¬ Relation.TransGen G.adj v a := fun h => ht (h.tail hat)
      simp [hat, hav, ih a hat hva]
    · simp [hat]

theorem actPartial_self {σ : ℝ → ℝ} {K : Set ℝ} (hK : ∀ z, z ∉ K → DifferentiableAt ℝ σ z)
    {θ : G.Param} {x : G.Input → ℝ} (hx : x ∈ G.admissible σ K θ) (v : V) :
    Drift.actPartial G σ θ x v v = 0 :=
  actPartial_eq_zero_of_not_transGen hK hx v v fun h => G.acyclic.transGen.asymmetric v v h h

/-- The pre-activation `u_v` along `ζ_v` for `(p, q, r)` moves by `p u_v + q`, for any activation
(the neuron `v` does not precede itself). -/
theorem hasDerivAt_pre_self {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (p q r : ℝ)
    (x : G.Input → ℝ) {v : V} (hv : ∃ a, G.adj a v) (hbias : G.biased v ∨ q = 0)
    (θ : G.Param) :
    HasDerivAt (fun τ : ℝ => G.pre σ (θ + τ • zeta p q r v θ) x v) (p * G.pre σ θ x v + q) 0 := by
  have hx : x ∈ G.admissible σ ∅ θ := by simp [Graph.admissible]
  have h := Drift.hasDerivAt_pre_line_defect p q r (fun z _ => hσ z) hv hbias hx v
  rw [actPartial_self (fun z _ => hσ z) hx v, mul_zero, add_zero] at h
  simpa using h

/-! ### The unit network -/

variable (G) in
/-- **The unit network of the neuron `v`** at the input `x`: one place, the pre-activation `u_v`,
and the outputs of the network with the free activation of `v`. -/
noncomputable def unitNet {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (x : G.Input → ℝ) (v : V) :
    UnitNet G.Param 1 G.Output where
  pre θ _ _ := G.pre σ θ x v
  out θ α o := freePre G σ x v θ (α 0) o
  pre_tri _ _ _ _ _ := rfl
  pre_diff _ := fun z => (differentiableAt_pre' hσ z.1 x v).comp z differentiableAt_fst
  out_diff o := differentiable_freePre hσ x v o

/-- **A hidden neuron is a unit** with the directions `ζ_in = ζ_v(p, q, 0)` and
`ζ_out = ζ_v(0, 0, r)`. -/
theorem isUnit {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (p q r : ℝ) (x : G.Input → ℝ) {v : V}
    (hv : G.IsHidden v) (hbias : G.biased v ∨ q = 0) :
    IsUnit (unitNet G hσ x v) p q r (zeta p q 0 v) (zeta 0 0 r v) where
  in_pre θ _ _ := hasDerivAt_pre_self hσ p q 0 x hv.1 hbias θ
  in_out θ α o := by
    have hne : (o : V) ≠ v := by
      rintro h
      obtain ⟨t, ht⟩ := hv.2
      exact o.2.2 t (h ▸ ht)
    have := hasDerivAt_freePre_in hσ p q x (fun h => hv.1.elim fun a ha => h a ha) hbias θ (α 0)
      (o : V)
    show HasDerivAt (fun τ : ℝ => freePre G σ x v (θ + τ • zeta p q 0 v θ) (α 0) o) 0 0
    simpa [hne] using this
  out_pre θ _ _ := by
    have := hasDerivAt_pre_self hσ 0 0 r x hv.1 (Or.inr rfl) θ
    show HasDerivAt (fun τ : ℝ => G.pre σ (θ + τ • zeta 0 0 r v θ) x v) 0 0
    simpa using this
  out_out θ α o := by
    have := hasDerivAt_freePre_out hσ r x v θ (α 0) (o : V)
    show HasDerivAt (fun τ : ℝ => freePre G σ x v (θ + τ • zeta 0 0 r v θ) ((α + τ • r • α) 0) o)
      0 0
    have e : ∀ τ : ℝ, (α + τ • r • α) 0 = α 0 + τ * (r * α 0) := fun τ => by simp
    simp only [e]
    exact this

theorem zeta_add (p q r : ℝ) (v : V) (θ : G.Param) :
    zeta p q 0 v θ + zeta 0 0 r v θ = zeta p q r v θ := by
  ext i
  rcases i with e | u
  · simp [zeta]
  · simp only [zeta, PiLp.add_apply]
    split_ifs <;> ring

/-- The outputs of the unit network are the outputs of the network. -/
theorem f_eq {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (x : G.Input → ℝ) {v : V} (hv : G.IsHidden v)
    (θ : G.Param) (o : G.Output) : (unitNet G hσ x v).f σ θ o = G.pre σ θ x o := by
  have hA : (unitNet G hσ x v).act σ θ 0 0 = σ (G.pre σ θ x v) := by
    rw [UnitNet.act_eq]; simp [unitNet]
  show freePre G σ x v θ ((unitNet G hσ x v).act σ θ 0 0) o = _
  rw [hA, freePre_act σ x v (fun h => hv.1.elim fun a ha => h a ha) θ]

/-- **Lemma `arch-lem:shared` for a hidden neuron of a network on a directed acyclic graph**, from
the abstract lemma: for a differentiable `σ`, a hidden neuron `v` which is biased or `q = 0`, and
a function `g` of the outputs, differentiable at the outputs,
`⟨ζ_v(θ), ∇_θ g(f_θ(x))⟩ = (∂g/∂a_v) Δ(u_v)`, with the total derivative `∂g/∂a_v` of
`SharedUnit.UnitNet.unitPartial`. -/
theorem inner_zeta_gradient_comp {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (p q r : ℝ)
    (x : G.Input → ℝ) {v : V} (hv : G.IsHidden v) (hbias : G.biased v ∨ q = 0) (θ : G.Param)
    {g : (G.Output → ℝ) → ℝ} (hg : DifferentiableAt ℝ g fun o : G.Output => G.pre σ θ x o) :
    ⟪zeta p q r v θ, ∇ (fun θ' : G.Param => g fun o : G.Output => G.pre σ θ' x o) θ⟫
      = (unitNet G hσ x v).unitPartial σ θ 0 g * Drift.defect σ p q r (G.pre σ θ x v) := by
  have hf : ∀ θ', (fun o => (unitNet G hσ x v).f σ θ' o) = fun o : G.Output => G.pre σ θ' x o :=
    fun θ' => funext fun o => f_eq hσ x hv θ' o
  have h := (unitNet G hσ x v).inner_zeta_gradient_comp σ hσ (isUnit hσ p q r x hv hbias) θ
    (g := g) (by rw [hf]; exact hg)
  simp only [hf, zeta_add, Fin.sum_univ_one] at h
  exact h

/-- The vertices which do not follow `v` do not see the free activation of `v`. -/
theorem freePre_eq_of_not_transGen (σ : ℝ → ℝ) (x : G.Input → ℝ) (v : V) (θ : G.Param)
    (α α' : ℝ) (t : V) (ht : ¬ Relation.TransGen G.adj v t) :
    freePre G σ x v θ α t = freePre G σ x v θ α' t := by
  induction t using G.acyclic.induction with
  | _ t ih =>
    rw [freePre_eq, freePre_eq]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hat : G.adj a t
    · have hav : a ≠ v := fun h => ht (h ▸ Relation.TransGen.single hat)
      have hva : ¬ Relation.TransGen G.adj v a := fun h => ht (h.tail hat)
      simp [hat, hav, freeAct, ih a hat hva]
    · simp [hat]

/-- The network with the free activation `σ(u_v) + ε` is the perturbed forward pass
`Drift.preShift`. -/
theorem freePre_eq_preShift (σ : ℝ → ℝ) (x : G.Input → ℝ) {v : V} (hv : ¬ G.IsInput v)
    (θ : G.Param) (ε : ℝ) :
    freePre G σ x v θ (σ (G.pre σ θ x v) + ε) = Drift.preShift G σ θ x v ε := by
  have hvv : freePre G σ x v θ (σ (G.pre σ θ x v) + ε) v = G.pre σ θ x v := by
    rw [freePre_eq_of_not_transGen σ x v θ _ (σ (G.pre σ θ x v)) v
      fun h => G.acyclic.transGen.asymmetric v v h h, freePre_act σ x v hv θ]
  funext t
  induction t using G.acyclic.induction with
  | _ t ih =>
    rw [freePre_eq, Drift.preShift_eq_sum_ite]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hat : G.adj a t
    · simp only [hat, ↓reduceIte, freeAct, Drift.actShift]
      by_cases hav : a = v
      · subst hav
        rw [← ih a hat, hvv]
        simp [hv]
      · by_cases ha : G.IsInput a
        · simp [hav, ha]
        · simp [hav, ha, ih a hat]
    · simp [hat]

/-- The total derivative of the unit network is the total derivative `Drift.gPartial` of the
perturbed forward pass. -/
theorem unitPartial_eq_gPartial {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (x : G.Input → ℝ)
    {v : V} (hv : G.IsHidden v) (θ : G.Param) (g : (G.Output → ℝ) → ℝ) :
    (unitNet G hσ x v).unitPartial σ θ 0 g = Drift.gPartial G σ θ x v g := by
  have hvin : ¬ G.IsInput v := fun h => hv.1.elim fun a ha => h a ha
  have hA : ∀ ε : ℝ, (unitNet G hσ x v).act σ θ (ε • Pi.single 0 1) 0
      = σ (G.pre σ θ x v) + ε := fun ε => by
    rw [UnitNet.act_eq]; simp [unitNet]
  rw [UnitNet.unitPartial, Drift.gPartial]
  congr 1
  funext ε
  show g (fun o => freePre G σ x v θ ((unitNet G hσ x v).act σ θ (ε • Pi.single 0 1) 0) o) = _
  rw [hA, freePre_eq_preShift σ x hvin θ ε]

/-- `inner_zeta_gradient_comp` with the total derivative `Drift.gPartial` of the perturbed
forward pass: the abstract lemma gives back `Drift.inner_zeta_gradient_comp` for a differentiable
activation. -/
theorem inner_zeta_gradient_comp_gPartial {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (p q r : ℝ)
    (x : G.Input → ℝ) {v : V} (hv : G.IsHidden v) (hbias : G.biased v ∨ q = 0) (θ : G.Param)
    {g : (G.Output → ℝ) → ℝ} (hg : DifferentiableAt ℝ g fun o : G.Output => G.pre σ θ x o) :
    ⟪zeta p q r v θ, ∇ (fun θ' : G.Param => g fun o : G.Output => G.pre σ θ' x o) θ⟫
      = Drift.gPartial G σ θ x v g * Drift.defect σ p q r (G.pre σ θ x v) := by
  rw [inner_zeta_gradient_comp hσ p q r x hv hbias θ hg, unitPartial_eq_gPartial hσ x hv θ g]

end SharedDag

end Appendix

end ConservationLaws
