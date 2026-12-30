/-
The defect of an activation without property (H), on a directed acyclic graph.
Paper: Lemma `arch-lem:shared` (one place per unit: a neuron of a network on a graph).

For real `p, q, r` the *defect* of `σ` is `Δ(z) = (p z + q) σ'(z) - r σ(z)`; property (H) with
`(p, q, r)` says `Δ = 0`. For a hidden neuron `v` the *total derivative with respect to the
activation of `v`* of a function `g` of the outputs is defined by a perturbed forward pass: in
`preShift σ θ x v ε` the activation `σ(u_v)` is replaced by `σ(u_v) + ε` wherever it is used,
i.e. in the pre-activations of all successors of `v`, and
`∂g/∂a_v = d/dε g(u_o(ε))_o |_{ε = 0}`.

Proved:
* `hasDerivAt_pre_line_defect`: along the line `τ ↦ θ + τ ζ_v(θ)` the pre-activation of a vertex
  `t` has the derivative `[t = v] (p u_v + q) + Δ(u_v) ∂u_t/∂a_v` at `τ = 0`;
* `inner_zeta_gradient_comp` (**Lemma `arch-lem:shared`**):
  `⟨ζ_v(θ), ∇_θ g(f_θ(x))⟩ = (∂g/∂a_v) Δ(u_v)`, and `inner_zeta_field_eq`, the case of one output;
* `actPartial_eq_sum_back`: `∂u_o/∂a_v = ∑_t w_{vt} g_t`, with the backward pass `g_t = ∂u_o/∂u_t`.

The activation is only asked to be differentiable at the pre-activations of the hidden neurons
(an admissible input), and `g` only differentiable at the output.
-/
import ConservationLaws.NeuronLawDAG
import ConservationLaws.Backprop

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Drift

open scoped RealInnerProductSpace Gradient Topology Classical
open Finset Graph

variable {V : Type*} [Fintype V] {G : Graph V}

/-- **The defect** `Δ(z) = (p z + q) σ'(z) - r σ(z)` of the activation `σ` for the triple
`(p, q, r)`. Property (H) with `(p, q, r)` is the vanishing of the defect. -/
noncomputable def defect (σ : ℝ → ℝ) (p q r : ℝ) (z : ℝ) : ℝ :=
  (p * z + q) * deriv σ z - r * σ z

/-- Under property (H) the defect vanishes wherever `σ` is differentiable. -/
theorem defect_eq_zero {σ : ℝ → ℝ} {p q r : ℝ} (hσ : PropertyH σ p q r) {z : ℝ}
    (hz : DifferentiableAt ℝ σ z) : defect σ p q r z = 0 := by
  rw [defect, hσ.eqn z hz, sub_self]

variable (G) in
/-- **The perturbed forward pass**: the pre-activations of the network in which the activation
of the vertex `v` is replaced by `σ(u_v) + ε` in the pre-activations of its successors. -/
noncomputable def preShift (σ : ℝ → ℝ) (θ : G.Param) (x : G.Input → ℝ) (v : V) (ε : ℝ) :
    V → ℝ :=
  G.acyclic.fix fun t rec =>
    (∑ a, if h : G.adj a t then
        weight θ a t * ((if ha : G.IsInput a then x ⟨a, ha⟩ else σ (rec a h))
          + if a = v then ε else 0) else 0)
      + bias θ t

variable (G) in
/-- The activations of the perturbed forward pass: `a_a + [a = v] ε`. -/
noncomputable def actShift (σ : ℝ → ℝ) (θ : G.Param) (x : G.Input → ℝ) (v : V) (ε : ℝ)
    (a : V) : ℝ :=
  (if ha : G.IsInput a then x ⟨a, ha⟩ else σ (preShift G σ θ x v ε a)) + if a = v then ε else 0

theorem preShift_eq_sum_ite (σ : ℝ → ℝ) (θ : G.Param) (x : G.Input → ℝ) (v : V) (ε : ℝ)
    (t : V) :
    preShift G σ θ x v ε t
      = (∑ a, if G.adj a t then weight θ a t * actShift G σ θ x v ε a else 0) + bias θ t := by
  rw [preShift, WellFounded.fix_eq]
  rfl

/-- Without perturbation the perturbed forward pass is the forward pass. -/
theorem preShift_zero (σ : ℝ → ℝ) (θ : G.Param) (x : G.Input → ℝ) (v : V) :
    preShift G σ θ x v 0 = G.pre σ θ x := by
  funext t
  induction t using G.acyclic.induction with
  | _ t ih =>
    rw [preShift_eq_sum_ite, pre_eq_sum_ite]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hat : G.adj a t
    · simp only [hat, ↓reduceIte, actShift, act]
      by_cases ha : G.IsInput a
      · simp [ha]
      · simp [ha, ih a hat]
    · simp [hat]

variable (G) in
/-- **The total derivative of the pre-activation `u_o` with respect to the activation of `v`**:
`∂u_o/∂a_v = d/dε u_o(ε) |_{ε = 0}` for the perturbed forward pass. For an output `o` this is
`∂f^o/∂a_v`. -/
noncomputable def actPartial (σ : ℝ → ℝ) (θ : G.Param) (x : G.Input → ℝ) (v o : V) : ℝ :=
  deriv (fun ε => preShift G σ θ x v ε o) 0

variable (G) in
/-- **The total derivative of a function `g` of the outputs with respect to the activation of
`v`**: `∂g/∂a_v = d/dε g(u_o(ε))_o |_{ε = 0}` for the perturbed forward pass. -/
noncomputable def gPartial (σ : ℝ → ℝ) (θ : G.Param) (x : G.Input → ℝ) (v : V)
    (g : (G.Output → ℝ) → ℝ) : ℝ :=
  deriv (fun ε => g fun o : G.Output => preShift G σ θ x v ε o) 0

/-- **The forward recursion for `∂u_t/∂a_v`**: at an admissible input,
`∂u_t/∂a_v = ∑_{a → t} w_{at} ([a not an input] σ'(u_a) ∂u_a/∂a_v + [a = v])`. -/
theorem hasDerivAt_preShift {σ : ℝ → ℝ} {K : Set ℝ}
    (hK : ∀ z, z ∉ K → DifferentiableAt ℝ σ z) {θ : G.Param} {x : G.Input → ℝ}
    (hx : x ∈ G.admissible σ K θ) (v t : V) :
    HasDerivAt (fun ε => preShift G σ θ x v ε t)
      (∑ a, if G.adj a t then weight θ a t * ((if G.IsInput a then 0
          else deriv σ (G.pre σ θ x a) * actPartial G σ θ x v a) + if a = v then 1 else 0)
        else 0) 0 := by
  induction t using G.acyclic.induction with
  | _ t ih =>
    have hterm : ∀ a, HasDerivAt
        (fun ε => if G.adj a t then weight θ a t * actShift G σ θ x v ε a else 0)
        (if G.adj a t then weight θ a t * ((if G.IsInput a then 0
          else deriv σ (G.pre σ θ x a) * actPartial G σ θ x v a) + if a = v then 1 else 0)
          else 0) 0 := by
      intro a
      by_cases hat : G.adj a t
      · simp only [hat, ↓reduceIte]
        refine HasDerivAt.const_mul _ ?_
        have hshift : HasDerivAt (fun ε : ℝ => if a = v then ε else 0)
            (if a = v then 1 else 0) 0 := by
          by_cases hav : a = v
          · simp only [hav, ↓reduceIte]; exact hasDerivAt_id 0
          · simp only [hav, ↓reduceIte]; exact hasDerivAt_const _ _
        unfold actShift
        by_cases ha : G.IsInput a
        · simp only [ha, ↓reduceDIte, ↓reduceIte]
          exact (hasDerivAt_const (0 : ℝ) (x ⟨a, ha⟩)).add hshift
        · simp only [ha, ↓reduceDIte, ↓reduceIte]
          have hda := ih a hat
          have hd : HasDerivAt (fun ε => preShift G σ θ x v ε a) (actPartial G σ θ x v a) 0 := by
            rw [actPartial, hda.deriv]; exact hda
          have hσd := hK _ (hx a (G.isHidden_of_adj_of_not_isInput hat ha))
          have hσd' : HasDerivAt σ (deriv σ (G.pre σ θ x a)) (preShift G σ θ x v 0 a) := by
            rw [preShift_zero]; exact hσd.hasDerivAt
          exact (hσd'.comp 0 hd).add hshift
      · simp only [hat, ↓reduceIte]
        exact hasDerivAt_const _ _
    have hsum := (HasDerivAt.fun_sum fun a (_ : a ∈ (univ : Finset V)) => hterm a).add
      (hasDerivAt_const (0 : ℝ) (bias θ t))
    have hfun : (fun ε => preShift G σ θ x v ε t) = fun ε =>
        (∑ a, if G.adj a t then weight θ a t * actShift G σ θ x v ε a else 0) + bias θ t :=
      funext fun ε => preShift_eq_sum_ite σ θ x v ε t
    rw [hfun]
    exact hsum.congr_deriv (add_zero _)

/-- The forward recursion for `∂u_t/∂a_v`, as an equation. -/
theorem actPartial_eq {σ : ℝ → ℝ} {K : Set ℝ}
    (hK : ∀ z, z ∉ K → DifferentiableAt ℝ σ z) {θ : G.Param} {x : G.Input → ℝ}
    (hx : x ∈ G.admissible σ K θ) (v t : V) :
    actPartial G σ θ x v t
      = ∑ a, if G.adj a t then weight θ a t * ((if G.IsInput a then 0
          else deriv σ (G.pre σ θ x a) * actPartial G σ θ x v a) + if a = v then 1 else 0)
        else 0 :=
  (hasDerivAt_preShift hK hx v t).deriv

theorem hasDerivAt_actPartial {σ : ℝ → ℝ} {K : Set ℝ}
    (hK : ∀ z, z ∉ K → DifferentiableAt ℝ σ z) {θ : G.Param} {x : G.Input → ℝ}
    (hx : x ∈ G.admissible σ K θ) (v t : V) :
    HasDerivAt (fun ε => preShift G σ θ x v ε t) (actPartial G σ θ x v t) 0 := by
  rw [actPartial_eq hK hx v t]; exact hasDerivAt_preShift hK hx v t

/-! ### The derivative along `ζ_v` -/

/-- **The pre-activations along the line `τ ↦ θ + τ ζ_v(θ)`, for any activation.** Let `v` be a
vertex which is not an input, and let `v` be biased or `q = 0`. At an admissible input the
pre-activation of a vertex `t` has the derivative `[t = v] (p u_v + q) + Δ(u_v) ∂u_t/∂a_v` at
`τ = 0`. Under property (H) (`Δ = 0`) this is `hasDerivAt_pre_line`. -/
theorem hasDerivAt_pre_line_defect {σ : ℝ → ℝ} (p q r : ℝ) {K : Set ℝ}
    (hK : ∀ z, z ∉ K → DifferentiableAt ℝ σ z) {v : V} (hv : ∃ a, G.adj a v)
    (hbias : G.biased v ∨ q = 0) {θ : G.Param} {x : G.Input → ℝ}
    (hx : x ∈ G.admissible σ K θ) (t : V) :
    HasDerivAt (fun τ : ℝ => G.pre σ (θ + τ • zeta p q r v θ) x t)
      ((if t = v then p * G.pre σ θ x v + q else 0)
        + defect σ p q r (G.pre σ θ x v) * actPartial G σ θ x v t) 0 := by
  have hvin : ¬ G.IsInput v := fun h => hv.elim fun a ha => h a ha
  set ζ := zeta p q r v θ with hζ
  set Δv := defect σ p q r (G.pre σ θ x v) with hΔv
  set S : V → ℝ := actPartial G σ θ x v with hS
  induction t using G.acyclic.induction with
  | _ t ih =>
    set A : V → ℝ := fun a => if G.IsInput a then 0
      else deriv σ (G.pre σ θ x a) * ((if a = v then p * G.pre σ θ x v + q else 0) + Δv * S a)
      with hA
    have hact : ∀ a, G.adj a t → HasDerivAt (fun τ : ℝ => G.act σ (θ + τ • ζ) x a) (A a) 0 := by
      intro a hat
      by_cases ha : G.IsInput a
      · simp only [act_of_isInput σ _ x ha, hA, ha, ↓reduceIte]
        exact hasDerivAt_const _ _
      · simp only [act_of_not_isInput σ _ x ha, hA, ha, ↓reduceIte]
        have hd := hK _ (hx a (G.isHidden_of_adj_of_not_isInput hat ha))
        exact hd.hasDerivAt.comp_of_eq 0 (ih a hat) (by simp)
    have hterm : ∀ a, HasDerivAt
        (fun τ : ℝ => if G.adj a t then weight (θ + τ • ζ) a t * G.act σ (θ + τ • ζ) x a else 0)
        (if G.adj a t then weight ζ a t * G.act σ θ x a + weight θ a t * A a else 0) 0 := by
      intro a
      by_cases hat : G.adj a t
      · simp only [hat, ↓reduceIte]
        have hwt : HasDerivAt (fun τ : ℝ => weight (θ + τ • ζ) a t) (weight ζ a t) 0 := by
          simp only [weight_add, weight_smul]
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (weight ζ a t)).const_add
            (weight θ a t)
        refine (hwt.fun_mul (hact a hat)).congr_deriv ?_
        simp
      · simp only [hat, ↓reduceIte]
        exact hasDerivAt_const _ _
    have hbt : HasDerivAt (fun τ : ℝ => bias (θ + τ • ζ) t) (bias ζ t) 0 := by
      simp only [bias_add, bias_smul]
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (bias ζ t)).const_add (bias θ t)
    have hsum := (HasDerivAt.fun_sum fun a (_ : a ∈ (univ : Finset V)) => hterm a).add hbt
    have hfun : (fun τ : ℝ => G.pre σ (θ + τ • ζ) x t) = fun τ : ℝ =>
        (∑ a, if G.adj a t then weight (θ + τ • ζ) a t * G.act σ (θ + τ • ζ) x a else 0)
          + bias (θ + τ • ζ) t :=
      funext fun τ => pre_eq_sum_ite σ _ x t
    rw [hfun]
    refine hsum.congr_deriv ?_
    -- the contribution of one antecedent
    have hterm' : ∀ a, (if G.adj a t then weight ζ a t * G.act σ θ x a + weight θ a t * A a
        else 0) = (if t = v then p * (if G.adj a t then weight θ a t * G.act σ θ x a else 0)
          else 0)
        + Δv * (if G.adj a t then weight θ a t * ((if G.IsInput a then 0
          else deriv σ (G.pre σ θ x a) * S a) + if a = v then 1 else 0) else 0) := by
      intro a
      by_cases hat : G.adj a t
      · simp only [hat, ↓reduceIte]
        by_cases hav : a = v
        · subst hav
          have hta : t ≠ a := fun h => G.irrefl a (h ▸ hat)
          simp only [hζ, weight_zeta, hta, hA, hvin, act_of_not_isInput σ θ x hvin, ↓reduceIte,
            hΔv, defect]
          ring
        · simp only [hζ, weight_zeta, hav, hA, ↓reduceIte]
          by_cases htv : t = v
          · by_cases ha : G.IsInput a
            · simp only [htv, ha, ↓reduceIte]; ring
            · simp only [htv, ha, ↓reduceIte]; ring
          · by_cases ha : G.IsInput a
            · simp only [htv, ha, ↓reduceIte]; ring
            · simp only [htv, ha, ↓reduceIte]; ring
      · simp [hat]
    rw [Finset.sum_congr rfl fun a _ => hterm' a, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← actPartial_eq hK hx v t]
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
      simp only [↓reduceIte, ← Finset.mul_sum]
      rw [hb, pre_eq_sum_ite σ θ x t]
      ring
    · have hb : bias ζ t = 0 := by
        rw [hζ, bias_zeta]
        simp only [htv, ↓reduceIte]
      simp only [htv, ↓reduceIte, Finset.sum_const_zero, hb]
      ring

/-- **Lemma `arch-lem:shared`, one output.** Let `v` be a hidden neuron which is biased, or let
`q = 0`. At an admissible input `x`, for every output `o`,
`⟨ζ_v(θ), ∇_θ f^o_θ(x)⟩ = (∂f^o/∂a_v) Δ(u_v)`. -/
theorem inner_zeta_field_eq {σ : ℝ → ℝ} (p q r : ℝ) {K : Set ℝ}
    (hK : ∀ z, z ∉ K → DifferentiableAt ℝ σ z) {v : V} (hv : G.IsHidden v)
    (hbias : G.biased v ∨ q = 0) {θ : G.Param} {x : G.Input → ℝ}
    (hx : x ∈ G.admissible σ K θ) (o : G.Output) :
    ⟪zeta p q r v θ, (G.family σ K).field θ x o⟫
      = actPartial G σ θ x v o * defect σ p q r (G.pre σ θ x v) := by
  have hne : (o : V) ≠ v := by
    rintro rfl
    obtain ⟨t, ht⟩ := hv.2
    exact o.2.2 t ht
  have h := hasDerivAt_pre_line_defect p q r hK hv.1 hbias hx (o : V)
  simp only [hne, ↓reduceIte, zero_add] at h
  exact (inner_gradient_eq_of_hasDerivAt_line (differentiableAt_pre hK hx (o : V)) h).trans
    (mul_comm _ _)

/-- Under property (H), `inner_zeta_field_eq` gives back `inner_zeta_field`. -/
theorem inner_zeta_field_eq_zero {σ : ℝ → ℝ} {p q r : ℝ} (hσ : PropertyH σ p q r)
    {K : Set ℝ} (hK : ∀ z, z ∉ K → DifferentiableAt ℝ σ z) {v : V} (hv : G.IsHidden v)
    (hbias : G.biased v ∨ q = 0) {θ : G.Param} {x : G.Input → ℝ}
    (hx : x ∈ G.admissible σ K θ) (o : G.Output) :
    ⟪zeta p q r v θ, (G.family σ K).field θ x o⟫ = 0 := by
  rw [inner_zeta_field_eq p q r hK hv hbias hx o, defect_eq_zero hσ (hK _ (hx v hv)), mul_zero]

/-- The chain rule for `∂g/∂a_v`: `∂g/∂a_v = ∑_o (∂g/∂f^o) (∂f^o/∂a_v)`, with the partial
derivatives `∂g/∂f^o` of `g` at the output `f_θ(x)`. -/
theorem hasDerivAt_gPartial {σ : ℝ → ℝ} {K : Set ℝ}
    (hK : ∀ z, z ∉ K → DifferentiableAt ℝ σ z) {θ : G.Param} {x : G.Input → ℝ}
    (hx : x ∈ G.admissible σ K θ) (v : V) {g : (G.Output → ℝ) → ℝ}
    (hg : DifferentiableAt ℝ g fun o : G.Output => G.pre σ θ x o) :
    HasDerivAt (fun ε => g fun o : G.Output => preShift G σ θ x v ε o)
      (fderiv ℝ g (fun o : G.Output => G.pre σ θ x o)
        (fun o : G.Output => actPartial G σ θ x v o)) 0 := by
  have hpi : HasDerivAt (fun ε => fun o : G.Output => preShift G σ θ x v ε o)
      (fun o : G.Output => actPartial G σ θ x v o) 0 :=
    hasDerivAt_pi.mpr fun o => hasDerivAt_actPartial hK hx v o
  have hg' : HasFDerivAt g (fderiv ℝ g (fun o : G.Output => G.pre σ θ x o))
      (fun o : G.Output => preShift G σ θ x v 0 o) := by
    rw [preShift_zero]; exact hg.hasFDerivAt
  exact hg'.comp_hasDerivAt 0 hpi

theorem gPartial_eq {σ : ℝ → ℝ} {K : Set ℝ}
    (hK : ∀ z, z ∉ K → DifferentiableAt ℝ σ z) {θ : G.Param} {x : G.Input → ℝ}
    (hx : x ∈ G.admissible σ K θ) (v : V) {g : (G.Output → ℝ) → ℝ}
    (hg : DifferentiableAt ℝ g fun o : G.Output => G.pre σ θ x o) :
    gPartial G σ θ x v g
      = ∑ o : G.Output, fderiv ℝ g (fun o : G.Output => G.pre σ θ x o) (Pi.single o 1)
          * actPartial G σ θ x v o := by
  rw [gPartial, (hasDerivAt_gPartial hK hx v hg).deriv]
  conv_lhs => rw [show (fun o : G.Output => actPartial G σ θ x v o)
    = ∑ o : G.Output, actPartial G σ θ x v o • Pi.single o 1 from by
      ext o'; simp [Finset.sum_apply, Pi.single_apply]]
  simp [map_sum, map_smul, mul_comm]

/-- The derivative of `g(f_θ(x))` along the line `τ ↦ θ + τ ζ_v(θ)` is `(∂g/∂a_v) Δ(u_v)`. -/
theorem hasDerivAt_comp_line {σ : ℝ → ℝ} (p q r : ℝ) {K : Set ℝ}
    (hK : ∀ z, z ∉ K → DifferentiableAt ℝ σ z) {v : V} (hv : G.IsHidden v)
    (hbias : G.biased v ∨ q = 0) {θ : G.Param} {x : G.Input → ℝ}
    (hx : x ∈ G.admissible σ K θ) {g : (G.Output → ℝ) → ℝ}
    (hg : DifferentiableAt ℝ g fun o : G.Output => G.pre σ θ x o) :
    HasDerivAt (fun τ : ℝ => g fun o : G.Output => G.pre σ (θ + τ • zeta p q r v θ) x o)
      (gPartial G σ θ x v g * defect σ p q r (G.pre σ θ x v)) 0 := by
  have hpi : HasDerivAt (fun τ : ℝ => fun o : G.Output => G.pre σ (θ + τ • zeta p q r v θ) x o)
      (defect σ p q r (G.pre σ θ x v) • fun o : G.Output => actPartial G σ θ x v o) 0 := by
    refine hasDerivAt_pi.mpr fun o => ?_
    have hne : (o : V) ≠ v := by
      rintro rfl
      obtain ⟨t, ht⟩ := hv.2
      exact o.2.2 t ht
    have h := hasDerivAt_pre_line_defect p q r hK hv.1 hbias hx (o : V)
    simp only [hne, ↓reduceIte, zero_add] at h
    simpa using h
  have hg' : HasFDerivAt g (fderiv ℝ g (fun o : G.Output => G.pre σ θ x o))
      (fun o : G.Output => G.pre σ (θ + (0 : ℝ) • zeta p q r v θ) x o) := by
    simpa using hg.hasFDerivAt
  refine (hg'.comp_hasDerivAt 0 hpi).congr_deriv ?_
  rw [map_smul, smul_eq_mul, gPartial, (hasDerivAt_gPartial hK hx v hg).deriv, mul_comm]

/-- **Lemma `arch-lem:shared`** (on a directed acyclic graph). Let `v` be a hidden neuron which
is biased, or let `q = 0`, let `x` be an admissible input and `g` a function of the outputs,
differentiable at `f_θ(x)`. Then
`⟨ζ_v(θ), ∇_θ g(f_θ(x))⟩ = (∂g/∂a_v) Δ(u_v)`, where `∂g/∂a_v` is the total derivative of `g`
with respect to the activation of `v` (`gPartial`) and `Δ(z) = (p z + q) σ'(z) - r σ(z)`. -/
theorem inner_zeta_gradient_comp {σ : ℝ → ℝ} (p q r : ℝ) {K : Set ℝ}
    (hK : ∀ z, z ∉ K → DifferentiableAt ℝ σ z) {v : V} (hv : G.IsHidden v)
    (hbias : G.biased v ∨ q = 0) {θ : G.Param} {x : G.Input → ℝ}
    (hx : x ∈ G.admissible σ K θ) {g : (G.Output → ℝ) → ℝ}
    (hg : DifferentiableAt ℝ g fun o : G.Output => G.pre σ θ x o) :
    ⟪zeta p q r v θ, ∇ (fun θ' : G.Param => g fun o : G.Output => G.pre σ θ' x o) θ⟫
      = gPartial G σ θ x v g * defect σ p q r (G.pre σ θ x v) := by
  have hd : DifferentiableAt ℝ (fun θ' : G.Param => g fun o : G.Output => G.pre σ θ' x o) θ :=
    hg.comp θ (differentiableAt_pi.mpr fun o => differentiableAt_pre hK hx (o : V))
  exact inner_gradient_eq_of_hasDerivAt_line hd (hasDerivAt_comp_line p q r hK hv hbias hx hg)

/-! ### `∂f^o/∂a_v` by the backward pass -/

/-- **`∂u_o/∂a_v` by the backward pass**: for a vertex `o` without outgoing edge which is not an
input and a vertex `v ≠ o`, `∂u_o/∂a_v = ∑_t w_{vt} g_t` with `g_t = ∂u_o/∂u_t` (`back`). -/
theorem actPartial_eq_sum_back {σ : ℝ → ℝ} {K : Set ℝ}
    (hK : ∀ z, z ∉ K → DifferentiableAt ℝ σ z) {θ : G.Param} {x : G.Input → ℝ}
    (hx : x ∈ G.admissible σ K θ) {o : V} (ho : G.IsOutput o) (v : V) :
    actPartial G σ θ x v o = ∑ t, weight θ v t * G.back σ θ x o t := by
  set d : V → ℝ := actPartial G σ θ x v with hd
  set c : V → ℝ := fun a => if G.IsInput a then 0 else deriv σ (G.pre σ θ x a) * d a with hc
  set g : V → ℝ := G.back σ θ x o with hg
  have hrec : ∀ t, d t = weight θ v t + ∑ a, weight θ a t * c a := by
    intro t
    simp only [hd, hc]
    rw [actPartial_eq hK hx v t]
    have e : ∀ a, (if G.adj a t then weight θ a t * ((if G.IsInput a then 0
        else deriv σ (G.pre σ θ x a) * actPartial G σ θ x v a) + if a = v then 1 else 0) else 0)
        = (if a = v then weight θ a t else 0) + weight θ a t * (if G.IsInput a then 0
          else deriv σ (G.pre σ θ x a) * actPartial G σ θ x v a) := by
      intro a
      by_cases hat : G.adj a t
      · simp only [hat, ↓reduceIte]
        split_ifs <;> ring
      · simp [hat, weight_of_not_adj θ hat]
    rw [Finset.sum_congr rfl fun a _ => e a, Finset.sum_add_distrib]
    simp
  have hdin : ∀ t, G.IsInput t → d t = 0 := by
    intro t ht
    rw [hd, actPartial_eq hK hx v t]
    exact Finset.sum_eq_zero fun a _ => by simp [ht a]
  have h1 : ∀ a, c a * ∑ t, weight θ a t * g t
      = if a = o ∨ G.IsInput a then 0 else g a * d a := by
    intro a
    by_cases hao : a = o
    · subst hao
      have : ∑ t, weight θ a t * g t = 0 :=
        Finset.sum_eq_zero fun t _ => by rw [weight_of_not_adj θ (ho.2 t), zero_mul]
      simp [this]
    · by_cases hin : G.IsInput a
      · simp [hc, hin]
      · have hb : g a = deriv σ (G.pre σ θ x a) * ∑ t, weight θ a t * g t := back_eq σ θ x hao
        simp only [hao, hin, or_self, ↓reduceIte, hc]
        rw [hb]; ring
  have h2 : ∀ t, g t * d t
      = (if t = o then d o else 0) + (if t = o ∨ G.IsInput t then 0 else g t * d t) := by
    intro t
    by_cases hto : t = o
    · subst hto
      simp [hg]
    · by_cases hin : G.IsInput t
      · simp [hto, hin, hdin t hin]
      · simp [hto, hin]
  have h3 : ∑ t, g t * weight θ v t = ∑ t, g t * d t - ∑ a, c a * ∑ t, weight θ a t * g t := by
    have : ∀ t, g t * weight θ v t = g t * d t - ∑ a, g t * (weight θ a t * c a) := by
      intro t
      have e : ∑ a, g t * (weight θ a t * c a) = g t * ∑ a, weight θ a t * c a :=
        (Finset.mul_sum _ _ _).symm
      rw [e, hrec t]
      ring
    simp only [this, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by ring
  have h4 : d o = ∑ t, g t * weight θ v t := by
    rw [h3]
    simp only [h1]
    rw [Finset.sum_congr rfl fun t _ => h2 t, Finset.sum_add_distrib]
    simp
  rw [h4]
  exact Finset.sum_congr rfl fun t _ => mul_comm _ _

end Drift

end ConservationLaws
