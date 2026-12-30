/-
Local versions of the forward-pass lemmas, for inputs at which only the vertices below a given
vertex avoid the kinks of the activation. Used for Lemma `app-lem:peel`
(sections/appendix/g-other.tex), whose intervals `I_ℓ` only require that the layers strictly
below `ℓ` avoid kinks.

* `Graph.differentiableAt_pre_of_below`: the pre-activation of `v` is differentiable in the
  parameter if all hidden strict ancestors of `v` avoid the kinks.
* `Graph.hasDerivAt_pre_line_of_below`: the variation of the pre-activations along `ζ_v(θ)`
  (`hasDerivAt_pre_line` under the same local assumption).
-/
import ConservationLaws.NeuronLawDAG

set_option linter.unusedSectionVars false

namespace ConservationLaws

open scoped RealInnerProductSpace Gradient Topology Classical
open Finset

namespace Graph

variable {V : Type*} [Fintype V] {G : Graph V}

/-- The pre-activation of `v` is differentiable in the parameter if every hidden vertex in a
downward closed set `Q` which contains the antecedents of `v` avoids the kinks. -/
theorem differentiableAt_pre_of_below {σ : ℝ → ℝ} {K : Set ℝ}
    (hK : ∀ z, z ∉ K → DifferentiableAt ℝ σ z) {θ : G.Param} {x : G.Input → ℝ}
    (Q : V → Prop) (hQ : ∀ a t, G.adj a t → Q t → Q a)
    (hx : ∀ a, G.IsHidden a → Q a → G.pre σ θ x a ∉ K) (v : V) (hv : ∀ a, G.adj a v → Q a) :
    DifferentiableAt ℝ (fun θ' : G.Param => G.pre σ θ' x v) θ := by
  induction v using G.acyclic.induction with
  | _ v ih =>
    have hfun : (fun θ' : G.Param => G.pre σ θ' x v) = fun θ' =>
        (∑ a, if G.adj a v then weight θ' a v * G.act σ θ' x a else 0) + bias θ' v :=
      funext fun θ' => pre_eq_sum_ite σ θ' x v
    rw [hfun]
    refine DifferentiableAt.add (DifferentiableAt.fun_sum fun a _ => ?_)
      (differentiableAt_bias v θ)
    by_cases h : G.adj a v
    · simp only [h, ↓reduceIte]
      refine (differentiableAt_weight a v θ).mul ?_
      by_cases ha : G.IsInput a
      · simp only [act_of_isInput σ _ x ha]
        exact differentiableAt_const _
      · simp only [act_of_not_isInput σ _ x ha]
        exact (hK _ (hx a (G.isHidden_of_adj_of_not_isInput h ha) (hv a h))).comp θ
          (ih a h fun b hb => hQ b a hb (hv a h))
    · simp only [h, ↓reduceIte]
      exact differentiableAt_const _

/-- **The pre-activations along the line `τ ↦ θ + τ ζ_v(θ)`**, under the local assumption of
`differentiableAt_pre_of_below`. -/
theorem hasDerivAt_pre_line_of_below {σ : ℝ → ℝ} {p q r : ℝ} (hσ : PropertyH σ p q r) {K : Set ℝ}
    (hK : ∀ z, z ∉ K → DifferentiableAt ℝ σ z) {v : V} (hv : ∃ a, G.adj a v)
    (hbias : G.biased v ∨ q = 0) {θ : G.Param} {x : G.Input → ℝ}
    (Q : V → Prop) (hQ : ∀ a t, G.adj a t → Q t → Q a)
    (hx : ∀ a, G.IsHidden a → Q a → G.pre σ θ x a ∉ K) (t : V) (ht : ∀ a, G.adj a t → Q a) :
    HasDerivAt (fun τ : ℝ => G.pre σ (θ + τ • zeta p q r v θ) x t)
      (if t = v then p * G.pre σ θ x v + q else 0) 0 := by
  have hvin : ¬ G.IsInput v := fun h => hv.elim fun a ha => h a ha
  set ζ := zeta p q r v θ with hζ
  induction t using G.acyclic.induction with
  | _ t ih =>
    have ih : ∀ a, G.adj a t → HasDerivAt (fun τ : ℝ => G.pre σ (θ + τ • ζ) x a)
        (if a = v then p * G.pre σ θ x v + q else 0) 0 :=
      fun a hat => ih a hat (fun b hb => hQ b a hb (ht a hat))
    -- the derivative of the activation of an antecedent `a` of `t`
    set A : V → ℝ := fun a => if G.IsInput a then 0
      else deriv σ (G.pre σ θ x a) * (if a = v then p * G.pre σ θ x v + q else 0) with hA
    have hact : ∀ a, G.adj a t → HasDerivAt (fun τ : ℝ => G.act σ (θ + τ • ζ) x a) (A a) 0 := by
      intro a hat
      by_cases ha : G.IsInput a
      · simp only [act_of_isInput σ _ x ha, hA, ha, ↓reduceIte]
        exact hasDerivAt_const _ _
      · simp only [act_of_not_isInput σ _ x ha, hA, ha, ↓reduceIte]
        have hd := hK _ (hx a (G.isHidden_of_adj_of_not_isInput hat ha) (ht a hat))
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
    by_cases htv : t = v
    · subst htv
      simp only [↓reduceIte]
      have hterm' : ∀ a, (if G.adj a t then weight ζ a t * G.act σ θ x a + weight θ a t * A a
          else 0) = p * (if G.adj a t then weight θ a t * G.act σ θ x a else 0) := by
        intro a
        by_cases hat : G.adj a t
        · have hne : a ≠ t := fun h => G.irrefl t (h ▸ hat)
          have hAa : A a = 0 := by
            simp only [hA]
            split_ifs <;> simp
          simp only [hat, hζ, weight_zeta, hne, hAa, ↓reduceIte]
          ring
        · simp only [hat, ↓reduceIte, mul_zero]
      simp only [hterm', ← mul_sum]
      have hpre := pre_eq_sum_ite σ θ x t
      have hb : bias ζ t = p * bias θ t + q := by
        rw [hζ, bias_zeta]
        simp only [↓reduceIte]
        rcases hbias with hb | hq
        · simp only [hb, ↓reduceIte]
        · by_cases hb : G.biased t
          · simp only [hb, ↓reduceIte]
          · simp only [hb, ↓reduceIte, bias_of_not_biased θ hb, hq]; ring
      rw [hb, hpre]
      ring
    · simp only [htv, ↓reduceIte]
      have hb : bias ζ t = 0 := by
        rw [hζ, bias_zeta]
        simp only [htv, ↓reduceIte]
      have hterm' : ∀ a, (if G.adj a t then weight ζ a t * G.act σ θ x a + weight θ a t * A a
          else 0) = 0 := by
        intro a
        by_cases hat : G.adj a t
        · simp only [hat, ↓reduceIte]
          by_cases hav : a = v
          · subst hav
            have hd := hK _ (hx a (G.isHidden_of_adj_of_not_isInput hat hvin) (ht a hat))
            have e := hσ.eqn _ hd
            simp only [hA, hvin, hζ, weight_zeta, htv, act_of_not_isInput σ θ x hvin,
              ↓reduceIte]
            linear_combination weight θ a t * e
          · have hAa : A a = 0 := by
              simp only [hA]
              split_ifs <;> simp
            simp only [hζ, weight_zeta, htv, hav, hAa, ↓reduceIte]
            ring
        · simp only [hat, ↓reduceIte]
      simp only [hterm', sum_const_zero, hb, add_zero]

end Graph

end ConservationLaws
