/-
The rescaling flow of one hidden neuron leaves the network function unchanged.
Paper: Proposition `thm:H` / Theorem `app-thm:H` (i) ("Symmetry") and the proof of Proposition
`dag-prop:H`.

The flow `φ^τ` of the vector field `ζ_v` multiplies the weights of the edges into `v` by
`e^{pτ}`, those of the edges out of `v` by `e^{-rτ}`, and moves the bias of `v` along
`b' = p b + q`. If `σ` has property (H), the pre-activation `u` of `v` moves along
`u' = p u + q`, and `σ(u_τ) = e^{rτ} σ(u)`, so nothing changes after `v`.

The identity `σ(u_τ) = e^{rτ} σ(u)` is proved here from the classification of the activations
with property (H) (`ClassH.lean`), and not, as in the paper, by differentiating
`e^{-rτ} σ(u_τ)` away from the kinks.
-/
import ConservationLaws.NeuronLawDAG
import ConservationLaws.ClassH

set_option linter.unusedSectionVars false

namespace ConservationLaws

open scoped Classical
open Finset

/-- `∫_0^τ e^{ps} ds`: equal to `(e^{pτ} - 1)/p` for `p ≠ 0` and to `τ` for `p = 0`. -/
noncomputable def expInt (p τ : ℝ) : ℝ := if p = 0 then τ else (Real.exp (p * τ) - 1) / p

/-- The solution at time `τ` of `u' = p u + q` with the value `u` at time `0`. -/
noncomputable def affineFlow (p q τ u : ℝ) : ℝ := Real.exp (p * τ) * u + q * expInt p τ

theorem mul_expInt_add_one (p τ : ℝ) : p * expInt p τ + 1 = Real.exp (p * τ) := by
  unfold expInt
  split_ifs with hp
  · simp [hp]
  · field_simp
    ring

@[simp] theorem expInt_zero (p : ℝ) : expInt p 0 = 0 := by
  unfold expInt
  split_ifs <;> simp

@[simp] theorem affineFlow_zero (p q u : ℝ) : affineFlow p q 0 u = u := by
  simp [affineFlow]

theorem hasDerivAt_expInt (p τ : ℝ) : HasDerivAt (expInt p) (Real.exp (p * τ)) τ := by
  unfold expInt
  by_cases hp : p = 0
  · simp only [hp, ↓reduceIte, zero_mul, Real.exp_zero]
    exact hasDerivAt_id τ
  · simp only [hp, ↓reduceIte]
    have h1 : HasDerivAt (fun τ : ℝ => Real.exp (p * τ)) (Real.exp (p * τ) * (p * 1)) τ :=
      ((hasDerivAt_id τ).const_mul p).exp
    have h2 := (h1.sub_const 1).div_const p
    refine h2.congr_deriv ?_
    field_simp

/-- `τ ↦ affineFlow p q τ u` solves `u' = p u + q`. -/
theorem hasDerivAt_affineFlow (p q u τ : ℝ) :
    HasDerivAt (fun τ => affineFlow p q τ u) (p * affineFlow p q τ u + q) τ := by
  unfold affineFlow
  have h1 : HasDerivAt (fun τ : ℝ => Real.exp (p * τ)) (Real.exp (p * τ) * (p * 1)) τ :=
    ((hasDerivAt_id τ).const_mul p).exp
  have h2 := (h1.mul_const u).add ((hasDerivAt_expInt p τ).const_mul q)
  refine h2.congr_deriv ?_
  have := mul_expInt_add_one p τ
  linear_combination -q * this

/-- **The integrated form of property (H)** (proof of Theorem `app-thm:H` (i)): if `u_τ` solves
`u' = p u + q`, then `σ(u_τ) = e^{rτ} σ(u_0)`, for all times `τ`. -/
theorem sigma_affineFlow {σ : ℝ → ℝ} {K : Set ℝ} {p q r : ℝ} (hσK : IsActivation σ K)
    (hσ : PropertyH σ p q r) (τ u : ℝ) :
    σ (affineFlow p q τ u) = Real.exp (r * τ) * σ u := by
  by_cases h0 : σ = 0
  · simp [h0]
  rcases ((propertyHOff_iff_propertyH hσK).mpr hσ).classification hσK h0 with
    ⟨hp, c, -, hform⟩ | ⟨hp, hρ, cp, cm, -, hform⟩
  · subst hp
    have hq : q ≠ 0 := by simpa using hσ.pq_ne
    rw [hform]
    simp only [affineFlow, expInt, ↓reduceIte, zero_mul, Real.exp_zero, one_mul]
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    field_simp
    ring
  · have hkey : affineFlow p q τ u - -q / p = Real.exp (p * τ) * (u - -q / p) := by
      simp only [affineFlow, expInt, hp, ↓reduceIte]
      field_simp
      ring
    have hexp : Real.exp (p * τ) ^ (r / p) = Real.exp (r * τ) := by
      rw [← Real.exp_mul]
      congr 1
      field_simp
    have hpos : 0 < Real.exp (p * τ) := Real.exp_pos _
    rw [hform]
    rcases le_or_gt (-q / p) u with hu | hu
    · have hu' : 0 ≤ u - -q / p := sub_nonneg.mpr hu
      have hfl : -q / p ≤ affineFlow p q τ u := by
        have : 0 ≤ affineFlow p q τ u - -q / p := by
          rw [hkey]; exact mul_nonneg hpos.le hu'
        linarith
      rw [powerAbout_of_le hfl, powerAbout_of_le hu, hkey, Real.mul_rpow hpos.le hu', hexp]
      ring
    · have hu' : 0 < -q / p - u := sub_pos.mpr hu
      have hkey' : -q / p - affineFlow p q τ u = Real.exp (p * τ) * (-q / p - u) := by
        linear_combination -hkey
      have hfl : affineFlow p q τ u < -q / p := by
        have : 0 < -q / p - affineFlow p q τ u := by
          rw [hkey']; exact mul_pos hpos hu'
        linarith
      rw [powerAbout_of_lt hfl, powerAbout_of_lt hu, hkey', Real.mul_rpow hpos.le hu'.le, hexp]
      ring

namespace Graph

variable {V : Type*} [Fintype V] {G : Graph V}

/-- **The flow `φ^τ` of the vector field `ζ_v`** (proof of Theorem `app-thm:H` (i) and of
Proposition `dag-prop:H`): the weights of the edges into `v` are multiplied by `e^{pτ}`,
those of the edges out of `v` by `e^{-rτ}`, and the bias of `v` moves along `b' = p b + q`.
It is defined for all times. -/
noncomputable def flow (p q r : ℝ) (v : V) (τ : ℝ) (θ : G.Param) : G.Param :=
  WithLp.toLp 2 fun i => match i with
    | Sum.inl e => (if e.1.2 = v then Real.exp (p * τ) else 1)
        * (if e.1.1 = v then Real.exp (-(r * τ)) else 1) * θ (Sum.inl e)
    | Sum.inr u => if u.1 = v then affineFlow p q τ (θ (Sum.inr u)) else θ (Sum.inr u)

theorem weight_flow (p q r : ℝ) (v : V) (τ : ℝ) (θ : G.Param) (a t : V) :
    weight (flow p q r v τ θ) a t
      = (if t = v then Real.exp (p * τ) else 1) * (if a = v then Real.exp (-(r * τ)) else 1)
        * weight θ a t := by
  unfold weight
  split_ifs <;> simp_all [flow]

theorem bias_flow (p q r : ℝ) (v : V) (τ : ℝ) (θ : G.Param) (u : V) :
    bias (flow p q r v τ θ) u
      = if u = v then (if G.biased u then affineFlow p q τ (bias θ u) else 0) else bias θ u := by
  unfold bias
  split_ifs <;> simp_all [flow]

/-- `φ^0 = id`. -/
theorem flow_zero (p q r : ℝ) (v : V) (θ : G.Param) : flow p q r v 0 θ = θ := by
  refine ext_weight_bias (fun a t => ?_) (fun u => ?_)
  · rw [weight_flow]; simp
  · rw [bias_flow]
    by_cases hu : u = v
    · subst hu
      by_cases hb : G.biased u
      · simp [hb]
      · simp [hb, bias_of_not_biased θ hb]
    · simp [hu]

/-- `φ^τ` is the flow of `ζ_v`, in the coordinates of the weights:
`(d/dτ) w(φ^τ θ) = w(ζ_v(φ^τ θ))`. -/
theorem hasDerivAt_weight_flow (p q r : ℝ) (v : V) (θ : G.Param) (a t : V) (τ : ℝ) :
    HasDerivAt (fun τ => weight (flow p q r v τ θ) a t)
      (weight (zeta p q r v (flow p q r v τ θ)) a t) τ := by
  have hp : HasDerivAt (fun τ : ℝ => Real.exp (p * τ)) (Real.exp (p * τ) * (p * 1)) τ :=
    ((hasDerivAt_id τ).const_mul p).exp
  have hr : HasDerivAt (fun τ : ℝ => Real.exp (-(r * τ))) (Real.exp (-(r * τ)) * -(r * 1)) τ :=
    (((hasDerivAt_id τ).const_mul r).neg).exp
  simp only [weight_zeta, weight_flow]
  by_cases hadj : G.adj a t
  · by_cases ht : t = v
    · have ha : a ≠ v := fun h => G.irrefl v (by rw [h, ht] at hadj; exact hadj)
      simp only [ht, ha, ↓reduceIte, mul_one, add_zero]
      refine (hp.mul_const (weight θ a v)).congr_deriv ?_
      ring
    · by_cases ha : a = v
      · simp only [ht, ha, ↓reduceIte, one_mul, zero_add]
        refine (hr.mul_const (weight θ v t)).congr_deriv ?_
        ring
      · simp only [ht, ha, ↓reduceIte, one_mul, add_zero]
        exact hasDerivAt_const _ _
  · simp only [weight_of_not_adj θ hadj, mul_zero, neg_zero, ite_self, add_zero]
    exact hasDerivAt_const _ _

/-- `φ^τ` is the flow of `ζ_v`, in the coordinates of the biases:
`(d/dτ) b(φ^τ θ) = b(ζ_v(φ^τ θ))`. -/
theorem hasDerivAt_bias_flow (p q r : ℝ) (v : V) (θ : G.Param) (u : V) (τ : ℝ) :
    HasDerivAt (fun τ => bias (flow p q r v τ θ) u)
      (bias (zeta p q r v (flow p q r v τ θ)) u) τ := by
  simp only [bias_zeta, bias_flow]
  by_cases hu : u = v
  · subst hu
    by_cases hb : G.biased u
    · simp only [hb, ↓reduceIte]
      exact hasDerivAt_affineFlow p q (bias θ u) τ
    · simp only [hb, ↓reduceIte]
      exact hasDerivAt_const _ _
  · simp only [hu, ↓reduceIte]
    exact hasDerivAt_const _ _

/-- **The pre-activations along the flow.** Let `σ` be an activation in the sense of the
paper with property (H), let `v` be a vertex which is not an input, and let `v` be biased or
`q = 0`. Along the flow `φ^τ` of `ζ_v` the pre-activation of `v` is the solution of
`u' = p u + q`, and the pre-activations of all other vertices do not change. This holds for
every input `x`. -/
theorem pre_flow {σ : ℝ → ℝ} {K : Set ℝ} {p q r : ℝ} (hσK : IsActivation σ K)
    (hσ : PropertyH σ p q r) {v : V} (hv : ∃ a, G.adj a v) (hbias : G.biased v ∨ q = 0)
    (τ : ℝ) (θ : G.Param) (x : G.Input → ℝ) (t : V) :
    G.pre σ (flow p q r v τ θ) x t
      = if t = v then affineFlow p q τ (G.pre σ θ x v) else G.pre σ θ x t := by
  have hvin : ¬ G.IsInput v := fun h => hv.elim fun a ha => h a ha
  induction t using G.acyclic.induction with
  | _ t ih =>
    have hact : ∀ a, G.adj a t → G.act σ (flow p q r v τ θ) x a
        = if a = v then Real.exp (r * τ) * G.act σ θ x a else G.act σ θ x a := by
      intro a hat
      by_cases ha : G.IsInput a
      · have hav : a ≠ v := fun h => hvin (h ▸ ha)
        simp only [act_of_isInput σ _ x ha, hav, ↓reduceIte]
      · rw [act_of_not_isInput σ _ x ha, act_of_not_isInput σ _ x ha, ih a hat]
        by_cases hav : a = v
        · simp only [hav, ↓reduceIte]
          exact sigma_affineFlow hσK hσ τ _
        · simp only [hav, ↓reduceIte]
    rw [pre_eq_sum_ite]
    by_cases htv : t = v
    · subst htv
      simp only [↓reduceIte]
      have hterm : ∀ a, (if G.adj a t then
            weight (flow p q r t τ θ) a t * G.act σ (flow p q r t τ θ) x a else 0)
          = Real.exp (p * τ) * (if G.adj a t then weight θ a t * G.act σ θ x a else 0) := by
        intro a
        by_cases hat : G.adj a t
        · have hne : a ≠ t := fun h => G.irrefl t (h ▸ hat)
          simp only [hat, ↓reduceIte, hact a hat, hne, weight_flow, mul_one]
          ring
        · simp only [hat, ↓reduceIte, mul_zero]
      simp only [hterm, ← mul_sum]
      have hpre := pre_eq_sum_ite σ θ x t
      rw [bias_flow]
      simp only [↓reduceIte]
      by_cases hb : G.biased t
      · simp only [hb, ↓reduceIte, hpre, affineFlow]
        ring
      · have hq : q = 0 := hbias.resolve_left hb
        simp only [hb, ↓reduceIte, hpre, affineFlow, bias_of_not_biased θ hb, hq]
        ring
    · simp only [htv, ↓reduceIte]
      rw [pre_eq_sum_ite σ θ x t, bias_flow]
      simp only [htv, ↓reduceIte]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases hat : G.adj a t
      · simp only [hat, ↓reduceIte, hact a hat, weight_flow, htv, one_mul]
        by_cases hav : a = v
        · simp only [hav, ↓reduceIte]
          have : Real.exp (-(r * τ)) * Real.exp (r * τ) = 1 := by
            rw [← Real.exp_add]; simp
          linear_combination weight θ v t * G.act σ θ x v * this
        · simp only [hav, ↓reduceIte, one_mul]
      · simp only [hat, ↓reduceIte]

/-- **Proposition `thm:H` / Theorem `app-thm:H` (i) and Proposition `dag-prop:H`: Symmetry.** Let `σ` be
an activation in the sense of the paper with property (H), and let `v` be a hidden neuron
which is biased, or let `q = 0`. Then the flow `φ^τ` of `ζ_v` does not change the network
function: `f_{φ^τ(θ)} = f_θ` for all `θ` and `τ`. -/
theorem family_flow {σ : ℝ → ℝ} {K : Set ℝ} {p q r : ℝ} (hσK : IsActivation σ K)
    (hσ : PropertyH σ p q r) {v : V} (hv : G.IsHidden v) (hbias : G.biased v ∨ q = 0)
    (τ : ℝ) (θ : G.Param) :
    (G.family σ K).f (flow p q r v τ θ) = (G.family σ K).f θ := by
  funext x o
  have hne : (o : V) ≠ v := by
    rintro rfl
    obtain ⟨t, ht⟩ := hv.2
    exact o.2.2 t ht
  have := pre_flow hσK hσ hv.1 hbias τ θ x (o : V)
  simp only [hne, ↓reduceIte] at this
  exact this

end Graph

end ConservationLaws
