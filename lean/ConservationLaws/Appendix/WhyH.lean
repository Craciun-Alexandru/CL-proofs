/-
Gradient generators of affine symmetries of one neuron.
Paper: Proposition `app-prop:whyH` (sections/appendix/b-property-h.tex).

Let `λ(τ) σ(α(τ) z + β(τ)) = σ(z) + s(τ)` along a curve through `(1, 0, 1, 0)` with derivative
`(p, q, -r, s₀)` at `τ = 0`. For a hidden neuron `v` of a network with biases, the curve of
parameters which replaces the incoming weights `w_{av}` by `α w_{av}`, the bias `b_v` by
`α b_v + β`, the outgoing weights `w_{vt}` by `λ w_{vt}`, and the biases `b_t` of the successors
by `b_t - s w_{vt}`, does not change the network function (`pre_curve`). Its velocity at `τ = 0`
is the vector `ξ_v(θ)` with the entries of `ζ_v(θ)` and the entry `-s₀ w_{vt}` in `b_t`
(`hasDerivAt_curve`), so `ξ_v(θ) ∈ N(θ)`. The field `ξ_v` is a gradient field if and only if
`s₀ = 0`: the derivative of its `b_t`-entry with respect to `w_{vt}` is `-s₀`, and that of its
`w_{vt}`-entry with respect to `b_t` is zero, while the second derivative of a function is
symmetric.
-/
import ConservationLaws.Symmetry
import ConservationLaws.SubNetwork
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Appendix

namespace WhyH

open scoped Classical Gradient RealInnerProductSpace Topology
open Finset Graph Filter

variable {V : Type*} [Fintype V] {G : Graph V}

/-! ### Curves in the parameter space -/

/-- A curve in the parameter space is differentiable with velocity `ξ` if all its weights and
biases are, with the weights and biases of `ξ` as derivatives. -/
theorem hasDerivAt_of_weight_bias {c : ℝ → G.Param} {ξ : G.Param} {t₀ : ℝ}
    (hw : ∀ a v, HasDerivAt (fun τ => weight (c τ) a v) (weight ξ a v) t₀)
    (hb : ∀ v, HasDerivAt (fun τ => bias (c τ) v) (bias ξ v) t₀) :
    HasDerivAt c ξ t₀ := by
  have h1 : HasDerivAt (fun τ => WithLp.ofLp (c τ)) (WithLp.ofLp ξ) t₀ := by
    refine hasDerivAt_pi.2 fun i => ?_
    rcases i with ⟨⟨a, v⟩, h⟩ | ⟨v, h⟩
    · have := hw a v
      simpa [weight, show G.adj a v from h] using this
    · have := hb v
      simpa [bias, show G.biased v from h] using this
  have h2 := (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 (WithLp.ofLp (c t₀))).comp_hasDerivAt t₀ h1
  rw [show (WithLp.toLp 2 ∘ fun τ => WithLp.ofLp (c τ)) = c from funext fun τ => by simp] at h2
  convert h2 using 1
  simp

/-! ### The vector `ξ_v` -/

/-- The part of `ξ_v(θ)` in the biases of the successors: `-w_{vt}` in `b_t`. -/
noncomputable def extra (v : V) (θ : G.Param) : G.Param :=
  paramOf (fun _ _ => 0) (fun t => -weight θ v t)

/-- **The vector `ξ_v(θ)` of Proposition `app-prop:whyH`**: the entries of `ζ_v(θ)`
(equation `app-eq:zeta`), and the entry `-s₀ w_{vt}` in the bias `b_t` of every successor `t`
of `v`. -/
noncomputable def xi (p q r s₀ : ℝ) (v : V) (θ : G.Param) : G.Param :=
  zeta p q r v θ + s₀ • extra v θ

theorem weight_extra (v : V) (θ : G.Param) (a t : V) : weight (extra v θ) a t = 0 := by
  simp [extra, weight_paramOf]

theorem bias_extra (v : V) (θ : G.Param) (t : V) :
    bias (extra v θ) t = if G.biased t then -weight θ v t else 0 := by
  simp [extra, bias_paramOf]

/-- `θ ↦ ξ_v(θ) - ζ_v(θ)`, as a linear map. -/
noncomputable def extraL (v : V) : G.Param →ₗ[ℝ] G.Param where
  toFun := extra v
  map_add' θ θ' := by
    refine ext_weight_bias (fun a t => ?_) (fun t => ?_)
    · simp [weight_extra]
    · simp only [bias_add, bias_extra, weight_add]
      split_ifs <;> ring
  map_smul' c θ := by
    refine ext_weight_bias (fun a t => ?_) (fun t => ?_)
    · simp [weight_extra]
    · simp only [bias_smul, bias_extra, weight_smul, RingHom.id_apply]
      split_ifs <;> ring

/-! ### The curve of parameters -/

/-- **The curve of parameters in the proof of Proposition `app-prop:whyH`**: `w_{av} ↦ α w_{av}`,
`b_v ↦ α b_v + β`, `w_{vt} ↦ λ w_{vt}`, and `b_t ↦ b_t - s w_{vt}` for the other vertices `t`. -/
noncomputable def curve (α β lam s : ℝ → ℝ) (v : V) (θ : G.Param) (τ : ℝ) : G.Param :=
  paramOf (fun a t => (if t = v then α τ else 1) * (if a = v then lam τ else 1) * weight θ a t)
    (fun u => if u = v then α τ * bias θ u + β τ else bias θ u - s τ * weight θ v u)

theorem weight_curve (α β lam s : ℝ → ℝ) (v : V) (θ : G.Param) (τ : ℝ) (a t : V) :
    weight (curve α β lam s v θ τ) a t
      = (if t = v then α τ else 1) * (if a = v then lam τ else 1) * weight θ a t := by
  rw [curve, weight_paramOf]
  by_cases h : G.adj a t
  · rw [ite_eq_left h]
  · rw [ite_eq_right h, weight_of_not_adj θ h, mul_zero]

theorem bias_curve (α β lam s : ℝ → ℝ) (v : V) (θ : G.Param) (τ : ℝ)
    (u : V) (hu : G.biased u) :
    bias (curve α β lam s v θ τ) u
      = if u = v then α τ * bias θ u + β τ else bias θ u - s τ * weight θ v u := by
  rw [curve, bias_paramOf, ite_eq_left hu]

/-- **The network function is constant along the curve.** In a network with biases, let `v` be
a vertex which is not an input, and let `λ σ(α z + β) = σ(z) + s` for all `z` at the time `τ`.
Then at the parameter `curve τ` the pre-activation of `v` is `α u_v + β`, and the
pre-activations of all other vertices are unchanged. -/
theorem pre_curve {σ : ℝ → ℝ} (hG : G.WithBiases) {v : V} (hv : ∃ a, G.adj a v)
    {α β lam s : ℝ → ℝ} {τ : ℝ} (hsym : ∀ z, lam τ * σ (α τ * z + β τ) = σ z + s τ)
    (θ : G.Param) (x : G.Input → ℝ) (t : V) :
    G.pre σ (curve α β lam s v θ τ) x t
      = if t = v then α τ * G.pre σ θ x v + β τ else G.pre σ θ x t := by
  have hvin : ¬ G.IsInput v := fun h => hv.elim fun a ha => h a ha
  have hvb : G.biased v := (hG v).mpr hv
  induction t using G.acyclic.induction with
  | _ t ih =>
    have hact : ∀ a, G.adj a t → a ≠ v →
        G.act σ (curve α β lam s v θ τ) x a = G.act σ θ x a := by
      intro a hat hav
      by_cases ha : G.IsInput a
      · simp only [act_of_isInput σ _ x ha]
      · rw [act_of_not_isInput σ _ x ha, act_of_not_isInput σ _ x ha, ih a hat, ite_eq_right hav]
    rw [pre_eq_sum_ite]
    by_cases htv : t = v
    · subst htv
      rw [ite_eq_left rfl]
      have hterm : ∀ a, (if G.adj a t then
            weight (curve α β lam s t θ τ) a t * G.act σ (curve α β lam s t θ τ) x a else 0)
          = α τ * (if G.adj a t then weight θ a t * G.act σ θ x a else 0) := by
        intro a
        by_cases hat : G.adj a t
        · have hne : a ≠ t := fun h => G.irrefl t (h ▸ hat)
          rw [ite_eq_left hat, ite_eq_left hat, hact a hat hne, weight_curve, ite_eq_left rfl, ite_eq_right hne]
          ring
        · rw [ite_eq_right hat, ite_eq_right hat, mul_zero]
      simp only [hterm, ← mul_sum]
      rw [bias_curve _ _ _ _ _ _ _ _ hvb, ite_eq_left rfl, pre_eq_sum_ite σ θ x t]
      ring
    · rw [ite_eq_right htv, pre_eq_sum_ite σ θ x t]
      have hterm : ∀ a, (if G.adj a t then
            weight (curve α β lam s v θ τ) a t * G.act σ (curve α β lam s v θ τ) x a else 0)
          = (if G.adj a t then weight θ a t * G.act σ θ x a else 0)
            + (if a = v then s τ * weight θ v t else 0) := by
        intro a
        by_cases hat : G.adj a t
        · rw [ite_eq_left hat, ite_eq_left hat, weight_curve, ite_eq_right htv]
          by_cases hav : a = v
          · subst hav
            rw [ite_eq_left rfl, ite_eq_left rfl, act_of_not_isInput σ _ x hvin,
              act_of_not_isInput σ _ x hvin, ih a hat, ite_eq_left rfl]
            linear_combination weight θ a t * hsym (G.pre σ θ x a)
          · rw [ite_eq_right hav, ite_eq_right hav, hact a hat hav]
            ring
        · rw [ite_eq_right hat, ite_eq_right hat, zero_add]
          by_cases hav : a = v
          · subst hav; rw [ite_eq_left rfl, weight_of_not_adj θ hat, mul_zero]
          · rw [ite_eq_right hav]
      simp only [hterm, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
      by_cases hvt : G.adj v t
      · have htb : G.biased t := (hG t).mpr ⟨v, hvt⟩
        rw [bias_curve _ _ _ _ _ _ _ _ htb, ite_eq_right htv]
        ring
      · have hw : weight θ v t = 0 := weight_of_not_adj θ hvt
        by_cases htb : G.biased t
        · rw [bias_curve _ _ _ _ _ _ _ _ htb, ite_eq_right htv, hw]
          ring
        · rw [bias_of_not_biased _ htb, bias_of_not_biased θ htb, hw]
          ring

/-- **The velocity of the curve at `τ = 0` is `ξ_v(θ)`.** -/
theorem hasDerivAt_curve {α β lam s : ℝ → ℝ} {p q r s₀ : ℝ}
    (hα : HasDerivAt α p 0) (hβ : HasDerivAt β q 0) (hlam : HasDerivAt lam (-r) 0)
    (hs : HasDerivAt s s₀ 0) (v : V) (θ : G.Param) :
    HasDerivAt (curve α β lam s v θ) (xi p q r s₀ v θ) 0 := by
  refine hasDerivAt_of_weight_bias (fun a t => ?_) (fun u => ?_)
  · simp only [weight_curve, xi, weight_add, weight_smul, weight_extra, mul_zero, add_zero,
      weight_zeta]
    by_cases hat : G.adj a t
    · by_cases htv : t = v
      · have hav : a ≠ v := fun h => G.irrefl v (by rw [h, htv] at hat; exact hat)
        simp only [htv, hav, ite_true, ite_false, mul_one, add_zero]
        exact hα.mul_const _
      · by_cases hav : a = v
        · simp only [htv, hav, ite_true, ite_false, one_mul, zero_add]
          refine (hlam.mul_const _).congr_deriv ?_
          ring
        · simp only [htv, hav, ite_false, one_mul, add_zero]
          exact hasDerivAt_const _ _
    · simp only [weight_of_not_adj θ hat, mul_zero, neg_zero, ite_self, add_zero]
      exact hasDerivAt_const _ _
  · by_cases hub : G.biased u
    · simp only [bias_curve _ _ _ _ _ _ _ _ hub, xi, bias_add, bias_smul, bias_extra,
        bias_zeta, ite_eq_left hub]
      by_cases huv : u = v
      · subst huv
        simp only [ite_true, weight_of_not_adj θ (G.irrefl u), neg_zero, mul_zero, add_zero]
        exact (hα.mul_const _).add hβ |>.congr_deriv (by ring)
      · simp only [huv, ite_false, zero_add]
        refine ((hs.mul_const (weight θ v u)).const_sub (bias θ u)).congr_deriv ?_
        ring
    · simp only [bias_of_not_biased _ hub]
      exact hasDerivAt_const _ _

theorem curve_zero {α β lam s : ℝ → ℝ} (hα0 : α 0 = 1) (hβ0 : β 0 = 0) (hlam0 : lam 0 = 1)
    (hs0 : s 0 = 0) (v : V) (θ : G.Param) : curve α β lam s v θ 0 = θ := by
  refine ext_weight_bias (fun a t => ?_) (fun u => ?_)
  · rw [weight_curve, hα0, hlam0]; simp
  · by_cases hub : G.biased u
    · rw [bias_curve _ _ _ _ _ _ _ _ hub, hα0, hβ0, hs0]; simp
    · rw [bias_of_not_biased _ hub, bias_of_not_biased θ hub]

/-! ### Proposition `app-prop:whyH` -/

/-- **Equation `app-eq:affsym-inf`.** If `λ(τ) σ(α(τ) z + β(τ)) = σ(z) + s(τ)` for all `z` and
all `τ` near `0`, along a curve through `(1, 0, 1, ·)` at `τ = 0` which is differentiable at `0`
with derivative `(p, q, -r, s₀)`, then `(p z + q) σ'(z) = r σ(z) + s₀`. -/
theorem affsym_inf {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) {α β lam s : ℝ → ℝ}
    {p q r s₀ : ℝ} (hα : HasDerivAt α p 0) (hβ : HasDerivAt β q 0)
    (hlam : HasDerivAt lam (-r) 0) (hs : HasDerivAt s s₀ 0)
    (hα0 : α 0 = 1) (hβ0 : β 0 = 0) (hlam0 : lam 0 = 1)
    (hsym : ∀ᶠ τ in 𝓝 0, ∀ z, lam τ * σ (α τ * z + β τ) = σ z + s τ) (z : ℝ) :
    (p * z + q) * deriv σ z = r * σ z + s₀ := by
  have h1 : HasDerivAt (fun τ => α τ * z + β τ) (p * z + q) 0 := (hα.mul_const z).add hβ
  have h2 : HasDerivAt (fun τ => σ (α τ * z + β τ)) (deriv σ z * (p * z + q)) 0 :=
    (hσ z).hasDerivAt.comp_of_eq 0 h1 (by simp [hα0, hβ0])
  have h3 := hlam.mul h2
  have h4 : HasDerivAt (fun τ => lam τ * σ (α τ * z + β τ)) s₀ 0 :=
    (hs.const_add (σ z)).congr_of_eventuallyEq (hsym.mono fun τ hτ => hτ z)
  have h6 := h3.unique h4
  simp only [hα0, hβ0, hlam0, one_mul, add_zero] at h6
  linear_combination h6

/-- **The vector `ξ_v(θ)` lies in `N(θ)`** (Proposition `app-prop:whyH`). In a network with
biases with a differentiable activation `σ`, let `v` be a hidden neuron, and let
`λ(τ) σ(α(τ) z + β(τ)) = σ(z) + s(τ)` for all `z` and all `τ` near `0`, along a curve through
`(1, 0, 1, 0)` at `τ = 0` which is differentiable at `0` with derivative `(p, q, -r, s₀)`. Then
the vector with the entries `app-eq:zeta` and the entry `-s₀ w_{vt}` in `b_t` for every
successor `t` of `v` lies in `N(θ)`, for every `θ`. (The set `K` of kinks is arbitrary.) -/
theorem xi_mem_kernel {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (hG : G.WithBiases) (K : Set ℝ)
    {α β lam s : ℝ → ℝ} {p q r s₀ : ℝ} (hα : HasDerivAt α p 0) (hβ : HasDerivAt β q 0)
    (hlam : HasDerivAt lam (-r) 0) (hs : HasDerivAt s s₀ 0)
    (hα0 : α 0 = 1) (hβ0 : β 0 = 0) (hlam0 : lam 0 = 1) (hs0 : s 0 = 0)
    (hsym : ∀ᶠ τ in 𝓝 0, ∀ z, lam τ * σ (α τ * z + β τ) = σ z + s τ)
    {v : V} (hv : G.IsHidden v) (θ : G.Param) :
    xi p q r s₀ v θ ∈ (G.family σ K).kernel θ := by
  refine (Family.mem_kernel_iff_fderiv _).mpr fun x _ o => ?_
  have hov : (o : V) ≠ v := by
    rintro h
    obtain ⟨t, ht⟩ := hv.2
    exact o.2.2 t (h ▸ ht)
  have hc := hasDerivAt_curve (G := G) hα hβ hlam hs v θ
  have hd : HasDerivAt (fun τ => G.pre σ (curve α β lam s v θ τ) x o)
      (fderiv ℝ (fun θ' : G.Param => G.pre σ θ' x o) θ (xi p q r s₀ v θ)) 0 := by
    have hf := (differentiableAt_pre' hσ θ x (o : V)).hasFDerivAt
    rw [← curve_zero hα0 hβ0 hlam0 hs0 v θ] at hf
    have := hf.comp_hasDerivAt (0 : ℝ) hc
    rwa [curve_zero hα0 hβ0 hlam0 hs0 v θ] at this
  have h0 : HasDerivAt (fun τ => G.pre σ (curve α β lam s v θ τ) x o) 0 0 := by
    refine (hasDerivAt_const (0 : ℝ) (G.pre σ θ x o)).congr_of_eventuallyEq ?_
    filter_upwards [hsym] with τ hτ
    rw [pre_curve hG hv.1 hτ θ x o, ite_eq_right hov]
  exact hd.unique h0

/-- **`ξ_v` is a gradient field if and only if `s₀ = 0`** (Proposition `app-prop:whyH`), for a
hidden neuron `v` of a network with biases. -/
theorem exists_hasGradientAt_xi_iff (hG : G.WithBiases) {v : V} (hv : G.IsHidden v)
    (p q r s₀ : ℝ) :
    (∃ Φ : G.Param → ℝ, ∀ θ, HasGradientAt Φ (xi p q r s₀ v θ) θ) ↔ s₀ = 0 := by
  constructor
  · rintro ⟨Φ, hΦ⟩
    obtain ⟨t, hvt⟩ := hv.2
    have htb : G.biased t := (hG t).mpr ⟨v, hvt⟩
    let E : G.Param →L[ℝ] G.Param := LinearMap.toContinuousLinearMap (extraL v)
    let A : G.Param →L[ℝ] G.Param →L[ℝ] ℝ := s₀ • ((innerSL ℝ).comp E)
    have hΨ : ∀ θ, HasFDerivAt (fun θ => Φ θ - Lambda p q r v θ) (A θ) θ := by
      intro θ
      have h1 := hasGradientAt_iff_hasFDerivAt.mp (hΦ θ)
      have h2 := hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_Lambda p q r v θ)
      refine (h1.sub h2).congr_fderiv ?_
      ext w
      simp [A, E, extraL, xi]
    have hsymm := second_derivative_symmetric (f := fun θ => Φ θ - Lambda p q r v θ)
      (f' := fun θ => A θ) (x := 0) hΨ (A.hasFDerivAt (x := 0))
      (paramOf (fun a b => if a = v ∧ b = t then 1 else 0) (fun _ => 0))
      (paramOf (fun _ _ => 0) (fun u => if u = t then 1 else 0))
    simp [A, E, extraL, inner_eq, weight_extra, bias_extra, weight_paramOf, bias_paramOf,
      ite_and] at hsymm
    rcases hsymm with h | h
    · exact h
    · rw [Finset.sum_eq_single t (fun u _ hu => by simp [hu]) (fun h => absurd (mem_univ t) h)]
        at h
      simp [htb, hvt] at h
  · rintro rfl
    exact ⟨Lambda p q r v, fun θ => by
      simpa [xi] using hasGradientAt_Lambda p q r v θ⟩

/-- **Proposition `app-prop:whyH`.** Let `σ` be differentiable and not constant, and let
`τ ↦ (α, β, λ, s)(τ)` be a curve through `(1, 0, 1, 0)` at `τ = 0`, differentiable at `0` with
derivative `(p, q, -r, s₀)`, along which `λ σ(α z + β) = σ(z) + s` holds for all `z` (for `τ`
near `0`), where `(p, q) ≠ (0, 0)`. Then, for a network with biases on any graph:
1. `(p z + q) σ'(z) = r σ(z) + s₀` for all `z` (equation `app-eq:affsym-inf`);
2. for every hidden neuron `v` and every `θ`, the vector `ξ_v(θ)` with the entries
   `app-eq:zeta` and `-s₀ w_{vt}` in `b_t` lies in `N(θ)`;
3. the vector field `ξ_v` is a gradient field if and only if `s₀ = 0`;
4. in this case `r ≠ 0`, `σ` has property (H) with `(p, q, r)`, and `ξ_v = ζ_v = ∇Λ_v`. -/
theorem whyH {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (hnc : ∃ a b, σ a ≠ σ b)
    {α β lam s : ℝ → ℝ} {p q r s₀ : ℝ} (hα : HasDerivAt α p 0) (hβ : HasDerivAt β q 0)
    (hlam : HasDerivAt lam (-r) 0) (hs : HasDerivAt s s₀ 0)
    (hα0 : α 0 = 1) (hβ0 : β 0 = 0) (hlam0 : lam 0 = 1) (hs0 : s 0 = 0)
    (hsym : ∀ᶠ τ in 𝓝 0, ∀ z, lam τ * σ (α τ * z + β τ) = σ z + s τ)
    (hpq : p ≠ 0 ∨ q ≠ 0) (hG : G.WithBiases) (K : Set ℝ) :
    (∀ z, (p * z + q) * deriv σ z = r * σ z + s₀) ∧
    (∀ v, G.IsHidden v → ∀ θ, xi p q r s₀ v θ ∈ (G.family σ K).kernel θ) ∧
    (∀ v, G.IsHidden v →
      ((∃ Φ : G.Param → ℝ, ∀ θ, HasGradientAt Φ (xi p q r s₀ v θ) θ) ↔ s₀ = 0)) ∧
    (s₀ = 0 → r ≠ 0 ∧ PropertyH σ p q r ∧
      ∀ v θ, xi p q r s₀ v θ = zeta p q r v θ ∧ ∇ (Lambda (G := G) p q r v) θ = xi p q r s₀ v θ) := by
  have heq := affsym_inf hσ hα hβ hlam hs hα0 hβ0 hlam0 hsym
  refine ⟨heq, fun v hv θ => xi_mem_kernel hσ hG K hα hβ hlam hs hα0 hβ0 hlam0 hs0 hsym hv θ,
    fun v hv => exists_hasGradientAt_xi_iff hG hv p q r s₀, fun h0 => ?_⟩
  subst h0
  have hr : r ≠ 0 := by
    rintro rfl
    obtain ⟨a, b, hab⟩ := hnc
    exact hab (const_of_eqn_zero hσ hpq (fun z => by simpa using heq z) a b)
  refine ⟨hr, ⟨hpq, hr, fun z _ => by simpa using heq z⟩, fun v θ => ?_⟩
  have hx : xi p q r 0 v θ = zeta p q r v θ := by simp [xi]
  exact ⟨hx, by rw [gradient_Lambda, hx]⟩

end WhyH

end Appendix

end ConservationLaws
