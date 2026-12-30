/-
One conservation law per hidden neuron, on a directed acyclic graph.
Paper: Proposition `thm:H` (sections/results.tex) = Theorem `app-thm:H`
(sections/appendix/b-property-h.tex), and Proposition `dag-prop:H`
(sections/appendix/h-dag.tex), first part.

For a hidden neuron `v` of a network on a graph `G`, the vector `ζ_v(θ)` has the entries
`p w_{av}` at the edges into `v`, `p b_v + q` at the bias of `v` and `-r w_{vt}` at the edges
out of `v` (equation `app-eq:zeta`), and
`Λ_v(θ) = p/2 (∑_a w_{av}² + b_v²) + q b_v - r/2 ∑_t w_{vt}²` (equation `dag-eq:Lambda`).
If `σ` has property (H) and `v` is biased, or `q = 0`, then `ζ_v(θ) ∈ N(θ)`, `∇Λ_v = ζ_v`,
`Λ_v` is a conservation law on the whole parameter space, and the `ζ_v(θ)` are linearly
independent under the paper's condition.

The proof is by derivatives and not by the flow of `ζ_v`: along the line `τ ↦ θ + τ ζ_v(θ)`
the pre-activation of `v` has the derivative `p u_v + q` at `τ = 0`, and the pre-activation of
every other vertex has the derivative `0` (`hasDerivAt_pre_line`). This is proved by induction
along the edges, and it uses the chain rule only at the pre-activations of hidden neurons,
where `σ` is differentiable for an admissible input.
-/
import ConservationLaws.Network
import ConservationLaws.PropertyH
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Dimension.Constructions

set_option linter.unusedSectionVars false

namespace ConservationLaws

open scoped RealInnerProductSpace Gradient Topology Classical
open Finset

namespace Graph

variable {V : Type*} [Fintype V] {G : Graph V}

/-! ### The vector field `ζ_v` and the function `Λ_v` -/

/-- **The vector `ζ_v(θ)`** (equation `app-eq:zeta`, on a graph): `p w_{av}` at the edges
`a → v`, `p b_v + q` at the bias of `v` (if `v` is biased), `-r w_{vt}` at the edges `v → t`,
and zero elsewhere. -/
noncomputable def zeta (p q r : ℝ) (v : V) (θ : G.Param) : G.Param :=
  WithLp.toLp 2 fun i => match i with
    | Sum.inl e => (if e.1.2 = v then p * θ (Sum.inl e) else 0)
        + (if e.1.1 = v then -(r * θ (Sum.inl e)) else 0)
    | Sum.inr u => if u.1 = v then p * θ (Sum.inr u) + q else 0

/-- **The function `Λ_v`** (equations `app-eq:Lambda-general`, `dag-eq:Lambda`):
`Λ_v(θ) = p/2 (∑_{a → v} w_{av}² + b_v²) + q b_v - r/2 ∑_{v → t} w_{vt}²`.
If `v` carries no bias, the terms in `b_v` are absent (`bias θ v = 0`). -/
noncomputable def Lambda (p q r : ℝ) (v : V) (θ : G.Param) : ℝ :=
  p / 2 * (∑ a, weight θ a v ^ 2 + bias θ v ^ 2) + q * bias θ v
    - r / 2 * ∑ t, weight θ v t ^ 2

theorem weight_zeta (p q r : ℝ) (v : V) (θ : G.Param) (a t : V) :
    weight (zeta p q r v θ) a t
      = (if t = v then p * weight θ a t else 0) + (if a = v then -(r * weight θ a t) else 0) := by
  unfold weight
  split_ifs <;> simp_all [zeta]

theorem bias_zeta (p q r : ℝ) (v : V) (θ : G.Param) (u : V) :
    bias (zeta p q r v θ) u
      = if u = v then (if G.biased u then p * bias θ u + q else 0) else 0 := by
  unfold bias
  split_ifs <;> simp_all [zeta]

/-- The weight `w_{av}` as a continuous linear functional of the parameter. -/
noncomputable def weightL (a v : V) : G.Param →L[ℝ] ℝ :=
  if h : G.adj a v then EuclideanSpace.proj (Sum.inl ⟨(a, v), h⟩ : G.Index) else 0

/-- The bias `b_v` as a continuous linear functional of the parameter. -/
noncomputable def biasL (v : V) : G.Param →L[ℝ] ℝ :=
  if h : G.biased v then EuclideanSpace.proj (Sum.inr ⟨v, h⟩ : G.Index) else 0

@[simp] theorem weightL_apply (a v : V) (θ : G.Param) : weightL a v θ = weight θ a v := by
  unfold weightL weight
  split_ifs <;> simp

@[simp] theorem biasL_apply (v : V) (θ : G.Param) : biasL v θ = bias θ v := by
  unfold biasL bias
  split_ifs <;> simp

theorem hasFDerivAt_weight (a v : V) (θ : G.Param) :
    HasFDerivAt (fun θ : G.Param => weight θ a v) (weightL a v) θ := by
  have h : (fun θ : G.Param => weight θ a v) = fun θ => weightL a v θ :=
    funext fun θ => (weightL_apply a v θ).symm
  rw [h]
  exact (weightL a v).hasFDerivAt

theorem hasFDerivAt_bias (v : V) (θ : G.Param) :
    HasFDerivAt (fun θ : G.Param => bias θ v) (biasL v) θ := by
  have h : (fun θ : G.Param => bias θ v) = fun θ => biasL v θ :=
    funext fun θ => (biasL_apply v θ).symm
  rw [h]
  exact (biasL v).hasFDerivAt

/-- `Λ_v` is a polynomial in the parameters, in particular smooth. -/
theorem contDiff_Lambda (p q r : ℝ) (v : V) {n : WithTop ℕ∞} :
    ContDiff ℝ n (Lambda (G := G) p q r v) := by
  have hw : ∀ a t : V, ContDiff ℝ n (fun θ : G.Param => weight θ a t) := by
    intro a t
    have h : (fun θ : G.Param => weight θ a t) = fun θ => weightL a t θ :=
      funext fun θ => (weightL_apply a t θ).symm
    rw [h]
    exact (weightL (G := G) a t).contDiff
  have hb : ContDiff ℝ n (fun θ : G.Param => bias θ v) := by
    have h : (fun θ : G.Param => bias θ v) = fun θ => biasL v θ :=
      funext fun θ => (biasL_apply v θ).symm
    rw [h]
    exact (biasL (G := G) v).contDiff
  unfold Lambda
  exact ((contDiff_const.mul ((ContDiff.sum fun a _ => (hw a v).pow 2).add (hb.pow 2))).add
    (contDiff_const.mul hb)).sub (contDiff_const.mul (ContDiff.sum fun t _ => (hw v t).pow 2))

/-- **`∇Λ_v = ζ_v`** (Theorem `app-thm:H` (ii), first claim; on a graph). -/
theorem hasGradientAt_Lambda (p q r : ℝ) (v : V) (θ : G.Param) :
    HasGradientAt (Lambda p q r v) (zeta p q r v θ) θ := by
  have hw : HasFDerivAt (fun θ : G.Param => ∑ a, weight θ a v ^ 2) _ θ :=
    HasFDerivAt.fun_sum fun a _ => (hasFDerivAt_weight a v θ).pow 2
  have hw' : HasFDerivAt (fun θ : G.Param => ∑ t, weight θ v t ^ 2) _ θ :=
    HasFDerivAt.fun_sum fun t _ => (hasFDerivAt_weight v t θ).pow 2
  have h := (((hw.add ((hasFDerivAt_bias v θ).pow 2)).const_mul (p / 2)).add
    ((hasFDerivAt_bias v θ).const_mul q)).sub (hw'.const_mul (r / 2))
  rw [hasGradientAt_iff_hasFDerivAt]
  refine h.congr_fderiv ?_
  ext ξ
  have e1 : ∑ a, ∑ t, weight (zeta p q r v θ) a t * weight ξ a t
      = ∑ a, p * weight θ a v * weight ξ a v - ∑ t, r * weight θ v t * weight ξ v t := by
    have hterm : ∀ a t, weight (zeta p q r v θ) a t * weight ξ a t
        = (if t = v then p * weight θ a t * weight ξ a t else 0)
          + (if a = v then -(r * weight θ a t * weight ξ a t) else 0) := by
      intro a t
      rw [weight_zeta]
      split_ifs <;> ring
    simp only [hterm, sum_add_distrib]
    rw [sub_eq_add_neg]
    congr 1
    · simp
    · rw [Finset.sum_eq_single v (fun a _ ha => by simp [ha])
        (fun h => absurd (mem_univ _) h)]
      simp
  have e2 : ∑ u, bias (zeta p q r v θ) u * bias ξ u = (p * bias θ v + q) * bias ξ v := by
    have hterm : ∀ u, bias (zeta p q r v θ) u * bias ξ u
        = if u = v then (p * bias θ v + q) * bias ξ v else 0 := by
      intro u
      rw [bias_zeta]
      by_cases huv : u = v
      · subst huv
        by_cases hb : G.biased u
        · simp [hb]
        · simp [hb, bias_of_not_biased ξ hb]
      · simp [huv]
    simp only [hterm]
    simp
  simp only [InnerProductSpace.toDual_apply_apply, inner_eq, e1, e2]
  simp [mul_sum]
  have h1 : ∑ a, p / 2 * (2 * weight θ a v * weight ξ a v)
      = ∑ a, p * weight θ a v * weight ξ a v := sum_congr rfl fun a _ => by ring
  have h2 : ∑ t, r / 2 * (2 * weight θ v t * weight ξ v t)
      = ∑ t, r * weight θ v t * weight ξ v t := sum_congr rfl fun t _ => by ring
  rw [h1, h2]
  ring

theorem gradient_Lambda (p q r : ℝ) (v : V) (θ : G.Param) :
    ∇ (Lambda p q r v) θ = zeta p q r v θ :=
  (hasGradientAt_Lambda p q r v θ).gradient

/-! ### The infinitesimal symmetry -/

/-- **The pre-activations along the line `τ ↦ θ + τ ζ_v(θ)`.** Let `σ` have property (H), let
`v` be a vertex which is not an input, and let `v` be biased or `q = 0`. At an admissible
input, the pre-activation of `v` has the derivative `p u_v + q` at `τ = 0`, and the
pre-activation of every other vertex has the derivative `0`. This is the infinitesimal form of
the paper's argument for Theorem `app-thm:H` (i) and Proposition `dag-prop:H`. -/
theorem hasDerivAt_pre_line {σ : ℝ → ℝ} {p q r : ℝ} (hσ : PropertyH σ p q r) {K : Set ℝ}
    (hK : ∀ z, z ∉ K → DifferentiableAt ℝ σ z) {v : V} (hv : ∃ a, G.adj a v)
    (hbias : G.biased v ∨ q = 0) {θ : G.Param} {x : G.Input → ℝ}
    (hx : x ∈ G.admissible σ K θ) (t : V) :
    HasDerivAt (fun τ : ℝ => G.pre σ (θ + τ • zeta p q r v θ) x t)
      (if t = v then p * G.pre σ θ x v + q else 0) 0 := by
  have hvin : ¬ G.IsInput v := fun h => hv.elim fun a ha => h a ha
  set ζ := zeta p q r v θ with hζ
  induction t using G.acyclic.induction with
  | _ t ih =>
    -- the derivative of the activation of an antecedent `a` of `t`
    set A : V → ℝ := fun a => if G.IsInput a then 0
      else deriv σ (G.pre σ θ x a) * (if a = v then p * G.pre σ θ x v + q else 0) with hA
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
            have hd := hK _ (hx a (G.isHidden_of_adj_of_not_isInput hat hvin))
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

/-- **The infinitesimal symmetry is orthogonal to the gradients of the outputs**: for a hidden
neuron `v`, an admissible input `x` and an output `o`, `⟨ζ_v(θ), ∇_θ f^o_θ(x)⟩ = 0`. -/
theorem inner_zeta_field {σ : ℝ → ℝ} {p q r : ℝ} (hσ : PropertyH σ p q r) {K : Set ℝ}
    (hK : ∀ z, z ∉ K → DifferentiableAt ℝ σ z) {v : V} (hv : G.IsHidden v)
    (hbias : G.biased v ∨ q = 0) {θ : G.Param} {x : G.Input → ℝ}
    (hx : x ∈ G.admissible σ K θ) (o : G.Output) :
    ⟪zeta p q r v θ, (G.family σ K).field θ x o⟫ = 0 := by
  have hne : (o : V) ≠ v := by
    rintro rfl
    obtain ⟨t, ht⟩ := hv.2
    exact o.2.2 t ht
  have h := hasDerivAt_pre_line hσ hK hv.1 hbias hx (o : V)
  simp only [hne, ↓reduceIte] at h
  exact inner_gradient_eq_of_hasDerivAt_line (differentiableAt_pre hK hx (o : V)) h

/-- **Theorem `app-thm:H` (i) / Proposition `dag-prop:H`, infinitesimal form:**
`ζ_v(θ) ∈ N(θ)` for every hidden neuron `v` which is biased, or if `q = 0`. -/
theorem zeta_mem_kernel {σ : ℝ → ℝ} {p q r : ℝ} (hσ : PropertyH σ p q r) {K : Set ℝ}
    (hK : ∀ z, z ∉ K → DifferentiableAt ℝ σ z) {v : V} (hv : G.IsHidden v)
    (hbias : G.biased v ∨ q = 0) (θ : G.Param) :
    zeta p q r v θ ∈ (G.family σ K).kernel θ :=
  fun _ hx o => inner_zeta_field hσ hK hv hbias hx o

/-- **One law per hidden neuron** (Proposition `thm:H` / Theorem `app-thm:H` (ii), Proposition
`dag-prop:H`). Let `σ` have property (H) with `(p, q, r)`, and let `v` be a hidden
neuron which is biased, or let `q = 0`. Then `Λ_v` is a conservation law on the whole
parameter space. -/
theorem isLaw_Lambda {σ : ℝ → ℝ} {p q r : ℝ} (hσ : PropertyH σ p q r) {K : Set ℝ}
    (hK : ∀ z, z ∉ K → DifferentiableAt ℝ σ z) {v : V} (hv : G.IsHidden v)
    (hbias : G.biased v ∨ q = 0) :
    (G.family σ K).IsLaw Set.univ (Lambda p q r v) where
  isOpen := isOpen_univ
  contDiffOn := (contDiff_Lambda p q r v).contDiffOn
  orth := fun θ _ x hx o => by
    rw [gradient_Lambda]
    exact inner_zeta_field hσ hK hv hbias hx o

/-- Proposition `thm:H`, case *with biases*: if `σ` has property (H), every hidden neuron of a
network with biases carries the law `Λ_v`. -/
theorem isLaw_Lambda_of_withBiases {σ : ℝ → ℝ} {p q r : ℝ} (hσ : PropertyH σ p q r)
    {K : Set ℝ} (hK : ∀ z, z ∉ K → DifferentiableAt ℝ σ z) (hG : G.WithBiases) {v : V}
    (hv : G.IsHidden v) : (G.family σ K).IsLaw Set.univ (Lambda p q r v) :=
  isLaw_Lambda hσ hK hv (Or.inl ((hG v).mpr hv.1))

/-- Proposition `thm:H`, case *without biases*: if `σ` has property (H₀), every hidden neuron of
a network without biases carries the law `Λ_v` with `q = 0`. (The graph may have any set of
biased vertices here; for a network without biases the terms in `b_v` are absent.) -/
theorem isLaw_Lambda_of_propertyH₀ {σ : ℝ → ℝ} {p r : ℝ} (hσ : PropertyH₀ σ p r)
    {K : Set ℝ} (hK : ∀ z, z ∉ K → DifferentiableAt ℝ σ z) {v : V} (hv : G.IsHidden v) :
    (G.family σ K).IsLaw Set.univ (Lambda p 0 r v) :=
  isLaw_Lambda hσ hK hv (Or.inr rfl)

/-! ### Independence -/

/-- **Independence** (Proposition `thm:H` / Theorem `app-thm:H` (iii), Proposition `dag-prop:H`). At every
`θ` at which, for every hidden neuron `v`, the numbers `p w_{av}` (`a ∈ ant(v)`) and
`p b_v + q` (if `v` is biased) do not all vanish, the `S` vectors `ζ_v(θ)` are linearly
independent. -/
theorem linearIndependent_zeta (p q r : ℝ) (θ : G.Param)
    (hnd : ∀ v, G.IsHidden v →
      (∃ a, G.adj a v ∧ p * weight θ a v ≠ 0) ∨ (G.biased v ∧ p * bias θ v + q ≠ 0)) :
    LinearIndependent ℝ fun v : G.Hidden => zeta p q r v.1 θ := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hw : ∀ a t : V, ∑ u : G.Hidden, g u * weight (zeta p q r u.1 θ) a t = 0 := by
    intro a t
    have := congrArg (fun ξ : G.Param => weight ξ a t) hg
    simpa [weight_sum] using this
  have hb : ∀ t : V, ∑ u : G.Hidden, g u * bias (zeta p q r u.1 θ) t = 0 := by
    intro t
    have := congrArg (fun ξ : G.Param => bias ξ t) hg
    simpa [bias_sum] using this
  have hsingle : ∀ (v : V) (hv : G.IsHidden v) (c : ℝ),
      ∑ u : G.Hidden, g u * (if v = u.1 then c else 0) = g ⟨v, hv⟩ * c := by
    intro v hv c
    rw [Finset.sum_eq_single (⟨v, hv⟩ : G.Hidden)]
    · simp
    · intro u _ hu
      have : v ≠ u.1 := fun h => hu (Subtype.ext h.symm)
      simp [this]
    · intro h; exact absurd (mem_univ _) h
  rintro ⟨v, hv⟩
  induction v using G.acyclic.induction with
  | _ v ih =>
    rcases hnd v hv with ⟨a, hav, hne⟩ | ⟨hbv, hne⟩
    · have h1 := hw a v
      simp only [weight_zeta, mul_add, sum_add_distrib] at h1
      rw [hsingle v hv] at h1
      have h2 : ∑ u : G.Hidden, g u * (if a = u.1 then -(r * weight θ a v) else 0) = 0 := by
        by_cases ha : G.IsHidden a
        · rw [hsingle a ha, ih a hav ha, zero_mul]
        · refine Finset.sum_eq_zero fun u _ => ?_
          have : a ≠ u.1 := fun h => ha (h ▸ u.2)
          simp [this]
      rw [h2, add_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_right hne
    · have h1 := hb v
      simp only [bias_zeta] at h1
      rw [hsingle v hv] at h1
      simp only [hbv, ↓reduceIte] at h1
      exact (mul_eq_zero.mp h1).resolve_right hne

/-- **The `S` laws `Λ_v` are independent** at the parameters of `linearIndependent_zeta`
(Proposition `thm:H`, Proposition `dag-prop:H`). -/
theorem linearIndependent_gradient_Lambda (p q r : ℝ) (θ : G.Param)
    (hnd : ∀ v, G.IsHidden v →
      (∃ a, G.adj a v ∧ p * weight θ a v ≠ 0) ∨ (G.biased v ∧ p * bias θ v + q ≠ 0)) :
    LinearIndependent ℝ fun v : G.Hidden => ∇ (Lambda p q r v.1) θ := by
  simp only [gradient_Lambda]
  exact linearIndependent_zeta p q r θ hnd

/-- **`dim N(θ) ≥ S`** (Theorem `app-thm:H`, last sentence; Proposition `dag-prop:H`): at the
parameters of `linearIndependent_zeta`, if `σ` has property (H) and every hidden neuron is
biased, or `q = 0`. -/
theorem card_hidden_le_finrank_kernel {σ : ℝ → ℝ} {p q r : ℝ} (hσ : PropertyH σ p q r)
    {K : Set ℝ} (hK : ∀ z, z ∉ K → DifferentiableAt ℝ σ z)
    (hbias : (∀ v, G.IsHidden v → G.biased v) ∨ q = 0) (θ : G.Param)
    (hnd : ∀ v, G.IsHidden v →
      (∃ a, G.adj a v ∧ p * weight θ a v ≠ 0) ∨ (G.biased v ∧ p * bias θ v + q ≠ 0)) :
    Fintype.card G.Hidden ≤ Module.finrank ℝ ((G.family σ K).kernel θ) := by
  have hli := linearIndependent_zeta p q r θ hnd
  have hle : Submodule.span ℝ (Set.range fun v : G.Hidden => zeta p q r v.1 θ)
      ≤ (G.family σ K).kernel θ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨v, rfl⟩
    exact zeta_mem_kernel hσ hK v.2 (hbias.imp (fun h => h v.1 v.2) id) θ
  have := Submodule.finrank_mono hle
  rwa [finrank_span_eq_card hli] at this

end Graph

end ConservationLaws
