/-
Analyticity of the forward pass and of the variations, for Theorem `app-thm:power`
(sections/appendix/g-other.tex, "Powers of non-integer degree").

The proof of Lemma `app-lem:goodstep` uses that, along a line `x(t) = x₀ + t e`, the
pre-activations `u^m_k(t)` and the variations `\dot u^m_k(t)` are real-analytic on the intervals
where the layers below `m` avoid the kink; Lemma `app-lem:goodopen` uses that they depend
`C¹`-continuously on the parameter and the line. We prove the joint analyticity of
`(θ, x) ↦ u_v(θ, x)` at every point at which all hidden strict ancestors of `v` avoid the
kinks, for an activation which is analytic off its kink set.

* `Graph.analyticAt_pre_of_below`: joint analyticity of the pre-activation, composed with
  analytic maps into the parameter and input spaces.
* `Graph.dpre_eq_of_below`: the recursion `app-eq:var` of the variation at an input at which
  only the ancestors of `v` avoid the kinks (`dpre_eq_of_admissible` with a local hypothesis).
* `Graph.analyticAt_dpre_line`: the variation is analytic along a line.
* `analyticAt_powerAbout`: `c_± |z - z₀|^r` is analytic off `z₀`.
-/
import ConservationLaws.TwoLayer.Network
import ConservationLaws.TwoCount.OneDim
import Mathlib.Analysis.Calculus.FDeriv.Analytic

set_option linter.unusedSectionVars false

namespace ConservationLaws

open scoped Topology Classical
open Finset Set Polynomial

/-- `c_± |z - z₀|^r` (class (P)) is analytic off `z₀`. -/
theorem analyticAt_powerAbout {cp cm z0 r z : ℝ} (hz : z ≠ z0) :
    AnalyticAt ℝ (powerAbout cp cm z0 r) z := by
  have he : powerAbout cp cm z0 r = fun y => TwoCount.sP cp cm r (y - z0) := by
    funext y
    simp only [TwoCount.sP, powerAbout, sub_nonneg, sub_zero, zero_sub, neg_sub]
  rw [he]
  exact AnalyticAt.comp (g := TwoCount.sP cp cm r) (f := fun y => y - z0)
    (TwoCount.analyticAt_sP (sub_ne_zero.mpr hz)) (by fun_prop)

namespace Graph

variable {V : Type*} [Fintype V] {G : Graph V}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem analyticAt_weight_comp {Θ : E → G.Param} {q : E} (hΘ : AnalyticAt ℝ Θ q) (a v : V) :
    AnalyticAt ℝ (fun q => weight (Θ q) a v) q := by
  have := ((weightL (G := G) a v).analyticAt (Θ q)).comp hΘ
  simpa [Function.comp_def, weightL_apply] using this

theorem analyticAt_bias_comp {Θ : E → G.Param} {q : E} (hΘ : AnalyticAt ℝ Θ q) (v : V) :
    AnalyticAt ℝ (fun q => bias (Θ q) v) q := by
  have := ((biasL (G := G) v).analyticAt (Θ q)).comp hΘ
  simpa [Function.comp_def, biasL_apply] using this

/-- **Joint analyticity of the forward pass.** Let `σ` be analytic off `K`, and let `Θ`, `X` be
analytic at `q`. If every hidden vertex of a downward closed set `Q` containing the antecedents
of `v` has its pre-activation off `K` at `(Θ q, X q)`, then `q ↦ u_v(Θ q, X q)` is analytic
at `q`. -/
theorem analyticAt_pre_of_below {σ : ℝ → ℝ} {K : Set ℝ} (hK : ∀ z, z ∉ K → AnalyticAt ℝ σ z)
    {Θ : E → G.Param} {X : E → G.Input → ℝ} {q : E} (hΘ : AnalyticAt ℝ Θ q)
    (hX : AnalyticAt ℝ X q) (Q : V → Prop) (hQ : ∀ a t, G.adj a t → Q t → Q a)
    {θ₀ : G.Param} {x₀ : G.Input → ℝ} (hθ₀ : Θ q = θ₀) (hx₀ : X q = x₀)
    (hx : ∀ a, G.IsHidden a → Q a → G.pre σ θ₀ x₀ a ∉ K) (v : V)
    (hv : ∀ a, G.adj a v → Q a) :
    AnalyticAt ℝ (fun q => G.pre σ (Θ q) (X q) v) q := by
  subst hθ₀ hx₀
  induction v using G.acyclic.induction with
  | _ v ih =>
    have hfun : (fun q => G.pre σ (Θ q) (X q) v) = fun q =>
        (∑ a, if G.adj a v then weight (Θ q) a v * G.act σ (Θ q) (X q) a else 0)
          + bias (Θ q) v :=
      funext fun q => pre_eq_sum_ite σ _ _ v
    rw [hfun]
    refine AnalyticAt.add ?_ (analyticAt_bias_comp hΘ v)
    refine Finset.analyticAt_fun_sum (𝕜 := ℝ) _ fun a _ => ?_
    by_cases h : G.adj a v
    · simp only [h, ↓reduceIte]
      refine (analyticAt_weight_comp hΘ a v).mul ?_
      by_cases ha : G.IsInput a
      · simp only [act_of_isInput σ _ _ ha]
        have := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : G.Input => ℝ)
          ⟨a, ha⟩).analyticAt (X q)).comp hX
        simpa [Function.comp_def] using this
      · simp only [act_of_not_isInput σ _ _ ha]
        exact AnalyticAt.comp (g := σ) (f := fun q => G.pre σ (Θ q) (X q) a)
          (hK _ (hx a (G.isHidden_of_adj_of_not_isInput h ha) (hv a h)))
          (ih a h fun b hb => hQ b a hb (hv a h))
    · simp only [h, ↓reduceIte]
      exact analyticAt_const

/-- **The recursion `app-eq:var` of the variation**, at an input at which the hidden vertices of
a downward closed set `Q` containing the antecedents of `v` avoid the kinks:
`\dot u_v = ∑_{a → v} (ξ_{av} a_a + w_{av} σ'(u_a) \dot u_a) + ξ_{b_v}`. -/
theorem dpre_eq_of_below {σ : ℝ → ℝ} {K : Set ℝ} (hK : ∀ z, z ∉ K → DifferentiableAt ℝ σ z)
    {θ : G.Param} {x : G.Input → ℝ} (Q : V → Prop) (hQ : ∀ a t, G.adj a t → Q t → Q a)
    (hx : ∀ a, G.IsHidden a → Q a → G.pre σ θ x a ∉ K) (v : V) (hv : ∀ a, G.adj a v → Q a)
    (ξ : G.Param) :
    G.dpre σ θ x ξ v
      = ∑ a, (if G.adj a v then weight ξ a v * G.act σ θ x a + weight θ a v *
          (if G.IsInput a then 0 else deriv σ (G.pre σ θ x a) * G.dpre σ θ x ξ a) else 0)
        + bias ξ v := by
  let A : V → G.Param →L[ℝ] ℝ := fun a => if G.IsInput a then 0
    else deriv σ (G.pre σ θ x a) • fderiv ℝ (fun θ' : G.Param => G.pre σ θ' x a) θ
  have hact : ∀ a, G.adj a v → HasFDerivAt (fun θ' : G.Param => G.act σ θ' x a) (A a) θ := by
    intro a hav
    by_cases ha : G.IsInput a
    · simp only [A, ha, ↓reduceIte, act_of_isInput σ _ x ha]
      exact hasFDerivAt_const _ _
    · simp only [A, ha, ↓reduceIte, act_of_not_isInput σ _ x ha]
      exact (hK _ (hx a (G.isHidden_of_adj_of_not_isInput hav ha) (hv a hav))).hasDerivAt.comp_hasFDerivAt
        θ (differentiableAt_pre_of_below hK Q hQ hx a
          (fun b hb => hQ b a hb (hv a hav))).hasFDerivAt
  have hterm : ∀ a, HasFDerivAt
      (fun θ' : G.Param => if G.adj a v then weight θ' a v * G.act σ θ' x a else 0)
      (if G.adj a v then weight θ a v • A a + G.act σ θ x a • weightL a v else 0) θ := by
    intro a
    by_cases h : G.adj a v
    · simp only [h, ↓reduceIte]
      exact (hasFDerivAt_weight a v θ).mul (hact a h)
    · simp only [h, ↓reduceIte]
      exact hasFDerivAt_const _ _
  have hfun : (fun θ' : G.Param => G.pre σ θ' x v) = fun θ' =>
      ∑ a, (if G.adj a v then weight θ' a v * G.act σ θ' x a else 0) + bias θ' v :=
    funext fun θ' => pre_eq_sum_ite σ θ' x v
  have hd : HasFDerivAt (fun θ' : G.Param =>
      ∑ a, (if G.adj a v then weight θ' a v * G.act σ θ' x a else 0) + bias θ' v)
      ((∑ a, if G.adj a v then weight θ a v • A a + G.act σ θ x a • weightL a v else 0)
        + biasL v) θ :=
    (HasFDerivAt.fun_sum (u := Finset.univ) fun a _ => hterm a).add (hasFDerivAt_bias v θ)
  unfold dpre
  rw [hfun, hd.fderiv]
  simp only [add_apply, _root_.sum_apply, biasL_apply]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : G.adj a v
  · by_cases ha : G.IsInput a
    · simp [h, ha, A, weightL_apply]; ring
    · simp [h, ha, A, weightL_apply]; ring
  · simp [h]

/-- The pre-activation as a function of `((θ, x₀), t)`, along the lines `x₀ + t e`. -/
noncomputable def lineF (σ : ℝ → ℝ) (e : G.Input → ℝ) (v : V) :
    (G.Param × (G.Input → ℝ)) × ℝ → ℝ :=
  fun p => G.pre σ p.1.1 (p.1.2 + p.2 • e) v

/-- `lineF` is analytic at `((θ, x₀), t)` if the hidden ancestors of `v` avoid the kinks at
`x₀ + t e`. -/
theorem analyticAt_lineF {σ : ℝ → ℝ} {K : Set ℝ} (hK : ∀ z, z ∉ K → AnalyticAt ℝ σ z)
    (e : G.Input → ℝ) {θ : G.Param} {x₀ : G.Input → ℝ} {t : ℝ}
    (Q : V → Prop) (hQ : ∀ a t, G.adj a t → Q t → Q a)
    (hx : ∀ a, G.IsHidden a → Q a → G.pre σ θ (x₀ + t • e) a ∉ K) (v : V)
    (hv : ∀ a, G.adj a v → Q a) :
    AnalyticAt ℝ (lineF σ e v) ((θ, x₀), t) := by
  refine analyticAt_pre_of_below (E := (G.Param × (G.Input → ℝ)) × ℝ) hK
    (Θ := fun p => p.1.1) (X := fun p => p.1.2 + p.2 • e)
    (analyticAt_fst.comp analyticAt_fst)
    ((analyticAt_snd.comp analyticAt_fst).add (analyticAt_snd.smul analyticAt_const)) Q hQ
    (θ₀ := θ) (x₀ := x₀ + t • e) rfl rfl hx v hv

/-- **The pre-activation is analytic along a line** where the ancestors avoid the kinks. -/
theorem analyticAt_pre_line {σ : ℝ → ℝ} {K : Set ℝ} (hK : ∀ z, z ∉ K → AnalyticAt ℝ σ z)
    {θ : G.Param} {x₀ e : G.Input → ℝ} {t₀ : ℝ}
    (Q : V → Prop) (hQ : ∀ a t, G.adj a t → Q t → Q a)
    (hx : ∀ a, G.IsHidden a → Q a → G.pre σ θ (x₀ + t₀ • e) a ∉ K) (v : V)
    (hv : ∀ a, G.adj a v → Q a) :
    AnalyticAt ℝ (fun t => G.pre σ θ (x₀ + t • e) v) t₀ :=
  analyticAt_pre_of_below (E := ℝ) hK (Θ := fun _ => θ) (X := fun t => x₀ + t • e)
    analyticAt_const (analyticAt_const.add (analyticAt_id.smul analyticAt_const)) Q hQ
    (θ₀ := θ) (x₀ := x₀ + t₀ • e) rfl rfl hx v hv

/-- **The variation is analytic along a line** where the ancestors avoid the kinks. -/
theorem analyticAt_dpre_line {σ : ℝ → ℝ} {K : Set ℝ} (hK : ∀ z, z ∉ K → AnalyticAt ℝ σ z)
    {θ : G.Param} {x₀ e : G.Input → ℝ} {t₀ : ℝ} (ξ : G.Param)
    (Q : V → Prop) (hQ : ∀ a t, G.adj a t → Q t → Q a)
    (hx : ∀ a, G.IsHidden a → Q a → G.pre σ θ (x₀ + t₀ • e) a ∉ K) (v : V)
    (hv : ∀ a, G.adj a v → Q a) :
    AnalyticAt ℝ (fun t => G.dpre σ θ (x₀ + t • e) ξ v) t₀ := by
  -- `F (θ', t) = u_v(θ', x₀ + t e)`
  set F : G.Param × ℝ → ℝ := fun p => G.pre σ p.1 (x₀ + p.2 • e) v with hF
  have hFa : AnalyticAt ℝ F (θ, t₀) :=
    analyticAt_pre_of_below (E := G.Param × ℝ) hK (Θ := fun p => p.1)
      (X := fun p => x₀ + p.2 • e) analyticAt_fst
      (analyticAt_const.add (analyticAt_snd.smul analyticAt_const)) Q hQ
      (θ₀ := θ) (x₀ := x₀ + t₀ • e) rfl rfl hx v hv
  -- `t ↦ F'(θ, t) (ξ, 0)` is analytic at `t₀`
  have hD : AnalyticAt ℝ (fun t => fderiv ℝ F (θ, t) (ξ, 0)) t₀ := by
    have h1 : AnalyticAt ℝ (fun t : ℝ => fderiv ℝ F (θ, t)) t₀ :=
      AnalyticAt.comp (g := fderiv ℝ F) (f := fun t : ℝ => (θ, t)) hFa.fderiv (by fun_prop)
    have h2 := AnalyticAt.comp (g := ContinuousLinearMap.apply ℝ ℝ ((ξ, (0 : ℝ)) : G.Param × ℝ))
      (f := fun t : ℝ => fderiv ℝ F (θ, t))
      ((ContinuousLinearMap.apply ℝ ℝ ((ξ, (0 : ℝ)) : G.Param × ℝ)).analyticAt _) h1
    simpa [Function.comp_def] using h2
  refine hD.congr ?_
  -- near `t₀`, `F` is differentiable at `(θ, t)`, and the variation is `F'(θ, t)(ξ, 0)`
  have hev : ∀ᶠ t in 𝓝 t₀, AnalyticAt ℝ F (θ, t) := by
    have hc : ContinuousAt (fun t : ℝ => ((θ, t) : G.Param × ℝ)) t₀ := by fun_prop
    exact hc.eventually hFa.eventually_analyticAt
  filter_upwards [hev] with t ht
  have hcomp : (fun θ' : G.Param => G.pre σ θ' (x₀ + t • e) v)
      = F ∘ fun θ' : G.Param => ((θ', t) : G.Param × ℝ) := rfl
  have hin : HasFDerivAt (fun θ' : G.Param => ((θ', t) : G.Param × ℝ))
      (ContinuousLinearMap.inl ℝ G.Param ℝ) θ :=
    (hasFDerivAt_id θ).prodMk (hasFDerivAt_const t θ)
  have := (ht.differentiableAt.hasFDerivAt.comp θ hin)
  unfold dpre
  rw [hcomp, this.fderiv]
  simp

end Graph

end ConservationLaws
