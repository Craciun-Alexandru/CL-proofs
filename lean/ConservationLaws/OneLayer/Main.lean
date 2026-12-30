/-
**Proposition `prop:onelayer`**: one hidden layer, scalar output, all biases trainable,
`f_θ(x) = ∑_k a_k σ(⟨w_k, x⟩ + b_k) + b_0`, `x ∈ ℝ^{d_0}` (the network `layered D True` with
`D = (d_0, m, 1)`; the output carries the bias `b_0`).

Let `σ` be real analytic and not rational, with `R σ' = σ - Q` for rational functions `R ≠ 0` and
`Q`, written as `P₂ σ' + P₁ σ + P₀ = 0` with polynomials `P₁, P₂ ≠ 0` (`NonPoly.RelData`;
`R = -P₂/P₁`, `Q = -P₀/P₁`). If the network has a conservation law of class `C¹` on a connected
open set `U` which is not constant on `U`, then `R(z) = p z + q` is affine
(`P₂ = -(p X + q) P₁`) and `Q = 0` (`P₀ = 0`); that is, `(p z + q) σ'(z) = σ(z)`, property (H)
with `r = 1`.

The proof follows steps (i)–(iv) of the paper (`OneLayer/Separation.lean`, `OneLayer/Affine.lean`,
`OneLayer/Fiber.lean`):
(i) separation for the row `(w_k, b_k)`: `a_k F_k(x) = -R(u_k(x)) ∂_{a_k} H`;
(ii) `F_k` is affine in `x`, so `R` is affine, unless `∂_{a_k} H = 0` for all `k` at all generic
parameters, in which case `∇H = 0` there and `H` is constant;
(iii) `∇H = ∑_k c_k ζ_k + ∂_{b_0} H e_{b_0}` and `∂_{b_0} H = ∑_k c_k a_k Q(u_k(x))`;
(iv) moving the neuron `k` with `Λ_k` and `u_k(x)` fixed gives `c_k Q(u_k(x)) = 0`; if `Q ≠ 0`
this forces all `c_k = 0` at the generic parameters, so again `∇H = 0` and `H` is constant.
-/
import ConservationLaws.OneLayer.Fiber
import ConservationLaws.PropertyH

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace OneLayer

open scoped RealInnerProductSpace Gradient Topology Classical
open Finset Set Filter TwoLayer Polynomial

/-- A continuous function `Q` with `Q(⟨w, x⟩ + b) = 0` for every `x` with
`p w ≠ (p b + q) x`, where `w ≠ 0` and `(p, q) ≠ (0, 0)`, is zero: the excluded inputs `x`
cover at most one value of `⟨w, x⟩ + b`. -/
theorem eq_zero_of_generic {ι : Type*} [Fintype ι] {Q : ℝ → ℝ} (hQ : Continuous Q) {w : ι → ℝ}
    (hw : ∃ i, w i ≠ 0) {b p q : ℝ} (hpq : p ≠ 0 ∨ q ≠ 0)
    (h : ∀ x : ι → ℝ, (∃ i, p * w i - (p * b + q) * x i ≠ 0) → Q (∑ i, w i * x i + b) = 0)
    (z : ℝ) : Q z = 0 := by
  obtain ⟨e, he⟩ := exists_dir hw
  set xz : ℝ → ι → ℝ := fun z => (z - b) • e
  have hxz : ∀ z, ∑ i, w i * xz z i + b = z := fun z => by
    simp only [xz]; rw [sum_mul_smul, he]; ring
  -- two distinct values are not both excluded
  have hbad : ∀ z z', z ≠ z' → (∀ i, p * w i - (p * b + q) * xz z i = 0) →
      (∀ i, p * w i - (p * b + q) * xz z' i = 0) → False := by
    intro z z' hzz' h1 h2
    have he0 : ∃ i, e i ≠ 0 := by
      by_contra hne
      push Not at hne
      simp [hne] at he
    obtain ⟨i₀, hi₀⟩ := he0
    have hc : p * b + q = 0 := by
      have := (h1 i₀).trans (h2 i₀).symm
      simp only [xz, Pi.smul_apply, smul_eq_mul] at this
      have h3 : (p * b + q) * ((z - z') * e i₀) = 0 := by linear_combination -this
      rcases mul_eq_zero.mp h3 with h4 | h4
      · exact h4
      · exact absurd h4 (mul_ne_zero (sub_ne_zero.mpr hzz') hi₀)
    obtain ⟨j, hj⟩ := hw
    have hp : p = 0 := by
      have := h1 j
      rw [hc, zero_mul, sub_zero] at this
      exact (mul_eq_zero.mp this).resolve_right hj
    have hq : q = 0 := by rw [hp] at hc; linarith
    rcases hpq with h | h
    · exact h hp
    · exact h hq
  by_cases hz : ∃ i, p * w i - (p * b + q) * xz z i ≠ 0
  · rw [← hxz z]; exact h _ hz
  · push Not at hz
    -- every `z' ≠ z` is allowed
    have hev : ∀ᶠ z' in 𝓝[≠] z, Q z' = 0 := by
      filter_upwards [self_mem_nhdsWithin] with z' hz'
      have hz'' : ∃ i, p * w i - (p * b + q) * xz z' i ≠ 0 := by
        by_contra hne
        push Not at hne
        exact hbad z z' (Ne.symm hz') hz hne
      rw [← hxz z']
      exact h _ hz''
    exact tendsto_nhds_unique (hQ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (by filter_upwards [hev] with z' h'; exact h'.symm))

variable {D : Fin 3 → ℕ} (hd : ∀ ℓ, 0 < D ℓ)

section network

variable {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ) (A : NonPoly.RelData σ)
  {U : Set (layered D True).Param} (hU : IsOpen U) {H : (layered D True).Param → ℝ}
  (hH : ContDiffOn ℝ 1 H U)
  (hlaw : ∀ θ ∈ U, ∀ x o, ⟪∇ H θ, ((layered D True).family σ ∅).field θ x o⟫ = 0)
include hd hσ A hU hH hlaw

/-- If `∂_{a_k} H = 0` for all `k` at all parameters of `U` with no zero coordinate, then `H` is
constant on the connected open set `U`. -/
theorem const_of_iA_eq_zero (hout : D 2 = 1) (hconn : IsPreconnected U)
    (h0 : ∀ θ ∈ U, θ ∈ Good → ∀ k, (∇ H θ) (iA hd k) = 0) :
    ∀ θ ∈ U, ∀ θ' ∈ U, H θ = H θ' := by
  have hgrad : ∀ θ ∈ U, ∇ H θ = 0 := fun θ hθ =>
    Family.gradient_eq_zero_of_dense hU hH (by rw [dense_good.closure_eq]; exact subset_univ U)
      (fun θ' hθ'g hθ'U => gradient_eq_zero_of_iA hd hσ A hU hH hlaw hout hθ'U hθ'g
        (h0 θ' hθ'U hθ'g)) hθ
  exact fun θ hθ θ' hθ' => Family.eq_of_gradient_eq_zero_of_isPreconnected hU hconn hH hgrad hθ hθ'

/-- **Proposition `prop:onelayer`.** One hidden layer, scalar output, all biases. Let `σ` be
real analytic and not rational with `R σ' = σ - Q`, given as `P₂ σ' + P₁ σ + P₀ = 0`,
`P₁, P₂ ≠ 0` (`R = -P₂/P₁`, `Q = -P₀/P₁`). If a `C¹` conservation law `H` on a connected open
set `U` is not constant on `U`, then `R(z) = p z + q` (`P₂ = -(p X + q) P₁`), `Q = 0`
(`P₀ = 0`), and `(p z + q) σ'(z) = σ(z)` (property (H) with `r = 1`). -/
theorem onelayer (hout : D 2 = 1) (hconn : IsPreconnected U)
    (hnc : ∃ θ ∈ U, ∃ θ' ∈ U, H θ ≠ H θ') :
    ∃ p q : ℝ, A.P2 = -(C p * X + C q) * A.P1 ∧ A.P0 = 0 ∧ PropertyH σ p q 1 := by
  have hconst := const_of_iA_eq_zero hd hσ A hU hH hlaw hout hconn
  -- a generic parameter with `∂_{a_k} H ≠ 0`
  have hex : ∃ θ ∈ U, θ ∈ Good ∧ ∃ k, (∇ H θ) (iA hd k) ≠ 0 := by
    by_contra hne
    push Not at hne
    obtain ⟨θ, hθ, θ', hθ', hne'⟩ := hnc
    exact hne' (hconst (fun θ h1 h2 k => hne θ h1 h2 k) θ hθ θ' hθ')
  obtain ⟨θ₀, hθ₀, hg₀, k₀, hk₀⟩ := hex
  -- step (ii): `R` is affine
  obtain ⟨p, q, hR⟩ := exists_affine hd hσ A hU hH hlaw hθ₀ hg₀ hk₀
  have hpq : p ≠ 0 ∨ q ≠ 0 := by
    by_contra h
    push Not at h
    apply A.hP2
    rw [hR, h.1, h.2]
    simp
  -- step (iv): `Q = 0`
  set Qf : ℝ → ℝ := fun z => σ z - (p * z + q) * deriv σ z with hQf
  have hQc : Continuous Qf :=
    hσ.continuous.sub ((continuous_const.mul continuous_id).add continuous_const |>.mul
      hσ.deriv.continuous)
  have hQ : ∀ z, Qf z = 0 := by
    by_contra hne
    push Not at hne
    obtain ⟨z₀, hz₀⟩ := hne
    obtain ⟨θ, hθ, θ', hθ', hne'⟩ := hnc
    refine hne' (hconst (fun θ hθ hg k => ?_) θ hθ θ' hθ')
    by_contra hk
    have hw : ∃ i, θ (iW hd k i) ≠ 0 := ⟨⟨⟨0, ⟨0, hd 0⟩⟩, (layered.isInput_iff hd _).mpr rfl⟩, hg _⟩
    refine hz₀ (eq_zero_of_generic hQc hw (b := θ (iB hd k)) hpq (fun x hx => ?_) z₀)
    have := fiber_step hd hσ A hU hH hlaw hR hθ hg k x hx
    exact (mul_eq_zero.mp this).resolve_left hk
  refine ⟨p, q, hR, Polynomial.funext fun z => ?_, ⟨hpq, one_ne_zero, fun z _ => ?_⟩⟩
  · have h := A.hrel z
    rw [hR] at h
    have hz := hQ z
    simp only [hQf] at hz
    simp only [eval_mul, eval_neg, eval_add, eval_C, eval_X] at h
    simp only [eval_zero]
    linear_combination h - (A.P1.eval z) * hz
  · have hz := hQ z
    simp only [hQf] at hz
    linarith

end network

/-- **Proposition `prop:onelayer`** for the architecture `(d, m, 1)`, `d, m ≥ 1`. -/
theorem onelayer_dm {d m : ℕ} (hd0 : 0 < d) (hm : 0 < m) {σ : ℝ → ℝ}
    (hσ : AnalyticOnNhd ℝ σ univ) (A : NonPoly.RelData σ)
    {U : Set (layered ![d, m, 1] True).Param} (hU : IsOpen U) (hconn : IsPreconnected U)
    {H : (layered ![d, m, 1] True).Param → ℝ} (hH : ContDiffOn ℝ 1 H U)
    (hlaw : ∀ θ ∈ U, ∀ x o, ⟪∇ H θ, ((layered ![d, m, 1] True).family σ ∅).field θ x o⟫ = 0)
    (hnc : ∃ θ ∈ U, ∃ θ' ∈ U, H θ ≠ H θ') :
    ∃ p q : ℝ, A.P2 = -(C p * X + C q) * A.P1 ∧ A.P0 = 0 ∧ PropertyH σ p q 1 := by
  have hd : ∀ ℓ : Fin 3, 0 < (![d, m, 1] : Fin 3 → ℕ) ℓ := by
    intro ℓ
    fin_cases ℓ <;> simp [hd0, hm]
  exact onelayer hd hσ A hU hH hlaw rfl hconn hnc

/-- **Proposition `prop:onelayer`, contrapositive form**: if `R` is not affine or `Q ≠ 0`, every
`C¹` conservation law of the network `(d, m, 1)` with biases on a connected open set is
constant. -/
theorem onelayer_noLaw {d m : ℕ} (hd0 : 0 < d) (hm : 0 < m) {σ : ℝ → ℝ}
    (hσ : AnalyticOnNhd ℝ σ univ) (A : NonPoly.RelData σ)
    (hA : ¬ ∃ p q : ℝ, A.P2 = -(C p * X + C q) * A.P1 ∧ A.P0 = 0)
    {U : Set (layered ![d, m, 1] True).Param} (hU : IsOpen U) (hconn : IsPreconnected U)
    {H : (layered ![d, m, 1] True).Param → ℝ} (hH : ContDiffOn ℝ 1 H U)
    (hlaw : ∀ θ ∈ U, ∀ x o, ⟪∇ H θ, ((layered ![d, m, 1] True).family σ ∅).field θ x o⟫ = 0) :
    ∀ θ ∈ U, ∀ θ' ∈ U, H θ = H θ' := by
  by_contra h
  push Not at h
  obtain ⟨p, q, h1, h2, -⟩ := onelayer_dm hd0 hm hσ A hU hconn hH hlaw h
  exact hA ⟨p, q, h1, h2⟩

end OneLayer

end ConservationLaws
