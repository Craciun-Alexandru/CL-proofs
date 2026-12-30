/-
Steps (ii) and (iii) of the proof of Proposition `prop:onelayer`.

(ii) In the identity of step (i), `a_k F_k(x) P₁(u_k) = ∂_{a_k} H · P₂(u_k)`, the function `F_k`
is affine in `x`. If `w_k ≠ 0` and `a_k ≠ 0`, this forces `∇_{w_k} H = λ w_k`, and with
`μ = ∂_{b_k} H - λ b_k` the polynomial identity `a_k (λ z + μ) P₁ = ∂_{a_k} H · P₂`
(`OneLayer.affine_of_sep`). So `R = -P₂/P₁` is affine as soon as `∂_{a_k} H ≠ 0` at one such
parameter (`OneLayer.exists_affine`); if `∂_{a_k} H = 0` for all `k`, then `∇H = 0` there
(`OneLayer.gradient_eq_zero_of_iA`).

(iii) If `R(z) = p z + q` (`P₂ = -(p X + q) P₁`), then with `c_k = -∂_{a_k} H / a_k`,
`∇_{(w_k, b_k, a_k)} H = c_k (p w_k, p b_k + q, -a_k)` (`OneLayer.row_eq`) and
`∂_{b_0} H + ∑_k ∂_{a_k} H · Q(u_k(x)) = 0` for every `x`, with `Q = σ - R σ'`
(`OneLayer.bias_eq`).
-/
import ConservationLaws.OneLayer.Separation

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace OneLayer

open scoped RealInnerProductSpace Gradient Topology Classical
open Finset Set Filter TwoLayer Polynomial

/-! ### The algebra of step (ii) -/

section algebra

variable {ι : Type*} [Fintype ι]

theorem sum_mul_smul (w e : ι → ℝ) (r : ℝ) : ∑ i, w i * (r • e) i = r * ∑ i, w i * e i := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem exists_dir {w : ι → ℝ} (hw : ∃ i, w i ≠ 0) : ∃ e : ι → ℝ, ∑ i, w i * e i = 1 := by
  obtain ⟨i₀, hi₀⟩ := hw
  refine ⟨Pi.single i₀ (w i₀)⁻¹, ?_⟩
  simp only [Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact mul_inv_cancel₀ hi₀

theorem exists_eval_ne_zero {P : ℝ[X]} (hP : P ≠ 0) : ∃ z, P.eval z ≠ 0 := by
  by_contra h
  push Not at h
  exact hP (Polynomial.funext fun z => by simpa using h z)

/-- **Step (ii), algebra.** If `a (⟨ψ, x⟩ + γ) P₁(⟨w, x⟩ + c) = A P₂(⟨w, x⟩ + c)` for all `x`,
with `w ≠ 0`, `a ≠ 0`, `P₁ ≠ 0`, then `ψ = λ w`, `γ = λ c + μ` and
`a (λ X + μ) P₁ = A P₂`. -/
theorem affine_of_sep {w ψ : ι → ℝ} {c γ a A : ℝ} {P₁ P₂ : ℝ[X]} (hw : ∃ i, w i ≠ 0)
    (ha : a ≠ 0) (hP₁ : P₁ ≠ 0)
    (h : ∀ x : ι → ℝ, a * (∑ i, ψ i * x i + γ) * P₁.eval (∑ i, w i * x i + c)
      = A * P₂.eval (∑ i, w i * x i + c)) :
    ∃ l μ : ℝ, (∀ i, ψ i = l * w i) ∧ γ = l * c + μ ∧ C a * (C l * X + C μ) * P₁ = C A * P₂ := by
  obtain ⟨e, he⟩ := exists_dir hw
  obtain ⟨z₀, hz₀⟩ := exists_eval_ne_zero hP₁
  -- `ψ` vanishes on the kernel of `w`
  have hker : ∀ y : ι → ℝ, ∑ i, w i * y i = 0 → ∑ i, ψ i * y i = 0 := by
    intro y hy
    set x₀ : ι → ℝ := (z₀ - c) • e
    have hx₀ : ∑ i, w i * x₀ i + c = z₀ := by rw [sum_mul_smul, he]; ring
    have hx₀y : ∑ i, w i * (x₀ + y) i + c = z₀ := by
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hy, add_zero]
      exact hx₀
    have h1 := h x₀
    have h2 := h (x₀ + y)
    rw [hx₀] at h1
    rw [hx₀y] at h2
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib] at h2
    have h3 : a * (∑ i, ψ i * y i) * P₁.eval z₀ = 0 := by linear_combination h2 - h1
    rcases mul_eq_zero.mp h3 with h4 | h4
    · exact (mul_eq_zero.mp h4).resolve_left ha
    · exact absurd h4 hz₀
  set l := ∑ i, ψ i * e i with hl
  have hψ : ∀ i, ψ i = l * w i := by
    intro i
    have hs : ∀ f : ι → ℝ, ∑ j, f j * (Pi.single i 1 - w i • e : ι → ℝ) j
        = f i - w i * ∑ j, f j * e j := by
      intro f
      simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, sum_mul_smul]
      simp [Pi.single_apply]
    have h1 := hker (Pi.single i 1 - w i • e) (by rw [hs, he]; ring)
    rw [hs, ← hl] at h1
    linarith
  refine ⟨l, γ - l * c, hψ, by ring, Polynomial.funext fun z => ?_⟩
  have h1 := h ((z - c) • e)
  rw [sum_mul_smul ψ, sum_mul_smul w, he, show (z - c) * 1 + c = z by ring, ← hl] at h1
  simp only [eval_mul, eval_C, eval_add, eval_X]
  linear_combination h1

/-- With `R = -P₂/P₁ = p z + q`, the identity of step (ii) gives `a λ = -A p` and `a μ = -A q`. -/
theorem coeff_of_affine {P₁ P₂ : ℝ[X]} (hP₁ : P₁ ≠ 0) {p q a A l μ : ℝ}
    (hR : P₂ = -(C p * X + C q) * P₁) (h : C a * (C l * X + C μ) * P₁ = C A * P₂) :
    a * l = -A * p ∧ a * μ = -A * q := by
  rw [hR, ← mul_assoc] at h
  have h' := mul_right_cancel₀ hP₁ h
  have h0 := congrArg (eval 0) h'
  have h1 := congrArg (eval 1) h'
  simp only [eval_mul, eval_C, eval_add, eval_X, eval_neg] at h0 h1
  constructor <;> nlinarith

end algebra

/-! ### Steps (ii) and (iii) in the network -/

variable {D : Fin 3 → ℕ} (hd : ∀ ℓ, 0 < D ℓ)

/-- The parameters with no zero coordinate; on them `a_k ≠ 0` and `w_k ≠ 0`. -/
def Good : Set (layered D True).Param := {θ | ∀ i, θ i ≠ 0}

theorem isOpen_good : IsOpen (Good (D := D)) := by
  have : Good (D := D) = ⋂ i, {θ : (layered D True).Param | θ i ≠ 0} := by
    ext θ; simp [Good]
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_ne_fun (continuous_coord i) continuous_const

theorem dense_good : Dense (Good (D := D)) := by
  have h := Graph.dense_setOf_ne_zero (G := layered D True) (κ := Empty) (fun j _ => j.elim)
    (fun j => j.elim) (fun j => j.elim)
  refine h.mono ?_
  intro θ hθ
  exact hθ.1

section network

variable {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ) (A : NonPoly.RelData σ)
  {U : Set (layered D True).Param} (hU : IsOpen U) {H : (layered D True).Param → ℝ}
  (hH : ContDiffOn ℝ 1 H U)
  (hlaw : ∀ θ ∈ U, ∀ x o, ⟪∇ H θ, ((layered D True).family σ ∅).field θ x o⟫ = 0)
include hσ A hU hH hlaw

/-- **Step (ii) at a parameter of `U` with no zero coordinate.** -/
theorem affine_at {θ : (layered D True).Param} (hθ : θ ∈ U) (hg : θ ∈ Good) (k : Fin (D 1)) :
    ∃ l μ : ℝ, (∀ i, (∇ H θ) (iW hd k i) = l * θ (iW hd k i))
      ∧ (∇ H θ) (iB hd k) = l * θ (iB hd k) + μ
      ∧ C (θ (iA hd k)) * (C l * X + C μ) * A.P1 = C ((∇ H θ) (iA hd k)) * A.P2 := by
  have hw : ∃ i, θ (iW hd k i) ≠ 0 := by
    exact ⟨⟨⟨0, ⟨0, hd 0⟩⟩, (layered.isInput_iff hd _).mpr rfl⟩, hg _⟩
  exact affine_of_sep hw (hg _) A.hP1 fun x =>
    separation hd hσ A hU hH hlaw hθ k hw x

/-- If `∂_{a_k} H = 0` for all `k` at a parameter of `U` with no zero coordinate, then
`∇H = 0` there. -/
theorem gradient_eq_zero_of_iA (hout : D 2 = 1) {θ : (layered D True).Param} (hθ : θ ∈ U)
    (hg : θ ∈ Good) (h0 : ∀ k, (∇ H θ) (iA hd k) = 0) : ∇ H θ = 0 := by
  have hσd : Differentiable ℝ σ := fun z => (hσ z (mem_univ _)).differentiableAt
  have hrow : ∀ k, (∀ i, (∇ H θ) (iW hd k i) = 0) ∧ (∇ H θ) (iB hd k) = 0 := by
    intro k
    obtain ⟨l, μ, hψ, hγ, hpol⟩ := affine_at hd hσ A hU hH hlaw hθ hg k
    rw [h0 k, C_0, zero_mul] at hpol
    have hpol' := (mul_eq_zero.mp hpol).resolve_right A.hP1
    have hlin := (mul_eq_zero.mp hpol').resolve_left (C_ne_zero.mpr (hg _))
    have e0 := congrArg (eval 0) hlin
    have e1 := congrArg (eval 1) hlin
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_zero] at e0 e1
    have hl : l = 0 := by linarith
    have hμ : μ = 0 := by linarith
    refine ⟨fun i => by rw [hψ i, hl, zero_mul], by rw [hγ, hl, hμ]; ring⟩
  have hu : ∀ k x, u hd (∇ H θ) k x = 0 := by
    intro k x
    simp [u, (hrow k).1, (hrow k).2]
  have hO : (∇ H θ) (iO hd) = 0 := by
    have h := law_coord hd hσd hlaw hθ 0
    simpa [h0, hu] using h
  exact param_eq_zero hd hout (fun k i => (hrow k).1 i) (fun k => (hrow k).2) h0 hO

/-- **Step (ii): `R` is affine** as soon as `∂_{a_k} H ≠ 0` at one parameter of `U` with no zero
coordinate: `P₂ = -(p X + q) P₁`. -/
theorem exists_affine {θ : (layered D True).Param} (hθ : θ ∈ U) (hg : θ ∈ Good) {k : Fin (D 1)}
    (hk : (∇ H θ) (iA hd k) ≠ 0) : ∃ p q : ℝ, A.P2 = -(C p * X + C q) * A.P1 := by
  obtain ⟨l, μ, -, -, hpol⟩ := affine_at hd hσ A hU hH hlaw hθ hg k
  refine ⟨-(θ (iA hd k) * l / (∇ H θ) (iA hd k)), -(θ (iA hd k) * μ / (∇ H θ) (iA hd k)),
    Polynomial.funext fun z => ?_⟩
  have h := congrArg (eval z) hpol
  simp only [eval_mul, eval_C, eval_add, eval_X, eval_neg] at h ⊢
  field_simp
  linear_combination -h

/-- **Step (iii), the row of `k`.** If `P₂ = -(p X + q) P₁`, then at a parameter of `U` with no
zero coordinate, with `c_k = -∂_{a_k} H / a_k`, `∇_{w_k} H = c_k p w_k` and
`∂_{b_k} H = c_k (p b_k + q)`. -/
theorem row_eq {p q : ℝ} (hR : A.P2 = -(C p * X + C q) * A.P1) {θ : (layered D True).Param}
    (hθ : θ ∈ U) (hg : θ ∈ Good) (k : Fin (D 1)) :
    (∀ i, (∇ H θ) (iW hd k i) = -(∇ H θ) (iA hd k) / θ (iA hd k) * p * θ (iW hd k i))
      ∧ (∇ H θ) (iB hd k) = -(∇ H θ) (iA hd k) / θ (iA hd k) * (p * θ (iB hd k) + q) := by
  obtain ⟨l, μ, hψ, hγ, hpol⟩ := affine_at hd hσ A hU hH hlaw hθ hg k
  obtain ⟨h1, h2⟩ := coeff_of_affine A.hP1 hR hpol
  have ha : θ (iA hd k) ≠ 0 := hg _
  have hl : l = -(∇ H θ) (iA hd k) / θ (iA hd k) * p := by
    field_simp; linarith
  have hμ : μ = -(∇ H θ) (iA hd k) / θ (iA hd k) * q := by
    field_simp; linarith
  refine ⟨fun i => by rw [hψ i, hl], by rw [hγ, hl, hμ]; ring⟩

/-- `F_k(x) = c_k (p u_k(x) + q)`. -/
theorem u_grad_eq {p q : ℝ} (hR : A.P2 = -(C p * X + C q) * A.P1) {θ : (layered D True).Param}
    (hθ : θ ∈ U) (hg : θ ∈ Good) (k : Fin (D 1)) (x : (layered D True).Input → ℝ) :
    θ (iA hd k) * u hd (∇ H θ) k x = -(∇ H θ) (iA hd k) * (p * u hd θ k x + q) := by
  obtain ⟨hW, hB⟩ := row_eq hd hσ A hU hH hlaw hR hθ hg k
  have ha : θ (iA hd k) ≠ 0 := hg _
  set c := -(∇ H θ) (iA hd k) / θ (iA hd k) with hc
  have hac : θ (iA hd k) * c = -(∇ H θ) (iA hd k) := by rw [hc]; field_simp
  have hu' : u hd (∇ H θ) k x = c * (p * u hd θ k x + q) := by
    simp only [u, hW, hB]
    have : ∑ i, c * p * θ (iW hd k i) * x i = c * p * ∑ i, θ (iW hd k i) * x i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]
    ring
  rw [hu', ← mul_assoc, hac]

/-- **Step (iii), the bias of the output**: `∂_{b_0} H + ∑_k ∂_{a_k} H · Q(u_k(x)) = 0` for every
input `x`, with `Q(z) = σ(z) - (p z + q) σ'(z)`. -/
theorem bias_eq {p q : ℝ} (hR : A.P2 = -(C p * X + C q) * A.P1) {θ : (layered D True).Param}
    (hθ : θ ∈ U) (hg : θ ∈ Good) (x : (layered D True).Input → ℝ) :
    ∑ k, (∇ H θ) (iA hd k) * (σ (u hd θ k x) - (p * u hd θ k x + q) * deriv σ (u hd θ k x))
      + (∇ H θ) (iO hd) = 0 := by
  have hσd : Differentiable ℝ σ := fun z => (hσ z (mem_univ _)).differentiableAt
  have h := law_coord hd hσd hlaw hθ x
  rw [← h]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have e := u_grad_eq hd hσ A hU hH hlaw hR hθ hg k x
  linear_combination (-deriv σ (u hd θ k x)) * e

end network

end OneLayer

end ConservationLaws
