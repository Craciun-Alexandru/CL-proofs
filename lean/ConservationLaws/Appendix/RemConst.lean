/-
Symmetric activations without laws.
Paper: Remark `app-rem:const` (sections/appendix/b-property-h.tex), the statements about `σ`.

The differentiable solutions of `(p z + q) σ'(z) = r σ(z) + s₀` with `s₀ ≠ 0` are the functions
`σ₀ - s₀/r` with `σ₀` satisfying the equation of property (H) for `(p, q, r)`, and for `r = 0`
affine functions (`solutions_affsym_inf`). Hence a differentiable, nonconstant activation with a
neuron symmetry (Proposition `app-prop:whyH`) and without property (H) is `σ₀ + c₀` with `σ₀`
of property (H), not affine, and `c₀ ≠ 0` (`eq_add_const_of_symmetry`). Conversely every
`σ₀ + c₀` with `σ₀` of property (H) has a neuron symmetry, with `s₀ = -r c₀`
(`exists_symmetry_add_const`), so for `c₀ ≠ 0` its generator is not a gradient field. The
examples `z² + 1` and `e^z + 1` (`sq_add_one`, `exp_add_one`).
-/
import ConservationLaws.Appendix.WhyH

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Appendix

namespace RemConst

open Filter Topology

/-- An affine function `a z + b` with `a ≠ 0` has property (H) with `(p, q, r) = (1, b/a, 1)`. -/
theorem propertyH_affine {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    PropertyH (fun z => a * z + b) 1 (b / a) 1 where
  pq_ne := Or.inl one_ne_zero
  r_ne := one_ne_zero
  eqn z _ := by
    have : deriv (fun z => a * z + b) z = a := by
      simp
    rw [this]
    field_simp

/-- A function whose derivative is a constant `k` everywhere is `k z + σ 0`. -/
theorem eq_affine_of_deriv {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) {k : ℝ}
    (h : ∀ z, deriv σ z = k) : σ = fun z => k * z + σ 0 := by
  have hd : ∀ z, HasDerivAt (fun z => σ z - k * z) 0 z := by
    intro z
    have := (hσ z).hasDerivAt.sub ((hasDerivAt_id z).const_mul k)
    rw [h z, mul_one, sub_self] at this
    exact this
  funext z
  have := is_const_of_deriv_eq_zero (fun z => (hd z).differentiableAt) (fun z => (hd z).deriv) z 0
  simp at this
  linarith

/-- **Remark `app-rem:const`, the solutions of `app-eq:affsym-inf`.** Let `σ` be differentiable
with `(p z + q) σ'(z) = r σ(z) + s₀` for all `z`, where `(p, q) ≠ (0, 0)` and `s₀ ≠ 0`. Then
either `r ≠ 0` and `σ = σ₀ - s₀/r`, where `σ₀ = σ + s₀/r` satisfies the equation of property (H)
with `(p, q, r)`, or `r = 0`, `p = 0`, and `σ` is affine with slope `s₀/q ≠ 0`. -/
theorem solutions_affsym_inf {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) {p q r s₀ : ℝ}
    (hpq : p ≠ 0 ∨ q ≠ 0) (hs₀ : s₀ ≠ 0) (h : ∀ z, (p * z + q) * deriv σ z = r * σ z + s₀) :
    (r ≠ 0 ∧ PropertyH (fun z => σ z + s₀ / r) p q r ∧ σ = fun z => (σ z + s₀ / r) - s₀ / r) ∨
      (r = 0 ∧ p = 0 ∧ q ≠ 0 ∧ σ = fun z => s₀ / q * z + σ 0) := by
  by_cases hr : r = 0
  · subst hr
    have hp : p = 0 := by
      by_contra hp
      have := h (-q / p)
      rw [show p * (-q / p) + q = 0 by field_simp; ring] at this
      simp at this
      exact hs₀ this.symm
    subst hp
    have hq : q ≠ 0 := hpq.resolve_left (fun h => h rfl)
    refine Or.inr ⟨rfl, rfl, hq, eq_affine_of_deriv hσ fun z => ?_⟩
    have := h z
    simp at this
    field_simp
    linarith
  · refine Or.inl ⟨hr, ⟨hpq, hr, fun z _ => ?_⟩, by funext z; ring⟩
    have hd : deriv (fun z => σ z + s₀ / r) z = deriv σ z := by
      simp
    rw [hd, h z]
    field_simp

/-- **Remark `app-rem:const`, converse.** If `σ₀` is differentiable and satisfies the equation of
property (H) with `(p, q, r)`, then `σ₀ - s₀/r` solves `(p z + q) σ'(z) = r σ(z) + s₀`. -/
theorem affsym_inf_sub_const {σ₀ : ℝ → ℝ} (hσ₀ : Differentiable ℝ σ₀) {p q r : ℝ}
    (hH : PropertyH σ₀ p q r) (s₀ : ℝ) (z : ℝ) :
    (p * z + q) * deriv (fun z => σ₀ z - s₀ / r) z = r * (σ₀ z - s₀ / r) + s₀ := by
  have hd : deriv (fun z => σ₀ z - s₀ / r) z = deriv σ₀ z := by
    simp
  rw [hd, hH.eqn z (hσ₀ z)]
  field_simp [hH.r_ne]
  ring

/-- **Remark `app-rem:const`: the activations with a neuron symmetry and without (H).** Let `σ`
be differentiable and not constant, and let `λ(τ) σ(α(τ) z + β(τ)) = σ(z) + s(τ)` for all `z`
and all `τ` near `0`, along a curve through `(1, 0, 1, 0)` which is differentiable at `0` with
derivative `(p, q, -r, s₀)`, `(p, q) ≠ (0, 0)`. If `σ` does not have property (H), then
`σ = σ₀ + c₀` with `c₀ ≠ 0` and a function `σ₀` with property (H) which is not affine. -/
theorem eq_add_const_of_symmetry {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ)
    (hnc : ∃ a b, σ a ≠ σ b) {α β lam s : ℝ → ℝ} {p q r s₀ : ℝ} (hα : HasDerivAt α p 0)
    (hβ : HasDerivAt β q 0) (hlam : HasDerivAt lam (-r) 0) (hs : HasDerivAt s s₀ 0)
    (hα0 : α 0 = 1) (hβ0 : β 0 = 0) (hlam0 : lam 0 = 1)
    (hsym : ∀ᶠ τ in 𝓝 0, ∀ z, lam τ * σ (α τ * z + β τ) = σ z + s τ)
    (hpq : p ≠ 0 ∨ q ≠ 0) (hnoH : ¬ ∃ p q r, PropertyH σ p q r) :
    ∃ σ₀ : ℝ → ℝ, ∃ c₀ : ℝ, c₀ ≠ 0 ∧ (∃ p q r, PropertyH σ₀ p q r) ∧
      (¬ ∃ a b : ℝ, σ₀ = fun z => a * z + b) ∧ σ = fun z => σ₀ z + c₀ := by
  have heq := WhyH.affsym_inf hσ hα hβ hlam hs hα0 hβ0 hlam0 hsym
  have hs₀ : s₀ ≠ 0 := by
    rintro rfl
    have hr : r ≠ 0 := by
      rintro rfl
      obtain ⟨a, b, hab⟩ := hnc
      exact hab (const_of_eqn_zero hσ hpq (fun z => by simpa using heq z) a b)
    exact hnoH ⟨p, q, r, hpq, hr, fun z _ => by simpa using heq z⟩
  -- an affine nonconstant function has (H)
  have haff : ∀ a b : ℝ, (σ = fun z => a * z + b) → False := by
    intro a b hab
    have ha : a ≠ 0 := by
      rintro rfl
      obtain ⟨x, y, hxy⟩ := hnc
      exact hxy (by simp [hab])
    exact hnoH ⟨1, b / a, 1, hab ▸ propertyH_affine ha b⟩
  rcases solutions_affsym_inf hσ hpq hs₀ heq with ⟨hr, hH, hform⟩ | ⟨-, -, -, hform⟩
  · refine ⟨fun z => σ z + s₀ / r, -(s₀ / r), by simp [hs₀, hr], ⟨p, q, r, hH⟩, ?_, ?_⟩
    · rintro ⟨a, b, hab⟩
      exact haff a (b - s₀ / r) (by funext z; have := congrFun hab z; linarith)
    · funext z; ring
  · exact (haff _ _ hform).elim

/-- **Remark `app-rem:const`: `σ₀ + c₀` has a neuron symmetry.** If `σ₀` is an activation in the
sense of the paper with property (H) for `(p, q, r)`, then along the curve
`α = e^{pτ}`, `β = q ∫_0^τ e^{pt} dt`, `λ = e^{-rτ}`, `s = c₀ (e^{-rτ} - 1)` the function
`σ = σ₀ + c₀` satisfies `λ σ(α z + β) = σ(z) + s` for all `τ` and `z`; the derivative at `0` is
`(p, q, -r, -r c₀)`. For `c₀ ≠ 0` thus `s₀ = -r c₀ ≠ 0`. -/
theorem exists_symmetry_add_const {σ₀ : ℝ → ℝ} {K : Set ℝ} (hact : IsActivation σ₀ K)
    {p q r : ℝ} (hH : PropertyH σ₀ p q r) (c₀ : ℝ) :
    ∃ α β lam s : ℝ → ℝ, HasDerivAt α p 0 ∧ HasDerivAt β q 0 ∧ HasDerivAt lam (-r) 0 ∧
      HasDerivAt s (-(r * c₀)) 0 ∧ α 0 = 1 ∧ β 0 = 0 ∧ lam 0 = 1 ∧ s 0 = 0 ∧
      ∀ τ z, lam τ * (σ₀ (α τ * z + β τ) + c₀) = (σ₀ z + c₀) + s τ := by
  have he : ∀ k : ℝ, HasDerivAt (fun τ : ℝ => Real.exp (k * τ)) k 0 := fun k => by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul k).exp
  refine ⟨fun τ => Real.exp (p * τ), fun τ => q * expInt p τ, fun τ => Real.exp (-r * τ),
    fun τ => c₀ * (Real.exp (-r * τ) - 1), he p, ?_, he (-r), ?_, by simp, by simp, by simp,
    by simp, fun τ z => ?_⟩
  · simpa using (hasDerivAt_expInt p 0).const_mul q
  · simpa [mul_comm] using ((he (-r)).sub_const 1).const_mul c₀
  · have h1 := sigma_affineFlow hact hH τ z
    rw [affineFlow] at h1
    rw [h1, mul_add, ← mul_assoc, ← Real.exp_add]
    simp
    ring

/-- `z² + 1` does not have property (H), and it is `σ₀ + 1` with `σ₀(z) = z²` of property (H)
for `(1, 0, 2)`; so it has a neuron symmetry with `s₀ = -2`. -/
theorem sq_add_one :
    (¬ ∃ p q r, PropertyH (fun z : ℝ => z ^ 2 + 1) p q r) ∧ PropertyH (fun z : ℝ => z ^ 2) 1 0 2 := by
  refine ⟨?_, by simpa using propertyH_pow 1 0 (n := 2) (by norm_num)⟩
  rintro ⟨p, q, r, h⟩
  have := h.eqn 0 (by fun_prop)
  simp at this
  exact h.r_ne this.symm

/-- `e^z + 1` does not have property (H), and it is `σ₀ + 1` with `σ₀(z) = e^z` of property (H)
for `(0, 1, 1)`; so it has a neuron symmetry with `s₀ = -1`. -/
theorem exp_add_one :
    (¬ ∃ p q r, PropertyH (fun z : ℝ => Real.exp z + 1) p q r) ∧
      PropertyH Real.exp 0 1 1 := by
  refine ⟨?_, by simpa using propertyH_exp 1 (γ := 1) one_ne_zero⟩
  rintro ⟨p, q, r, h⟩
  have hd : ∀ z, deriv (fun z : ℝ => Real.exp z + 1) z = Real.exp z := fun z => by
    simp
  have e0 := h.eqn 0 (by fun_prop)
  have e1 := h.eqn 1 (by fun_prop)
  have e2 := h.eqn (-1) (by fun_prop)
  rw [hd] at e0 e1 e2
  simp only [mul_zero, zero_add, Real.exp_zero, mul_one, mul_neg] at e0 e1 e2
  have hE : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
  have hE1 : Real.exp 1 ≠ 1 := by
    intro h1; have := Real.exp_lt_exp.mpr (zero_lt_one' ℝ); simp [h1] at this
  have hEpos := Real.exp_pos 1
  have e2' : -p + q = r * (1 + Real.exp 1) := by
    linear_combination Real.exp 1 * e2 + (p - q + r) * hE
  have key : r * (Real.exp 1 - 1) ^ 2 = 0 := by
    linear_combination (-1) * e1 - Real.exp 1 * e2' + 2 * Real.exp 1 * e0
  rcases mul_eq_zero.mp key with h0 | h0
  · exact h.r_ne h0
  · exact hE1 (by linarith [pow_eq_zero_iff (n := 2) two_ne_zero |>.mp h0])

end RemConst

end Appendix

end ConservationLaws
