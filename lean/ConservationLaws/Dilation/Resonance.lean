/-
Lemma `app-s-lem:analytic` of `sections/appendix/c-no-laws.tex` (two-layer networks, Appendix
`app-app:nosym`): resonance of real-analytic activations.

Definition `app-s-def:res`: `σ` is *resonant* if `α σ(z) + β z σ'(z) = q(z)` for all `z ≠ 0`, with
`(α, β) ≠ (0, 0)` and a polynomial `q`; *resonant with biases* if
`α σ(z) + (β z + γ) σ'(z) = q(z)` for all `z ≠ 0`, with `(α, β, γ) ≠ 0`.

Lemma `app-s-lem:analytic`: for `σ` real-analytic on `ℝ`, `σ` is resonant iff it is a polynomial,
and resonant with biases iff `σ = p + c e^{λ z}` with a polynomial `p`
(`resonant_iff_isPoly`, `resonantBiases_iff`).

The proof follows the paper. The relation extends from `z ≠ 0` to `ℝ` by continuity.
* `β ≠ 0`: at `z₀ = -γ/β` the Taylor coefficients satisfy `(α + nβ) s_n = q_n`
  (`taylorCoeff_resonance`, with `q_n` the coefficients of `q` in powers of `z - z₀`), so
  `s_n = 0` for large `n` and `σ` is a polynomial (`isPoly_of_resonance`).
* `β = 0 ≠ γ`: the linear ODE `γ σ' = q - α σ`, whose solutions are `p + c e^{λ z}`,
  `λ = -α/γ` (`Dilation.exp_form`, and a primitive when `α = 0`).
* `β = γ = 0`: `σ = q/α`.

Blueprint: Appendix `app-app:nosym`, two layers, the lemma before Theorem `app-s-thm:two`.
-/
import ConservationLaws.Dilation.RatRelClass
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.HasseDeriv

namespace ConservationLaws

namespace Dilation

open scoped Topology Nat
open Polynomial Filter

/-- Definition `app-s-def:res` (for functions on `ℝ`): `σ` is *resonant*. -/
def Resonant (σ : ℝ → ℝ) : Prop :=
  ∃ (α β : ℝ) (q : ℝ[X]), (α, β) ≠ (0, 0) ∧
    ∀ z : ℝ, z ≠ 0 → α * σ z + β * z * deriv σ z = q.eval z

/-- Definition `app-s-def:res` (for functions on `ℝ`): `σ` is *resonant with biases*. -/
def ResonantBiases (σ : ℝ → ℝ) : Prop :=
  ∃ (α β γ : ℝ) (q : ℝ[X]), (α, β, γ) ≠ (0, 0, 0) ∧
    ∀ z : ℝ, z ≠ 0 → α * σ z + (β * z + γ) * deriv σ z = q.eval z

/-- A relation `α σ + (β z + γ) σ' = q` on `z ≠ 0` holds on `ℝ` for analytic `σ`. -/
theorem resonance_global {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) {α β γ : ℝ}
    {q : ℝ[X]} (h : ∀ z : ℝ, z ≠ 0 → α * σ z + (β * z + γ) * deriv σ z = q.eval z) :
    ∀ z, α * σ z + (β * z + γ) * deriv σ z = q.eval z := by
  have hc : Continuous σ := continuousOn_univ.mp hσ.continuousOn
  have hc' : Continuous (deriv σ) := continuousOn_univ.mp hσ.deriv.continuousOn
  have e := Continuous.ext_on (dense_compl_singleton (0 : ℝ))
    ((continuous_const.mul hc).add
      (((continuous_const.mul continuous_id).add continuous_const).mul hc'))
    q.continuous (fun z hz => h z hz)
  exact fun z => congrFun e z

/-- The differentiated relation: `(β z + γ) σ^{(n+1)} + (α + nβ) σ^{(n)} = q^{(n)}`. -/
theorem iterate_resonance {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) {α β γ : ℝ}
    {q : ℝ[X]} (h : ∀ z, α * σ z + (β * z + γ) * deriv σ z = q.eval z) :
    ∀ (n : ℕ) (z : ℝ), (β * z + γ) * deriv^[n + 1] σ z + (α + β * n) * deriv^[n] σ z
      = ((derivative^[n]) q).eval z := by
  have hAn : ∀ n, AnalyticOnNhd ℝ (deriv^[n] σ) Set.univ := fun n => hσ.iterated_deriv n
  have hD : ∀ n z, HasDerivAt (deriv^[n] σ) (deriv^[n + 1] σ z) z := by
    intro n z
    rw [Function.iterate_succ_apply']
    exact ((hAn n) z (Set.mem_univ _)).differentiableAt.hasDerivAt
  intro n
  induction n with
  | zero =>
    intro z
    simpa [add_comm] using h z
  | succ n ih =>
    intro z
    have hL : HasDerivAt
        (fun z => (β * z + γ) * deriv^[n + 1] σ z + (α + β * n) * deriv^[n] σ z)
        (β * deriv^[n + 1] σ z + (β * z + γ) * deriv^[n + 1 + 1] σ z
          + (α + β * n) * deriv^[n + 1] σ z) z := by
      have h1 : HasDerivAt (fun z : ℝ => β * z + γ) β z := by
        simpa using ((hasDerivAt_id z).const_mul β).add_const γ
      exact (h1.mul (hD (n + 1) z)).add ((hD n z).const_mul _)
    have hR : HasDerivAt (fun z => ((derivative^[n]) q).eval z)
        (((derivative^[n + 1]) q).eval z) z := by
      rw [Function.iterate_succ_apply']
      exact Polynomial.hasDerivAt _ z
    have e : (fun z => (β * z + γ) * deriv^[n + 1] σ z + (α + β * n) * deriv^[n] σ z)
        = fun z => ((derivative^[n]) q).eval z := funext ih
    rw [e] at hL
    have := hL.unique hR
    push_cast
    linear_combination this

/-- **The Taylor coefficients** (proof of Lemma `app-s-lem:analytic`): if
`α σ + (β z + γ) σ' = q` and `β ≠ 0`, then at `z₀ = -γ/β` the Taylor coefficients
`s_n = σ^{(n)}(z₀)/n!` of `σ` and the coefficients `q_n` of `q = ∑ q_n (z - z₀)^n` satisfy
`(α + nβ) s_n = q_n`. -/
theorem taylorCoeff_resonance {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) {α β γ : ℝ}
    (hβ : β ≠ 0) {q : ℝ[X]} (h : ∀ z, α * σ z + (β * z + γ) * deriv σ z = q.eval z) (n : ℕ) :
    (α + n * β) * (iteratedDeriv n σ (-γ / β) / n !) = (taylor (-γ / β) q).coeff n := by
  have h1 := iterate_resonance hσ h n (-γ / β)
  have hz0 : β * (-γ / β) + γ = 0 := by
    field_simp
    ring
  rw [hz0, zero_mul, zero_add] at h1
  have h2 : ((derivative^[n]) q).eval (-γ / β) = n ! * (hasseDeriv n q).eval (-γ / β) := by
    rw [← factorial_smul_hasseDeriv]
    simp [nsmul_eq_mul]
  have hn : (n ! : ℝ) ≠ 0 := by positivity
  have h3 : (hasseDeriv n q).eval (-γ / β) = (α + β * n) * deriv^[n] σ (-γ / β) / n ! := by
    rw [h1, h2]
    field_simp
  rw [taylor_coeff, iteratedDeriv_eq_iterate, h3]
  ring

/-- **Case `β ≠ 0` of Lemma `app-s-lem:analytic`**: an analytic solution of
`α σ + (β z + γ) σ' = q` on `ℝ` is a polynomial. -/
theorem isPoly_of_resonance {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) {α β γ : ℝ}
    (hβ : β ≠ 0) {q : ℝ[X]} (h : ∀ z, α * σ z + (β * z + γ) * deriv σ z = q.eval z) :
    AnalyticStatement.IsPoly σ := by
  have hAn : ∀ n, AnalyticOnNhd ℝ (deriv^[n] σ) Set.univ := fun n => hσ.iterated_deriv n
  have hI := iterate_resonance hσ h
  have hz0 : β * (-γ / β) + γ = 0 := by
    field_simp
    ring
  obtain ⟨M, hM1, hM2⟩ : ∃ M : ℕ, q.natDegree < M ∧ ∀ n ≥ M, α + β * (n : ℝ) ≠ 0 := by
    obtain ⟨K, hK⟩ := exists_nat_gt |α / β|
    refine ⟨max (q.natDegree + 1) K, lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _),
      fun n hn h0 => ?_⟩
    have h1 : (n : ℝ) = -(α / β) := by
      field_simp
      linarith
    have h2 : (K : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
    have h3 : -(α / β) ≤ |α / β| := neg_le_abs _
    linarith
  have hzero : ∀ n ≥ M, deriv^[n] σ (-γ / β) = 0 := by
    intro n hn
    have h1 := hI n (-γ / β)
    rw [hz0, zero_mul, zero_add,
      Polynomial.iterate_derivative_eq_zero (lt_of_lt_of_le hM1 hn), eval_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left (hM2 n hn)
  have hg0 : ∀ᶠ z in 𝓝 (-γ / β), deriv^[M] σ z = 0 := by
    have hA := (hAn M) (-γ / β) (Set.mem_univ _)
    refine analyticOrderAt_eq_top.mp (ENat.eq_top_iff_forall_ge.mpr fun n => ?_)
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hA]
    intro i _
    rw [iteratedDeriv_eq_iterate, ← Function.iterate_add_apply]
    exact hzero (i + M) (by omega)
  have hall := (hAn M).eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ (-γ / β)) hg0
  exact isPoly_of_iterate_deriv_eq_zero M hσ (fun z => hall (Set.mem_univ z))

/-- A differentiable `σ` with `γ σ' = q`, `γ ≠ 0`, is a polynomial. -/
theorem isPoly_of_deriv_eq {σ : ℝ → ℝ} (hσd : Differentiable ℝ σ) {γ : ℝ} (hγ : γ ≠ 0)
    {q : ℝ[X]} (h : ∀ z, γ * deriv σ z = q.eval z) : AnalyticStatement.IsPoly σ := by
  obtain ⟨Q, hQ⟩ := exists_antideriv (C γ⁻¹ * q)
  have hconst := is_const_of_deriv_eq_zero (f := fun z => σ z - Q.eval z)
    (fun z => (hσd z).sub Q.differentiableAt) (fun z => by
      have h1 : HasDerivAt (fun z => σ z - Q.eval z) (deriv σ z - (derivative Q).eval z) z :=
        (hσd z).hasDerivAt.sub (Q.hasDerivAt z)
      rw [h1.deriv, hQ, eval_mul, eval_C, ← h z]
      field_simp
      ring)
  refine ⟨Q + C (σ 0 - Q.eval 0), funext fun z => ?_⟩
  have := hconst z 0
  simp only [eval_add, eval_C]
  linarith

/-- `p + c e^{λ z}` satisfies `λ σ - σ' = λ p - p'`. -/
theorem polyExp_relation (p : ℝ[X]) (c l z : ℝ) :
    l * (p.eval z + c * Real.exp (l * z))
      - deriv (fun z => p.eval z + c * Real.exp (l * z)) z
      = (C l * p - derivative p).eval z := by
  have h : HasDerivAt (fun z => p.eval z + c * Real.exp (l * z))
      ((derivative p).eval z + c * (Real.exp (l * z) * l)) z := by
    have h1 : HasDerivAt (fun z => Real.exp (l * z)) (Real.exp (l * z) * l) z := by
      simpa using ((hasDerivAt_id z).const_mul l).exp
    exact (p.hasDerivAt z).add (h1.const_mul c)
  rw [h.deriv]
  simp only [eval_sub, eval_mul, eval_C]
  ring

/-- **Lemma `app-s-lem:analytic`, without biases**: a real-analytic `σ` is resonant if and only
if it is a polynomial. -/
theorem resonant_iff_isPoly {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) :
    Resonant σ ↔ AnalyticStatement.IsPoly σ := by
  constructor
  · rintro ⟨α, β, q, hne, h⟩
    have hg := resonance_global hσ (γ := 0) (q := q) (fun z hz => by
      simpa [mul_assoc] using h z hz)
    by_cases hβ : β = 0
    · have hα : α ≠ 0 := fun hα => hne (by rw [hα, hβ])
      refine ⟨C α⁻¹ * q, funext fun z => ?_⟩
      have := hg z
      rw [hβ] at this
      simp only [zero_mul, add_zero] at this
      simp only [eval_mul, eval_C, ← this]
      field_simp
    · exact isPoly_of_resonance hσ hβ hg
  · rintro ⟨p, rfl⟩
    exact ⟨1, 0, p, by simp, fun z _ => by simp⟩

/-- **Lemma `app-s-lem:analytic`, with biases**: a real-analytic `σ` is resonant with biases if
and only if `σ(z) = p(z) + c e^{λ z}` with a polynomial `p`. -/
theorem resonantBiases_iff {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) :
    ResonantBiases σ ↔
      ∃ (p : ℝ[X]) (c l : ℝ), σ = fun z => p.eval z + c * Real.exp (l * z) := by
  have hσd : Differentiable ℝ σ := fun z => (hσ z (Set.mem_univ _)).differentiableAt
  have ofPoly : AnalyticStatement.IsPoly σ →
      ∃ (p : ℝ[X]) (c l : ℝ), σ = fun z => p.eval z + c * Real.exp (l * z) := by
    rintro ⟨p, rfl⟩
    exact ⟨p, 0, 0, by simp⟩
  constructor
  · rintro ⟨α, β, γ, q, hne, h⟩
    have hg := resonance_global hσ h
    by_cases hβ : β = 0
    swap
    · exact ofPoly (isPoly_of_resonance hσ hβ hg)
    by_cases hγ : γ = 0
    · have hα : α ≠ 0 := fun hα => hne (by rw [hα, hβ, hγ])
      refine ofPoly ⟨C α⁻¹ * q, funext fun z => ?_⟩
      have := hg z
      rw [hβ, hγ] at this
      simp only [zero_mul, add_zero] at this
      simp only [eval_mul, eval_C, ← this]
      field_simp
    by_cases hα : α = 0
    · refine ofPoly (isPoly_of_deriv_eq hσd hγ (q := q) fun z => ?_)
      have := hg z
      rw [hα, hβ] at this
      simpa using this
    · -- `(γ/α) σ' + σ = q/α`: `σ = r + K e^{-(α/γ) z}`
      obtain ⟨r, K, hrK⟩ := exp_form hσd (div_ne_zero hγ hα) (C α⁻¹ * q) fun z => by
        have := hg z
        rw [hβ] at this
        simp only [zero_mul, zero_add] at this
        simp only [eval_mul, eval_C, ← this]
        field_simp
        ring
      exact ⟨r, K, -(γ / α)⁻¹, hrK⟩
  · rintro ⟨p, c, l, rfl⟩
    refine ⟨l, 0, -1, C l * p - derivative p, by simp, fun z _ => ?_⟩
    rw [← polyExp_relation p c l z]
    ring

end Dilation

end ConservationLaws
