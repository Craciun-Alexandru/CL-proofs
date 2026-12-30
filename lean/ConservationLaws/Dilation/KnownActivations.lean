/-
Swish, SiLU and softplus: `1, σ, σ'` are independent over the polynomials.

Paper: Corollary `app-s-cor:list` (`sections/appendix/c-no-laws.tex`) lists softplus
`log(1 + e^z)`, SiLU `z / (1 + e^{-z})` and Swish `z / (1 + e^{-βz})` with `β ≠ 0` among the
activations for which `N(θ) = 0` for generic `θ`, on every directed acyclic graph, with or without
biases, so that there is no nonconstant conservation law on a connected open set.

The corollary follows from Theorem `app-thm:kernel` (a) once `1, σ, σ'` are known to be
independent over the polynomials, which is proved here. With this independence
`AnalyticStatement.fullRankScalar_of_indep3` also gives full Lie rank for all layered
architectures (the route of the earlier version of the paper, Section `an-dilation`).

* Swish (`β > 0`): multiplying `P₀ + P₁σ + P₂σ' = 0` by `(1 + u)²`, `u = e^{-βz}`, gives
  `A + B u + C u² = 0` with `A = P₀ + zP₁ + P₂`, `B = 2P₀ + zP₁ + P₂ + βzP₂`, `C = P₀`, so
  `A = B = C = 0` (`exp_poly_zero`). For `β < 0` use `swish β z = z - swish (-β) z`.
* Softplus, `L = log(1 + u)`, `σ' = S = u / (1 + u)` with `u = e^z`: as `z → -∞` both are at most
  `u`, so `P₀ = 0`; then `0 ≤ L - S ≤ uS` gives `P₁ + P₂ = 0`, and `L > S` gives `P₁ = 0`.

The vanishing of the kernel `N(θ)` on every graph is `Graph.kernel_eq_bot_generic_softplus`,
`Graph.kernel_eq_bot_generic_swish`, `Graph.kernel_eq_bot_generic_silu` (`Kernel/List.lean`).
Mish and GELU: `Dilation/Mish.lean`, `Dilation/Gelu.lean`.
-/
import ConservationLaws.Dilation.Examples
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

namespace ConservationLaws

namespace Dilation

open scoped Topology
open Polynomial Filter Real

/-! ### Definitions -/

/-- Swish with parameter `β`: `z / (1 + e^{-βz}) = z · sigmoid(βz)`. -/
noncomputable def swish (β : ℝ) (z : ℝ) : ℝ := z * Real.sigmoid (β * z)

/-- SiLU `z / (1 + e^{-z})`, Swish with `β = 1`. -/
noncomputable def silu : ℝ → ℝ := swish 1

/-- Softplus `log(1 + e^z)`. -/
noncomputable def softplus (z : ℝ) : ℝ := Real.log (1 + Real.exp z)

theorem swish_eq (β z : ℝ) : swish β z = z / (1 + Real.exp (-(β * z))) := by
  rw [swish, Real.sigmoid_def, div_eq_mul_inv]

theorem silu_eq (z : ℝ) : silu z = z / (1 + Real.exp (-z)) := by
  rw [silu, swish_eq, one_mul]

theorem analyticOnNhd_swish (β : ℝ) : AnalyticOnNhd ℝ (swish β) Set.univ := by
  intro z _
  unfold swish
  fun_prop

theorem analyticOnNhd_softplus : AnalyticOnNhd ℝ softplus Set.univ := by
  intro z _
  unfold softplus
  exact (analyticAt_const.add analyticAt_rexp).log (show 0 < 1 + Real.exp z by positivity)

theorem hasDerivAt_swish (β z : ℝ) :
    HasDerivAt (swish β) (Real.sigmoid (β * z)
      + z * (β * (Real.sigmoid (β * z) * (1 - Real.sigmoid (β * z))))) z := by
  have h1 : HasDerivAt (fun z => β * z) β z := by simpa using (hasDerivAt_id z).const_mul β
  have h2 := (Real.hasDerivAt_sigmoid (β * z)).comp z h1
  have h3 := (hasDerivAt_id z).mul h2
  convert h3 using 1
  · rfl
  · simp only [Function.comp, id]
    ring

theorem deriv_swish (β z : ℝ) : deriv (swish β) z = Real.sigmoid (β * z)
    + z * (β * (Real.sigmoid (β * z) * (1 - Real.sigmoid (β * z)))) :=
  (hasDerivAt_swish β z).deriv

theorem sigmoid_eq_exp_div (z : ℝ) : Real.sigmoid z = Real.exp z / (1 + Real.exp z) := by
  rw [Real.sigmoid_def, Real.exp_neg]
  have := Real.exp_pos z
  field_simp
  ring

theorem deriv_softplus (z : ℝ) : deriv softplus z = Real.sigmoid z := by
  have h := ((Real.hasDerivAt_exp z).const_add 1).log (by positivity)
  rw [show softplus = fun z => Real.log (1 + Real.exp z) from rfl, h.deriv, sigmoid_eq_exp_div]

/-! ### Swish -/

theorem swish_global_pos {β : ℝ} (hβ : 0 < β) (P0 P1 P2 : ℝ[X])
    (h : ∀ z, P0.eval z + P1.eval z * swish β z + P2.eval z * deriv (swish β) z = 0) :
    P0 = 0 ∧ P1 = 0 ∧ P2 = 0 := by
  have hE := exp_poly_zero hβ (P0 + X * P1 + P2) (C 2 * P0 + X * P1 + P2 + C β * X * P2) P0
    (fun z => by
      have hz := h z
      rw [deriv_swish, swish] at hz
      simp only [Real.sigmoid_def] at hz
      set u := Real.exp (-(β * z)) with hu
      have hu0 : 0 < u := Real.exp_pos _
      have e2 : Real.exp (-(2 * β * z)) = u * u := by
        rw [hu, ← Real.exp_add]; ring_nf
      rw [e2]
      simp only [eval_add, eval_mul, eval_C, eval_X]
      have h1u : (1 + u) ≠ 0 := by positivity
      have : (P0.eval z + P1.eval z * (z * (1 + u)⁻¹) + P2.eval z * ((1 + u)⁻¹
          + z * (β * ((1 + u)⁻¹ * (1 - (1 + u)⁻¹))))) * (1 + u) ^ 2 = 0 := by
        rw [hz, zero_mul]
      field_simp at this
      linear_combination this)
  obtain ⟨a, b, c⟩ := hE
  have hX : (X : ℝ[X]) ≠ 0 := X_ne_zero
  have hCβ : (C β : ℝ[X]) ≠ 0 := by rw [Ne, C_eq_zero]; exact hβ.ne'
  have hb : C β * X * P2 = 0 := by linear_combination b - a - (C 2 - 1) * c
  have h2 : P2 = 0 := by
    rcases mul_eq_zero.mp hb with h | h
    · exact absurd h (mul_ne_zero hCβ hX)
    · exact h
  have h1 : X * P1 = 0 := by linear_combination a - c - h2
  exact ⟨c, (mul_eq_zero.mp h1).resolve_left hX, h2⟩

theorem swish_neg (β z : ℝ) : swish β z = z - swish (-β) z := by
  rw [swish, swish, neg_mul, Real.sigmoid_neg]; ring

theorem swish_global {β : ℝ} (hβ : β ≠ 0) (P0 P1 P2 : ℝ[X])
    (h : ∀ z, P0.eval z + P1.eval z * swish β z + P2.eval z * deriv (swish β) z = 0) :
    P0 = 0 ∧ P1 = 0 ∧ P2 = 0 := by
  rcases hβ.lt_or_gt with hn | hp
  · have e : swish β = fun z => z - swish (-β) z := funext (swish_neg β)
    have e' : swish β = id - swish (-β) := funext fun z => swish_neg β z
    have hd : ∀ z, deriv (swish β) z = 1 - deriv (swish (-β)) z := fun z => by
      have := ((hasDerivAt_id z).sub (hasDerivAt_swish (-β) z))
      rw [e', this.deriv, (hasDerivAt_swish (-β) z).deriv]
    obtain ⟨a, b, c⟩ := swish_global_pos (neg_pos.mpr hn) (P0 + X * P1 + P2) (-P1) (-P2)
      (fun z => by
        have hz := h z
        rw [hd, e] at hz
        simp only [eval_add, eval_mul, eval_neg, eval_X]
        linear_combination hz)
    have h1 : P1 = 0 := neg_eq_zero.mp b
    have h2 : P2 = 0 := neg_eq_zero.mp c
    refine ⟨?_, h1, h2⟩
    linear_combination a - X * h1 - h2
  · exact swish_global_pos hp P0 P1 P2 h

/-- `1, σ, σ'` are independent over the polynomials for Swish with `β ≠ 0`. -/
theorem indep3_swish {β : ℝ} (hβ : β ≠ 0) : Indep3 (swish β) :=
  indep3_of_global (analyticOnNhd_swish β) (swish_global hβ)

/-- `1, σ, σ'` are independent over the polynomials for SiLU. -/
theorem indep3_silu : Indep3 silu := indep3_swish one_ne_zero

/-! ### Softplus -/

/-- A polynomial `A` with `|A(z)| ≤ (|B(z)| + |C(z)|) e^z` for all `z` is zero (let `z → -∞`). -/
theorem poly_zero_of_le_exp (A B C' : ℝ[X])
    (h : ∀ z, |A.eval z| ≤ (|B.eval z| + |C'.eval z|) * Real.exp z) : A = 0 := by
  have tB := (tendsto_eval_mul_exp (B.comp (-X)) one_pos).abs
  have tC := (tendsto_eval_mul_exp (C'.comp (-X)) one_pos).abs
  simp only [abs_zero] at tB tC
  have t : Tendsto (fun t => (A.comp (-X)).eval t) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun t => ?_) (by simpa using tB.add tC)
    have := h (-t)
    simp only [eval_comp, eval_neg, eval_X, Real.norm_eq_abs]
    linarith
  have h0 := eq_zero_of_tendsto _ t
  refine Polynomial.funext fun z => ?_
  have := congrArg (eval (-z)) h0
  simpa [eval_comp] using this

theorem softplus_global (P0 P1 P2 : ℝ[X])
    (h : ∀ z, P0.eval z + P1.eval z * softplus z + P2.eval z * deriv softplus z = 0) :
    P0 = 0 ∧ P1 = 0 ∧ P2 = 0 := by
  -- `L = log(1 + u)`, `S = u / (1 + u)`, `u = e^z`
  have hS : ∀ z, 0 < Real.sigmoid z ∧ Real.sigmoid z ≤ Real.exp z := fun z => by
    refine ⟨Real.sigmoid_pos z, ?_⟩
    rw [sigmoid_eq_exp_div]
    have := Real.exp_pos z
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hL : ∀ z, Real.sigmoid z < softplus z ∧ softplus z ≤ Real.exp z := fun z => by
    have hu := Real.exp_pos z
    have h1 : 0 < 1 + Real.exp z := by positivity
    refine ⟨?_, ?_⟩
    · have := Real.log_lt_sub_one_of_pos (inv_pos.mpr h1) (by
        rw [Ne, inv_eq_one]; linarith)
      rw [Real.log_inv] at this
      rw [sigmoid_eq_exp_div, softplus]
      have e : Real.exp z / (1 + Real.exp z) = 1 - (1 + Real.exp z)⁻¹ := by
        field_simp; ring
      rw [e]; linarith
    · have := Real.log_le_sub_one_of_pos h1
      rw [softplus]; linarith
  have hz := fun z => (deriv_softplus z) ▸ h z
  -- `P₀ = 0`
  have h0 : P0 = 0 := poly_zero_of_le_exp P0 P1 P2 (fun z => by
    have e : P0.eval z = -(P1.eval z * softplus z + P2.eval z * Real.sigmoid z) := by
      linear_combination hz z
    rw [e, abs_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (Real.sigmoid_pos z),
      abs_of_pos ((Real.sigmoid_pos z).trans (hL z).1)]
    have := abs_nonneg (P1.eval z)
    have := abs_nonneg (P2.eval z)
    nlinarith [(hL z).2, (hS z).2])
  have hz' : ∀ z, P1.eval z * softplus z + P2.eval z * Real.sigmoid z = 0 := fun z => by
    have := hz z
    rw [h0, eval_zero] at this
    linear_combination this
  -- `P₁ + P₂ = 0`
  have h12 : P1 + P2 = 0 := poly_zero_of_le_exp (P1 + P2) P1 0 (fun z => by
    have hSz := Real.sigmoid_pos z
    have hu := Real.exp_pos z
    -- `0 ≤ L - S ≤ u S`
    have hLS : softplus z - Real.sigmoid z ≤ Real.exp z * Real.sigmoid z := by
      have e : Real.exp z * Real.sigmoid z + Real.sigmoid z = Real.exp z := by
        rw [sigmoid_eq_exp_div]; field_simp; ring
      linarith [(hL z).2]
    have hLS0 : 0 ≤ softplus z - Real.sigmoid z := by linarith [(hL z).1]
    have e : (P1 + P2).eval z * Real.sigmoid z
        = -(P1.eval z * (softplus z - Real.sigmoid z)) := by
      rw [eval_add]; linear_combination hz' z
    have key : |(P1 + P2).eval z| * Real.sigmoid z
        ≤ |P1.eval z| * Real.exp z * Real.sigmoid z := by
      rw [← abs_of_pos hSz, ← abs_mul, e, abs_neg, abs_mul, abs_of_pos hSz,
        abs_of_nonneg hLS0]
      have := abs_nonneg (P1.eval z)
      nlinarith
    rw [eval_zero, abs_zero, add_zero]
    exact le_of_mul_le_mul_right key hSz)
  -- `P₁ = 0`
  have h1 : P1 = 0 := Polynomial.funext fun z => by
    have e : P1.eval z * (softplus z - Real.sigmoid z) = 0 := by
      have := congrArg (eval z) h12
      rw [eval_add, eval_zero] at this
      linear_combination hz' z - Real.sigmoid z * this
    rw [eval_zero]
    exact (mul_eq_zero.mp e).resolve_right (by linarith [(hL z).1])
  refine ⟨h0, h1, ?_⟩
  linear_combination h12 - h1

/-- `1, σ, σ'` are independent over the polynomials for softplus. -/
theorem indep3_softplus : Indep3 softplus :=
  indep3_of_global analyticOnNhd_softplus softplus_global

end Dilation

end ConservationLaws
