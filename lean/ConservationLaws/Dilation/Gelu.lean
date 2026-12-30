/-
GELU `σ(z) = z Φ(z)`: `1, σ, σ'` are independent over the polynomials.

Paper: Corollary `app-s-cor:list` (`sections/appendix/c-no-laws.tex`) lists GELU `z Φ(z)`, `Φ`
the distribution function of the standard normal law, among the activations for which
`N(θ) = 0` for generic `θ`, on every directed acyclic graph, with or without biases, so that there
is no nonconstant conservation law on a connected open set.

As for Swish, softplus and Mish (`Dilation/KnownActivations.lean`, `Dilation/Mish.lean`) the
corollary follows from Theorem `app-thm:kernel` (a) once `1, σ, σ'` are known to be independent
over the polynomials, which is proved here. With
`φ = Φ' = c e`, `e(z) = e^{-z²/2}`, `c = 1/√(2π)`, `σ = zΦ`, `σ' = Φ + zφ`, a relation
`P₀ + P₁ σ + P₂ σ' = 0` reads `P₀ + A Φ + B e = 0` with `A = zP₁ + P₂`, `B = c z P₂`. If `A ≠ 0`,
eliminating `Φ` with the derivative (`e' = -z e`) gives
`(A P₀' - A' P₀) + (c A² + A B' - A' B - z A B) e = 0`, so `c A² + A B' - A' B - z A B = 0`
(polynomials against `e^{-z²/2}`, `poly_exp_sq_zero`): the rational function `R = B/(cA)` would
solve `R' = zR - 1`, which is impossible (`no_rat_mills`: in lowest terms `A` divides `A'`, so
`A` is a constant, and then the degrees in `B' + const = zB` do not match).
Hence `A = 0`, then `P₀ = B = 0`, and `P₁ = P₂ = 0`.

`Φ` is defined as `∫_{-∞}^z φ`, `φ(t) = e^{-t²/2}/√(2π)`; it is real-analytic because it
differs by a constant from the real part of a primitive of the entire function
`w ↦ e^{-w²/2}/√(2π)` (Morera, `Differentiable.isExactOn_univ`).

The vanishing of the kernel `N(θ)` on every graph is `Graph.kernel_eq_bot_generic_gelu`
(`Kernel/List.lean`). The route of the earlier version of the paper (Theorem `app-s-thm:deep`,
the Mills ratio, Lemma `app-s-lem:mills`) is not followed.
-/
import ConservationLaws.Dilation.Gaussian
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace ConservationLaws

namespace Dilation

open scoped Topology
open Polynomial Filter Real MeasureTheory

/-! ### The standard normal law -/

/-- The density of the standard normal law, `φ(z) = e^{-z²/2}/√(2π)`. -/
noncomputable def normPDF (z : ℝ) : ℝ := Real.exp (-(z ^ 2 / 2)) / Real.sqrt (2 * π)

/-- The distribution function of the standard normal law, `Φ(z) = ∫_{-∞}^z φ`. -/
noncomputable def normCDF (z : ℝ) : ℝ := ∫ t in Set.Iic z, normPDF t

/-- GELU, `z Φ(z)`. -/
noncomputable def gelu (z : ℝ) : ℝ := z * normCDF z

theorem normPDF_eq (z : ℝ) :
    normPDF z = (Real.sqrt (2 * π))⁻¹ * Real.exp (-(1 / 2 * z ^ 2)) := by
  rw [normPDF, div_eq_inv_mul]
  ring_nf

theorem continuous_normPDF : Continuous normPDF := by
  unfold normPDF
  fun_prop

theorem integrable_normPDF : Integrable normPDF := by
  have h := (integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).const_mul
    (Real.sqrt (2 * π))⁻¹
  have e : normPDF = fun x => (Real.sqrt (2 * π))⁻¹ * Real.exp (-(1 / 2) * x ^ 2) := by
    funext x
    rw [normPDF_eq]
    ring_nf
  rw [e]
  exact h

theorem normCDF_eq (z : ℝ) : normCDF z = normCDF 0 + ∫ t in (0 : ℝ)..z, normPDF t := by
  rw [normCDF, normCDF, ← intervalIntegral.integral_Iic_sub_Iic
    integrable_normPDF.integrableOn integrable_normPDF.integrableOn]
  ring

theorem hasDerivAt_normCDF (z : ℝ) : HasDerivAt normCDF (normPDF z) z := by
  have h := ((continuous_normPDF.integral_hasStrictDerivAt 0 z).hasDerivAt).const_add
    (normCDF 0)
  have e : normCDF = fun u => normCDF 0 + ∫ t in (0 : ℝ)..u, normPDF t := funext normCDF_eq
  rw [e]
  exact h

/-- `Φ` is real-analytic: up to a constant, it is the real part of a primitive of the entire
function `e^{-w²/2}/√(2π)`. -/
theorem analyticOnNhd_normCDF : AnalyticOnNhd ℝ normCDF Set.univ := by
  set f : ℂ → ℂ := fun w => Complex.exp (-(w ^ 2 / 2)) / (Real.sqrt (2 * π) : ℂ) with hf_def
  have hf : Differentiable ℂ f := by
    rw [hf_def]
    fun_prop
  obtain ⟨G, hG⟩ := hf.isExactOn_univ
  have hGd : Differentiable ℂ G := fun w => (hG w (Set.mem_univ _)).differentiableAt
  have hfr : ∀ x : ℝ, (f x).re = normPDF x := by
    intro x
    have e : f x = ((normPDF x : ℝ) : ℂ) := by
      rw [hf_def, normPDF]
      push_cast
      rfl
    rw [e, Complex.ofReal_re]
  have hgder : ∀ x : ℝ, HasDerivAt (fun x : ℝ => (G x).re) (normPDF x) x := by
    intro x
    have := (hG x (Set.mem_univ _)).real_of_complex
    rwa [hfr] at this
  have hgan : AnalyticOnNhd ℝ (fun x : ℝ => (G x).re) Set.univ := by
    intro x _
    have h1 : AnalyticAt ℝ (fun x : ℝ => G x) x :=
      (hGd.analyticAt (x : ℂ)).restrictScalars.comp (Complex.ofRealCLM.analyticAt x)
    exact Complex.reCLM.analyticAt _ |>.comp h1
  have hc := is_const_of_deriv_eq_zero (f := fun x => normCDF x - (G x).re)
    (fun x => ((hasDerivAt_normCDF x).sub (hgder x)).differentiableAt)
    (fun x => ((hasDerivAt_normCDF x).sub (hgder x)).deriv.trans (sub_self _))
  have e : normCDF = fun x : ℝ => (G (x : ℂ)).re + (normCDF 0 - (G ((0 : ℝ) : ℂ)).re) := by
    funext x
    have := hc x 0
    linarith
  rw [e]
  exact fun x _ => (hgan x (Set.mem_univ _)).add analyticAt_const

theorem analyticOnNhd_gelu : AnalyticOnNhd ℝ gelu Set.univ := fun z _ =>
  analyticAt_id.mul (analyticOnNhd_normCDF z (Set.mem_univ _))

theorem hasDerivAt_gelu (z : ℝ) : HasDerivAt gelu (normCDF z + z * normPDF z) z := by
  have h : HasDerivAt (fun y => y * normCDF y) (1 * normCDF z + z * normPDF z) z :=
    (hasDerivAt_id' z).mul (hasDerivAt_normCDF z)
  rw [one_mul] at h
  exact h

theorem deriv_gelu (z : ℝ) : deriv gelu z = normCDF z + z * normPDF z :=
  (hasDerivAt_gelu z).deriv

/-! ### No rational solution of `R' = zR - 1` -/

/-- **No rational solution of `R' = c⁻¹(zR - 1)`, `c ≠ 0`**, in polynomial form: for `R = B/A`
the equation is `c A² + A B' - A' B - z A B = 0`. (`c = 1`: the Mills ratio is not rational.) -/
theorem no_rat_mills {c : ℝ} (hc : c ≠ 0) {A B : ℝ[X]} (hA : A ≠ 0) :
    C c * A * A + A * derivative B - derivative A * B - X * A * B ≠ 0 := by
  intro h
  set g := GCDMonoid.gcd A B with hg
  have hg0 : g ≠ 0 := gcd_ne_zero_of_left hA
  obtain ⟨A1, hA1⟩ := GCDMonoid.gcd_dvd_left A B
  obtain ⟨B1, hB1⟩ := GCDMonoid.gcd_dvd_right A B
  rw [← hg] at hA1 hB1
  have hcop : IsCoprime A1 B1 := by
    have h1 := isCoprime_div_gcd_div_gcd_of_gcd_ne_zero (p := A) (q := B) hg0
    rw [← hg] at h1
    have e1 : A / g = A1 := by
      conv_lhs => rw [hA1]
      exact mul_div_cancel_left₀ _ hg0
    have e2 : B / g = B1 := by
      conv_lhs => rw [hB1]
      exact mul_div_cancel_left₀ _ hg0
    rwa [e1, e2] at h1
  have hA10 : A1 ≠ 0 := by
    rintro rfl
    exact hA (by rw [hA1, mul_zero])
  have h1 : g * g * (C c * A1 * A1 + A1 * derivative B1 - derivative A1 * B1 - X * A1 * B1)
      = 0 := by
    rw [hA1, hB1] at h
    rw [derivative_mul, derivative_mul] at h
    linear_combination h
  have h2 : C c * A1 * A1 + A1 * derivative B1 - derivative A1 * B1 - X * A1 * B1 = 0 :=
    (mul_eq_zero.mp h1).resolve_left (mul_ne_zero hg0 hg0)
  have hdvd : A1 ∣ derivative A1 * B1 :=
    ⟨C c * A1 + derivative B1 - X * B1, by linear_combination -h2⟩
  have hd0 : derivative A1 = 0 := dvd_derivative_iff.mp (hcop.dvd_of_dvd_mul_right hdvd)
  have hAc := eq_C_of_derivative_eq_zero hd0
  set a := A1.coeff 0
  have ha : a ≠ 0 := by
    intro ha
    apply hA10
    rw [hAc, ha, C_0]
  rw [hd0, hAc] at h2
  have h3 : C a * (C (c * a) + derivative B1 - X * B1) = 0 := by
    rw [C_mul]
    linear_combination h2
  have h4 : C (c * a) + derivative B1 = X * B1 := by
    have := (mul_eq_zero.mp h3).resolve_left (C_ne_zero.mpr ha)
    linear_combination this
  by_cases hB : B1 = 0
  · rw [hB, derivative_zero, mul_zero, add_zero, C_eq_zero] at h4
    exact mul_ne_zero hc ha h4
  · have hdeg := congrArg natDegree h4
    rw [natDegree_X_mul hB] at hdeg
    have hle : natDegree (C (c * a) + derivative B1) ≤ natDegree B1 := by
      refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · rw [natDegree_C]
        exact Nat.zero_le _
      · exact natDegree_derivative_le B1 |>.trans (Nat.sub_le _ _)
    omega

/-! ### Independence -/

/-- Polynomials against `e^{-z²/2}`: `U + V e^{-z²/2} = 0` on the line forces `U = V = 0`. -/
theorem poly_exp_sq_zero (U V : ℝ[X])
    (h : ∀ z, U.eval z + V.eval z * Real.exp (-(1 / 2 * z ^ 2)) = 0) : U = 0 ∧ V = 0 := by
  have hU : U = 0 := by
    apply eq_zero_of_tendsto
    have t := (tendsto_eval_mul_exp_sq V (by norm_num : (0 : ℝ) < 1 / 2)).neg
    rw [neg_zero] at t
    exact t.congr fun z => by linarith [h z]
  refine ⟨hU, Polynomial.funext fun z => ?_⟩
  have h1 := h z
  rw [hU, eval_zero, zero_add] at h1
  simpa using (mul_eq_zero.mp h1).resolve_right (Real.exp_pos _).ne'

theorem gelu_global (P0 P1 P2 : ℝ[X])
    (h : ∀ z, P0.eval z + P1.eval z * gelu z + P2.eval z * deriv gelu z = 0) :
    P0 = 0 ∧ P1 = 0 ∧ P2 = 0 := by
  set c := (Real.sqrt (2 * π))⁻¹ with hc_def
  have hc : c ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr (by positivity))
  set e : ℝ → ℝ := fun z => Real.exp (-(1 / 2 * z ^ 2)) with he_def
  set A : ℝ[X] := X * P1 + P2
  set B : ℝ[X] := C c * (X * P2)
  have hrel : ∀ z, P0.eval z + A.eval z * normCDF z + B.eval z * e z = 0 := by
    intro z
    have hz := h z
    rw [deriv_gelu, gelu, normPDF_eq] at hz
    simp only [A, B, e, eval_add, eval_mul, eval_X, eval_C]
    linear_combination hz
  have hA : A = 0 := by
    by_contra hA
    have he : ∀ z, HasDerivAt e (-z * e z) z := by
      intro z
      have h0 : HasDerivAt (fun y : ℝ => -(1 / 2 * y ^ 2)) (-z) z := by
        have := ((hasDerivAt_pow 2 z).const_mul (1 / 2 : ℝ)).neg
        convert this using 1
        push_cast
        ring
      have := h0.exp
      rw [he_def]
      convert this using 1
      ring
    have hF : ∀ z, HasDerivAt (fun z => P0.eval z + A.eval z * normCDF z + B.eval z * e z)
        ((derivative P0).eval z + ((derivative A).eval z * normCDF z
          + A.eval z * (c * e z)) + ((derivative B).eval z * e z + B.eval z * (-z * e z))) z := by
      intro z
      have hΦ := hasDerivAt_normCDF z
      rw [normPDF_eq] at hΦ
      exact ((P0.hasDerivAt z).add ((A.hasDerivAt z).mul hΦ)).add ((B.hasDerivAt z).mul (he z))
    have hF0 : (fun z => P0.eval z + A.eval z * normCDF z + B.eval z * e z) = fun _ => 0 :=
      funext hrel
    have hd : ∀ z, (derivative P0).eval z + ((derivative A).eval z * normCDF z
          + A.eval z * (c * e z)) + ((derivative B).eval z * e z + B.eval z * (-z * e z)) = 0 := by
      intro z
      have := hF z
      rw [hF0] at this
      exact this.unique (hasDerivAt_const z 0)
    obtain ⟨-, hV⟩ := poly_exp_sq_zero (A * derivative P0 - derivative A * P0)
      (C c * A * A + A * derivative B - derivative A * B - X * A * B) (fun z => by
        have h1 := hrel z
        have h2 := hd z
        simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X]
        linear_combination A.eval z * h2 - (derivative A).eval z * h1)
    exact no_rat_mills hc hA hV
  have hrel0 : ∀ z, P0.eval z + B.eval z * e z = 0 := fun z => by
    have := hrel z
    rw [hA, eval_zero, zero_mul, add_zero] at this
    exact this
  obtain ⟨h0, hB⟩ := poly_exp_sq_zero P0 B hrel0
  have hX : (X : ℝ[X]) ≠ 0 := X_ne_zero
  have h2 : P2 = 0 := by
    have : X * P2 = 0 := (mul_eq_zero.mp hB).resolve_left (C_ne_zero.mpr hc)
    exact (mul_eq_zero.mp this).resolve_left hX
  have h1 : P1 = 0 := by
    have : X * P1 = 0 := by
      have := hA
      simp only [A, h2, add_zero] at this
      exact this
    exact (mul_eq_zero.mp this).resolve_left hX
  exact ⟨h0, h1, h2⟩

/-- `1, σ, σ'` are independent over the polynomials for GELU. -/
theorem indep3_gelu : Indep3 gelu :=
  indep3_of_global analyticOnNhd_gelu gelu_global

end Dilation

end ConservationLaws
