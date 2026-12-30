/-
Copyright 2026 Alexandru Craciun.
Released under the Apache License 2.0, see the file LICENSE.
-/
import ConservationLaws.Poly.SWitness
import ConservationLaws.Poly.OnePowerTwo
import ConservationLaws.Poly.TwoPowersTwo
import ConservationLaws.Poly.BiasedPowerTwo

/-!
# Polynomial activations at depth two (one hidden layer)

The class statements `onePower`, `polyTwoPowersFlat` and `polyShiftedPowerBiased` restricted to
networks with one hidden layer (`h = 2` in the convention of `FullRankScalar`), from Theorems
C-2, B2-2 and A2-2. Combined with P1 and P2: **every polynomial activation without property (H)
has full Lie rank at some parameter of every network `(d_0, d_1, d_2)` with one hidden layer,
with biases (`polyBiased_two`) and without biases (`polyUnbiased_two`).**
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace ConservationLaws

namespace AnalyticStatement

open Set Module Polynomial
open scoped Classical

/-- Full Lie rank at some parameter for every scalar architecture `(1, d_1, 1)` (one hidden
layer): the case `h = 2` of `FullRankScalar`. -/
def FullRankTwo (wb : Prop) (σ : ℝ → ℝ) : Prop :=
  ∀ d : Fin (2 + 1) → ℕ, (∀ ℓ, 0 < d ℓ) → d 0 = 1 → d (Fin.last 2) = 1 →
    ∃ θ : (layered d wb).Param,
      ((layered d wb).family σ ∅).lieRank θ = finrank ℝ (layered d wb).Param

theorem FullRankScalar.two {wb : Prop} {σ : ℝ → ℝ} (h : FullRankScalar wb σ) :
    FullRankTwo wb σ :=
  fun d => h 2 d le_rfl

/-- **Theorem C-2** (`onePower` at depth two). -/
theorem onePower_two (a c : ℝ) (n : ℕ) (ha : a ≠ 0) (hc : c ≠ 0) (hn : 2 ≤ n) :
    FullRankTwo False fun z => a * z ^ n + c :=
  fun d hd hd0 hdl => PolyOnePowerTwo.onePower_depthTwo a c n ha hc hn d hd hd0 hdl

/-- **Theorem B2-2** (`polyTwoPowersFlat` at depth two). -/
theorem twoPowersFlat_two (P : ℝ[X]) (hP : TwoPowers P) (h0 : (derivative P).eval 0 = 0) :
    FullRankTwo False fun z => P.eval z := by
  obtain ⟨i, j, hi, hij, hci, hcj⟩ := hP
  have h1 : P.coeff 1 = 0 := by
    have := coeff_derivative P 0
    rw [← coeff_zero_eq_eval_zero] at h0
    rw [h0] at this
    simpa using this.symm
  have hi2 : 2 ≤ i := by
    by_contra hlt
    obtain rfl : i = 1 := by omega
    exact hci h1
  exact fun d hd hd0 hdl => PolyTwoPowersTwo.twoPowers_depthTwo P hi2 hij hci hcj d hd hd0 hdl

/-- **Theorem A2-2** (`polyShiftedPowerBiased` at depth two). -/
theorem shiftedPower_two (a z₀ c : ℝ) (n : ℕ) (ha : a ≠ 0) (hc : c ≠ 0) (hn : 2 ≤ n) :
    FullRankTwo True fun z => a * (z - z₀) ^ n + c :=
  fun d hd hd0 hdl =>
    PolyBiasedTwo.shiftedPower_depthTwo trivial a z₀ c n ha hc hn d hd hd0 hdl

/-- **Polynomial activations with biases, one hidden layer**: every nonconstant polynomial
activation without property (H) has full Lie rank at some parameter of every scalar network
`(1, d_1, 1)` with biases (P1 and Theorem A2-2). -/
theorem polyBiased_two (P : ℝ[X]) (hc : ¬ ∃ c : ℝ, (fun z => P.eval z) = fun _ => c)
    (hH : ¬ ∃ p q r : ℝ, PropertyH (fun z => P.eval z) p q r) :
    FullRankTwo True fun z => P.eval z := by
  have hσa : AnalyticOnNhd ℝ (fun z => P.eval z) univ := PolyNet.analyticOnNhd_poly P
  have h0 : (fun z : ℝ => P.eval z) ≠ 0 := fun e => hc ⟨0, e⟩
  have hHc : ∀ (c z₀ : ℝ) (n : ℕ), c ≠ 0 → n ≠ 0 →
      (fun z => P.eval z) ≠ fun z => c * (z - z₀) ^ n := fun c z₀ n hc0 hn e =>
    hH ((analytic_propertyH_iff hσa h0).mpr (Or.inl ⟨c, z₀, n, hc0, hn, e⟩))
  by_cases hn : 2 ≤ P.natDegree
  · have hP0 : P ≠ 0 := fun e => by simp [e] at hn
    have hlc : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP0
    by_cases hs : ∃ z₀, P = C P.leadingCoeff * (X - C z₀) ^ P.natDegree + C (P.eval z₀)
    · obtain ⟨z₀, hz⟩ := hs
      have hfun : (fun z => P.eval z)
          = fun z => P.leadingCoeff * (z - z₀) ^ P.natDegree + P.eval z₀ := by
        funext z
        conv_lhs => rw [hz]
        simp
      by_cases hc0 : P.eval z₀ = 0
      · exfalso
        refine hHc P.leadingCoeff z₀ P.natDegree hlc (by omega) ?_
        rw [hfun, hc0]
        simp
      · rw [hfun]
        exact shiftedPower_two _ _ _ _ hlc hc0 hn
    · simp only [not_exists] at hs
      exact (PolyMain.fullRankScalar_biased P hn hs).two
  · exfalso
    have h1 : P.natDegree ≤ 1 := by omega
    have hP := eq_X_add_C_of_natDegree_le_one h1
    by_cases ha : P.coeff 1 = 0
    · refine hc ⟨P.coeff 0, funext fun z => ?_⟩
      rw [hP, ha]; simp
    · refine hHc (P.coeff 1) (-(P.coeff 0 / P.coeff 1)) 1 ha one_ne_zero (funext fun z => ?_)
      conv_lhs => rw [hP]
      simp only [eval_add, eval_mul, eval_C, eval_X, pow_one]
      field_simp
      ring

/-- **Polynomial activations without biases, one hidden layer**: every polynomial activation
which is not affine and does not have property (H₀) has full Lie rank at some parameter of
every scalar network `(1, d_1, 1)` without biases (P2, Theorems B2-2 and C-2). -/
theorem polyUnbiased_two (P : ℝ[X])
    (hna : ¬ ∃ a b : ℝ, (fun z : ℝ => P.eval z) = fun z => a * z + b)
    (hH : ¬ ∃ p r : ℝ, PropertyH (fun z => P.eval z) p 0 r) :
    FullRankTwo False fun z => P.eval z := by
  rcases poly_cases P hna with h | ⟨n, hn, hcn, hPn⟩
  · by_cases h0 : (derivative P).eval 0 = 0
    · exact twoPowersFlat_two P h h0
    · obtain ⟨i, j, hi, hij, -, hj⟩ := h
      exact (polyNondegUnbiased_holds P (le_trans (by omega) (le_natDegree_of_ne_zero hj)) h0).two
  · have hc0 : P.coeff 0 ≠ 0 := by
      intro h0
      refine hH ⟨1, n, ?_⟩
      have hpow := propertyH_pow (P.coeff n) 0 (n := n) (by omega)
      have e : (fun z : ℝ => P.eval z) = fun z => P.coeff n * (z - 0) ^ n := by
        funext z
        have e := congrArg (Polynomial.eval z) hPn
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X] at e
        rw [e, h0]; ring
      rw [e]
      simpa using hpow
    have e : (fun z : ℝ => P.eval z) = fun z => P.coeff n * z ^ n + P.coeff 0 := by
      funext z
      have e := congrArg (Polynomial.eval z) hPn
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X] at e
      rw [e]; ring
    rw [e]
    exact onePower_two (P.coeff n) (P.coeff 0) n hcn hc0 hn

/-- From the scalar architectures `(1, d_1, 1)` to all architectures `(d_0, d_1, d_2)` with one
hidden layer (the reduction to scalar input and output, `layered.exists_fullRank_of_scalar`,
which works at fixed depth). -/
theorem exists_fullRank_two {wb : Prop} {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (h : FullRankTwo wb σ) (d : Fin (2 + 1) → ℕ) (hd : ∀ ℓ, 0 < d ℓ) :
    ∃ θ : (layered d wb).Param,
      ((layered d wb).family σ ∅).lieRank θ = finrank ℝ (layered d wb).Param := by
  obtain ⟨θ', hθ'⟩ := h (layered.sc d) (layered.sc_pos hd) (layered.sc_zero _) (layered.sc_last _)
  exact layered.exists_fullRank_of_scalar d hd (by norm_num) wb hσ θ' hθ'

/-- **Theorem `an-main` for polynomial activations with one hidden layer, with biases**: every
nonconstant polynomial activation without property (H) has full Lie rank at some parameter of
every network `(d_0, d_1, d_2)` with biases. -/
theorem polyBiased_two_all (P : ℝ[X]) (hc : ¬ ∃ c : ℝ, (fun z => P.eval z) = fun _ => c)
    (hH : ¬ ∃ p q r : ℝ, PropertyH (fun z => P.eval z) p q r)
    (d : Fin (2 + 1) → ℕ) (hd : ∀ ℓ, 0 < d ℓ) :
    ∃ θ : (layered d True).Param, ((layered d True).family (fun z => P.eval z) ∅).lieRank θ
      = finrank ℝ (layered d True).Param :=
  exists_fullRank_two (PolyNet.analyticOnNhd_poly P) (polyBiased_two P hc hH) d hd

/-- **Theorem `an-main` for polynomial activations with one hidden layer, without biases**:
every polynomial activation which is not affine and does not have property (H₀) has full Lie
rank at some parameter of every network `(d_0, d_1, d_2)` without biases. -/
theorem polyUnbiased_two_all (P : ℝ[X])
    (hna : ¬ ∃ a b : ℝ, (fun z : ℝ => P.eval z) = fun z => a * z + b)
    (hH : ¬ ∃ p r : ℝ, PropertyH (fun z => P.eval z) p 0 r)
    (d : Fin (2 + 1) → ℕ) (hd : ∀ ℓ, 0 < d ℓ) :
    ∃ θ : (layered d False).Param, ((layered d False).family (fun z => P.eval z) ∅).lieRank θ
      = finrank ℝ (layered d False).Param :=
  exists_fullRank_two (PolyNet.analyticOnNhd_poly P) (polyUnbiased_two P hna hH) d hd

end AnalyticStatement

end ConservationLaws
