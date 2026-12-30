/-
The class `R σ' = σ - q` of Section `an-dilation` of Appendix `sec:appendix-analytic`
(sections/appendix/c2-analytic.tex), reduced by `Dilation/RatRel.lean`: what remains is the
case of an algebraic `σ` (Sections `an-minimal`, `an-rad`); with an affine `R` and a polynomial `q` the activation is a
polynomial plus an exponential ("Small degrees"), which is a class of its own with biases
(Section `an-retained`) and remains open here without biases.
-/
import ConservationLaws.Dilation.RatRel
import ConservationLaws.Dilation.RatRelAffine
import ConservationLaws.Dilation.RatDerivClass
import Mathlib.Analysis.Analytic.Order

namespace ConservationLaws

namespace Dilation

open scoped Topology Classical
open Finset Polynomial Filter Module

/-- `σ` is transcendental over the polynomials: no nontrivial relation `∑ p_i σ^i = 0` near
`0` with polynomial coefficients. -/
def Transc (σ : ℝ → ℝ) : Prop :=
  ∀ (N : ℕ) (p : Fin (N + 1) → ℝ[X]),
    (∀ᶠ z in 𝓝 (0 : ℝ), ∑ i, (p i).eval z * σ z ^ (i : ℕ) = 0) → p = 0

/-- The relation `R σ' = σ - q` in polynomial form has an affine `R = -P₂/P₁`. -/
def AffineR (P : Fin 3 → ℝ[X]) : Prop := ∃ a b : ℝ, P 2 = (C a * X + C b) * P 1

/-- A relation near `0` holds on the line. -/
theorem rel3_global {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) {P : Fin 3 → ℝ[X]}
    (hrel : Rel3 σ P) :
    ∀ z, (P 2).eval z * deriv σ z + (P 1).eval z * σ z + (P 0).eval z = 0 := by
  have hF : AnalyticOnNhd ℝ
      (fun z => (P 2).eval z * deriv σ z + (P 1).eval z * σ z + (P 0).eval z) Set.univ := by
    have e := fun i => AnalyticOnNhd.eval_polynomial (𝕜 := ℝ) (P i)
    exact (((e 2).mul hσ.deriv).add ((e 1).mul hσ)).add (e 0)
  have h0 : (fun z => (P 2).eval z * deriv σ z + (P 1).eval z * σ z + (P 0).eval z)
      =ᶠ[𝓝 (0 : ℝ)] 0 := by
    filter_upwards [hrel] with z hz
    simp only [Fin.sum_univ_three, f3, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_one] at hz
    simp only [Pi.zero_apply]
    linarith
  have hall := hF.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ 0) h0
  exact fun z => hall (Set.mem_univ z)

/-- The data of `Dilation/RatRel.lean` from a relation near `0`. -/
theorem ratRelData_of {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) (htr : Transc σ)
    {P : Fin 3 → ℝ[X]} (hP1 : P 1 ≠ 0) (hrel : Rel3 σ P) (hna : ¬ AffineR P) :
    Nonempty (RatRelData σ) := by
  have hP2 : P 2 ≠ 0 := fun h => hna ⟨0, 0, by rw [h]; simp⟩
  exact ⟨⟨⟨P 0, P 1, P 2, rel3_global hσ hrel, hP1, hP2, htr⟩,
    fun a b h => hna ⟨a, b, h⟩⟩⟩

/-- The data of `Dilation/RatRelAffine.lean` from a relation near `0` with affine `R`, if
`(a z + b) σ' + σ` is not a polynomial. -/
theorem affRelData_of {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) (htr : Transc σ)
    {P : Fin 3 → ℝ[X]} (hP1 : P 1 ≠ 0) (hrel : Rel3 σ P) {a b : ℝ}
    (haff : P 2 = (C a * X + C b) * P 1) (hP2 : P 2 ≠ 0)
    (hq : ¬ ∃ p : ℝ[X], ∀ z, (a * z + b) * deriv σ z + σ z = p.eval z) :
    Nonempty (AffRelData σ) := by
  have hglob := rel3_global hσ hrel
  have hσc : Continuous σ := by
    have := hσ.continuousOn
    rwa [continuousOn_univ] at this
  have hσ'c : Continuous (deriv σ) := by
    have := hσ.deriv.continuousOn
    rwa [continuousOn_univ] at this
  have hfc : Continuous (fun z => (a * z + b) * deriv σ z + σ z) :=
    ((((continuous_const.mul continuous_id).add continuous_const).mul hσ'c).add hσc)
  have h : ∀ z, (P 1).eval z * ((a * z + b) * deriv σ z + σ z) = (-(P 0)).eval z := by
    intro z
    have h1 := hglob z
    rw [haff] at h1
    simp only [eval_mul, eval_add, eval_C, eval_X] at h1
    rw [eval_neg]
    linear_combination h1
  obtain ⟨a', b', x, y, hbez, ha', hf⟩ := ratio_normal hfc hP1 h
  have hdeg : 0 < a'.degree := by
    by_contra hcon
    have hC := eq_C_of_degree_le_zero (not_lt.mp hcon)
    apply hq
    refine ⟨C (a'.coeff 0)⁻¹ * b', fun z => ?_⟩
    have hae : a'.eval z = a'.coeff 0 := by
      conv_lhs => rw [hC]
      exact eval_C
    rw [hf z, hae, eval_mul, eval_C, div_eq_inv_mul]
  have hdeg' : 0 < (a'.map (algebraMap ℝ ℂ)).degree := by rwa [degree_map]
  obtain ⟨ζ, hζ⟩ := Complex.exists_root hdeg'
  have hζa : aeval ζ a' = 0 := by
    rw [aeval_def, eval₂_eq_eval_map]
    exact hζ
  have hζb : aeval ζ b' ≠ 0 := by
    intro hb
    have h1 := congrArg (aeval ζ) hbez
    simp only [map_add, map_mul, map_one, hζa, hb, zero_mul, add_zero] at h1
    exact zero_ne_one h1
  have hL : (C a * X + C b : ℝ[X]) ≠ 0 := by
    intro h0
    apply hP2
    rw [haff, h0, zero_mul]
  have ha'0 : a' ≠ 0 := fun h0 => ha' 0 (by rw [h0, eval_zero])
  refine ⟨⟨⟨-b', a', (C a * X + C b) * a', fun z => ?_, ha'0, mul_ne_zero hL ha'0, htr⟩,
    a, b, rfl, ha', ζ, hζa, ?_⟩⟩
  · have h1 := hf z
    have h2 := ha' z
    rw [eq_div_iff h2] at h1
    simp only [eval_mul, eval_add, eval_C, eval_X, eval_neg]
    linear_combination h1
  · rw [map_neg]
    exact neg_ne_zero.mpr hζb

/-! ### Affine `R` and polynomial `q` -/

/-- A polynomial solution of `b r' + r = p`. -/
theorem poly_particular (b : ℝ) : ∀ (n : ℕ) (p : ℝ[X]), p.natDegree ≤ n →
    ∃ r : ℝ[X], C b * derivative r + r = p := by
  intro n
  induction n with
  | zero =>
    intro p hp
    refine ⟨p, ?_⟩
    rw [eq_C_of_natDegree_le_zero hp]
    simp
  | succ n ih =>
    intro p hp
    obtain ⟨r1, hr1⟩ := ih (-(C b * derivative p)) (by
      rw [natDegree_neg]
      exact (natDegree_C_mul_le _ _).trans ((natDegree_derivative_le p).trans (by omega)))
    refine ⟨p + r1, ?_⟩
    rw [derivative_add, mul_add]
    linear_combination hr1

/-- **Constant `R`, polynomial `q`** ("Small degrees" of `an-dilation`): a solution of
`b σ' + σ = p` with `b ≠ 0` is a polynomial plus a multiple of an exponential. -/
theorem exp_form {σ : ℝ → ℝ} (hσd : Differentiable ℝ σ) {b : ℝ} (hb : b ≠ 0) (p : ℝ[X])
    (h : ∀ z, b * deriv σ z + σ z = p.eval z) :
    ∃ (r : ℝ[X]) (K : ℝ), σ = fun z => r.eval z + K * Real.exp (-b⁻¹ * z) := by
  obtain ⟨r, hr⟩ := poly_particular b p.natDegree p le_rfl
  have hw : ∀ z, HasDerivAt (fun z => (σ z - r.eval z) * Real.exp (b⁻¹ * z))
      ((deriv σ z - (derivative r).eval z) * Real.exp (b⁻¹ * z)
        + (σ z - r.eval z) * (Real.exp (b⁻¹ * z) * b⁻¹)) z := by
    intro z
    have h1 : HasDerivAt (fun z => σ z - r.eval z) (deriv σ z - (derivative r).eval z) z :=
      (hσd z).hasDerivAt.sub (r.hasDerivAt z)
    have h2 : HasDerivAt (fun z => Real.exp (b⁻¹ * z)) (Real.exp (b⁻¹ * z) * b⁻¹) z := by
      have := ((hasDerivAt_id z).const_mul b⁻¹).exp
      simpa using this
    exact h1.mul h2
  have hw0 : ∀ z, deriv (fun z => (σ z - r.eval z) * Real.exp (b⁻¹ * z)) z = 0 := by
    intro z
    rw [(hw z).deriv]
    have h1 := h z
    have h2 := congrArg (eval z) hr
    simp only [eval_add, eval_mul, eval_C] at h2
    have h3 : (deriv σ z - (derivative r).eval z) + (σ z - r.eval z) * b⁻¹ = 0 := by
      field_simp
      linarith
    linear_combination Real.exp (b⁻¹ * z) * h3
  have hconst := is_const_of_deriv_eq_zero (fun z => (hw z).differentiableAt) hw0
  refine ⟨r, (σ 0 - r.eval 0) * Real.exp (b⁻¹ * 0), funext fun z => ?_⟩
  have h1 : (σ z - r.eval z) * Real.exp (b⁻¹ * z)
      = (σ 0 - r.eval 0) * Real.exp (b⁻¹ * 0) := hconst z 0
  have h2 : Real.exp (b⁻¹ * z) * Real.exp (-b⁻¹ * z) = 1 := by
    rw [← Real.exp_add]
    simp
  linear_combination (-(σ z - r.eval z)) * h2 + Real.exp (-b⁻¹ * z) * h1

theorem isPoly_of_iterate_deriv_eq_zero : ∀ (M : ℕ) {σ : ℝ → ℝ},
    AnalyticOnNhd ℝ σ Set.univ → (∀ z, deriv^[M] σ z = 0) → AnalyticStatement.IsPoly σ := by
  intro M
  induction M with
  | zero =>
    intro σ _ h
    exact ⟨0, funext fun z => by simpa using h z⟩
  | succ M ih =>
    intro σ hσ h
    obtain ⟨q, hq⟩ := ih hσ.deriv (fun z => by
      have := h z
      rwa [Function.iterate_succ_apply] at this)
    obtain ⟨Q, hQ⟩ := exists_antideriv q
    have hd : Differentiable ℝ σ := fun z => (hσ z (Set.mem_univ _)).differentiableAt
    have hconst := is_const_of_deriv_eq_zero (f := fun z => σ z - Q.eval z)
      (fun z => (hd z).sub Q.differentiableAt) (fun z => by
        have h1 : HasDerivAt (fun z => σ z - Q.eval z) (deriv σ z - (derivative Q).eval z) z :=
          (hd z).hasDerivAt.sub (Q.hasDerivAt z)
        rw [h1.deriv, hQ, hq]
        simp)
    refine ⟨Q + C (σ 0 - Q.eval 0), funext fun z => ?_⟩
    have := hconst z 0
    simp only [eval_add, eval_C]
    linarith

/-- **Nonconstant affine `R`, polynomial `q`** ("Small degrees" of `an-dilation`: "Taylor
expansion at the real root of `R` makes `σ` polynomial"): an analytic solution of
`(a z + b) σ' + σ = p` with `a ≠ 0` is a polynomial. -/
theorem isPoly_of_affine {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) {a b : ℝ} (ha : a ≠ 0)
    (p : ℝ[X]) (h : ∀ z, (a * z + b) * deriv σ z + σ z = p.eval z) :
    AnalyticStatement.IsPoly σ := by
  have hAn : ∀ n, AnalyticOnNhd ℝ (deriv^[n] σ) Set.univ := fun n => hσ.iterated_deriv n
  have hD : ∀ n z, HasDerivAt (deriv^[n] σ) (deriv^[n + 1] σ z) z := by
    intro n z
    rw [Function.iterate_succ_apply']
    exact ((hAn n) z (Set.mem_univ _)).differentiableAt.hasDerivAt
  have hI : ∀ (n : ℕ) (z : ℝ), (a * z + b) * deriv^[n + 1] σ z + (a * n + 1) * deriv^[n] σ z
      = ((derivative^[n]) p).eval z := by
    intro n
    induction n with
    | zero =>
      intro z
      simpa using h z
    | succ n ih =>
      intro z
      have hL : HasDerivAt
          (fun z => (a * z + b) * deriv^[n + 1] σ z + (a * n + 1) * deriv^[n] σ z)
          (a * deriv^[n + 1] σ z + (a * z + b) * deriv^[n + 1 + 1] σ z
            + (a * n + 1) * deriv^[n + 1] σ z) z := by
        have h1 : HasDerivAt (fun z : ℝ => a * z + b) a z := by
          simpa using ((hasDerivAt_id z).const_mul a).add_const b
        exact (h1.mul (hD (n + 1) z)).add ((hD n z).const_mul _)
      have hR : HasDerivAt (fun z => ((derivative^[n]) p).eval z)
          (((derivative^[n + 1]) p).eval z) z := by
        rw [Function.iterate_succ_apply']
        exact Polynomial.hasDerivAt _ z
      have e : (fun z => (a * z + b) * deriv^[n + 1] σ z + (a * n + 1) * deriv^[n] σ z)
          = fun z => ((derivative^[n]) p).eval z := funext ih
      rw [e] at hL
      have := hL.unique hR
      push_cast
      linear_combination this
  have hz0 : a * (-b / a) + b = 0 := by
    field_simp
    ring
  obtain ⟨M, hM1, hM2⟩ : ∃ M : ℕ, p.natDegree < M ∧ ∀ n ≥ M, a * (n : ℝ) + 1 ≠ 0 := by
    obtain ⟨K, hK⟩ := exists_nat_gt |a⁻¹|
    refine ⟨max (p.natDegree + 1) K, lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _),
      fun n hn h0 => ?_⟩
    have h5 : a * n = -1 := by linarith
    have h1 : (n : ℝ) = -a⁻¹ := by
      calc (n : ℝ) = a⁻¹ * (a * n) := by field_simp
        _ = -a⁻¹ := by rw [h5]; ring
    have h2 : (K : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
    have h3 : -a⁻¹ ≤ |a⁻¹| := neg_le_abs _
    linarith
  have hzero : ∀ n ≥ M, deriv^[n] σ (-b / a) = 0 := by
    intro n hn
    have h1 := hI n (-b / a)
    rw [hz0, zero_mul, zero_add,
      Polynomial.iterate_derivative_eq_zero (lt_of_lt_of_le hM1 hn), eval_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left (hM2 n hn)
  have hg0 : ∀ᶠ z in 𝓝 (-b / a), deriv^[M] σ z = 0 := by
    have hA := (hAn M) (-b / a) (Set.mem_univ _)
    refine analyticOrderAt_eq_top.mp (ENat.eq_top_iff_forall_ge.mpr fun n => ?_)
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hA]
    intro i _
    rw [iteratedDeriv_eq_iterate, ← Function.iterate_add_apply]
    exact hzero (i + M) (by omega)
  have hall := (hAn M).eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ (-b / a)) hg0
  exact isPoly_of_iterate_deriv_eq_zero M hσ (fun z => hall (Set.mem_univ z))

end Dilation

namespace AnalyticStatement

open _root_.ConservationLaws.Dilation Polynomial

/-- **Full Lie rank for a transcendental `σ` with a relation `P₀ + P₁ σ + P₂ σ' = 0`,
`P₁ ≠ 0`, in which `R = -P₂/P₁` is not affine** (Section `an-dilation`, equations (2), (3)),
with and without biases. -/
theorem fullRankScalar_of_rel3 {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ)
    (htr : Transc σ) {P : Fin 3 → ℝ[X]} (hP1 : P 1 ≠ 0) (hrel : Rel3 σ P) (hna : ¬ AffineR P)
    (wb : Prop) : FullRankScalar wb σ := by
  obtain ⟨A⟩ := ratRelData_of hσ htr hP1 hrel hna
  exact fullRankScalar_of_ratRelData hσ A wb

/-- **Full Lie rank for a transcendental `σ` with a relation `P₀ + P₁ σ + P₂ σ' = 0`,
`P₁ ≠ 0`, `P₂ = (a z + b) P₁ ≠ 0`, when `(a z + b) σ' + σ` is not a polynomial** (Section
`an-dilation`, equation (3)), with and without biases. -/
theorem fullRankScalar_of_rel3_aff {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ)
    (htr : Transc σ) {P : Fin 3 → ℝ[X]} (hP1 : P 1 ≠ 0) (hrel : Rel3 σ P) {a b : ℝ}
    (haff : P 2 = (C a * X + C b) * P 1) (hP2 : P 2 ≠ 0)
    (hq : ¬ ∃ p : ℝ[X], ∀ z, (a * z + b) * deriv σ z + σ z = p.eval z) (wb : Prop) :
    FullRankScalar wb σ := by
  obtain ⟨A⟩ := affRelData_of hσ htr hP1 hrel haff hP2 hq
  exact fullRankScalar_of_affRelData hσ A wb

/-- A transcendental analytic `σ` which is not rational and has a relation
`P₀ + P₁ σ + P₂ σ' = 0`, `P₁ ≠ 0`, has full Lie rank (with and without biases), or it is a
polynomial plus a multiple of an exponential. -/
theorem fullRankScalar_or_exp {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ)
    (hnr : ¬ IsRat σ) (htr : Transc σ) {P : Fin 3 → ℝ[X]} (hP1 : P 1 ≠ 0) (hrel : Rel3 σ P)
    (wb : Prop) :
    FullRankScalar wb σ ∨ ∃ (r : ℝ[X]) (K μ : ℝ), K ≠ 0 ∧ μ ≠ 0 ∧
      σ = fun z => r.eval z + K * Real.exp (μ * z) := by
  by_cases haff : AffineR P
  swap
  · exact Or.inl (fullRankScalar_of_rel3 hσ htr hP1 hrel haff wb)
  obtain ⟨a, b, hab⟩ := haff
  have hσc : Continuous σ := by
    have := hσ.continuousOn
    rwa [continuousOn_univ] at this
  have hσd : Differentiable ℝ σ := fun z => (hσ z (Set.mem_univ _)).differentiableAt
  have hglob := rel3_global hσ hrel
  have hP2 : P 2 ≠ 0 := by
    intro h2
    apply hnr
    refine isRat_of_mul_eq hσc hP1 (B := -(P 0)) fun z => ?_
    have h1 := hglob z
    rw [h2, eval_zero, zero_mul, zero_add] at h1
    rw [eval_neg]
    linarith
  by_cases hq : ∃ p : ℝ[X], ∀ z, (a * z + b) * deriv σ z + σ z = p.eval z
  swap
  · exact Or.inl (fullRankScalar_of_rel3_aff hσ htr hP1 hrel hab hP2 hq wb)
  obtain ⟨p, hp⟩ := hq
  by_cases ha : a = 0
  · have hb : b ≠ 0 := by
      intro hb
      apply hP2
      rw [hab, ha, hb]
      simp
    obtain ⟨r, K, hrK⟩ := exp_form hσd hb p (fun z => by
      have := hp z
      rw [ha, zero_mul, zero_add] at this
      exact this)
    refine Or.inr ⟨r, K, -b⁻¹, ?_, neg_ne_zero.mpr (inv_ne_zero hb), hrK⟩
    intro hK
    apply hnr
    refine IsPoly.isRat ⟨r, ?_⟩
    rw [hrK, hK]
    simp
  · exact absurd (isPoly_of_affine hσ ha p hp).isRat hnr

/-- What is left of `ratRelBiased`: `σ` algebraic over the polynomials (Section `an-minimal`).
Statement only. -/
def algRemBiased : Prop :=
  ∀ σ : ℝ → ℝ, AnalyticOnNhd ℝ σ Set.univ → ¬ IsRat σ → ¬ IsPolyExp σ →
    (¬ ∃ p q r : ℝ, PropertyH σ p q r) → RatRel σ → ¬ Transc σ → FullRankScalar True σ

/-- What is left of `ratRelUnbiased`: `σ` algebraic over the polynomials (Sections
`an-minimal`, `an-rad`), or a polynomial plus a multiple of an exponential. Statement only. -/
def algRemUnbiased : Prop :=
  ∀ σ : ℝ → ℝ, AnalyticOnNhd ℝ σ Set.univ → ¬ IsRat σ → RatRel σ →
    (¬ Transc σ ∨ ∃ (r : ℝ[X]) (K μ : ℝ), K ≠ 0 ∧ μ ≠ 0 ∧
      σ = fun z => r.eval z + K * Real.exp (μ * z)) → FullRankScalar False σ

/-- **The class `R σ' = σ - q` with biases**, given the case of an algebraic `σ`. -/
theorem ratRelBiased_of_alg (h : algRemBiased) : ratRelBiased := by
  rintro σ hσ h1 h2 h3 ⟨P, hP1, hrel⟩
  by_cases htr : Transc σ
  swap
  · exact h σ hσ h1 h2 h3 ⟨P, hP1, hrel⟩ htr
  rcases fullRankScalar_or_exp hσ h1 htr hP1 hrel True with hfull | ⟨r, K, μ, hK, hμ, hrK⟩
  · exact hfull
  · exfalso
    by_cases hr : r = 0
    · apply h3
      have h0 : σ ≠ 0 := by
        intro h0
        apply h1
        exact IsPoly.isRat ⟨0, by rw [h0]; funext z; simp⟩
      refine (analytic_propertyH_iff hσ h0).mpr (Or.inr ⟨K, μ, hK, hμ, ?_⟩)
      rw [hrK, hr]
      simp
    · exact h2 ⟨r, K, μ, hr, hK, hμ, hrK⟩

/-- **The class `R σ' = σ - q` without biases**, given the case of an algebraic `σ` and the
case of a polynomial plus an exponential. -/
theorem ratRelUnbiased_of_alg (h : algRemUnbiased) : ratRelUnbiased := by
  rintro σ hσ h1 ⟨P, hP1, hrel⟩
  by_cases htr : Transc σ
  swap
  · exact h σ hσ h1 ⟨P, hP1, hrel⟩ (Or.inl htr)
  rcases fullRankScalar_or_exp hσ h1 htr hP1 hrel False with hfull | hexp
  · exact hfull
  · exact h σ hσ h1 ⟨P, hP1, hrel⟩ (Or.inr hexp)

/-- **Theorem `an-main` with biases**, given the three class statements for polynomial,
rational and polynomial-plus-exponential activations and the case of an algebraic `σ` with
`1, σ, σ'` dependent. -/
theorem withBiases_of_alg (h1 : polyBiased) (h2 : ratBiased) (h3 : polyExpBiased)
    (h4 : algRemBiased) : withBiases :=
  withBiases_of_four h1 h2 h3 (ratRelBiased_of_alg h4)

/-- **Theorem `an-main` without biases**, given the three class statements for polynomial and
rational activations and the remaining case of the relation `R σ' = σ - q`. -/
theorem withoutBiases_of_alg (h1 : polyTwoPowers) (h2 : onePower) (h3 : ratUnbiased)
    (h4 : algRemUnbiased) : withoutBiases :=
  withoutBiases_of_four h1 h2 h3 (ratRelUnbiased_of_alg h4)

end AnalyticStatement

end ConservationLaws
