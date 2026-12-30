/-
Section `an-rad` of Appendix `sec:appendix-analytic` (sections/appendix/c2-analytic.tex),
without biases, `q = 0`, `R` a Laurent polynomial: the moving poles in the residue one.

"In residue one we need `R(u_i)(S(u_i)^{± p/m} - a_i') ∈ V` for a scalar `a_i'`. At the
indicated moving pole `R` has only a simple zero. Thus `p/m ≤ 1` and `p = m` ..."

Here: let `k ≠ 1` be an exponent of `R` such that `σ^{k-1}` is a rational function. A solution
of (5) for the power `k` and one neuron gives `R(u)(σ^{k-1}(u) - c) ∈ V` with a scalar `c`.
Since `R` is a Laurent polynomial, `(R σ^{k-1})(u)` then lies in a fixed finite-dimensional
space which does not depend on the scale and on `c`. If `R σ^{k-1}` is not a Laurent
polynomial, this fails at a generic scale.
-/
import ConservationLaws.Algebraic.RadU

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ConservationLaws

namespace Alg

open scoped Topology Classical
open Finset Polynomial Filter Module ConservationLaws.Dilation
  ConservationLaws.AnalyticStatement

/-- If every solution `(c, δ)` of (5) at a generic scale satisfies
`Nn(u) = Dd(u) (c N(u) - u^e δ)` (up to a factor `Q(u)`), and `Nn/Dd` is not a Laurent
polynomial, then (5) has no solution at a generic scale. -/
theorem pole_finish {σ : ℝ → ℝ} {k : ℤ} {Q Nn Dd N TN TD : ℝ[X]} {e : ℕ} (hQ : Q ≠ 0)
    (hDd : Dd ≠ 0) (hnl : ∀ (e' : ℕ) (M : ℝ[X]), X ^ e' * Nn ≠ M * Dd)
    (hcore : ∀ g : ℝ → ℝ, g ∈ An (Set.Icc (0 : ℝ) 1) →
      (¬ ∃ c : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, g x = c) →
      ∀ (V : Submodule ℝ (ℝ → ℝ)) [Module.Finite ℝ V], V ≤ An (Set.Icc (0 : ℝ) 1) →
      ∀ᶠ s in 𝓝[≠] (1 : ℝ), ∀ c : ℝ, ∀ δ ∈ V,
        (∀ x ∈ Set.Icc (0 : ℝ) 1,
          PowEq (σ (s * g x)) k (c * σ (s * g x) + deriv σ (s * g x) * δ x)) →
        ∀ x ∈ Set.Icc (0 : ℝ) 1, Q.eval (s * g x) * (Nn.eval (s * g x)
          - Dd.eval (s * g x) * (N.eval (s * g x) * c - (s * g x) ^ e * δ x)) = 0) :
    BaseP σ k TN TD := by
  obtain ⟨G, nn, dd, hG, hN, hD, hcop, hdd⟩ := lowest_terms Nn Dd hDd
  have hdnl : ∀ (κ : ℝ) (e' : ℕ), dd ≠ C κ * X ^ e' := by
    intro κ e' h
    have hκ : κ ≠ 0 := by
      rintro rfl
      exact hdd (by rw [h]; simp)
    have h1 : (C κ⁻¹ * C κ : ℝ[X]) = 1 := by rw [← C_mul, inv_mul_cancel₀ hκ, C_1]
    apply hnl e' (C κ⁻¹ * nn)
    rw [hN, hD, h]
    linear_combination (-(nn * G * X ^ e')) * h1
  intro g hg hgc V _ hV
  obtain ⟨D, hDdef⟩ : ∃ D : ℕ, D = e + N.natDegree := ⟨_, rfl⟩
  have hV' := powSpace_le_An hg (withOne_le hV) D
  have hfin : (BadS (powSpace g (V ⊔ Submodule.span ℝ {fun _ : ℝ => (1 : ℝ)}) D)
      nn dd g).Finite :=
    finite_bad_nonLaurent (mem_An.mp hg).continuousOn hgc hcop hdd hdnl
  have hne0 : ∀ᶠ s in 𝓝[≠] (1 : ℝ), s ≠ 0 :=
    (eventually_ne_nhds one_ne_zero).filter_mono nhdsWithin_le_nhds
  filter_upwards [hcore g hg hgc V hV, eventually_notMem_of_finite hfin 1, hne0]
    with s hs hsB hs0 c δ hδ hprem
  exfalso
  apply hsB
  have hδW : δ ∈ V ⊔ Submodule.span ℝ {fun _ : ℝ => (1 : ℝ)} := Submodule.mem_sup_left hδ
  have hw : (fun x => N.eval (s * g x) * (fun _ : ℝ => c) x
      - (X ^ e : ℝ[X]).eval (s * g x) * δ x)
      ∈ powSpace g (V ⊔ Submodule.span ℝ {fun _ : ℝ => (1 : ℝ)}) D :=
    Submodule.sub_mem _ (eval_scale_mem s N (by omega) (const_mem_withOne V c))
      (eval_scale_mem s (X ^ e) (by rw [natDegree_X_pow]; omega) hδW)
  refine ⟨hs0, _, hw, ?_⟩
  have hsg : (fun x => s * g x) ∈ An (Set.Icc (0 : ℝ) 1) :=
    mem_An.mpr (analyticOnNhd_const.mul (mem_An.mp hg))
  have hf : (fun x => nn.eval (s * g x) - dd.eval (s * g x)
      * (N.eval (s * g x) * (fun _ : ℝ => c) x - (X ^ e : ℝ[X]).eval (s * g x) * δ x))
      ∈ An (Set.Icc (0 : ℝ) 1) :=
    mem_An.mpr ((mem_An.mp (eval_comp_mem_An nn hsg)).sub
      ((mem_An.mp (eval_comp_mem_An dd hsg)).mul (mem_An.mp (hV' hw))))
  have hz := cancel_An hf (g := fun x => (Q * G).eval (s * g x))
    (mem_An.mp (eval_comp_mem_An (Q * G) hsg)).continuousOn
    (fun x hx => by
      have h1 := hs c δ hδ hprem x hx
      rw [hN, hD] at h1
      simp only [eval_mul, eval_pow, eval_X] at h1 ⊢
      linear_combination h1)
    (fun h0 => (mul_ne_zero hQ hG)
      (poly_zero_of_vals (mem_An.mp hg).continuousOn hgc hs0 _ h0))
  intro x hx
  have h2 := hz x hx
  beta_reduce at h2 ⊢
  linarith

/-- The power `n ≥ 2` with `σ^{n-1} = A/B` rational, `q = 0`, `R = -N/z^e`: if `R σ^{n-1}` is
not a Laurent polynomial, (5) for the power `n` and one neuron has no solution at a generic
scale. -/
theorem base_pos_pole {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) (hnr : ¬ IsRat σ)
    {P1 P2 N A B TN TD : ℝ[X]} (hrel : ∀ z, P2.eval z * deriv σ z + P1.eval z * σ z = 0)
    (hP1 : P1 ≠ 0) (hP2 : P2 ≠ 0) {e : ℕ} (hL : X ^ e * P2 = N * P1) {n : ℕ} (hn : 2 ≤ n)
    (hBA : ∀ z, B.eval z * σ z ^ (n - 1) = A.eval z) (hB : B ≠ 0)
    (hnl : ∀ (e' : ℕ) (M : ℝ[X]), X ^ e' * (N * A) ≠ M * B) : BaseP σ (n : ℤ) TN TD := by
  have hrel' : ∀ z, P2.eval z * deriv σ z + P1.eval z * σ z + (0 : ℝ[X]).eval z = 0 :=
    fun z => by
      rw [eval_zero, add_zero]
      exact hrel z
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
  have hBA' : ∀ z, B.eval z * σ z ^ (j + 1) = A.eval z := by simpa using hBA
  have hq : ∀ z, B.eval z * σ z ^ (j + 2) + (-A).eval z * σ z + (0 : ℝ[X]).eval z = 0 :=
    fun z => by
      rw [eval_neg, eval_zero]
      linear_combination σ z * hBA' z
  refine pole_finish (Q := P1) (N := N) (e := e) hP1 hB hnl ?_
  intro g hg hgc V _ hV
  filter_upwards [core_pos hσ hnr hrel' hq hP2 g hg hgc V hV] with s hs c δ hδ hprem x hx
  have h1 := (hs c δ hδ hprem).1 x hx
  have h2 : (s * g x) ^ e * P2.eval (s * g x) = N.eval (s * g x) * P1.eval (s * g x) := by
    have := congrArg (fun p : ℝ[X] => p.eval (s * g x)) hL
    simpa using this
  simp only [eval_mul, eval_add, eval_neg, eval_C] at h1 ⊢
  linear_combination (s * g x) ^ e * h1
    + (-A.eval (s * g x) + c * B.eval (s * g x)) * h2

/-- The power `k < 0` with `σ^{1-k} = A/B` rational, `q = 0`, `R = -N/z^e`: if `R σ^{k-1}` is
not a Laurent polynomial, (5) for the power `k` and one neuron has no solution at a generic
scale. -/
theorem base_neg_pole {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) (hnr : ¬ IsRat σ)
    {P1 P2 N A B TN TD : ℝ[X]} (hrel : ∀ z, P2.eval z * deriv σ z + P1.eval z * σ z = 0)
    (hP1 : P1 ≠ 0) (hP2 : P2 ≠ 0) {e : ℕ} (hL : X ^ e * P2 = N * P1) {k : ℤ} (hk : ¬ 0 ≤ k)
    (hBA : ∀ z, B.eval z * σ z ^ ((-k).toNat + 1) = A.eval z) (hA : A ≠ 0) (hB : B ≠ 0)
    (hnl : ∀ (e' : ℕ) (M : ℝ[X]), X ^ e' * (N * B) ≠ M * A) : BaseP σ k TN TD := by
  have hrel' : ∀ z, P2.eval z * deriv σ z + P1.eval z * σ z + (0 : ℝ[X]).eval z = 0 :=
    fun z => by
      rw [eval_zero, add_zero]
      exact hrel z
  by_cases hnrm : IsRat (fun z => σ z ^ (-k).toNat)
  · exact base_neg_rat hσ hnr hrel' rfl hP2 hk hnrm
  have hq : ∀ z, B.eval z * σ z ^ ((-k).toNat + 1) + (0 : ℝ[X]).eval z * σ z ^ (-k).toNat
      + (-A).eval z = 0 := fun z => by
    rw [eval_neg, eval_zero]
    linear_combination hBA z
  refine pole_finish (Q := P1) (N := N) (e := e) hP1 hA hnl ?_
  intro g hg hgc V _ hV
  filter_upwards [core_neg hσ hrel' hk hnrm hq hP2 hB g hg hgc V hV]
    with s hs c δ hδ hprem x hx
  have h1 := (hs c δ hδ hprem).1 x hx
  have h2 : (s * g x) ^ e * P2.eval (s * g x) = N.eval (s * g x) * P1.eval (s * g x) := by
    have := congrArg (fun p : ℝ[X] => p.eval (s * g x)) hL
    simpa using this
  simp only [eval_mul, eval_add, eval_neg, eval_C] at h1 ⊢
  linear_combination (-(s * g x) ^ e) * h1
    - (B.eval (s * g x) - c * A.eval (s * g x)) * h2

end Alg

namespace AnalyticStatement

open Polynomial _root_.ConservationLaws.Dilation

/-- **Section `an-rad` without biases, moving poles in the residue one**: a real-analytic `σ`
which is not rational, with `P₂ σ' + P₁ σ = 0` (`q = 0`), `P₁ ≠ 0`, such that
`R = -P₂/P₁ = -N/z^e` is a Laurent polynomial, not proportional to `z`, with an exponent
`k = j - e ≠ 1` for which `σ^{|k-1|} = A/B` is rational and `R σ^{k-1}` is not a Laurent
polynomial (`N A/B` for `k ≥ 2`, `N B/A` for `k < 0`), has zero tangent kernel at a dense set
of parameters without biases, hence full Lie rank (scalar input and output, any widths). -/
theorem fullRankScalar_of_rad_pole {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ)
    (hnr : ¬ IsRat σ) {P1 P2 : ℝ[X]}
    (hrel : ∀ z, P2.eval z * deriv σ z + P1.eval z * σ z = 0)
    (hP1 : P1 ≠ 0) (hna : ∀ a : ℝ, P2 ≠ C a * X * P1) {e : ℕ} {N : ℝ[X]}
    (hL : X ^ e * P2 = N * P1) {j : ℕ} (hj : N.coeff j ≠ 0) {A B : ℝ[X]} (hA : A ≠ 0)
    (hB : B ≠ 0) (hBA : ∀ z, B.eval z * σ z ^ ((j : ℤ) - e - 1).natAbs = A.eval z)
    (hnl : (e + 1 < j ∧ ∀ (e' : ℕ) (M : ℝ[X]), X ^ e' * (N * A) ≠ M * B)
      ∨ (j < e ∧ ∀ (e' : ℕ) (M : ℝ[X]), X ^ e' * (N * B) ≠ M * A)) :
    FullRankScalar False σ := by
  have hP2 : P2 ≠ 0 := fun h => hna 0 (by rw [h]; simp)
  obtain ⟨D⟩ := Alg.exists_dataU_const hσ hnr hrel hP1 hna hL hj (fun RN RD _ => by
    rcases hnl with ⟨hje, hnl⟩ | ⟨hje, hnl⟩
    · have hk : (j : ℤ) - e = ((j - e : ℕ) : ℤ) := by omega
      rw [hk]
      refine Alg.base_pos_pole hσ hnr hrel hP1 hP2 hL (by omega) ?_ hB hnl
      have h0 : ((j : ℤ) - e - 1).natAbs = j - e - 1 := by omega
      rw [h0] at hBA
      exact hBA
    · refine Alg.base_neg_pole hσ hnr hrel hP1 hP2 hL (by omega) ?_ hA hB hnl
      have h0 : ((j : ℤ) - e - 1).natAbs = (-((j : ℤ) - e)).toNat + 1 := by omega
      rw [h0] at hBA
      exact hBA)
  exact fullRankScalar_of_dataU hσ (Alg.indep2_of_not_isRat hσ hnr) D

/-- What is left of `algRadExpUnbiased`: a nonrational `σ` with a rational power `σ^N`,
`N ≥ 2`, and `P₂ σ' + P₁ σ = 0`, where `R = -P₂/P₁ = -N/z^e` is a Laurent polynomial which is
not proportional to `z`, and for every exponent `k = j - e ≠ 1` of `R` the function
`σ^{|k-1|} = A/B` is rational and `R σ^{k-1}` is a Laurent polynomial. In the normal form
`σ^m = M(z^p)` of the paper these are the case `p = m` (paths) and "The case `a = 0`".
Statement only. -/
def algRadPoleUnbiased : Prop :=
  ∀ σ : ℝ → ℝ, AnalyticOnNhd ℝ σ Set.univ → ¬ IsRat σ →
    (∃ N : ℕ, 2 ≤ N ∧ IsRat (fun z => σ z ^ N)) →
    ∀ P1 P2 : ℝ[X], P1 ≠ 0 → (∀ z, P2.eval z * deriv σ z + P1.eval z * σ z = 0) →
      (∃ (e : ℕ) (N : ℝ[X]), X ^ e * P2 = N * P1 ∧
        ∀ j : ℕ, N.coeff j ≠ 0 → j ≠ e + 1 → ∃ A B : ℝ[X], A ≠ 0 ∧ B ≠ 0 ∧
          (∀ z, B.eval z * σ z ^ ((j : ℤ) - e - 1).natAbs = A.eval z) ∧
          ((e + 1 < j ∧ ∃ (e' : ℕ) (M : ℝ[X]), X ^ e' * (N * A) = M * B)
            ∨ (j < e ∧ ∃ (e' : ℕ) (M : ℝ[X]), X ^ e' * (N * B) = M * A))) →
      (∀ a : ℝ, P2 ≠ C a * X * P1) → FullRankScalar False σ

/-- The radicals in the residue one follow from those without a moving pole. -/
theorem algRadExpUnbiased_of_pole (h : algRadPoleUnbiased) : algRadExpUnbiased := by
  rintro σ hσ hnr hpow P1 P2 hP1 hrel ⟨e, N, hL, hall⟩ hna
  by_cases hgood : ∀ j : ℕ, N.coeff j ≠ 0 → j ≠ e + 1 → ∃ A B : ℝ[X], A ≠ 0 ∧ B ≠ 0 ∧
      (∀ z, B.eval z * σ z ^ ((j : ℤ) - e - 1).natAbs = A.eval z) ∧
      ((e + 1 < j ∧ ∃ (e' : ℕ) (M : ℝ[X]), X ^ e' * (N * A) = M * B)
        ∨ (j < e ∧ ∃ (e' : ℕ) (M : ℝ[X]), X ^ e' * (N * B) = M * A))
  · exact h σ hσ hnr hpow P1 P2 hP1 hrel ⟨e, N, hL, hgood⟩ hna
  · push Not at hgood
    obtain ⟨j, hj, hj1, hbad⟩ := hgood
    obtain ⟨A, B, hBz, hAB⟩ := hall j hj
    have hB : B ≠ 0 := by
      rintro rfl
      exact hBz 0 (by simp)
    have hBA : ∀ z, B.eval z * σ z ^ ((j : ℤ) - e - 1).natAbs = A.eval z := fun z => by
      have h1 : σ z ^ ((j : ℤ) - e - 1).natAbs = A.eval z / B.eval z := congrFun hAB z
      rw [h1, mul_div_cancel₀ _ (hBz z)]
    have hn0 : ((j : ℤ) - e - 1).natAbs ≠ 0 := by omega
    have hA : A ≠ 0 := by
      rintro rfl
      refine hnr (Alg.isRat_of_const (r := 0) fun z => ?_)
      have h1 := hBA z
      rw [eval_zero] at h1
      exact pow_eq_zero_iff hn0 |>.mp ((mul_eq_zero.mp h1).resolve_left (hBz z))
    have hje : j ≠ e := by
      rintro rfl
      apply hnr
      have h0 : (((j : ℕ) : ℤ) - j - 1).natAbs = 1 := by omega
      rw [h0] at hAB
      exact ⟨A, B, hBz, by simpa using hAB⟩
    have hb := hbad A B hA hB hBA
    refine fullRankScalar_of_rad_pole hσ hnr hrel hP1 hna hL hj hA hB hBA ?_
    rcases Nat.lt_or_ge e j with hlt | hge
    · exact Or.inl ⟨by omega, hb.1 (by omega)⟩
    · exact Or.inr ⟨by omega, hb.2 (by omega)⟩

/-- **Theorem `an-main` without biases**, given the two class statements for polynomial
activations and the radicals of Section `an-rad` without a moving pole. -/
theorem withoutBiases_of_radPole (h1 : polyTwoPowers) (h2 : onePower)
    (h4 : algRadPoleUnbiased) : withoutBiases :=
  withoutBiases_of_radExp h1 h2 (algRadExpUnbiased_of_pole h4)

end AnalyticStatement

end ConservationLaws
