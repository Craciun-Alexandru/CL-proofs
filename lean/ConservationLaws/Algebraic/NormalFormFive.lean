/-
Section `an-rad` of Appendix `sec:appendix-analytic` (sections/appendix/c2-analytic.tex), the
normal form (Lemma A1 of the blueprint `paths`): the case `σ^m = a/B` (`A` constant).
Either `B ∣ X N₀` (`R σ^m` is a Laurent polynomial): then `B = β X^{m s₀} + B(0)` and `σ` is
the Möbius case `a = 0` (`s₀ = 1`) or in class E for the exponent `m s₀` (`s₀ ≥ 2`,
`G = (β w + B(0))^{s₀}/a^{s₀}`); or `B ∤ X N₀`, and then `B ∈ ℝ[X^m]` and `σ` is in class E for
the exponent `m`.
-/
import ConservationLaws.Algebraic.NormalFormFour

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ConservationLaws

namespace Alg

open scoped Topology Classical
open Polynomial Filter ConservationLaws.Dilation ConservationLaws.AnalyticStatement

namespace NFCtx

variable {σ : ℝ → ℝ} {P1 P2 : ℝ[X]} (c : NFCtx σ P1 P2)

/-- **Case `A` constant** (`σ^m = a/B`): the Möbius form with `a = 0`, or class E. -/
theorem case_four_b (hd : c.A.natDegree ≠ c.B.natDegree) (hA0 : c.A.eval 0 ≠ 0)
    (hAc : c.A.natDegree = 0) : MobiusNF σ ∨ CaseE σ P1 P2 := by
  have hm := c.hm
  obtain ⟨j, s0, N₀, hN, hN0, hs1, hes, hdeg, hdvd, -, h1⟩ := c.data_four hd hA0
  have hN₀ : N₀ ≠ 0 := fun h => hN0 (by rw [h, eval_zero])
  set a := c.A.coeff 0
  have hAa : c.A = C a := eq_C_of_natDegree_eq_zero hAc
  have ha : a ≠ 0 := by
    intro h
    apply c.hA
    rw [hAa, h, C_0]
  have hms : 1 ≤ c.m * s0 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  -- `N₀ B' = m X^{m s₀ - 1} B`
  have h2 : N₀ * derivative c.B = C (c.m : ℝ) * X ^ (c.m * s0 - 1) * c.B := by
    apply mul_left_cancel₀ (neg_ne_zero.mpr (C_ne_zero.mpr ha))
    rw [hAa] at h1
    simp only [wronskian, derivative_C, mul_zero, zero_sub] at h1
    linear_combination h1
  -- `X^{m s₀} P₂ = X N₀ P₁`
  have hR : X ^ (c.m * s0) * P2 = X * N₀ * P1 := by
    have h3 := c.hL
    have he : c.e = j + (c.m * s0 - 1) := by omega
    rw [hN, he, pow_add] at h3
    have h4 : X ^ (c.m * s0 - 1) * P2 = N₀ * P1 := by
      apply mul_left_cancel₀ (pow_ne_zero j (X_ne_zero : (X : ℝ[X]) ≠ 0))
      linear_combination h3
    have h5 : X ^ (c.m * s0) = (X : ℝ[X]) * X ^ (c.m * s0 - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hms]
    rw [h5, mul_assoc, h4]
    ring
  have hσB : ∀ z, (C a⁻¹ * c.B).eval z * σ z ^ c.m = 1 := by
    intro z
    have := c.hS z
    rw [hAa, eval_C] at this
    rw [eval_mul, eval_C, mul_assoc, this, inv_mul_cancel₀ ha]
  have hN0z : ∀ a' : ℝ, ∀ k, 1 ≤ k → N₀ ≠ C a' * X ^ k := by
    intro a' k hk h
    apply hN0
    rw [h, eval_mul, eval_pow, eval_X, zero_pow (by omega), mul_zero]
  by_cases hdiv : c.B ∣ X * N₀
  · -- `R σ^m` Laurent: `B` is a binomial in `X^{m s₀}`
    obtain ⟨Cq, hCq⟩ := c.hBX.dvd_of_dvd_mul_left hdiv
    have hCq2 : Cq * derivative c.B = C (c.m : ℝ) * X ^ (c.m * s0 - 1) := by
      apply mul_left_cancel₀ c.hB
      rw [hCq] at h2
      linear_combination h2
    have hCq0 : Cq.eval 0 ≠ 0 := by
      intro h
      apply hN0
      rw [hCq, eval_mul, h, mul_zero]
    have hCqu : IsUnit Cq := by
      have h3 : Cq ∣ X ^ (c.m * s0 - 1) * C (c.m : ℝ) := ⟨derivative c.B, by rw [hCq2]; ring⟩
      have h4 := ((isCoprime_X_of_eval hCq0).pow_right (n := c.m * s0 - 1)).dvd_of_dvd_mul_left h3
      exact isUnit_of_dvd_unit h4 c.hCm
    obtain ⟨γ, hγ, hγe⟩ := Polynomial.isUnit_iff.mp hCqu
    have hγ0 : γ ≠ 0 := hγ.ne_zero
    rw [← hγe] at hCq hCq2
    have hB' : derivative c.B = C ((c.m : ℝ) / γ) * X ^ (c.m * s0 - 1) := by
      calc derivative c.B = C γ⁻¹ * (C γ * derivative c.B) := by
            rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hγ0, C_1, one_mul]
        _ = C ((c.m : ℝ) / γ) * X ^ (c.m * s0 - 1) := by
            rw [hCq2, div_eq_inv_mul, C_mul]
            ring
    have hBform := eq_of_derivative_eq_C_mul_X_pow hB'
    rw [Nat.sub_add_cancel hms] at hBform
    set β := (c.m : ℝ) / γ / (((c.m * s0 - 1 : ℕ) : ℝ) + 1)
    set b₀ := c.B.eval 0
    have hβ : β ≠ 0 := div_ne_zero (div_ne_zero c.hm0 hγ0) (by positivity)
    have hN0B : N₀ = C γ * c.B := by rw [hCq, mul_comm]
    have hdB : c.B.natDegree = c.m * s0 := by
      rw [← hdeg, hN0B, natDegree_C_mul hγ0]
    rcases Nat.lt_or_ge s0 2 with hs | hs
    · left
      have hs' : s0 = 1 := by omega
      rw [hs', mul_one] at hBform
      refine c.mobius (a := 0) (b := a) (c' := β) (d := b₀) ?_ hBform (Or.inl ha)
      rw [hAa, C_0, zero_mul, zero_add]
    · right
      have hexpL : expand ℝ (c.m * s0) (C β * X + C b₀) = c.B := by
        rw [hBform, map_add, map_mul, expand_C, expand_X, expand_C]
      refine ⟨⟨C (a⁻¹ ^ s0) * (C β * X + C b₀) ^ s0, C γ * (C β * X + C b₀), c.m * s0, 1,
        hms, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      · simp only [eval_mul, eval_C, eval_pow, eval_add, eval_X, mul_zero, zero_add]
        exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero ha)) (pow_ne_zero _ c.hB0)
      · intro z
        rw [map_mul, expand_C, map_pow (expand ℝ (c.m * s0)), hexpL, eval_mul, eval_C, eval_pow,
          pow_mul]
        have h3 := hσB z
        rw [eval_mul, eval_C] at h3
        calc a⁻¹ ^ s0 * c.B.eval z ^ s0 * (σ z ^ c.m) ^ s0
            = (a⁻¹ * c.B.eval z * σ z ^ c.m) ^ s0 := by ring
          _ = 1 := by rw [h3, one_pow]
      · rw [mul_one, map_mul, expand_C, hexpL, ← hN0B]
        exact hR
      · rw [natDegree_C_mul hγ0, natDegree_linear hβ]
      · intro a' h
        have h3 := congrArg (eval 0) h
        simp only [eval_mul, eval_C, eval_add, eval_X, mul_zero, zero_add, pow_one] at h3
        exact mul_ne_zero hγ0 c.hB0 h3
      · intro h
        rw [map_mul, expand_C, map_pow (expand ℝ (c.m * s0)), hexpL, map_mul, expand_C, hexpL] at h
        have hXB : X * (C γ * c.B) ≠ 0 :=
          mul_ne_zero X_ne_zero (mul_ne_zero (C_ne_zero.mpr hγ0) c.hB)
        have h3 := natDegree_le_of_dvd h hXB
        rw [natDegree_C_mul (pow_ne_zero _ (inv_ne_zero ha)), natDegree_pow,
          natDegree_mul X_ne_zero (mul_ne_zero (C_ne_zero.mpr hγ0) c.hB), natDegree_X,
          natDegree_C_mul hγ0, hdB] at h3
        nlinarith
  · -- class E for the exponent `m`
    right
    have hm0 : c.m ≠ 0 := by omega
    have h5 : X ^ (c.m * s0) = (X : ℝ[X]) * X ^ (c.m * s0 - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hms]
    have hN0c : ∀ i, ¬ c.m ∣ i → N₀.coeff i = 0 := fun i hi => by
      by_contra h
      exact hi (hdvd i h)
    have hBc : ∀ i, ¬ c.m ∣ i → c.B.coeff i = 0 := by
      refine coeff_eq_zero_of_mul_X_derivative (U := N₀)
        (V := C (c.m : ℝ) * X ^ (c.m * s0)) hN0c ?_ ?_ ?_ ?_
      · intro i hi
        rw [coeff_C_mul_X_pow, if_neg]
        rintro rfl
        exact hi (dvd_mul_right _ _)
      · rw [coeff_zero_eq_eval_zero]
        exact hN0
      · rw [coeff_C_mul_X_pow, if_neg (by omega)]
      · rw [h5]
        linear_combination X * h2
    have hBc' : ∀ i, ¬ c.m ∣ i → (C a⁻¹ * c.B).coeff i = 0 := fun i hi => by
      rw [coeff_C_mul, hBc i hi, mul_zero]
    have eG := expand_contract_of_coeff hm0 hBc'
    have eN := expand_contract_of_coeff hm0 hN0c
    refine ⟨⟨contract c.m (C a⁻¹ * c.B), contract c.m N₀, c.m, s0, by omega, ?_, ?_, ?_, ?_,
      ?_, ?_⟩⟩
    · rw [← coeff_zero_eq_eval_zero, coeff_contract hm0, zero_mul, coeff_C_mul,
        coeff_zero_eq_eval_zero]
      exact mul_ne_zero (inv_ne_zero ha) c.hB0
    · intro z
      rw [eG]
      exact hσB z
    · rw [eN]
      exact hR
    · have h3 := natDegree_expand c.m (contract c.m N₀)
      rw [eN, hdeg, mul_comm] at h3
      exact (Nat.eq_of_mul_eq_mul_right (by omega) h3).symm
    · intro a' h
      apply hN0z a' (c.m * s0) hms
      rw [← eN, h, map_mul, expand_C, map_pow, expand_X, ← pow_mul]
    · intro h
      rw [eG, eN] at h
      exact hdiv ((dvd_mul_left c.B (C a⁻¹)).trans h)

end NFCtx

end Alg

end ConservationLaws
