/-
Section `an-rad` of Appendix `sec:appendix-analytic` (sections/appendix/c2-analytic.tex), the
normal form (Lemma A1 of the blueprint `paths`): the case `deg A ≠ deg B`, `A(0) ≠ 0`,
`A` not constant (`R` has the exponents `1 - m`, `1`, and `σ^m = (a z^m + b)/d`).
-/
import ConservationLaws.Algebraic.NormalFormThree

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ConservationLaws

namespace Alg

open scoped Topology Classical
open Polynomial Filter ConservationLaws.Dilation ConservationLaws.AnalyticStatement

namespace NFCtx

variable {σ : ℝ → ℝ} {P1 P2 : ℝ[X]} (c : NFCtx σ P1 P2)

/-- The common data of the cases with `deg A ≠ deg B`, `A(0) ≠ 0`: `N = X^j N₀`, `R` has the
top exponent `1` and the lowest exponent `1 - m s₀`, `N₀ ∈ ℝ[X^m]` has degree `m s₀`, and
`N₀ W(B, A) = -m X^{m s₀ - 1} A B`. -/
theorem data_four (hd : c.A.natDegree ≠ c.B.natDegree) (hA0 : c.A.eval 0 ≠ 0) :
    ∃ (j s0 : ℕ) (N₀ : ℝ[X]), c.N = X ^ j * N₀ ∧ N₀.eval 0 ≠ 0 ∧ 1 ≤ s0 ∧
      c.e + 1 = j + c.m * s0 ∧ N₀.natDegree = c.m * s0 ∧
      (∀ i, N₀.coeff i ≠ 0 → c.m ∣ i) ∧ c.A ^ s0 ∣ N₀ ∧
      N₀ * wronskian c.B c.A = (-(C (c.m : ℝ)) * X ^ (c.m * s0 - 1)) * c.A * c.B := by
  have hm := c.hm
  obtain ⟨j, N₀, hN, hN0⟩ := exists_eq_X_pow_mul_eval_zero_ne_zero c.hN
  have hN₀ : N₀ ≠ 0 := fun h => hN0 (by rw [h, eval_zero])
  have hj := c.bot_ne hN hN0 hA0
  have htop := c.top_ne hd
  have hcj : c.N.coeff j ≠ 0 := by
    rw [← zero_add j, c.coeff_N hN, coeff_zero_eq_eval_zero]
    exact hN0
  have hdvd := c.dvd_bot hcj (by omega)
  set s0 := (c.e + 1 - j) / c.m with hs0
  have hs1 : 1 ≤ s0 := one_le_div_of_dvd (by omega) hdvd (by omega)
  have hes : c.e + 1 = j + c.m * s0 := by
    have := Nat.mul_div_cancel' hdvd
    rw [← hs0] at this
    omega
  have hAX : IsCoprime c.A X := isCoprime_X_of_eval hA0
  have hAb : c.A ^ s0 ∣ N₀ := by
    obtain ⟨e', h1⟩ := c.hbot j hcj hj
    rw [hN, ← mul_assoc, ← pow_add] at h1
    exact (hAX.pow (m := s0) (n := e' + j)).dvd_of_dvd_mul_left h1
  have hdeg : N₀.natDegree = c.m * s0 := by
    rw [hN, natDegree_mul (pow_ne_zero _ X_ne_zero) hN₀, natDegree_X_pow] at htop
    omega
  refine ⟨j, s0, N₀, hN, hN0, hs1, hes, hdeg, fun i hi => c.dvd_of_coeff_N0 hN (c.hmod j hcj) hi,
    hAb, ?_⟩
  have h2 := c.hW
  have he : c.e = j + (c.m * s0 - 1) := by
    have : 1 ≤ c.m * s0 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  rw [hN, he, pow_add] at h2
  apply mul_left_cancel₀ (pow_ne_zero j (X_ne_zero : (X : ℝ[X]) ≠ 0))
  linear_combination h2

/-- **Case `deg A ≠ deg B`, `A(0) ≠ 0`, `A` not constant**: the Möbius form with `c = 0`. -/
theorem case_four_a (hd : c.A.natDegree ≠ c.B.natDegree) (hA0 : c.A.eval 0 ≠ 0)
    (hAc : 1 ≤ c.A.natDegree) : MobiusNF σ := by
  have hm := c.hm
  obtain ⟨j, s0, N₀, hN, hN0, hs1, hes, hdeg, hdvd, hAb, h1⟩ := c.data_four hd hA0
  have hN₀ : N₀ ≠ 0 := fun h => hN0 (by rw [h, eval_zero])
  -- `s₀ = 1`
  have hs : s0 = 1 := by
    have h2 : c.A ^ s0 ∣ c.A := by
      have h3 := hAb.trans (c.N0_dvd hN hN0)
      exact (c.hcop.pow_left (m := s0)).dvd_of_dvd_mul_right h3
    have h3 := natDegree_le_of_dvd h2 c.hA
    rw [natDegree_pow] at h3
    nlinarith
  subst hs
  rw [mul_one] at hdeg h1
  rw [pow_one] at hAb
  have hN0form := eq_binomial_of_coeff (by omega) hdeg.le hdvd
  set n₀ := N₀.coeff 0
  set nT := N₀.coeff c.m
  have hn₀ : n₀ ≠ 0 := by simp only [n₀, coeff_zero_eq_eval_zero]; exact hN0
  have hnT : nT ≠ 0 := by
    have := leadingCoeff_ne_zero.mpr hN₀
    rwa [leadingCoeff, hdeg] at this
  obtain ⟨m', hm'⟩ : ∃ m', c.m = m' + 1 := ⟨c.m - 1, by omega⟩
  rw [show c.m - 1 = m' by omega] at h1
  -- leading coefficients: `nT (deg A - deg B) = -m`
  have hlc : nT * ((c.A.natDegree : ℝ) - c.B.natDegree) = -(c.m : ℝ) := by
    have h2 := congrArg leadingCoeff h1
    have hw := (natDegree_wronskian_of_ne c.hB c.hA (Ne.symm hd)).2
    rw [leadingCoeff_mul, hw, leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_mul,
      leadingCoeff_neg, leadingCoeff_C, leadingCoeff_X_pow, leadingCoeff, hdeg] at h2
    have hlA := leadingCoeff_ne_zero.mpr c.hA
    have hlB := leadingCoeff_ne_zero.mpr c.hB
    have h3 : (c.A.leadingCoeff * c.B.leadingCoeff)
        * (nT * ((c.A.natDegree : ℝ) - c.B.natDegree) + c.m) = 0 := by
      linear_combination h2
    have h4 := (mul_eq_zero.mp h3).resolve_left (mul_ne_zero hlA hlB)
    linear_combination h4
  have h2 : N₀ * derivative N₀ = (C nT * C (c.m : ℝ) * X ^ m') * N₀ := by
    have hd2 : derivative N₀ = C nT * (C (c.m : ℝ) * X ^ m') := by
      conv_lhs => rw [hN0form]
      rw [derivative_add, derivative_C, zero_add, derivative_C_mul, derivative_X_pow, hm',
        Nat.add_sub_cancel]
    rw [hd2]
    ring
  have L1 := logDeriv_pow h1 c.m
  rcases lt_or_gt_of_ne hd with hlt | hgt
  · -- `deg A < deg B`: `A^m N₀^δ = κ B^m`, so `A` is constant
    exfalso
    set δ := c.B.natDegree - c.A.natDegree
    have hδ : (δ : ℝ) = (c.B.natDegree : ℝ) - c.A.natDegree := by
      simp only [δ]
      rw [Nat.cast_sub hlt.le]
    have L2 := logDeriv_pow (logDeriv_one_left h2) δ
    have L := logDeriv_mul L1 L2
    have hV : C (c.m : ℝ) * (-C (c.m : ℝ) * X ^ m') + C (δ : ℝ) * (C nT * C (c.m : ℝ) * X ^ m')
        = 0 := by
      have : C (c.m : ℝ) * (-C (c.m : ℝ) * X ^ m') + C (δ : ℝ) * (C nT * C (c.m : ℝ) * X ^ m')
          = C (c.m : ℝ) * X ^ m' * C (nT * δ - c.m) := by
        simp only [C_sub, C_mul]
        ring
      rw [this, hδ, show nT * ((c.B.natDegree : ℝ) - c.A.natDegree) - c.m = 0 by
        linear_combination -hlc, C_0, mul_zero]
    rw [hV, zero_mul, zero_mul] at L
    simp only [one_pow, mul_one] at L
    have hW0 : wronskian (c.A ^ c.m * N₀ ^ δ) (c.B ^ c.m) = 0 := by
      rw [← wronskian_neg_eq, (mul_eq_zero.mp L).resolve_left hN₀, neg_zero]
    obtain ⟨κ, hκ⟩ := eq_C_mul_of_wronskian_eq_zero (pow_ne_zero _ c.hB) hW0
    have hκ0 : κ ≠ 0 := by
      rintro rfl
      rw [C_0, zero_mul] at hκ
      rcases mul_eq_zero.mp hκ with h | h
      · exact pow_ne_zero _ c.hA h
      · exact pow_ne_zero _ hN₀ h
    have h3 : c.A ^ c.m ∣ C κ * c.B ^ c.m := ⟨N₀ ^ δ, hκ.symm⟩
    have h4 := (c.hcop.pow (m := c.m) (n := c.m)).dvd_of_dvd_mul_right h3
    have h5 := (isUnit_pow_iff (by omega)).mp
      (isUnit_of_dvd_unit h4 (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hκ0)))
    have := natDegree_eq_zero_of_isUnit h5
    omega
  · -- `deg A > deg B`: `A^m = κ B^m N₀^δ`, so `B` is constant
    set δ := c.A.natDegree - c.B.natDegree
    have hδ : (δ : ℝ) = (c.A.natDegree : ℝ) - c.B.natDegree := by
      simp only [δ]
      rw [Nat.cast_sub hgt.le]
    have L2 := logDeriv_pow (logDeriv_one_right h2) δ
    have L := logDeriv_mul L1 L2
    have hV : C (c.m : ℝ) * (-C (c.m : ℝ) * X ^ m') + C (δ : ℝ) * -(C nT * C (c.m : ℝ) * X ^ m')
        = 0 := by
      have : C (c.m : ℝ) * (-C (c.m : ℝ) * X ^ m') + C (δ : ℝ) * -(C nT * C (c.m : ℝ) * X ^ m')
          = -C (c.m : ℝ) * X ^ m' * C (nT * δ + c.m) := by
        simp only [C_add, C_mul]
        ring
      rw [this, hδ, show nT * ((c.A.natDegree : ℝ) - c.B.natDegree) + c.m = 0 by
        linear_combination hlc, C_0, mul_zero]
    rw [hV, zero_mul, zero_mul] at L
    simp only [one_pow, mul_one] at L
    have hQ : c.B ^ c.m * N₀ ^ δ ≠ 0 := mul_ne_zero (pow_ne_zero _ c.hB) (pow_ne_zero _ hN₀)
    have hW0 : wronskian (c.A ^ c.m) (c.B ^ c.m * N₀ ^ δ) = 0 := by
      rw [← wronskian_neg_eq, (mul_eq_zero.mp L).resolve_left hN₀, neg_zero]
    obtain ⟨κ, hκ⟩ := eq_C_mul_of_wronskian_eq_zero hQ hW0
    have hBu : IsUnit c.B := by
      have h3 : c.B ^ c.m ∣ c.A ^ c.m := ⟨C κ * N₀ ^ δ, by rw [hκ]; ring⟩
      exact (isUnit_pow_iff (show c.m ≠ 0 by omega)).mp
        ((c.hcop.symm.pow (m := c.m) (n := c.m)).isUnit_of_dvd' dvd_rfl h3)
    obtain ⟨b₀, hb₀, hb₀e⟩ := Polynomial.isUnit_iff.mp hBu
    have hb₀0 : b₀ ≠ 0 := hb₀.ne_zero
    -- `N₀ = γ A`
    obtain ⟨Cq, hCq⟩ := hAb
    have hCq2 : Cq * derivative c.A = -(C (c.m : ℝ) * X ^ m') := by
      apply mul_left_cancel₀ (mul_ne_zero c.hA (C_ne_zero.mpr hb₀0))
      rw [hCq, ← hb₀e] at h1
      simp only [wronskian, derivative_C, zero_mul, sub_zero] at h1
      linear_combination h1
    have hCq0 : Cq.eval 0 ≠ 0 := by
      intro h
      apply hN0
      rw [hCq, eval_mul, h, mul_zero]
    have hCqu : IsUnit Cq := by
      have h3 : Cq ∣ X ^ m' * -C (c.m : ℝ) := ⟨derivative c.A, by rw [hCq2]; ring⟩
      have h4 := ((isCoprime_X_of_eval hCq0).pow_right (n := m')).dvd_of_dvd_mul_left h3
      exact isUnit_of_dvd_unit h4 c.hCm.neg
    obtain ⟨γ, hγ, hγe⟩ := Polynomial.isUnit_iff.mp hCqu
    have hγ0 : γ ≠ 0 := hγ.ne_zero
    have hAform : c.A = C (γ⁻¹ * nT) * X ^ c.m + C (γ⁻¹ * n₀) := by
      have h3 : c.A = C γ⁻¹ * N₀ := by
        rw [hCq, ← hγe, mul_comm c.A, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hγ0, C_1, one_mul]
      rw [h3]
      conv_lhs => rw [hN0form]
      simp only [C_mul]
      ring
    have hBform : c.B = C 0 * X ^ c.m + C b₀ := by
      rw [← hb₀e, C_0, zero_mul, zero_add]
    exact c.mobius hAform hBform (Or.inl (mul_ne_zero (inv_ne_zero hγ0) hn₀))

end NFCtx

end Alg

end ConservationLaws
