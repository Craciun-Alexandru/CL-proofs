/-
Section `an-rad` of Appendix `sec:appendix-analytic` (sections/appendix/c2-analytic.tex), the
normal form (Lemma A1 of the blueprint `paths`): the cases `deg A ≠ deg B, A(0) = 0`
(`R ∝ z`, excluded) and `deg A = deg B, A(0) ≠ 0` (`R` has the exponents `1 - m`, `1`, `1 + m`
and `σ^m = (a z^m + b)/(c z^m + d)` with `b d ≠ 0`).
-/
import ConservationLaws.Algebraic.NormalFormBasic

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ConservationLaws

namespace Alg

open scoped Topology Classical
open Polynomial Filter ConservationLaws.Dilation ConservationLaws.AnalyticStatement

namespace NFCtx

variable {σ : ℝ → ℝ} {P1 P2 : ℝ[X]} (c : NFCtx σ P1 P2)

/-- `deg A ≠ deg B` and `A(0) = 0` would give `R ∝ z`. -/
theorem case_one (hd : c.A.natDegree ≠ c.B.natDegree) (hA0 : c.A.eval 0 = 0) : False := by
  obtain ⟨j, N₀, hN, hN0⟩ := exists_eq_X_pow_mul_eval_zero_ne_zero c.hN
  obtain ⟨r, A₀, hA, hA₀⟩ := exists_eq_X_pow_mul_eval_zero_ne_zero c.hA
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := by
    refine ⟨r - 1, ?_⟩
    rcases r with _ | r
    · rw [hA, pow_zero, one_mul] at hA0
      exact absurd hA0 hA₀
    · omega
  have hj := (c.bot_zero hN hN0 hA hA₀).1
  have ht := c.top_ne hd
  have hN₀ : N₀ ≠ 0 := fun h => hN0 (by rw [h, eval_zero])
  rw [hN, natDegree_mul (pow_ne_zero _ X_ne_zero) hN₀, natDegree_X_pow, hj] at ht
  apply c.hH5 (N₀.coeff 0)
  rw [hN, hj, eq_C_of_natDegree_eq_zero (by omega : N₀.natDegree = 0), mul_comm, coeff_C_zero]

/-- The divisibilities at the top and lowest exponents give a quotient `q ≥ 1`. -/
theorem one_le_div_of_dvd {m n : ℕ} (hm : 1 ≤ m) (h : m ∣ n) (hn : 0 < n) : 1 ≤ n / m := by
  obtain ⟨k, rfl⟩ := h
  rw [Nat.mul_div_cancel_left _ (by omega)]
  rcases k with _ | k
  · simp at hn
  · omega

/-- **Case `deg A = deg B`, `A(0) ≠ 0`**: the Möbius form with `b d ≠ 0`. -/
theorem case_two (hd : c.A.natDegree = c.B.natDegree) (hA0 : c.A.eval 0 ≠ 0) :
    MobiusNF σ := by
  have hm := c.hm
  obtain ⟨j, N₀, hN, hN0⟩ := exists_eq_X_pow_mul_eval_zero_ne_zero c.hN
  have hN₀ : N₀ ≠ 0 := fun h => hN0 (by rw [h, eval_zero])
  have hj := c.bot_ne hN hN0 hA0
  obtain ⟨htop, hdB⟩ := c.top_eq hd
  set jt := c.N.natDegree
  have hcj : c.N.coeff j ≠ 0 := by
    rw [← zero_add j, c.coeff_N hN, coeff_zero_eq_eval_zero]
    exact hN0
  have hct : c.N.coeff jt ≠ 0 := by
    rw [← leadingCoeff]
    exact leadingCoeff_ne_zero.mpr c.hN
  set qt := (jt - c.e - 1) / c.m with hqt
  set qb := (c.e + 1 - j) / c.m with hqb
  have hqt1 : 1 ≤ qt := one_le_div_of_dvd (by omega) (c.dvd_top hct htop) (by omega)
  have hqb1 : 1 ≤ qb := one_le_div_of_dvd (by omega) (c.dvd_bot hcj (by omega)) (by omega)
  have hAX : IsCoprime c.A X := isCoprime_X_of_eval hA0
  -- `B^qt ∣ N₀`, `A^qb ∣ N₀`
  have hBt : c.B ^ qt ∣ N₀ := by
    have h1 := c.htop jt hct htop
    rw [hN] at h1
    exact (c.hBX.pow (m := qt) (n := j)).dvd_of_dvd_mul_left h1
  have hAb : c.A ^ qb ∣ N₀ := by
    obtain ⟨e', h1⟩ := c.hbot j hcj hj
    rw [hN, ← mul_assoc, ← pow_add] at h1
    exact (hAX.pow (m := qb) (n := e' + j)).dvd_of_dvd_mul_left h1
  have hprod : c.A ^ qb * c.B ^ qt ∣ c.A * c.B :=
    ((c.hcop.pow (m := qb) (n := qt)).mul_dvd hAb hBt).trans (c.N0_dvd hN hN0)
  have hdeg := natDegree_le_of_dvd hprod (mul_ne_zero c.hA c.hB)
  rw [natDegree_mul (pow_ne_zero _ c.hA) (pow_ne_zero _ c.hB), natDegree_pow, natDegree_pow,
    natDegree_mul c.hA c.hB, hd] at hdeg
  have hq1 : qb = 1 ∧ qt = 1 := by
    constructor <;> nlinarith
  obtain ⟨hqb', hqt'⟩ := hq1
  rw [hqb', hqt', pow_one, pow_one] at hprod
  rw [hqb', pow_one] at hAb
  rw [hqt', pow_one] at hBt
  -- `N₀ = k A B`
  obtain ⟨u, hu⟩ := (c.hcop.mul_dvd hAb hBt)
  obtain ⟨v, hv⟩ := c.N0_dvd hN hN0
  have huv : u * v = 1 := by
    apply mul_left_cancel₀ (mul_ne_zero c.hA c.hB)
    rw [mul_one]
    conv_rhs => rw [hv, hu]
    ring
  obtain ⟨k, hk, hku⟩ := Polynomial.isUnit_iff.mp (IsUnit.of_mul_eq_one v huv)
  have hk0 : k ≠ 0 := hk.ne_zero
  have hem : c.e = j + (c.m - 1) := by
    have h1 : c.e + 1 - j = c.m * qb := by
      rw [hqb]
      exact (Nat.mul_div_cancel' (c.dvd_bot hcj (by omega))).symm
    rw [hqb'] at h1
    omega
  -- the Wronskian is a monomial
  have hWm : wronskian c.B c.A = C (-(c.m : ℝ) / k) * X ^ (c.m - 1) := by
    have h1 := c.hW
    rw [hN, hu, ← hku, hem, pow_add] at h1
    have h2 : (X ^ j * (c.A * c.B)) * (C k * wronskian c.B c.A)
        = (X ^ j * (c.A * c.B)) * (-(C (c.m : ℝ)) * X ^ (c.m - 1)) := by
      linear_combination h1
    have h3 := mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ X_ne_zero)
      (mul_ne_zero c.hA c.hB)) h2
    apply mul_left_cancel₀ (C_ne_zero.mpr hk0)
    rw [h3, ← mul_assoc, ← C_mul, mul_div_cancel₀ _ hk0, C_neg]
  obtain ⟨a, b, c', d, hAe, hBe⟩ := exists_eq_of_wronskian_eq_C_mul_X_pow hA0 c.hB0 hd
    (div_ne_zero (neg_ne_zero.mpr c.hm0) hk0) hWm
  rw [Nat.sub_add_cancel (by omega)] at hAe hBe
  refine c.mobius hAe hBe (Or.inl ?_)
  have := hA0
  rw [hAe] at this
  have h0 : (0 : ℝ) ^ c.m = 0 := zero_pow (by omega)
  simpa [h0] using this

end NFCtx

end Alg

end ConservationLaws
