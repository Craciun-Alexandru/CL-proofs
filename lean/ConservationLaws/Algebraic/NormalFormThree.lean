/-
Section `an-rad` of Appendix `sec:appendix-analytic` (sections/appendix/c2-analytic.tex), the
normal form (Lemma A1 of the blueprint `paths`): the case `deg A = deg B`, `A(0) = 0`
(`R` has the exponents `1`, `1 + m`, and `σ^m = a z^m/(c z^m + d)`). The differential equation
is integrated by the logarithmic derivative identities of `ForMathlib/PolynomialWronskian`:
`A^m N₀^r = κ X^{rm} B^m`.
-/
import ConservationLaws.Algebraic.NormalFormTwo

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ConservationLaws

namespace Alg

open scoped Topology Classical
open Polynomial Filter ConservationLaws.Dilation ConservationLaws.AnalyticStatement

/-- A polynomial of degree `≤ m` with coefficients only at multiples of `m` is a binomial. -/
theorem eq_binomial_of_coeff {P : ℝ[X]} {m : ℕ} (hm : 1 ≤ m) (hdeg : P.natDegree ≤ m)
    (hc : ∀ i, P.coeff i ≠ 0 → m ∣ i) : P = C (P.coeff 0) + C (P.coeff m) * X ^ m := by
  ext i
  rw [coeff_add, coeff_C, coeff_C_mul, coeff_X_pow]
  by_cases h0 : i = 0
  · subst h0
    rw [if_pos rfl, if_neg (by omega), mul_zero, add_zero]
  · rw [if_neg h0, zero_add]
    by_cases hi : i = m
    · rw [if_pos hi, hi, mul_one]
    · rw [if_neg hi, mul_zero]
      by_contra hne
      obtain ⟨t, rfl⟩ := hc i hne
      have hle : m * t ≤ m := (le_natDegree_of_ne_zero hne).trans hdeg
      rcases t with _ | _ | t
      · exact h0 (by simp)
      · exact hi (by simp)
      · nlinarith

namespace NFCtx

variable {σ : ℝ → ℝ} {P1 P2 : ℝ[X]} (c : NFCtx σ P1 P2)

/-- The coefficients of `N₀` (with `N = X^j N₀`) sit at multiples of `m` when `j ≡ e + 1`. -/
theorem dvd_of_coeff_N0 {j : ℕ} {N₀ : ℝ[X]} (hN : c.N = X ^ j * N₀) (hjm : j % c.m = (c.e + 1) % c.m)
    {i : ℕ} (hi : N₀.coeff i ≠ 0) : c.m ∣ i := by
  have h1 := c.hmod (i + j) (by rwa [c.coeff_N hN])
  rw [← hjm] at h1
  have h2 : i + j ≡ 0 + j [MOD c.m] := by rw [zero_add]; exact h1
  exact (Nat.modEq_zero_iff_dvd).mp (Nat.ModEq.add_right_cancel' j h2)

/-- **Case `deg A = deg B`, `A(0) = 0`**: the Möbius form with `b = 0`. -/
theorem case_three (hd : c.A.natDegree = c.B.natDegree) (hA0 : c.A.eval 0 = 0) :
    MobiusNF σ := by
  have hm := c.hm
  obtain ⟨j, N₀, hN, hN0⟩ := exists_eq_X_pow_mul_eval_zero_ne_zero c.hN
  have hN₀ : N₀ ≠ 0 := fun h => hN0 (by rw [h, eval_zero])
  obtain ⟨r, A₀, hA, hA₀⟩ := exists_eq_X_pow_mul_eval_zero_ne_zero c.hA
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := by
    refine ⟨r - 1, ?_⟩
    rcases r with _ | r
    · rw [hA, pow_zero, one_mul] at hA0
      exact absurd hA0 hA₀
    · omega
  obtain ⟨hj, hT⟩ := c.bot_zero hN hN0 hA hA₀
  obtain ⟨htop, hdB⟩ := c.top_eq hd
  set jt := c.N.natDegree
  have hct : c.N.coeff jt ≠ 0 := by
    rw [← leadingCoeff]
    exact leadingCoeff_ne_zero.mpr c.hN
  set qt := (jt - c.e - 1) / c.m with hqt
  have hqt1 : 1 ≤ qt := one_le_div_of_dvd (by omega) (c.dvd_top hct htop) (by omega)
  have hBt : c.B ^ qt ∣ N₀ := by
    have h1 := c.htop jt hct htop
    rw [hN] at h1
    exact (c.hBX.pow (m := qt) (n := j)).dvd_of_dvd_mul_left h1
  have hA₀B : IsCoprime A₀ c.B := by
    have := c.hcop
    rw [hA] at this
    exact this.of_mul_left_right
  have hNAB : N₀ ∣ A₀ * c.B := by
    have h1 : N₀ ∣ -(C (c.m : ℝ)) * (A₀ * c.B) := by
      refine ⟨C ((r' + 1 : ℕ) : ℝ) * A₀ * c.B + X * wronskian c.B A₀, ?_⟩
      linear_combination -hT
    exact (IsUnit.dvd_mul_left c.hCm.neg).mp h1
  have hqt' : qt = 1 := by
    have h1 : c.B ^ qt ∣ c.B := by
      have h2 := hBt.trans hNAB
      exact (hA₀B.symm.pow_left (m := qt)).dvd_of_dvd_mul_left h2
    have h3 := natDegree_le_of_dvd h1 c.hB
    rw [natDegree_pow] at h3
    nlinarith
  rw [hqt', pow_one] at hBt
  have hjt : jt = c.e + 1 + c.m := by
    have h1 := Nat.mul_div_cancel' (c.dvd_top hct htop)
    rw [← hqt, hqt', mul_one] at h1
    omega
  -- `N₀ = n₁ + nT X^m`
  have hdegN0 : N₀.natDegree = c.m := by
    have h1 : jt = j + N₀.natDegree := by
      simp only [jt]
      rw [hN, natDegree_mul (pow_ne_zero _ X_ne_zero) hN₀, natDegree_X_pow]
    omega
  have hN0form := eq_binomial_of_coeff (by omega) hdegN0.le
    (fun i hi => c.dvd_of_coeff_N0 hN (by rw [hj]) hi)
  set n₁ := N₀.coeff 0
  set nT := N₀.coeff c.m
  have hn₁ : n₁ ≠ 0 := by simp only [n₁, coeff_zero_eq_eval_zero]; exact hN0
  have hnT : nT ≠ 0 := by
    have := leadingCoeff_ne_zero.mpr hN₀
    rwa [leadingCoeff, hdegN0] at this
  -- `n₁ r = -m`
  have hrel : (c.m : ℝ) + ((r' + 1 : ℕ) : ℝ) * n₁ = 0 := by
    have h1 := congrArg (eval 0) hT
    simp only [eval_mul, eval_add, eval_neg, eval_C, eval_X, zero_mul, add_zero] at h1
    rw [← coeff_zero_eq_eval_zero] at h1
    have h2 : (A₀.eval 0 * c.B.eval 0) * ((c.m : ℝ) + ((r' + 1 : ℕ) : ℝ) * n₁) = 0 := by
      linear_combination h1
    exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero hA₀ c.hB0)
  -- the logarithmic derivative identities
  set U := X * N₀
  have hU : U ≠ 0 := mul_ne_zero X_ne_zero hN₀
  have h1 : U * wronskian c.B c.A = (-C (c.m : ℝ)) * c.A * c.B := by
    have h2 := c.hW
    rw [hN, hj] at h2
    apply mul_left_cancel₀ (pow_ne_zero c.e (X_ne_zero : (X : ℝ[X]) ≠ 0))
    linear_combination h2
  obtain ⟨m', hm'⟩ : ∃ m', c.m = m' + 1 := ⟨c.m - 1, by omega⟩
  have h2 : U * derivative N₀ = (C (c.m : ℝ) * (N₀ - C n₁)) * N₀ := by
    have hd2 : derivative N₀ = C nT * (C (c.m : ℝ) * X ^ m') := by
      conv_lhs => rw [hN0form]
      rw [derivative_add, derivative_C, zero_add, derivative_C_mul, derivative_X_pow, hm',
        Nat.add_sub_cancel]
    have hN2 : N₀ - C n₁ = C nT * X ^ c.m := by
      conv_lhs => rw [hN0form]
      ring
    rw [hd2, hN2, hm', pow_succ]
    ring
  have h3 : U * derivative X = N₀ * X := by
    rw [derivative_X]
    ring
  have L1 := logDeriv_pow h1 c.m
  have L2 := logDeriv_pow (logDeriv_one_left h2) (r' + 1)
  have L3 := logDeriv_pow (logDeriv_one_right h3) ((r' + 1) * c.m)
  have L := logDeriv_mul (logDeriv_mul L1 L2) L3
  have hV : C (c.m : ℝ) * -C (c.m : ℝ) + C ((r' + 1 : ℕ) : ℝ) * (C (c.m : ℝ) * (N₀ - C n₁))
      + C (((r' + 1) * c.m : ℕ) : ℝ) * -N₀ = 0 := by
    have : C (c.m : ℝ) * -C (c.m : ℝ) + C ((r' + 1 : ℕ) : ℝ) * (C (c.m : ℝ) * (N₀ - C n₁))
        + C (((r' + 1) * c.m : ℕ) : ℝ) * -N₀
        = -C (c.m : ℝ) * C ((c.m : ℝ) + ((r' + 1 : ℕ) : ℝ) * n₁) := by
      simp only [Nat.cast_mul, C_mul, C_add]
      ring
    rw [this, hrel, C_0, mul_zero]
  rw [hV, zero_mul, zero_mul] at L
  simp only [one_pow, mul_one] at L
  have hQ : c.B ^ c.m * X ^ ((r' + 1) * c.m) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ c.hB) (pow_ne_zero _ X_ne_zero)
  have hW0 : wronskian (c.A ^ c.m * N₀ ^ (r' + 1)) (c.B ^ c.m * X ^ ((r' + 1) * c.m)) = 0 := by
    rw [← wronskian_neg_eq, (mul_eq_zero.mp L).resolve_left hU, neg_zero]
  obtain ⟨κ, hκ⟩ := eq_C_mul_of_wronskian_eq_zero hQ hW0
  -- `A₀` is constant
  have hκ' : A₀ ^ c.m * N₀ ^ (r' + 1) = C κ * c.B ^ c.m := by
    apply mul_left_cancel₀ (pow_ne_zero ((r' + 1) * c.m) (X_ne_zero : (X : ℝ[X]) ≠ 0))
    rw [hA, mul_pow, ← pow_mul] at hκ
    linear_combination hκ
  have hκ0 : κ ≠ 0 := by
    rintro rfl
    rw [C_0, zero_mul] at hκ'
    rcases mul_eq_zero.mp hκ' with h | h
    · exact (pow_ne_zero _ (fun h' => hA₀ (by rw [h', eval_zero]))) h
    · exact pow_ne_zero _ hN₀ h
  have hA₀u : IsUnit A₀ := by
    have h1 : A₀ ^ c.m ∣ C κ * c.B ^ c.m := ⟨N₀ ^ (r' + 1), hκ'.symm⟩
    have h2 := (hA₀B.pow (m := c.m) (n := c.m)).dvd_of_dvd_mul_right h1
    exact (isUnit_pow_iff (by omega)).mp
      (isUnit_of_dvd_unit h2 (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hκ0)))
  obtain ⟨a₀, ha₀, ha₀e⟩ := Polynomial.isUnit_iff.mp hA₀u
  have ha₀0 : a₀ ≠ 0 := ha₀.ne_zero
  -- `N₀ (r B - X B') = -m B`
  have hT2 : N₀ * (C ((r' + 1 : ℕ) : ℝ) * c.B - X * derivative c.B) = -(C (c.m : ℝ) * c.B) := by
    apply mul_left_cancel₀ (C_ne_zero.mpr ha₀0)
    rw [← ha₀e] at hT
    simp only [wronskian, derivative_C, mul_zero, zero_sub] at hT
    linear_combination hT
  obtain ⟨Cq, hCq⟩ := hBt
  have hCq2 : Cq * (C ((r' + 1 : ℕ) : ℝ) * c.B - X * derivative c.B) = -C (c.m : ℝ) := by
    apply mul_left_cancel₀ c.hB
    rw [hCq] at hT2
    linear_combination hT2
  have hCqu : IsUnit Cq := isUnit_of_dvd_unit ⟨_, hCq2.symm⟩ c.hCm.neg
  obtain ⟨γ, hγ, hγe⟩ := Polynomial.isUnit_iff.mp hCqu
  have hγ0 : γ ≠ 0 := hγ.ne_zero
  -- `B = γ⁻¹ N₀`
  have hBform : c.B = C (γ⁻¹ * nT) * X ^ c.m + C (γ⁻¹ * n₁) := by
    have h1 : c.B = C γ⁻¹ * N₀ := by
      rw [hCq, ← hγe, mul_comm c.B, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hγ0, C_1, one_mul]
    rw [h1]
    conv_lhs => rw [hN0form]
    simp only [C_mul]
    ring
  -- `r = m`
  have hrm : r' + 1 = c.m := by
    have h1 := congrArg (fun p => p.coeff c.m) hCq2
    rw [← hγe, coeff_C_mul, coeff_sub, coeff_C_mul, coeff_X_mul_derivative, coeff_neg,
      coeff_C, if_neg (by omega), neg_zero] at h1
    have hBm : c.B.coeff c.m ≠ 0 := by
      rw [hBform, coeff_add, coeff_C_mul_X_pow, if_pos rfl, coeff_C, if_neg (by omega), add_zero]
      exact mul_ne_zero (inv_ne_zero hγ0) hnT
    have h2 : γ * c.B.coeff c.m * (((r' + 1 : ℕ) : ℝ) - c.m) = 0 := by
      linear_combination h1
    have h3 := (mul_eq_zero.mp h2).resolve_left (mul_ne_zero hγ0 hBm)
    exact_mod_cast sub_eq_zero.mp h3
  have hAform : c.A = C a₀ * X ^ c.m + C 0 := by
    rw [hA, hrm, ← ha₀e, C_0, add_zero, mul_comm]
  exact c.mobius hAform hBform (Or.inr (mul_ne_zero (inv_ne_zero hγ0) hnT))

end NFCtx

end Alg

end ConservationLaws
