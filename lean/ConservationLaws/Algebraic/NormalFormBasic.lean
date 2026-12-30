/-
Section `an-rad` of Appendix `sec:appendix-analytic` (sections/appendix/c2-analytic.tex), the
normal form of "Allowing moving coefficients" (Lemma A1 of the blueprint `paths`): the
top and lowest exponents of `R = -N/X^e`, read off `N · W(B, A) = -m X^e A B`.
-/
import ConservationLaws.Algebraic.NormalFormSetup

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ConservationLaws

namespace Alg

open scoped Topology Classical
open Polynomial Filter ConservationLaws.Dilation ConservationLaws.AnalyticStatement

/-- The Möbius alternative of `algRadNormalForm` (the paper's path case `σ^m = M(z^m)`). -/
def MobiusNF (σ : ℝ → ℝ) : Prop :=
  ∃ (m : ℕ) (a b c d : ℝ), 2 ≤ m ∧
    (∀ k : ℕ, 1 ≤ k → k < m → ¬ IsRat (fun z => σ z ^ k)) ∧
    d ≠ 0 ∧ a * d - b * c ≠ 0 ∧ (b ≠ 0 ∨ c ≠ 0) ∧
    ∀ z, (c * z ^ m + d) * σ z ^ m = a * z ^ m + b

namespace NFCtx

variable {σ : ℝ → ℝ} {P1 P2 : ℝ[X]} (c : NFCtx σ P1 P2)

theorem hB : c.B ≠ 0 := fun h => c.hB0 (by rw [h, eval_zero])

theorem hBX : IsCoprime c.B X := isCoprime_X_of_eval c.hB0

theorem hm0 : (c.m : ℝ) ≠ 0 := by
  have := c.hm
  exact_mod_cast (show c.m ≠ 0 by omega)

theorem hCm : IsUnit (C (c.m : ℝ)) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr c.hm0)

theorem hrhs : C (c.m : ℝ) * X ^ c.e * c.A * c.B ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr c.hm0) (pow_ne_zero _ X_ne_zero)) c.hA)
    c.hB

theorem hWne : wronskian c.B c.A ≠ 0 := by
  intro h
  have := c.hW
  rw [h, mul_zero, zero_eq_neg] at this
  exact c.hrhs this

/-- The Möbius output, from `A = a X^m + b`, `B = c X^m + d`. -/
theorem mobius {a b c' d : ℝ} (hA : c.A = C a * X ^ c.m + C b)
    (hBe : c.B = C c' * X ^ c.m + C d) (hbc : b ≠ 0 ∨ c' ≠ 0) : MobiusNF σ := by
  have hd : d ≠ 0 := by
    have := c.hB0
    rw [hBe] at this
    have h0 : (0 : ℝ) ^ c.m = 0 := zero_pow (by have := c.hm; omega)
    simpa [h0] using this
  refine ⟨c.m, a, b, c', d, c.hm, c.hmin, hd, ?_, hbc, fun z => ?_⟩
  · intro hdet
    apply c.hWne
    have h1 : C d * c.A = C b * c.B := by
      rw [hA, hBe]
      have : a * d = b * c' := by linarith
      simp only [mul_add, ← mul_assoc, ← C_mul, mul_comm d a, this, mul_comm d b]
    have h2 : C d * wronskian c.B c.A = 0 := by
      rw [← wronskian_C_mul_right, h1, wronskian_C_mul_right, wronskian_self_eq_zero, mul_zero]
    exact (mul_eq_zero.mp h2).resolve_left (C_ne_zero.mpr hd)
  · have := c.hS z
    rw [hA, hBe] at this
    simpa using this

/-- The top exponent of `R` is `1` when `deg A ≠ deg B`. -/
theorem top_ne (hd : c.A.natDegree ≠ c.B.natDegree) : c.N.natDegree = c.e + 1 := by
  have h1 := congrArg natDegree c.hW
  have hw := natDegree_wronskian_of_ne c.hB c.hA (Ne.symm hd)
  rw [natDegree_neg, natDegree_mul c.hN c.hWne, hw.1,
    natDegree_mul (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr c.hm0) (pow_ne_zero _ X_ne_zero))
      c.hA) c.hB,
    natDegree_mul (mul_ne_zero (C_ne_zero.mpr c.hm0) (pow_ne_zero _ X_ne_zero)) c.hA,
    natDegree_C_mul_X_pow _ _ c.hm0] at h1
  omega

/-- The top exponent of `R` is `> 1` when `deg A = deg B`; then `deg B ≥ 1`. -/
theorem top_eq (hd : c.A.natDegree = c.B.natDegree) :
    c.e + 1 < c.N.natDegree ∧ 1 ≤ c.B.natDegree := by
  have h1 := congrArg natDegree c.hW
  have hlt := natDegree_wronskian_lt_add c.hWne
  have hc := coeff_wronskian_natDegree c.B c.A
  rw [hd, sub_self, zero_mul, zero_mul] at hc
  have hne : (wronskian c.B c.A).natDegree ≠ c.B.natDegree + c.B.natDegree - 1 := by
    intro h
    apply c.hWne
    rw [← leadingCoeff_eq_zero, leadingCoeff, h]
    exact hc
  rw [natDegree_neg, natDegree_mul c.hN c.hWne,
    natDegree_mul (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr c.hm0) (pow_ne_zero _ X_ne_zero))
      c.hA) c.hB,
    natDegree_mul (mul_ne_zero (C_ne_zero.mpr c.hm0) (pow_ne_zero _ X_ne_zero)) c.hA,
    natDegree_C_mul_X_pow _ _ c.hm0] at h1
  rw [hd] at h1 hlt
  constructor <;> omega

/-- The exponents of `R` are `≡ 1 mod m`, above `1`. -/
theorem dvd_top {j : ℕ} (hj : c.N.coeff j ≠ 0) (h : c.e + 1 < j) :
    c.m ∣ j - c.e - 1 := by
  have := c.hmod j hj
  rw [Nat.sub_sub]
  exact (Nat.modEq_iff_dvd' h.le).mp this.symm

/-- The exponents of `R` are `≡ 1 mod m`, below `1`. -/
theorem dvd_bot {j : ℕ} (hj : c.N.coeff j ≠ 0) (h : j < c.e + 1) :
    c.m ∣ c.e + 1 - j :=
  (Nat.modEq_iff_dvd' h.le).mp (c.hmod j hj)

/-- The lowest exponent of `R` is `1` when `A(0) = 0`; the relation divided by `X^{e+r}`. -/
theorem bot_zero {j : ℕ} {N₀ : ℝ[X]} (hN : c.N = X ^ j * N₀) (hN0 : N₀.eval 0 ≠ 0) {r : ℕ}
    {A₀ : ℝ[X]} (hA : c.A = X ^ (r + 1) * A₀) (hA0 : A₀.eval 0 ≠ 0) :
    j = c.e + 1 ∧
      N₀ * (C ((r + 1 : ℕ) : ℝ) * A₀ * c.B + X * wronskian c.B A₀) = -(C (c.m : ℝ) * A₀ * c.B) := by
  have h1 := c.hW
  rw [hA, wronskian_X_pow_mul, hN] at h1
  set T := C ((r + 1 : ℕ) : ℝ) * A₀ * c.B + X * wronskian c.B A₀
  have hT0 : T.eval 0 ≠ 0 := by
    simp only [T, eval_add, eval_mul, eval_C, eval_X, zero_mul, add_zero]
    refine mul_ne_zero (mul_ne_zero ?_ hA0) c.hB0
    exact_mod_cast Nat.succ_ne_zero r
  have h2 : X ^ (j + r) * (N₀ * T) = X ^ (c.e + r + 1) * (-(C (c.m : ℝ) * A₀ * c.B)) := by
    rw [pow_add, pow_add, pow_add, pow_one]
    linear_combination h1
  have hj : j + r = c.e + r + 1 := by
    refine eq_of_X_pow_mul_eq_X_pow_mul ?_ ?_ h2
    · rw [eval_mul]
      exact mul_ne_zero hN0 hT0
    · simp only [eval_neg, eval_mul, eval_C, neg_ne_zero]
      exact mul_ne_zero (mul_ne_zero c.hm0 hA0) c.hB0
  refine ⟨by omega, ?_⟩
  rw [hj] at h2
  exact mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) h2

/-- The lowest exponent of `R` is `< 0` when `A(0) ≠ 0`. -/
theorem bot_ne {j : ℕ} {N₀ : ℝ[X]} (hN : c.N = X ^ j * N₀) (hN0 : N₀.eval 0 ≠ 0)
    (hA0 : c.A.eval 0 ≠ 0) : j < c.e := by
  obtain ⟨t, W₀, hW₀, hW₀0⟩ := exists_eq_X_pow_mul_eval_zero_ne_zero c.hWne
  have h1 := c.hW
  rw [hN, hW₀] at h1
  have h2 : X ^ (j + t) * (N₀ * W₀) = X ^ c.e * (-(C (c.m : ℝ) * c.A * c.B)) := by
    rw [pow_add]
    linear_combination h1
  have hj : j + t = c.e := by
    refine eq_of_X_pow_mul_eq_X_pow_mul ?_ ?_ h2
    · rw [eval_mul]
      exact mul_ne_zero hN0 hW₀0
    · simp only [eval_neg, eval_mul, eval_C, neg_ne_zero]
      exact mul_ne_zero (mul_ne_zero c.hm0 hA0) c.hB0
  have hne : j ≠ c.e := by
    intro h
    apply hN0
    have h3 : c.N.coeff (0 + j) = N₀.coeff 0 := by rw [hN, coeff_X_pow_mul]
    rw [zero_add, h, c.hNe, coeff_zero_eq_eval_zero] at h3
    exact h3.symm
  omega

/-- `N₀ ∣ A B` where `N = X^j N₀`, `N₀(0) ≠ 0`. -/
theorem N0_dvd {j : ℕ} {N₀ : ℝ[X]} (hN : c.N = X ^ j * N₀) (hN0 : N₀.eval 0 ≠ 0) :
    N₀ ∣ c.A * c.B := by
  have hX : IsCoprime N₀ (X ^ c.e) := (isCoprime_X_of_eval hN0).pow_right
  have h1 : N₀ ∣ X ^ c.e * (-(C (c.m : ℝ)) * (c.A * c.B)) := by
    refine ⟨X ^ j * wronskian c.B c.A, ?_⟩
    have := c.hW
    rw [hN] at this
    linear_combination -this
  have h2 := hX.dvd_of_dvd_mul_left h1
  exact (IsUnit.dvd_mul_left (c.hCm.neg) ).mp h2

/-- The coefficients of `N = X^j N₀`. -/
theorem coeff_N {j : ℕ} {N₀ : ℝ[X]} (hN : c.N = X ^ j * N₀) (i : ℕ) :
    c.N.coeff (i + j) = N₀.coeff i := by
  rw [hN, coeff_X_pow_mul]

end NFCtx

end Alg

end ConservationLaws
