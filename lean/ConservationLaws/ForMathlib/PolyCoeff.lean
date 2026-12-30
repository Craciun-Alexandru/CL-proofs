/-
Coefficients of compositions of real polynomials, used for the frame of degree `s ≥ 3` of the
polynomial case (`Poly/SWitness.lean`): `(p ∘ (a X)).coeff k = a^k p_k`,
`(K ∘ (a + b X)).coeff k = (∂^{(k)} K)(a) b^k` (Hasse derivative), and the coefficients of
`K ∘ G` below `X^s` only depend on `G` modulo `X^s`.
-/
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Derivative

namespace Polynomial

variable {R : Type*} [CommRing R]

theorem coeff_comp_C_mul_X (p : R[X]) (a : R) (k : ℕ) :
    (p.comp (C a * X)).coeff k = a ^ k * p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp, coeff_add, hp, hq, coeff_add, mul_add]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, X_pow_comp, mul_pow, ← C_pow,
      ← mul_assoc, ← C_mul, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    split_ifs with h
    · subst h; ring
    · ring

theorem coeff_comp_C_add_C_mul_X (K : R[X]) (a b : R) (k : ℕ) :
    (K.comp (C a + C b * X)).coeff k = (hasseDeriv k K).eval a * b ^ k := by
  have e : K.comp (C a + C b * X) = (taylor a K).comp (C b * X) := by
    rw [taylor_apply, comp_assoc, add_comp, X_comp, C_comp, add_comm]
  rw [e, coeff_comp_C_mul_X, taylor_coeff, mul_comm]

/-- The coefficients of `K ∘ A` below `X^s` only depend on `A` modulo `X^s`. -/
theorem coeff_comp_eq_of_X_pow_dvd (K A B : R[X]) {s : ℕ} (h : X ^ s ∣ A - B) {k : ℕ}
    (hk : k < s) : (K.comp A).coeff k = (K.comp B).coeff k := by
  have h1 : A - B ∣ K.comp A - K.comp B := by
    have := sub_dvd_eval_sub A B (K.map C)
    simpa [eval_map, comp] using this
  have h2 := (X_pow_dvd_iff.mp (dvd_trans h h1)) k hk
  rw [coeff_sub, sub_eq_zero] at h2
  exact h2

/-- **The coefficient of `t^{n+1}` in `P'(x t) K(G(t))`** when `P` and `G` have no
coefficients in degrees `2, …, n + 1`. -/
theorem coeff_derivative_comp_mul_comp (P K G : R[X]) (n : ℕ) (x : R)
    (hP : ∀ k, 2 ≤ k → k < n + 2 → P.coeff k = 0) (hG : ∀ k, 2 ≤ k → k < n + 2 → G.coeff k = 0) :
    ((derivative P).comp (C x * X) * K.comp G).coeff (n + 1)
      = P.coeff 1 * ((hasseDeriv (n + 1) K).eval (G.coeff 0) * G.coeff 1 ^ (n + 1))
        + x ^ (n + 1) * (P.coeff (n + 2) * ((n + 1 : ℕ) + 1)) * K.eval (G.coeff 0) := by
  have hF : (K.comp G).coeff (n + 1) = (K.comp (C (G.coeff 0) + C (G.coeff 1) * X)).coeff (n + 1) := by
    refine coeff_comp_eq_of_X_pow_dvd K G _ (s := n + 2) (X_pow_dvd_iff.mpr fun d hd => ?_) (by omega)
    rcases d with _ | _ | d
    · simp
    · simp
    · rw [coeff_sub, hG (d + 2) (by omega) hd]
      simp
  have hF0 : (K.comp G).coeff 0 = K.eval (G.coeff 0) := by
    rw [coeff_zero_eq_eval_zero, eval_comp, ← coeff_zero_eq_eval_zero]
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_succ', Finset.sum_eq_zero]
  · simp only [coeff_comp_C_mul_X, coeff_derivative, Nat.sub_zero, Nat.sub_self, hF, hF0,
      coeff_comp_C_add_C_mul_X]
    push_cast
    ring
  · intro i hi
    rw [Finset.mem_range] at hi
    rw [coeff_comp_C_mul_X, coeff_derivative, hP (i + 1 + 1) (by omega) (by omega)]
    simp

end Polynomial
