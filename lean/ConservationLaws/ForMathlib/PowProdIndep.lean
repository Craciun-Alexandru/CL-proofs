/-
Products of powers of two real variables with distinct exponent pairs are linearly independent
functions on `ℝ × ℝ`.
-/
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Basic.Real.Basic

open MvPolynomial

/-- The functions `(p, q) ↦ k_i p^{a_i} q^{b_i}` with nonzero `k_i` and pairwise distinct exponent
pairs `(a_i, b_i)` are linearly independent. -/
theorem linearIndependent_fun_pow_mul_pow {ι : Type*} [Fintype ι] (k : ι → ℝ)
    (hk : ∀ i, k i ≠ 0) (a b : ι → ℕ) (hinj : ∀ i j, a i = a j → b i = b j → i = j) :
    LinearIndependent ℝ fun i => fun x : ℝ × ℝ => k i * x.1 ^ a i * x.2 ^ b i := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  set m : ι → Fin 2 →₀ ℕ := fun i => Finsupp.single 0 (a i) + Finsupp.single 1 (b i) with hm
  have hminj : ∀ i, m i = m j → i = j := by
    intro i h
    have h0 := congrArg (fun f => f 0) h
    have h1 := congrArg (fun f => f 1) h
    simp only [hm] at h0 h1
    simp at h0 h1
    exact hinj i j h0 h1
  set P : MvPolynomial (Fin 2) ℝ := ∑ i, monomial (m i) (c i * k i) with hP
  have hmon : ∀ i, (monomial (m i) (c i * k i) : MvPolynomial (Fin 2) ℝ)
      = C (c i * k i) * X 0 ^ a i * X 1 ^ b i := by
    intro i
    rw [hm, X_pow_eq_monomial, X_pow_eq_monomial, C_mul_monomial, monomial_mul_monomial]
    simp
  have hinf : Infinite ℝ := Infinite.of_injective (Nat.cast : ℕ → ℝ) Nat.cast_injective
  have hP0 : P = 0 := by
    apply MvPolynomial.funext
    intro x
    have h := congrFun hc (x 0, x 1)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
    simp only [hP, map_sum, hmon, map_mul, map_pow, eval_C, eval_X, map_zero]
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hcoeff := congrArg (fun Q : MvPolynomial (Fin 2) ℝ => Q.coeff (m j)) hP0
  simp only [hP, coeff_sum, coeff_monomial, AddMonoidAlgebra.coeff_zero, FunLike.coe_zero,
    Pi.zero_apply] at hcoeff
  rw [Finset.sum_eq_single j (fun i _ hij => by rw [ite_eq_right]; exact fun h => hij (hminj i h.symm))
    (by simp), ite_eq_left rfl] at hcoeff
  exact (mul_eq_zero.mp hcoeff).resolve_right (hk j)
