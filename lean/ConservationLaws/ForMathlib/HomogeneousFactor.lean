/-
Copyright 2026 Alexandru Craciun.
Released under the Apache License 2.0, see the file LICENSE.
-/
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Divisors of weighted homogeneous polynomials

Lemma HOMFAC of the blueprint `polynomial-b2` §2.5 (WP-B4): over a domain, with weights in
`ℕ`, a divisor of a nonzero weighted homogeneous polynomial is weighted homogeneous.

The proof uses the grading map `gradeMap w : MvPolynomial σ R →ₐ[R] (MvPolynomial σ R)[T]`,
`X i ↦ X i · T^{w i}`, whose `T^j`-coefficient is the weighted homogeneous component of degree
`j`. A polynomial is weighted homogeneous iff its image has a single `T`-power; in the
polynomial ring over a domain, natural degree and trailing degree are additive, so the factors of
a product with a single `T`-power have a single `T`-power.
-/

set_option linter.deprecated false

namespace MvPolynomial

open Polynomial

variable {R σ : Type*} [CommRing R] (w : σ → ℕ)

/-- The grading map `X i ↦ X i · T^{w i}`. -/
noncomputable def gradeMap : MvPolynomial σ R →ₐ[R] Polynomial (MvPolynomial σ R) :=
  aeval fun i => Polynomial.C (X i) * Polynomial.X ^ (w i)

theorem gradeMap_monomial (d : σ →₀ ℕ) (c : R) :
    gradeMap w (monomial d c) = Polynomial.C (monomial d c) * Polynomial.X ^ (Finsupp.weight w d) := by
  rw [gradeMap, aeval_monomial, monomial_eq]
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, ← pow_mul, Polynomial.algebraMap_apply,
    map_mul, map_prod, map_pow, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul,
    Finset.prod_pow_eq_pow_sum, MvPolynomial.algebraMap_eq]
  rw [mul_assoc]
  congr 3
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem coeff_gradeMap (φ : MvPolynomial σ R) (j : ℕ) :
    (gradeMap w φ).coeff j = weightedHomogeneousComponent w j φ := by
  classical
  induction φ using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [gradeMap_monomial, Polynomial.coeff_C_mul_X_pow]
    ext d'
    rw [coeff_weightedHomogeneousComponent]
    simp only [coeff_monomial]
    split_ifs <;> aesop
  | add p q hp hq =>
    rw [map_add, Polynomial.coeff_add, hp, hq, map_add]

variable {w}

theorem coeff_gradeMap_ne_zero {φ : MvPolynomial σ R} {d : σ →₀ ℕ} (hd : φ.coeff d ≠ 0) :
    (gradeMap w φ).coeff (Finsupp.weight w d) ≠ 0 := by
  classical
  rw [coeff_gradeMap]
  intro h
  apply hd
  have := congrArg (fun f : MvPolynomial σ R => f.coeff d) h
  simpa [coeff_weightedHomogeneousComponent] using this

theorem gradeMap_eq_of_isWeightedHomogeneous {φ : MvPolynomial σ R} {e : ℕ}
    (hφ : IsWeightedHomogeneous w φ e) :
    gradeMap w φ = Polynomial.C φ * Polynomial.X ^ e := by
  classical
  refine Polynomial.ext fun j => ?_
  rw [coeff_gradeMap, Polynomial.coeff_C_mul_X_pow]
  ext d
  rw [coeff_weightedHomogeneousComponent]
  by_cases hj : j = e
  · subst hj; rw [if_pos rfl]
    by_cases hd : φ.coeff d = 0
    · rw [hd]; split_ifs <;> rfl
    · rw [if_pos (hφ hd)]
  · simp only [if_neg hj, MvPolynomial.coeff_zero]
    split_ifs with h
    · by_contra hd; exact hj (h.symm.trans (hφ hd))
    · rfl

variable [IsDomain R]

/-- **HOMFAC**: over a domain, with weights in `ℕ`, a divisor of a nonzero weighted homogeneous
polynomial is weighted homogeneous. -/
theorem IsWeightedHomogeneous.of_dvd {p q : MvPolynomial σ R} {e : ℕ}
    (hp : IsWeightedHomogeneous w p e) (hp0 : p ≠ 0) (hq : q ∣ p) :
    ∃ e', IsWeightedHomogeneous w q e' := by
  classical
  obtain ⟨q', rfl⟩ := hq
  have hq0 : q ≠ 0 := left_ne_zero_of_mul hp0
  have hq'0 : q' ≠ 0 := right_ne_zero_of_mul hp0
  have hne : ∀ φ : MvPolynomial σ R, φ ≠ 0 → gradeMap w φ ≠ 0 := fun φ hφ h => by
    obtain ⟨d, hd⟩ := ne_zero_iff.mp hφ
    exact coeff_gradeMap_ne_zero hd (by rw [h, Polynomial.coeff_zero])
  have hP := gradeMap_eq_of_isWeightedHomogeneous hp
  rw [map_mul] at hP
  have hM : (Polynomial.C (q * q') * Polynomial.X ^ e : Polynomial (MvPolynomial σ R))
      = Polynomial.monomial e (q * q') := by rw [Polynomial.C_mul_X_pow_eq_monomial]
  have hdeg := congrArg Polynomial.natDegree hP
  have htr := congrArg Polynomial.natTrailingDegree hP
  rw [Polynomial.natDegree_mul (hne q hq0) (hne q' hq'0), hM,
    Polynomial.natDegree_monomial, if_neg hp0] at hdeg
  rw [Polynomial.natTrailingDegree_mul' (mul_ne_zero
      (mt Polynomial.trailingCoeff_eq_zero.mp (hne q hq0))
      (mt Polynomial.trailingCoeff_eq_zero.mp (hne q' hq'0))), hM,
    Polynomial.natTrailingDegree_monomial hp0] at htr
  have h1 := Polynomial.natTrailingDegree_le_natDegree (gradeMap w q)
  have h2 := Polynomial.natTrailingDegree_le_natDegree (gradeMap w q')
  refine ⟨(gradeMap w q).natDegree, fun d hd => ?_⟩
  have hc := coeff_gradeMap_ne_zero (w := w) hd
  have l1 := Polynomial.le_natDegree_of_ne_zero hc
  have l2 := Polynomial.natTrailingDegree_le_of_ne_zero hc
  omega

end MvPolynomial
