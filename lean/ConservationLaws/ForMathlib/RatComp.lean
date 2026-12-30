import ConservationLaws.ForMathlib.PolynomialResidue
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.Tactic.LinearCombination

/-!
# Rational functions of a polynomial

Three algebraic facts used in the proof of Theorem `app-thm:analytic` for polynomial activations
without biases (Appendix E, Section `pt-sec`, paragraph "Splitting at a layer of width one").

* `Polynomial.isUnit_of_comp_dvd_comp`, `Polynomial.exists_eq_comp_of_mul_comp_eq_comp`:
  a polynomial `g` which is a rational function `A(z)/B(z)` of a nonconstant polynomial `z` is a
  polynomial in `z` ("this function has no poles").
* `Polynomial.comp_eq_of_natDegree_comp_le`, `Polynomial.exists_eq_C_add_C_mul_of_mul_comp_eq_comp`:
  if moreover `deg g ≤ deg z`, then `g = α + β z`.
* `Polynomial.eq_shifted_pow_of_affine_mul_derivative`: a polynomial `σ` of degree `r ≥ 2` with
  `(α + β X) σ' = γ σ + γ'` and `(α, β) ≠ (0, 0)` is a shifted power `a (X - z₀)^r + c`.
-/

namespace Polynomial

variable {K : Type*} [Field K]

/-- If `A` and `B` are coprime and `B ∘ z ∣ A ∘ z`, then `B` is a unit, provided that `z` is not
constant. (Bézout: `U A + V B = 1` gives `(U ∘ z)(A ∘ z) + (V ∘ z)(B ∘ z) = 1`.) -/
theorem isUnit_of_comp_dvd_comp {A B z : K[X]} (hAB : IsCoprime A B) (hz : 0 < z.natDegree)
    (h : B.comp z ∣ A.comp z) : IsUnit B := by
  obtain ⟨U, V, hUV⟩ := hAB
  have hc : IsCoprime (A.comp z) (B.comp z) :=
    ⟨U.comp z, V.comp z, by rw [← mul_comp, ← mul_comp, ← add_comp, hUV, one_comp]⟩
  have hu : IsUnit (B.comp z) := hc.isUnit_of_dvd' h dvd_rfl
  have hB0 : B ≠ 0 := by rintro rfl; simp at hu
  have hdeg : (B.comp z).natDegree = 0 := natDegree_eq_zero_of_isUnit hu
  rw [natDegree_comp, mul_eq_zero] at hdeg
  have hB : B.natDegree = 0 := hdeg.resolve_right hz.ne'
  rw [isUnit_iff_degree_eq_zero, degree_eq_natDegree hB0, hB]
  rfl

/-- **A rational function of a nonconstant polynomial which is a polynomial has no poles.**
If `g (B ∘ z) = A ∘ z` with `B ≠ 0` and `z` not constant, then `g = Q ∘ z` for a polynomial
`Q`. -/
theorem exists_eq_comp_of_mul_comp_eq_comp {A B z g : K[X]} (hB : B ≠ 0)
    (hz : 0 < z.natDegree) (h : g * B.comp z = A.comp z) : ∃ Q : K[X], g = Q.comp z := by
  classical
  let _ := EuclideanDomain.gcdMonoid K[X]
  set D := GCDMonoid.gcd A B with hD
  have hD0 : D ≠ 0 := gcd_ne_zero_of_right hB
  set A' := A / D
  set B' := B / D
  have hA : A = D * A' := (EuclideanDomain.mul_div_cancel' hD0 (gcd_dvd_left A B)).symm
  have hB' : B = D * B' := (EuclideanDomain.mul_div_cancel' hD0 (gcd_dvd_right A B)).symm
  have hcop : IsCoprime A' B' := isCoprime_div_gcd_div_gcd hB
  have hDz : D.comp z ≠ 0 := by
    intro h0
    rcases comp_eq_zero_iff.mp h0 with h1 | ⟨-, h2⟩
    · exact hD0 h1
    · rw [h2, natDegree_C] at hz; exact lt_irrefl 0 hz
  have h' : g * B'.comp z = A'.comp z := by
    rw [hA, hB', mul_comp, mul_comp] at h
    refine mul_left_cancel₀ hDz ?_
    rw [← h]; ring
  obtain ⟨u, hu⟩ := isUnit_of_comp_dvd_comp hcop hz ⟨g, by rw [← h', mul_comm]⟩
  obtain ⟨b, hb0, hb⟩ : ∃ b : K, b ≠ 0 ∧ B' = C b := by
    have hdeg : B'.natDegree = 0 := natDegree_eq_zero_of_isUnit ⟨u, hu⟩
    refine ⟨B'.coeff 0, fun h0 => ?_, eq_C_of_natDegree_eq_zero hdeg⟩
    have : B' = 0 := by rw [eq_C_of_natDegree_eq_zero hdeg, h0, C_0]
    exact (u.ne_zero) (hu.trans this)
  refine ⟨C b⁻¹ * A', ?_⟩
  rw [mul_comp, C_comp, ← h', hb, C_comp, mul_comm g, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hb0,
    C_1, one_mul]

/-- **The degree bound.** If `Q ∘ z` has degree at most that of a nonconstant `z`, then `Q` is
affine, so that `Q ∘ z = α + β z` with `α = Q₀`, `β = Q₁`. -/
theorem comp_eq_of_natDegree_comp_le {R : Type*} [CommRing R] [NoZeroDivisors R] {Q z : R[X]}
    (hz : 0 < z.natDegree) (h : (Q.comp z).natDegree ≤ z.natDegree) :
    Q.comp z = C (Q.coeff 0) + C (Q.coeff 1) * z := by
  rw [natDegree_comp] at h
  have hQ : Q.natDegree ≤ 1 := by
    by_contra hQ
    push Not at hQ
    have : 2 * z.natDegree ≤ Q.natDegree * z.natDegree := Nat.mul_le_mul_right _ hQ
    omega
  conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hQ]
  simp only [add_comp, mul_comp, C_comp, X_comp]
  ring

/-- **The two steps together**, as used for `⟨π, ∇_ϑ z_ϑ(x)⟩` and for `(α + β z) σ'(z)`: a
polynomial `g` of degree at most `deg z` which is a rational function `A(z)/B(z)` of a
nonconstant polynomial `z` is of the form `α + β z`. -/
theorem exists_eq_C_add_C_mul_of_mul_comp_eq_comp {A B z g : K[X]} (hB : B ≠ 0)
    (hz : 0 < z.natDegree) (h : g * B.comp z = A.comp z) (hg : g.natDegree ≤ z.natDegree) :
    ∃ α β : K, g = C α + C β * z := by
  obtain ⟨Q, rfl⟩ := exists_eq_comp_of_mul_comp_eq_comp hB hz h
  exact ⟨_, _, comp_eq_of_natDegree_comp_le hz hg⟩

/-- **A shifted power from a first-order identity.** Let `σ` have degree `r ≥ 2` over a field of
characteristic zero, and let `(α + β X) σ' = γ σ + γ'` with `α ≠ 0` or `β ≠ 0`. Then `β ≠ 0`,
`γ = r β`, and `σ = a (X - z₀)^r + c` with `z₀ = -α/β`, `a` the leading coefficient of `σ` and
`c = σ(z₀)`; moreover `γ' = -γ c`. -/
theorem eq_shifted_pow_of_affine_mul_derivative [CharZero K] {σ : K[X]} {r : ℕ}
    (hr : σ.natDegree = r) (hr2 : 2 ≤ r) {α β γ γ' : K} (hαβ : α ≠ 0 ∨ β ≠ 0)
    (h : (C α + C β * X) * derivative σ = C γ * σ + C γ') :
    β ≠ 0 ∧ γ = r * β ∧
      σ = C σ.leadingCoeff * (X - C (-α / β)) ^ r + C (σ.eval (-α / β)) ∧
      γ' = -γ * σ.eval (-α / β) := by
  have hσ0 : σ ≠ 0 := by rintro rfl; simp at hr; omega
  have hlc : σ.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hσ0
  have hlc' : σ.coeff r = σ.leadingCoeff := by rw [← hr]; rfl
  have hr1 : σ.coeff (r + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  -- the coefficients of `X^r` and `X^(r-1)` of both sides
  have hcoef : ∀ k : ℕ, ((C α + C β * X) * derivative σ).coeff (k + 1)
      = α * (σ.coeff (k + 2) * (k + 2)) + β * (σ.coeff (k + 1) * (k + 1)) := by
    intro k
    rw [add_mul, coeff_add, mul_assoc, coeff_C_mul, coeff_C_mul, coeff_X_mul, coeff_derivative,
      coeff_derivative]
    push_cast; ring
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  have hk1 : σ.coeff (k + 2) = 0 := hr1
  have hR : (C γ * σ + C γ').coeff (k + 1) = γ * σ.leadingCoeff := by
    rw [coeff_add, coeff_C_mul, coeff_C]
    simp only [Nat.add_one_ne_zero, ↓reduceIte, add_zero, hlc']
  have e1 := (hcoef k).symm.trans ((congrArg (fun p => p.coeff (k + 1)) h).trans hR)
  rw [hk1, hlc'] at e1
  -- `γ = (k + 1) β`
  have hγ : γ = ((k + 1 : ℕ) : K) * β := by
    push_cast
    apply mul_right_cancel₀ hlc
    linear_combination -e1
  have hβ : β ≠ 0 := by
    intro hβ0
    have hα : α ≠ 0 := hαβ.resolve_right (not_not.mpr hβ0)
    have hγ0 : γ = 0 := by rw [hγ, hβ0, mul_zero]
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hR' : (C γ * σ + C γ').coeff (j + 1) = 0 := by
      rw [coeff_add, coeff_C_mul, coeff_C]
      simp only [Nat.add_one_ne_zero, ↓reduceIte, add_zero, hγ0, zero_mul]
    have e2 := (hcoef j).symm.trans ((congrArg (fun p => p.coeff (j + 1)) h).trans hR')
    rw [show j + 2 = j + 1 + 1 by ring, hlc', hβ0] at e2
    have : α * σ.leadingCoeff * ((j : K) + 2) = 0 := by linear_combination e2
    rcases mul_eq_zero.mp this with h3 | h3
    · exact mul_ne_zero hα hlc h3
    · have : ((j + 2 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast at this; exact this h3
  set z₀ := -α / β with hz₀
  have hlin : C α + C β * X = C β * (X - C z₀) := by
    rw [hz₀, mul_sub, ← C_mul, mul_div_cancel₀ _ hβ, C_neg]; ring
  have hE : (X - C z₀) * derivative σ - C ((k + 1 : ℕ) : K) * σ = C (γ' / β) := by
    have h2 := congrArg (fun p => C β⁻¹ * p) h
    simp only [hlin, hγ] at h2
    rw [C_mul] at h2
    rw [div_eq_inv_mul, C_mul]
    have : C β⁻¹ * C β = (1 : K[X]) := by rw [← C_mul, inv_mul_cancel₀ hβ, C_1]
    linear_combination h2 + (-((X - C z₀) * derivative σ) + C ((k + 1 : ℕ) : K) * σ) * this
  refine ⟨hβ, hγ, eq_C_mul_X_sub_C_pow_add_C_of_euler hr (Nat.succ_pos k) hE, ?_⟩
  have h3 := congrArg (eval z₀) h
  simp only [eval_mul, eval_add, eval_C, eval_X, hz₀] at h3
  rw [mul_div_cancel₀ _ hβ] at h3
  linear_combination -h3
