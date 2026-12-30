/-
The chain rule for partial derivatives of a substitution of multivariate polynomials, and its
consequences for the substitution `scaleZero` (scaled variables set to zero).
-/
import ConservationLaws.ForMathlib.SlopeScaling

open Finset

namespace MvPolynomial

variable {σ τ R : Type*} [CommRing R]

/-- **Chain rule**: `∂ᵢ (p ∘ f) = ∑ⱼ (∂ⱼ p ∘ f) ∂ᵢ fⱼ`. -/
theorem pderiv_aeval [Fintype σ] [DecidableEq σ] (f : σ → MvPolynomial τ R)
    (p : MvPolynomial σ R) (i : τ) :
    pderiv i (aeval f p) = ∑ j, aeval f (pderiv j p) * pderiv i (f j) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [algebraMap_eq]
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, sum_add_distrib]
  | mul_X p j hp =>
    have key : ∀ b, aeval f (pderiv b (p * X j)) * pderiv i (f b) =
        aeval f (pderiv b p) * pderiv i (f b) * f j +
          (if b = j then aeval f p * pderiv i (f j) else 0) := by
      intro b
      rw [Derivation.leibniz, pderiv_X, smul_eq_mul, smul_eq_mul]
      by_cases hb : b = j
      · subst hb; simp; ring
      · simp [Ne.symm hb, hb]; ring
    simp only [key, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
    rw [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul, ← sum_mul]
    ring

/-- **Chain rule** for an arbitrary derivation: `D (p ∘ f) = ∑ⱼ (∂ⱼ p ∘ f) D fⱼ`. -/
theorem _root_.Derivation.map_aeval_mvPolynomial [Fintype σ] [DecidableEq σ] {A : Type*}
    [CommRing A] [Algebra R A] (D : Derivation R A A) (f : σ → A) (p : MvPolynomial σ R) :
    D (aeval f p) = ∑ j, aeval f (pderiv j p) * D (f j) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, sum_add_distrib]
  | mul_X p j hp =>
    have key : ∀ b, aeval f (pderiv b (p * X j)) * D (f b) =
        aeval f (pderiv b p) * D (f b) * f j +
          (if b = j then aeval f p * D (f j) else 0) := by
      intro b
      rw [Derivation.leibniz, pderiv_X, smul_eq_mul, smul_eq_mul]
      by_cases hb : b = j
      · subst hb; simp; ring
      · simp [Ne.symm hb, hb]; ring
    simp only [key, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
    rw [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul, ← sum_mul]
    ring

section ScaleZero

variable {k : Type*} [Field k] [Fintype σ] [DecidableEq σ] (s : σ → Prop) [DecidablePred s]

/-- `p(0, x)` does not depend on the scaled variables. -/
theorem pderiv_scaleZero_of_scaled {i : σ} (hi : s i) (p : MvPolynomial σ k) :
    pderiv i (scaleZero s p) = 0 := by
  rw [scaleZero, pderiv_aeval]
  refine sum_eq_zero fun j _ => ?_
  by_cases hj : s j
  · simp [hj]
  · have : j ≠ i := fun e => hj (e ▸ hi)
    simp [hj, pderiv_X_of_ne this]

/-- Derivatives in the unscaled variables commute with `p ↦ p(0, x)`. -/
theorem pderiv_scaleZero_of_not_scaled {i : σ} (hi : ¬ s i) (p : MvPolynomial σ k) :
    pderiv i (scaleZero s p) = scaleZero s (pderiv i p) := by
  rw [scaleZero, pderiv_aeval, sum_eq_single i]
  · simp [hi]
  · intro j _ hj
    by_cases hsj : s j
    · simp [hsj]
    · simp [hsj, pderiv_X_of_ne hj]
  · simp

end ScaleZero

end MvPolynomial
