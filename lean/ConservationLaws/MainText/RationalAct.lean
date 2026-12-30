/-
Rational activations, the second hypothesis of Theorem `thm:conv` (b) (sections/results.tex).

`IsRationalFun σ`: `σ(z) = P(z)/Q(z)` with polynomials `P`, `Q ≠ 0` at every real `z` with
`Q(z) ≠ 0`. For a continuous `σ` this is the library's `AnalyticStatement.IsRat σ` (a quotient
`P/Q` with `Q` without real zeros, everywhere): reduce the fraction; a real zero of the reduced
denominator would be a zero of the reduced numerator, by continuity.
-/
import ConservationLaws.AnalyticCases
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Topology.Algebra.Module.Cardinality

namespace ConservationLaws

namespace MainText

open Polynomial Set

/-- **`σ` is a rational function**: `σ(z) = P(z)/Q(z)` with polynomials `P` and `Q ≠ 0` at every
real `z` at which `Q` does not vanish. -/
def IsRationalFun (σ : ℝ → ℝ) : Prop :=
  ∃ P Q : ℝ[X], Q ≠ 0 ∧ ∀ z : ℝ, Q.eval z ≠ 0 → σ z = P.eval z / Q.eval z

/-- A continuous rational function has a representation `P/Q` with `Q` without real zeros. -/
theorem isRationalFun_iff_isRat {σ : ℝ → ℝ} (hσ : Continuous σ) :
    IsRationalFun σ ↔ AnalyticStatement.IsRat σ := by
  constructor
  · rintro ⟨P, Q, hQ, h⟩
    set G := GCDMonoid.gcd P Q
    have hG : G ≠ 0 := gcd_ne_zero_of_right hQ
    set P' := P / G
    set Q' := Q / G
    have hP : P = G * P' := (EuclideanDomain.mul_div_cancel' hG (GCDMonoid.gcd_dvd_left P Q)).symm
    have hQ' : Q = G * Q' :=
      (EuclideanDomain.mul_div_cancel' hG (GCDMonoid.gcd_dvd_right P Q)).symm
    obtain ⟨a, b, hab⟩ := isCoprime_div_gcd_div_gcd (p := P) hQ
    have hfin : {z : ℝ | Q.IsRoot z}.Finite := Polynomial.finite_setOfPred_isRoot hQ
    have hdense : Dense {z : ℝ | Q.IsRoot z}ᶜ := hfin.countable.dense_compl ℝ
    have hcont1 : Continuous fun z => σ z * Q'.eval z := hσ.mul Q'.continuous
    have hmul : (fun z => σ z * Q'.eval z) = fun z => P'.eval z := by
      refine hcont1.ext_on hdense P'.continuous fun z hz => ?_
      have hz' : Q.eval z ≠ 0 := hz
      have hGQ : G.eval z * Q'.eval z ≠ 0 := by rwa [hQ', eval_mul] at hz'
      have hGz : G.eval z ≠ 0 := left_ne_zero_of_mul hGQ
      have hQz : Q'.eval z ≠ 0 := right_ne_zero_of_mul hGQ
      simp only
      rw [h z hz', hP, hQ', eval_mul, eval_mul]
      field_simp
    have hroot : ∀ z, Q'.eval z ≠ 0 := by
      intro z hz
      have h1 := congrFun hmul z
      simp only [hz, mul_zero] at h1
      have h2 : a.eval z * P'.eval z + b.eval z * Q'.eval z = 1 := by
        have := congrArg (Polynomial.eval z) hab
        simpa only [eval_add, eval_mul, eval_one] using this
      rw [← h1, hz] at h2
      simp at h2
    refine ⟨P', Q', hroot, funext fun z => ?_⟩
    rw [eq_div_iff (hroot z)]
    exact congrFun hmul z
  · rintro ⟨P, Q, hQ, rfl⟩
    exact ⟨P, Q, fun h0 => hQ 0 (by simp [h0]), fun z _ => rfl⟩

end MainText

end ConservationLaws
