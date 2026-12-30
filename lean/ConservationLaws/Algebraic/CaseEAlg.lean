/-
Section `an-rad` of Appendix `sec:appendix-analytic` (sections/appendix/c2-analytic.tex),
"Allowing moving coefficients": the polynomial algebra for the radicals `σ^m = 1/G(z^m)`
("class E"): reversal of a window polynomial, and the pole of `R σ^{1+mi}` for `i > 0`.
-/
import ConservationLaws.Algebraic.Rows

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ConservationLaws

namespace Alg

open Finset Polynomial

/-- The reversal of a polynomial of degree at most `2D`: `∑_j p_j X^{2D-j}`. -/
noncomputable def rev2 (D : ℕ) (P : ℝ[X]) : ℝ[X] :=
  ∑ j ∈ range (2 * D + 1), C (P.coeff j) * X ^ (2 * D - j)

theorem coeff_rev2 (D : ℕ) (P : ℝ[X]) {i : ℕ} (hi : i ≤ 2 * D) :
    (rev2 D P).coeff i = P.coeff (2 * D - i) := by
  simp only [rev2, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single (2 * D - i)]
  · rw [if_pos (by omega)]
  · intro j hj hne
    rw [if_neg]
    have := mem_range.mp hj
    omega
  · intro h
    exact absurd (mem_range.mpr (by omega)) h

theorem eval_rev2 (D : ℕ) {P : ℝ[X]} (hP : P.natDegree ≤ 2 * D) {t : ℝ} (ht : t ≠ 0) :
    (rev2 D P).eval t = t ^ (2 * D) * P.eval t⁻¹ := by
  rw [rev2, eval_finsetSum, eval_eq_sum_range' (p := P) (n := 2 * D + 1) (by omega),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ 2 * D := by have := mem_range.mp hj; omega
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  rw [inv_pow, pow_sub₀ _ ht hj']
  ring

/-- If `p_j ≠ 0` for some `j > D` (a positive exponent `1 + m(j - D)` of the window), then
`Gm^D` does not divide `N₀ · (rev2 D P)(Gm)` unless `Gm ∣ N₀`. -/
theorem not_dvd_rev2 {Gm N0 : ℝ[X]} (hGm : ¬ Gm ∣ N0) (hG0 : Gm ≠ 0) {D : ℕ} {P : ℝ[X]}
    (hP : P.natDegree ≤ 2 * D) {j : ℕ} (hj : D < j) (hPj : P.coeff j ≠ 0) :
    ¬ Gm ^ D ∣ N0 * (rev2 D P).comp Gm := by
  have hj2 : j ≤ 2 * D := by
    by_contra h
    exact hPj (coeff_eq_zero_of_natDegree_lt (by omega))
  set F := rev2 D P with hFdef
  have hFc : F.coeff (2 * D - j) ≠ 0 := by
    rw [coeff_rev2 D P (by omega)]
    rwa [show 2 * D - (2 * D - j) = j by omega]
  have hF0 : F ≠ 0 := fun h => hFc (by rw [h, coeff_zero])
  obtain ⟨F2, hFeq, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd F hF0 0
  rw [C_0, sub_zero] at hFeq hnd
  set k := rootMultiplicity 0 F
  have hk : k < D := by
    by_contra hk
    have hdvd : X ^ (2 * D - j + 1) ∣ F := by
      rw [hFeq]
      exact Dvd.dvd.mul_right (pow_dvd_pow X (by omega)) _
    exact hFc ((X_pow_dvd_iff.mp hdvd) _ (by omega))
  set a := F2.coeff 0
  have ha : a ≠ 0 := fun h => hnd (X_dvd_iff.mpr h)
  obtain ⟨F3, hF3⟩ : X ∣ F2 - C a := X_dvd_iff.mpr (by simp [a])
  have hcomp : F.comp Gm = Gm ^ k * (C a + Gm * F3.comp Gm) := by
    have : F = X ^ k * (C a + X * F3) := by
      rw [hFeq, ← hF3]
      ring
    rw [this]
    simp only [mul_comp, pow_comp, X_comp, add_comp, C_comp]
  intro hdvd
  rw [hcomp] at hdvd
  have e : Gm ^ D = Gm ^ k * Gm ^ (D - k) := by
    rw [← pow_add]
    congr 1
    omega
  rw [e, show N0 * (Gm ^ k * (C a + Gm * F3.comp Gm))
      = Gm ^ k * (N0 * (C a + Gm * F3.comp Gm)) by ring] at hdvd
  have h1 := (mul_dvd_mul_iff_left (pow_ne_zero k hG0)).mp hdvd
  have h2 : Gm ∣ N0 * (C a + Gm * F3.comp Gm) :=
    (dvd_pow_self Gm (by omega)).trans h1
  rw [show N0 * (C a + Gm * F3.comp Gm) = N0 * C a + Gm * (N0 * F3.comp Gm) by ring] at h2
  have h3 : Gm ∣ N0 * C a := (dvd_add_left (dvd_mul_right Gm _)).mp h2
  apply hGm
  have : N0 = N0 * C a * C a⁻¹ := by
    rw [mul_assoc, ← C_mul, mul_inv_cancel₀ ha, C_1, mul_one]
  rw [this]
  exact Dvd.dvd.mul_right h3 _

/-- The reversal of degree `D`: `∑_{j ≤ D} p_j X^{D-j}`. -/
noncomputable def rev1 (D : ℕ) (P : ℝ[X]) : ℝ[X] :=
  ∑ j ∈ range (D + 1), C (P.coeff j) * X ^ (D - j)

theorem coeff_rev1 (D : ℕ) (P : ℝ[X]) (i : ℕ) :
    (rev1 D P).coeff i = if i ≤ D then P.coeff (D - i) else 0 := by
  simp only [rev1, finsetSum_coeff, coeff_C_mul_X_pow]
  split_ifs with hi
  · rw [Finset.sum_eq_single (D - i)]
    · rw [if_pos (by omega)]
    · intro j hj hne
      rw [if_neg]
      have := mem_range.mp hj
      omega
    · intro h
      exact absurd (mem_range.mpr (by omega)) h
  · refine Finset.sum_eq_zero fun j hj => ?_
    rw [if_neg]
    have := mem_range.mp hj
    omega

/-- Without positive exponents in the window, the reversal is `X^D` times the reversal of
degree `D`. -/
theorem rev2_eq_of_low {D : ℕ} {P : ℝ[X]} (hP : P.natDegree ≤ 2 * D)
    (hlow : ∀ j, D < j → P.coeff j = 0) : rev2 D P = X ^ D * rev1 D P := by
  ext i
  rw [coeff_X_pow_mul', coeff_rev1]
  by_cases hi : i ≤ 2 * D
  · rw [coeff_rev2 D P hi]
    split_ifs with h1 h2
    · congr 1
      omega
    · exact hlow _ (by omega)
    · exact hlow _ (by omega)
  · rw [coeff_eq_zero_of_natDegree_lt]
    · split_ifs with h1 h2
      · omega
      · rfl
      · rfl
    · refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := 2 * D) fun j _ =>
        (natDegree_C_mul_X_pow_le _ _).trans (by omega)) ?_
      omega

end Alg

end ConservationLaws
