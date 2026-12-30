/-
Polynomial lemmas for the rational activations (Section `an-retained` of
`c2-analytic.tex`, "Nonpolynomial rational `σ` without real poles").
-/
import ConservationLaws.Dilation.Descent
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Algebra.Polynomial

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ConservationLaws

namespace Dilation

open scoped Topology Classical
open Finset Polynomial Filter

/-- The homogenization `Q^n F(U/Q)` of `F` of degree at most `n`. -/
noncomputable def hom (F : ℝ[X]) (n : ℕ) (U Q : ℝ[X]) : ℝ[X] :=
  ∑ i ∈ range (n + 1), C (F.coeff i) * U ^ i * Q ^ (n - i)

section field

variable {K : Type*} [Field K] [Algebra ℝ K]

theorem aeval_hom (F : ℝ[X]) {n : ℕ} (hn : F.natDegree ≤ n) (U Q : ℝ[X]) (y : K)
    (hq : aeval y Q ≠ 0) :
    aeval y (hom F n U Q) = aeval y Q ^ n * aeval (aeval y U / aeval y Q) F := by
  rw [hom, map_sum, aeval_eq_sum_range' (Nat.lt_succ_of_le hn), mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
  simp only [map_mul, map_pow, aeval_C, Algebra.smul_def, div_pow]
  have : aeval y Q ^ n = aeval y Q ^ i * aeval y Q ^ (n - i) := by
    rw [← pow_add]
    congr 1
    omega
  rw [this]
  field_simp

theorem aeval_hom_root (F : ℝ[X]) (n : ℕ) (U Q : ℝ[X]) (y : K) (hq : aeval y Q = 0) :
    aeval y (hom F n U Q) = algebraMap ℝ K (F.coeff n) * aeval y U ^ n := by
  rw [hom, map_sum, sum_range_succ, sum_eq_zero, zero_add]
  · simp
  · intro i hi
    have : n - i ≠ 0 := by
      have := mem_range.mp hi
      omega
    simp [hq, this]

end field

theorem natDegree_wr_le (F G : ℝ[X]) {f g : ℕ} (hF : F.natDegree ≤ f) (hG : G.natDegree ≤ g) :
    (derivative F * G - F * derivative G).natDegree ≤ f + g - 1 := by
  by_cases hF0 : F.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero hF0]
    simp only [derivative_C, zero_mul, zero_sub, natDegree_neg]
    exact (natDegree_C_mul_le _ _).trans ((natDegree_derivative_le G).trans (by omega))
  by_cases hG0 : G.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero hG0]
    simp only [derivative_C, mul_zero, sub_zero]
    exact (natDegree_mul_C_le _ _).trans ((natDegree_derivative_le F).trans (by omega))
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · exact natDegree_mul_le.trans (by have := natDegree_derivative_le F; omega)
  · exact natDegree_mul_le.trans (by have := natDegree_derivative_le G; omega)

/-- The numerator of `(A/B)'` has degree at most `2 max(deg A, deg B) - 2`. -/
theorem natDegree_N_le (A B : ℝ[X]) (hB : B.natDegree ≠ 0) :
    (derivative A * B - A * derivative B).natDegree
      ≤ 2 * max A.natDegree B.natDegree - 2 := by
  rcases eq_or_ne A.natDegree B.natDegree with hab | hab
  · have hB0 : B ≠ 0 := fun h => hB (by rw [h, natDegree_zero])
    have hlc : B.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hB0
    have h1 : (A - C (A.leadingCoeff / B.leadingCoeff) * B).natDegree ≤ B.natDegree - 1 := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [coeff_sub, coeff_C_mul]
      rcases eq_or_lt_of_le (show B.natDegree ≤ N by omega) with h | h
      · have hA : A.coeff N = A.leadingCoeff := by
          rw [← h, ← hab]
          rfl
        have hB' : B.coeff N = B.leadingCoeff := by
          rw [← h]
          rfl
        rw [hA, hB']
        field_simp
        ring
      · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt h]
        ring
    have e : derivative A * B - A * derivative B
        = derivative (A - C (A.leadingCoeff / B.leadingCoeff) * B) * B
          - (A - C (A.leadingCoeff / B.leadingCoeff) * B) * derivative B := by
      simp only [derivative_sub, derivative_mul, derivative_C, zero_mul, zero_add]
      ring
    rw [e]
    refine (natDegree_wr_le _ _ h1 le_rfl).trans ?_
    omega
  · refine (natDegree_wr_le _ _ le_rfl le_rfl).trans ?_
    omega

theorem eventually_eval_ne_zero {Q : ℝ[X]} (hQ : Q ≠ 0) : ∀ᶠ y in atTop, Q.eval y ≠ 0 := by
  obtain ⟨M, hM⟩ := (Polynomial.finite_setOfPred_isRoot hQ).bddAbove
  filter_upwards [eventually_gt_atTop M] with y hy h0
  exact absurd (hM h0) (not_le.mpr hy)

theorem exists_bound_comp {f : ℝ → ℝ} (hf : Continuous f) (M : ℝ) :
    ∃ M', ∀ z, |z| ≤ M → |f z| ≤ M' := by
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn hf.continuousOn
  exact ⟨C, fun z hz => by simpa using hC z (abs_le.mp hz)⟩

/-- If `M = L² h` near every zero of `L`, with `h` continuous there, then `L²` divides `M`. -/
theorem sq_dvd_of_local {M L : ℂ[X]} (hL : L ≠ 0)
    (h : ∀ x0, L.eval x0 = 0 → ∃ hh : ℂ → ℂ, ContinuousAt hh x0 ∧
      ∀ᶠ y in 𝓝[≠] x0, M.eval y = L.eval y ^ 2 * hh y) : L ^ 2 ∣ M := by
  by_cases hM : M = 0
  · rw [hM]
    exact dvd_zero _
  rw [IsAlgClosed.dvd_iff_roots_le_roots (pow_ne_zero 2 hL) hM, roots_pow,
    Multiset.le_iff_count]
  intro a
  rw [Multiset.count_nsmul, count_roots, count_roots]
  by_cases ha : L.eval a = 0
  swap
  · rw [rootMultiplicity_eq_zero ha]
    simp
  obtain ⟨hh, hc, he⟩ := h a ha
  obtain ⟨L1, hL1, hL1d⟩ := L.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hL a
  obtain ⟨M1, hM1, hM1d⟩ := M.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hM a
  by_contra hlt
  push Not at hlt
  have hM1a : M1.eval a ≠ 0 := fun h0 => hM1d (dvd_iff_isRoot.mpr h0)
  have key : ∀ᶠ y in 𝓝[≠] a, M1.eval y
      = (y - a) ^ (2 * rootMultiplicity a L - rootMultiplicity a M)
        * (L1.eval y ^ 2 * hh y) := by
    filter_upwards [he, self_mem_nhdsWithin] with y hy hne
    have hya : y - a ≠ 0 := sub_ne_zero.mpr hne
    have e1 := congrArg (eval y) hL1
    have e2 := congrArg (eval y) hM1
    simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C] at e1 e2
    rw [e2, e1] at hy
    have hp : (y - a) ^ (2 * rootMultiplicity a L) = (y - a) ^ rootMultiplicity a M
        * (y - a) ^ (2 * rootMultiplicity a L - rootMultiplicity a M) := by
      rw [← pow_add]
      congr 1
      omega
    have h3 : (y - a) ^ rootMultiplicity a M * M1.eval y = (y - a) ^ rootMultiplicity a M
        * ((y - a) ^ (2 * rootMultiplicity a L - rootMultiplicity a M)
          * (L1.eval y ^ 2 * hh y)) := by
      rw [hy, mul_pow, ← pow_mul, mul_comm (rootMultiplicity a L) 2, hp]
      ring
    exact mul_left_cancel₀ (pow_ne_zero _ hya) h3
  have t1 : Tendsto (fun y => M1.eval y) (𝓝[≠] a) (𝓝 (M1.eval a)) :=
    (M1.continuous.tendsto a).mono_left nhdsWithin_le_nhds
  have t2 : Tendsto (fun y => (y - a) ^ (2 * rootMultiplicity a L - rootMultiplicity a M)
      * (L1.eval y ^ 2 * hh y)) (𝓝[≠] a) (𝓝 0) := by
    have hcont : ContinuousAt (fun y => (y - a)
        ^ (2 * rootMultiplicity a L - rootMultiplicity a M) * (L1.eval y ^ 2 * hh y)) a := by
      refine ContinuousAt.mul ?_ ?_
      · fun_prop
      · exact (L1.continuous.continuousAt.pow 2).mul hc
    have h0 := hcont.tendsto
    simp only [sub_self] at h0
    rw [zero_pow (by omega), zero_mul] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  exact hM1a (tendsto_nhds_unique (t1.congr' key) t2)

/-- The local computation at a pole of order `κ' + 1`. -/
theorem loc_alg {e Az B2z Nzz N2z c w r : ℂ} {κ' : ℕ}
    (hN : Nzz + ((κ' : ℂ) + 1) * Az * B2z = e * N2z)
    (he : e ≠ 0) (hB : B2z ≠ 0) (hNz : Nzz ≠ 0)
    (h : c * (Az / (e ^ (κ' + 1) * B2z))
      + w * (e ^ κ' * Nzz / (e ^ (κ' + 1) * B2z) ^ 2) + r = 0) :
    w - c / ((κ' : ℂ) + 1) * e
      = e ^ 2 * ((-(c / ((κ' : ℂ) + 1)) * N2z - r * e ^ κ' * B2z ^ 2) / Nzz) := by
  have hk : ((κ' : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero κ'
  have h1 : c * Az * B2z * e + w * Nzz + r * e ^ (κ' + 2) * B2z ^ 2 = 0 := by
    have h2 := congrArg (fun t => t * (e ^ (κ' + 2) * B2z ^ 2)) h
    simp only [zero_mul] at h2
    rw [← h2]
    field_simp
    ring
  rw [mul_div_assoc', eq_div_iff hNz]
  field_simp
  linear_combination ((κ' : ℂ) + 1) * h1 - c * e * hN

theorem poly_zero_of_vals {g : ℝ → ℝ} (hc : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    (hn : ¬ ∃ c : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, g x = c) {t : ℝ} (ht : t ≠ 0) (p : ℝ[X])
    (h : ∀ x ∈ Set.Icc (0 : ℝ) 1, p.eval (t * g x) = 0) : p = 0 := by
  push Not at hn
  obtain ⟨x1, hx1, hne⟩ := hn (g 0)
  have hsub : Set.uIcc (0 : ℝ) x1 ⊆ Set.Icc (0 : ℝ) 1 := by
    rw [Set.uIcc_of_le hx1.1]
    exact Set.Icc_subset_Icc le_rfl hx1.2
  have hiv := intermediate_value_uIcc (hc.mono hsub)
  have hinf : (Set.uIcc (g 0) (g x1)).Infinite := by
    rw [Set.uIcc]
    exact Set.Icc_infinite (by
      rcases lt_or_gt_of_ne hne with h1 | h1
      · rw [min_eq_right h1.le, max_eq_left h1.le]
        exact h1
      · rw [min_eq_left h1.le, max_eq_right h1.le]
        exact h1)
  apply eq_zero_of_infinite_isRoot
  refine Set.Infinite.mono ?_ (hinf.image (f := fun z => t * z)
    (fun a _ b _ hab => mul_left_cancel₀ ht hab))
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨x, hx, rfl⟩ := hiv hz
  exact h x (hsub hx)

end Dilation

end ConservationLaws
