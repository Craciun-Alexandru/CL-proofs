/-
Section `an-rad` of Appendix `sec:appendix-analytic` (sections/appendix/c2-analytic.tex), the
normal form of "Allowing moving coefficients" (Lemma A1 of the blueprint `paths`): the
data. With `m ≥ 2` least such that `σ^m` is rational, `σ^m = A/B` in lowest terms, and
`R = -P₂/P₁ = -N/X^e`, the relation `R (σ^m)' = m σ^m` reads `N · W(B, A) = -m X^e A B`
(`W(B, A) = B A' - B' A`); the hypothesis on the exponents of `R` gives the congruences
`j ≡ e + 1 mod m` and the divisibilities `B^q ∣ N`, `A^q ∣ X^{e'} N`.
-/
import ConservationLaws.Algebraic.CaseE
import ConservationLaws.ForMathlib.PolynomialWronskian

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ConservationLaws

namespace Alg

open scoped Topology Classical
open Polynomial Filter ConservationLaws.Dilation ConservationLaws.AnalyticStatement

/-- The data of the normal form (Lemma A1 of the blueprint `paths`). -/
structure NFCtx (σ : ℝ → ℝ) (P1 P2 : ℝ[X]) where
  m : ℕ
  A : ℝ[X]
  B : ℝ[X]
  N : ℝ[X]
  e : ℕ
  hm : 2 ≤ m
  hmin : ∀ k : ℕ, 1 ≤ k → k < m → ¬ IsRat (fun z => σ z ^ k)
  hcop : IsCoprime A B
  hA : A ≠ 0
  hB0 : B.eval 0 ≠ 0
  hS : ∀ z, B.eval z * σ z ^ m = A.eval z
  hL : X ^ e * P2 = N * P1
  hW : N * wronskian B A = -(C (m : ℝ) * X ^ e * A * B)
  hN : N ≠ 0
  hNe : N.coeff e = 0
  hH5 : ∀ c : ℝ, N ≠ C c * X ^ (e + 1)
  hmod : ∀ j, N.coeff j ≠ 0 → j % m = (e + 1) % m
  htop : ∀ j, N.coeff j ≠ 0 → e + 1 < j → B ^ ((j - e - 1) / m) ∣ N
  hbot : ∀ j, N.coeff j ≠ 0 → j < e → ∃ e' : ℕ, A ^ ((e + 1 - j) / m) ∣ X ^ e' * N

theorem isCoprime_X_of_eval {B : ℝ[X]} (hB0 : B.eval 0 ≠ 0) : IsCoprime B X := by
  refine (irreducible_X.coprime_iff_not_dvd.mpr ?_).symm
  rw [X_dvd_iff, coeff_zero_eq_eval_zero]
  exact hB0

/-- `σ^n = A₁/B₁` forces `m ∣ n` and `A₁/B₁ = (A/B)^{n/m}`. -/
theorem dvd_of_rat_pow {σ : ℝ → ℝ} (hσc : Continuous σ) {m : ℕ} (hm : 1 ≤ m)
    (hmin : ∀ k : ℕ, 1 ≤ k → k < m → ¬ IsRat (fun z => σ z ^ k)) {A B : ℝ[X]} (hA : A ≠ 0)
    (hS : ∀ z, B.eval z * σ z ^ m = A.eval z) {n : ℕ} {A₁ B₁ : ℝ[X]} (hB₁ : B₁ ≠ 0)
    (h₁ : ∀ z, B₁.eval z * σ z ^ n = A₁.eval z) :
    m ∣ n ∧ B₁ * A ^ (n / m) = A₁ * B ^ (n / m) := by
  have key : ∀ z, (B₁ * A ^ (n / m)).eval z * σ z ^ (n % m) = (A₁ * B ^ (n / m)).eval z := by
    intro z
    have hpow : σ z ^ n = σ z ^ (n % m) * (σ z ^ m) ^ (n / m) := by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    have h1 := h₁ z
    rw [hpow] at h1
    have h2 : (B.eval z * σ z ^ m) ^ (n / m) = A.eval z ^ (n / m) := by rw [hS z]
    rw [eval_mul, eval_mul, eval_pow, eval_pow]
    linear_combination B.eval z ^ (n / m) * h1 - B₁.eval z * σ z ^ (n % m) * h2
  have hρ : n % m = 0 := by
    by_contra hρ
    exact hmin (n % m) (by omega) (Nat.mod_lt n (by omega))
      (isRat_of_mul_eq (hσc.pow _) (mul_ne_zero hB₁ (pow_ne_zero _ hA)) key)
  refine ⟨Nat.dvd_of_mod_eq_zero hρ, Polynomial.funext fun z => ?_⟩
  have := key z
  rw [hρ, pow_zero, mul_one] at this
  exact this

/-- The relation `R (σ^m)' = m σ^m` as a polynomial identity. -/
theorem wronskian_rel {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) (hnr : ¬ IsRat σ)
    {P1 P2 : ℝ[X]} (hrel : ∀ z, P2.eval z * deriv σ z + P1.eval z * σ z = 0) {m : ℕ}
    {A B : ℝ[X]} (hS : ∀ z, B.eval z * σ z ^ m = A.eval z) :
    P2 * wronskian B A + C (m : ℝ) * A * B * P1 = 0 := by
  have hσc := continuous_of_analytic hσ
  have hder : ∀ z, (derivative B).eval z * σ z ^ m
      + B.eval z * ((m : ℝ) * σ z ^ (m - 1) * deriv σ z) = (derivative A).eval z := by
    intro z
    have h1 := (B.hasDerivAt z).mul ((hσ z trivial).differentiableAt.hasDerivAt.pow m)
    have h3 : HasDerivAt (fun y => B.eval y * σ y ^ m) ((derivative A).eval z) z :=
      (A.hasDerivAt z).congr_of_eventuallyEq (Eventually.of_forall hS)
    exact h1.unique h3
  refine (lin_zero hσc hnr (W := 0) fun z => ?_).1
  rw [eval_zero, zero_add]
  have h1 := hder z
  have h2 := hS z
  have h3 := hrel z
  simp only [wronskian, eval_add, eval_mul, eval_sub, eval_C]
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · subst hm0
    simp only [pow_zero, mul_one, Nat.cast_zero, zero_mul, mul_zero, add_zero] at h1 h2 ⊢
    rw [← h1, ← h2]
    ring
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at h1
    linear_combination (P2.eval z * B.eval z * σ z) * (-h1)
      + (P2.eval z * (derivative B).eval z * σ z - ((k + 1 : ℕ) : ℝ) * B.eval z * P1.eval z
        * σ z) * h2
      + (((k + 1 : ℕ) : ℝ) * B.eval z ^ 2 * σ z ^ (k + 1)) * h3

/-- **The data of the normal form**, from the hypotheses of `algRadNormalForm`. -/
theorem exists_nfCtx {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) (hnr : ¬ IsRat σ)
    (hpow : ∃ N : ℕ, 2 ≤ N ∧ IsRat (fun z => σ z ^ N)) {P1 P2 : ℝ[X]} (hP1 : P1 ≠ 0)
    (hrel : ∀ z, P2.eval z * deriv σ z + P1.eval z * σ z = 0)
    (hex : ∃ (e : ℕ) (N : ℝ[X]), X ^ e * P2 = N * P1 ∧
        ∀ j : ℕ, N.coeff j ≠ 0 → j ≠ e + 1 → ∃ A B : ℝ[X], A ≠ 0 ∧ B ≠ 0 ∧
          (∀ z, B.eval z * σ z ^ ((j : ℤ) - e - 1).natAbs = A.eval z) ∧
          ((e + 1 < j ∧ ∃ (e' : ℕ) (M : ℝ[X]), X ^ e' * (N * A) = M * B)
            ∨ (j < e ∧ ∃ (e' : ℕ) (M : ℝ[X]), X ^ e' * (N * B) = M * A)))
    (hna : ∀ a : ℝ, P2 ≠ C a * X * P1) : Nonempty (NFCtx σ P1 P2) := by
  have hσc := continuous_of_analytic hσ
  -- the least `m`
  have hex' : ∃ k, 1 ≤ k ∧ IsRat (fun z => σ z ^ k) := by
    obtain ⟨N, hN, h⟩ := hpow
    exact ⟨N, by omega, h⟩
  set m := Nat.find hex' with hmdef
  have hmspec := Nat.find_spec hex'
  have hmin : ∀ k : ℕ, 1 ≤ k → k < m → ¬ IsRat (fun z => σ z ^ k) := fun k hk hkm hr =>
    Nat.find_min hex' hkm ⟨hk, hr⟩
  have hm2 : 2 ≤ m := by
    have h1 := hmspec.1
    by_contra h
    have : m = 1 := by omega
    apply hnr
    have h2 := hmspec.2
    rw [← hmdef, this] at h2
    simpa using h2
  -- lowest terms
  obtain ⟨P, Q, hQ, hPQ⟩ := hmspec.2
  have hQ0 : Q ≠ 0 := fun h => hQ 0 (by rw [h, eval_zero])
  obtain ⟨G, A, B, hG, hPA, hQB, hcop, hB⟩ := lowest_terms P Q hQ0
  have hS : ∀ z, B.eval z * σ z ^ m = A.eval z := by
    intro z
    have h1 : σ z ^ m = P.eval z / Q.eval z := congrFun hPQ z
    have hGz : G.eval z ≠ 0 := fun h => hQ z (by rw [hQB, eval_mul, h, zero_mul])
    have h2 : Q.eval z * σ z ^ m = P.eval z := by rw [h1]; field_simp [hQ z]
    rw [hQB, hPA, eval_mul, eval_mul, mul_assoc] at h2
    exact mul_left_cancel₀ hGz h2
  have hB0 : B.eval 0 ≠ 0 := fun h => hQ 0 (by rw [hQB, eval_mul, h, mul_zero])
  have hA : A ≠ 0 := by
    intro h
    apply hnr
    refine isRat_of_const (r := 0) fun z => ?_
    have h1 := hS z
    rw [h, eval_zero] at h1
    have hBz : B.eval z ≠ 0 := fun h' => hQ z (by rw [hQB, eval_mul, h', mul_zero])
    exact pow_eq_zero_iff (by omega) |>.mp ((mul_eq_zero.mp h1).resolve_left hBz)
  -- the relation
  obtain ⟨e, N, hL, hH4⟩ := hex
  have hP2 : P2 ≠ 0 := fun h => hna 0 (by rw [h]; simp)
  have hN : N ≠ 0 := by
    intro h
    rw [h, zero_mul] at hL
    exact hP2 ((mul_eq_zero.mp hL).resolve_left (pow_ne_zero _ X_ne_zero))
  have hW : N * wronskian B A = -(C (m : ℝ) * X ^ e * A * B) := by
    have h1 := wronskian_rel hσ hnr hrel hS
    apply mul_left_cancel₀ hP1
    have h2 : X ^ e * (P2 * wronskian B A + C (m : ℝ) * A * B * P1) = 0 := by rw [h1, mul_zero]
    linear_combination h2 - wronskian B A * hL
  have hBX := isCoprime_X_of_eval hB0
  refine ⟨{
      m := m, A := A, B := B, N := N, e := e, hm := hm2, hmin := hmin, hcop := hcop
      hA := hA, hB0 := hB0, hS := hS, hL := hL, hW := hW, hN := hN, hNe := ?_, hH5 := ?_
      hmod := ?_, htop := ?_, hbot := ?_ }⟩
  · by_contra hc
    obtain ⟨A₁, B₁, -, -, -, h | h⟩ := hH4 e hc (by omega)
    · omega
    · omega
  · intro c hc
    apply hna c
    apply mul_left_cancel₀ (pow_ne_zero e (X_ne_zero : (X : ℝ[X]) ≠ 0))
    rw [hL, hc]
    ring
  · intro j hj
    by_cases hje : j = e + 1
    · rw [hje]
    obtain ⟨A₁, B₁, hA₁, hB₁, h₁, -⟩ := hH4 j hj hje
    have hdvd := (dvd_of_rat_pow hσc (by omega) hmin hA hS hB₁ h₁).1
    have hne : j ≠ e := by
      intro h
      rw [h] at hj
      obtain ⟨_, _, _, _, _, h | h⟩ := hH4 e hj (by omega) <;> omega
    rcases lt_or_gt_of_ne hje with h | h
    · have : ((j : ℤ) - e - 1).natAbs = e + 1 - j := by omega
      rw [this] at hdvd
      exact ((Nat.modEq_iff_dvd' h.le).mpr hdvd)
    · have : ((j : ℤ) - e - 1).natAbs = j - (e + 1) := by omega
      rw [this] at hdvd
      exact ((Nat.modEq_iff_dvd' h.le).mpr hdvd).symm
  · intro j hj hlt
    obtain ⟨A₁, B₁, hA₁, hB₁, h₁, h | h⟩ := hH4 j hj (by omega)
    · obtain ⟨-, e', M, hM⟩ := h
      have habs : ((j : ℤ) - e - 1).natAbs = j - e - 1 := by omega
      rw [habs] at h₁
      have hq := (dvd_of_rat_pow hσc (by omega) hmin hA hS hB₁ h₁).2
      set q := (j - e - 1) / m
      have h2 : X ^ e' * N * A ^ q = M * B ^ q := by
        apply mul_left_cancel₀ hA₁
        linear_combination A ^ q * hM + M * hq
      have h3 : B ^ q ∣ X ^ e' * N * A ^ q := ⟨M, by rw [h2, mul_comm]⟩
      have h4 := (hcop.symm.pow (m := q) (n := q)).dvd_of_dvd_mul_right h3
      exact (hBX.pow (m := q) (n := e')).dvd_of_dvd_mul_left h4
    · omega
  · intro j hj hlt
    obtain ⟨A₁, B₁, hA₁, hB₁, h₁, h | h⟩ := hH4 j hj (by omega)
    · omega
    · obtain ⟨-, e', M, hM⟩ := h
      have habs : ((j : ℤ) - e - 1).natAbs = e + 1 - j := by omega
      rw [habs] at h₁
      have hq := (dvd_of_rat_pow hσc (by omega) hmin hA hS hB₁ h₁).2
      set q := (e + 1 - j) / m
      have h2 : X ^ e' * N * B ^ q = M * A ^ q := by
        apply mul_left_cancel₀ hB₁
        linear_combination B ^ q * hM - M * hq
      have h3 : A ^ q ∣ X ^ e' * N * B ^ q := ⟨M, by rw [h2, mul_comm]⟩
      exact ⟨e', (hcop.pow (m := q) (n := q)).dvd_of_dvd_mul_right h3⟩

end Alg

end ConservationLaws
